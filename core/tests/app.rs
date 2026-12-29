use smartnotes::app::*;
use smartnotes::check::LineState;
use smartnotes::math::{
    ApplicationEvidence, Counterexample, DerivativeDomain, DerivativeEvidence, ExtremumKind,
    ProbabilityEvidence, Rational, StepError, TrigEvidence, TrigProof,
};
use smartnotes::model::{page_at, Body, Nib, State};
use smartnotes::shapes::Shape;
use std::path::{Path, PathBuf};

struct Desk {
    app: App,
    t: f64,
}

impl Desk {
    /// A blank note, settled.
    fn new() -> Self {
        Self::with(|a| a.new_note())
    }
    fn demo() -> Self {
        Self::with(|a| a.open(0))
    }
    fn with(set: impl Fn(&mut App)) -> Self {
        Self::of(App::new(1200.0, 750.0, 2.0), set)
    }
    fn of(mut app: App, set: impl Fn(&mut App)) -> Self {
        set(&mut app);
        let mut d = Desk { app, t: 0.0 };
        d.wait(1.0);
        d
    }
    fn wait(&mut self, s: f64) {
        let end = self.t + s;
        while self.t < end {
            self.t = (self.t + 1.0 / 60.0).min(end);
            self.app.frame(self.t);
            // Once settled, nothing changes until the next timed event the
            // app itself reports, so jump straight to it (or to the end)
            // instead of drawing idle frames nobody looks at. Animations
            // still step frame by frame while `wake` says they are moving.
            match self.app.wake() {
                None => {
                    self.t = end;
                    self.app.frame(self.t);
                }
                Some(when) if when > self.t => {
                    self.t = when.min(end);
                    self.app.frame(self.t);
                }
                _ => {}
            }
        }
    }
    fn send(&mut self, id: i32, kind: Kind, phase: Phase, x: f32, y: f32) {
        self.t += 0.008;
        self.app.pointer(&Pointer { id, kind, phase, x, y, pressure: 0.5, time: self.t });
    }
    fn path(&mut self, kind: Kind, points: &[[f32; 2]]) {
        self.send(1, kind, Phase::Down, points[0][0], points[0][1]);
        for s in points.windows(2) {
            for i in 1..=10 {
                let k = i as f32 / 10.0;
                self.send(1, kind, Phase::Move, s[0][0] + (s[1][0] - s[0][0]) * k, s[0][1] + (s[1][1] - s[0][1]) * k);
            }
        }
        let end = points[points.len() - 1];
        self.send(1, kind, Phase::Up, end[0], end[1]);
        self.app.frame(self.t);
    }
    fn drag(&mut self, kind: Kind, a: [f32; 2], b: [f32; 2]) {
        self.path(kind, &[a, b]);
    }
    fn tap(&mut self, x: f32, y: f32) {
        self.send(1, Kind::Pen, Phase::Down, x, y);
        self.send(1, Kind::Pen, Phase::Up, x, y);
        self.wait(1.5);
    }
    /// Where a button is. There's no pressing one that isn't on screen.
    fn find(&self, h: Hit) -> [f32; 2] {
        self.app.place(h).unwrap_or_else(|| panic!("{h:?} isn't on screen"))
    }
    fn press(&mut self, h: Hit) {
        let [x, y] = self.find(h);
        self.tap(x, y);
    }
    fn write(&mut self, s: &str) {
        s.chars().for_each(|c| self.app.key(c));
    }
    fn ink(&self) -> usize {
        self.app.note().unwrap().live_items().count()
    }
    /// Screen to page.
    fn page(&self, x: f32, y: f32) -> [f32; 2] {
        self.app.scene.camera.to_world(x, y)
    }
    fn words(&self) -> Vec<String> {
        let n = self.app.note().unwrap();
        n.live_items().filter_map(|i| if let Body::Words { text, .. } = &i.body { Some(text.clone()) } else { None }).collect()
    }
}

fn folder(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("smartnotes-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

fn pdf_ask(app: &App) -> u64 {
    match app.asks.last() {
        Some(Ask::Pdf(id)) => *id,
        ask => panic!("expected a PDF request, got {ask:?}"),
    }
}

fn camera_ask(app: &App) -> u64 {
    match app.asks.last() {
        Some(Ask::Camera(id)) => *id,
        ask => panic!("expected a camera request, got {ask:?}"),
    }
}

fn stage_page(dir: &Path, id: u64, text: &str) {
    let sheet = smartnotes::print::page(
        &[smartnotes::print::print(65., 200., 24., text), smartnotes::print::print(65., 300., 24., "2. Next question")],
        &[],
    );
    smartnotes::store::save_picture(dir, id, &sheet).unwrap();
}

// ---- writing ----

#[test]
fn pen_writes_and_finger_does_not() {
    let mut d = Desk::new();
    d.drag(Kind::Finger, [400.0, 300.0], [500.0, 300.0]);
    assert_eq!(d.ink(), 0);
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    assert_eq!(d.ink(), 1);
}

#[test]
fn finger_draws_when_asked_to() {
    let mut d = Desk::new();
    d.app.tap(Hit::Finger);
    d.drag(Kind::Finger, [400.0, 300.0], [500.0, 300.0]);
    assert_eq!(d.ink(), 1);
    // Two fingers still scroll, and leave no mark.
    d.wait(2.0);
    d.send(1, Kind::Finger, Phase::Down, 400.0, 500.0);
    d.send(2, Kind::Finger, Phase::Down, 600.0, 500.0);
    for i in 1..20 {
        d.send(1, Kind::Finger, Phase::Move, 400.0, 500.0 - i as f32 * 8.0);
        d.send(2, Kind::Finger, Phase::Move, 600.0, 500.0 - i as f32 * 8.0);
    }
    d.send(1, Kind::Finger, Phase::Up, 400.0, 340.0);
    d.send(2, Kind::Finger, Phase::Up, 600.0, 340.0);
    d.wait(1.0);
    assert_eq!(d.ink(), 1);
    assert!(d.page(0.0, 64.0)[1] > 50.0);
}

#[test]
fn a_palm_beside_the_pen_does_nothing() {
    let mut d = Desk::new();
    d.send(1, Kind::Pen, Phase::Down, 400.0, 300.0);
    for (id, x) in [(2, 600.0), (3, 700.0)] {
        d.send(id, Kind::Finger, Phase::Down, x, 600.0);
        d.send(id, Kind::Finger, Phase::Up, x, 600.0);
    }
    d.send(1, Kind::Pen, Phase::Move, 500.0, 300.0);
    d.send(1, Kind::Pen, Phase::Up, 500.0, 300.0);
    assert_eq!(d.ink(), 1);
}

#[test]
fn two_finger_tap_undoes() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.wait(1.0);
    for p in [Phase::Down, Phase::Up] {
        d.send(1, Kind::Finger, p, 500.0, 400.0);
        d.send(2, Kind::Finger, p, 600.0, 400.0);
    }
    assert_eq!(d.ink(), 0);
    d.app.redo();
    assert_eq!(d.ink(), 1);
}

#[test]
fn tools_leave_while_writing_and_come_back() {
    let mut d = Desk::new();
    let [x, y] = d.find(Hit::Tool(Tool::Eraser));
    d.send(1, Kind::Pen, Phase::Down, 400.0, 300.0);
    d.wait(0.4);
    // Writing on the page keeps the top bar and dock visible and steady.
    assert!(d.app.place(Hit::Home).is_some(), "top bar never hides while writing");
    assert!(d.app.place(Hit::Tool(Tool::Eraser)).is_some(), "dock stays visible when writing above it");
    d.send(1, Kind::Pen, Phase::Move, x, y - 120.0);
    d.send(1, Kind::Pen, Phase::Up, x, y - 120.0);
    assert_eq!(d.ink(), 1);
    d.wait(0.5);
    d.tap(x, y);
    assert_eq!(d.app.tool, Tool::Eraser);
}

#[test]
fn tools_stay_down_while_you_write_where_they_go() {
    let mut d = Desk::new();
    let [x, y] = d.find(Hit::Tool(Tool::Eraser));
    d.drag(Kind::Pen, [400.0, 500.0], [x, y]);
    d.wait(3.0);
    assert_eq!(d.app.wake(), None);
    // So a line can be finished there.
    assert_eq!(d.app.place(Hit::Tool(Tool::Eraser)), None);
    d.drag(Kind::Pen, [x, y], [x + 40.0, y]);
    assert_eq!((d.ink(), d.app.tool), (2, Tool::Pen));
    d.wait(3.0);
    // What's left of them brings them back, and so does writing further up.
    d.press(Hit::Untuck);
    assert!(d.app.place(Hit::Tool(Tool::Eraser)).is_some());
    d.drag(Kind::Pen, [400.0, 500.0], [x, y]);
    d.wait(3.0);
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.wait(3.0);
    d.press(Hit::Tool(Tool::Eraser));
    assert_eq!(d.app.tool, Tool::Eraser);
}

#[test]
fn each_tool_has_its_settings_beside_it() {
    for (w, h) in [(1200.0, 750.0), (800.0, 1280.0), (400.0, 800.0)] {
        let mut d = Desk::of(App::new(w, h, 2.0), |a| a.new_note());
        d.press(Hit::Color(4));
        assert_eq!(d.app.shelf.kit.color, smartnotes::theme::COBALT);
        // Sliding along the pen's sizes, past the end and back.
        let [x, y] = d.find(Hit::Weight);
        d.drag(Kind::Finger, [x, y], [x + 300.0, y]);
        assert_eq!(d.app.shelf.kit.sizes[0], 4);
        d.drag(Kind::Pen, [x, y], [x - 80.0, y]);
        assert_eq!(d.app.shelf.kit.sizes[0], 0);
        d.press(Hit::Tool(Tool::Marker));
        d.press(Hit::Marker(3));
        d.press(Hit::Tool(Tool::Eraser));
        d.press(Hit::Rub(true));
        d.press(Hit::Tool(Tool::Lasso));
        d.press(Hit::LassoBox(true));
        d.press(Hit::Tool(Tool::Shape));
        d.press(Hit::Shape(Shape::Arrow));
        d.press(Hit::Tool(Tool::Words));
        d.press(Hit::Words(3));
        let kit = d.app.shelf.kit;
        assert!(kit.rub && kit.lasso_box && kit.shape == Shape::Arrow && kit.words == 3 && kit.marker == smartnotes::theme::MARKERS[3]);
        // None of it wrote on the page.
        assert_eq!(d.ink(), 0);
        assert_eq!(d.app.wake(), None);
    }
}

#[test]
fn a_colour_of_your_own_stays_at_hand() {
    let mut d = Desk::new();
    let mine = smartnotes::theme::PINK;
    d.press(Hit::Menu(Menu::Pen));
    d.app.tap(Hit::Ink(mine));
    d.app.tap(Hit::Dismiss);
    d.wait(1.0);
    d.press(Hit::Color(0));
    assert_eq!(d.app.shelf.kit.color, smartnotes::theme::INK);
    d.press(Hit::Ink(mine));
    assert_eq!(d.app.shelf.kit.color, mine);
}

#[test]
fn select_all_takes_the_page_you_see() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.drag(Kind::Pen, [400.0, 400.0], [500.0, 400.0]);
    d.wait(2.0);
    d.press(Hit::Tool(Tool::Lasso));
    d.press(Hit::SelectAll);
    d.press(Hit::Delete);
    assert_eq!(d.ink(), 0);
}

#[test]
fn the_tools_keep_clear_of_the_keyboard() {
    let mut d = Desk::new();
    d.press(Hit::Tool(Tool::Words));
    let [_, below] = d.find(Hit::Tool(Tool::Pen));
    d.tap(400.0, 110.0);
    let [x, above] = d.find(Hit::Tool(Tool::Pen));
    assert!(below > 600.0 && above < 200.0);
    // And the words keep clear of them.
    let n = d.app.note().unwrap();
    let top = d.app.scene.camera.to_screen(n.items().last().unwrap().bounds).y;
    assert!(top > above + 36.0);
    d.write("hi");
    d.tap(x, above);
    assert_eq!(d.app.tool, Tool::Pen);
    assert!(d.find(Hit::Tool(Tool::Pen))[1] > 600.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn nothing_redraws_when_nothing_happens() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.wait(3.0);
    assert_eq!(d.app.wake(), None);
    for set in [|a: &mut App| a.tap(Hit::Search), |a: &mut App| a.open(3), |_: &mut App| {}] {
        assert_eq!(Desk::with(set).app.wake(), None);
    }
}

#[test]
fn a_pen_pause_schedules_one_read_for_the_changed_line() {
    let mut d = Desk::demo();
    d.app.set_read_pause(0.25);
    d.wait(0.5);
    assert!(d.app.take_reads().is_empty());
    let n = d.app.note().unwrap();
    let l = n.lines(0)[1];
    let c = d.app.scene.camera;
    let (x, y) = (c.x + c.zoom * (l.left + l.right) / 2.0, c.y + c.zoom * (l.top + l.bottom) / 2.0);
    d.drag(Kind::Pen, [x, y], [x + 30.0, y]);
    d.wait(0.1);
    assert!(d.app.take_reads().is_empty());
    // Still writing before the pause resets it instead of queuing twice.
    d.drag(Kind::Pen, [x + 10.0, y], [x + 40.0, y]);
    d.wait(0.1);
    assert!(d.app.take_reads().is_empty());
    d.wait(0.3);
    let jobs = d.app.take_reads();
    assert_eq!(jobs.len(), 1);
    assert_eq!(jobs[0].question, 0);
    assert_eq!(jobs[0].note, d.app.note().unwrap().id);
    assert!(d.app.note().unwrap().lines(0).iter().any(|l| l.fingerprint == jobs[0].fingerprint));
    d.wait(3.0);
    assert_eq!(d.app.wake(), None);
    assert!(d.app.take_reads().is_empty());
}

#[test]
fn eraser_takes_whole_strokes_and_undo_returns_them() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.drag(Kind::Pen, [400.0, 500.0], [500.0, 500.0]);
    d.drag(Kind::Eraser, [450.0, 280.0], [450.0, 320.0]);
    assert_eq!(d.ink(), 1);
    d.app.undo();
    assert_eq!(d.ink(), 2);
}

#[test]
fn area_eraser_cuts_a_stroke_in_two() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [600.0, 300.0]);
    d.app.tap(Hit::Rub(true));
    d.drag(Kind::Eraser, [500.0, 270.0], [500.0, 330.0]);
    assert_eq!(d.ink(), 2);
    let [x, _] = d.page(500.0, 300.0);
    assert!(d.app.note().unwrap().live_items().all(|s| s.points().iter().all(|p| (p.x - x).abs() > 8.0)));
    d.app.undo();
    assert_eq!(d.ink(), 1);
    d.app.redo();
    assert_eq!(d.ink(), 2);
}

/// A damaged note can hold an ink item with no points; its library
/// thumbnail and the area eraser must both leave it alone, not panic.
#[test]
fn an_empty_ink_item_is_harmless_to_draw_and_erase() {
    let mut d = Desk::new();
    let i = match d.app.screen {
        Screen::Note(i) => i,
        _ => panic!("a note is open"),
    };
    let mut empty = smartnotes::model::Item::ink(Vec::new(), Nib::Ball, smartnotes::theme::INK);
    empty.bounds = smartnotes::draw::rect(100.0, 100.0, 60.0, 20.0);
    d.app.notes[i].items_mut().push(empty);
    let id = d.app.notes[i].id;
    d.app.go_home();
    d.wait(1.0);
    let at = d.app.notes.iter().position(|n| n.id == id).unwrap();
    d.app.open(at);
    d.app.tap(Hit::Rub(true));
    let c = d.app.scene.camera;
    let on = |x: f32, y: f32| [c.x + c.zoom * x, c.y + c.zoom * y];
    d.drag(Kind::Eraser, on(110.0, 110.0), on(150.0, 110.0));
    d.wait(0.5);
}

#[test]
fn holding_the_pen_still_straightens_the_line() {
    let mut d = Desk::new();
    d.send(1, Kind::Pen, Phase::Down, 300.0, 300.0);
    for i in 1..=30 {
        let wobble = (i as f32 * 0.5).sin() * 5.0;
        d.send(1, Kind::Pen, Phase::Move, 300.0 + i as f32 * 8.0, 300.0 + i as f32 * 3.0 + wobble);
    }
    d.send(1, Kind::Pen, Phase::Move, 540.0, 390.0);
    d.wait(0.8);
    d.send(1, Kind::Pen, Phase::Up, 540.0, 390.0);
    let n = d.app.note().unwrap();
    let p = n.live_items().next().unwrap().points();
    let (a, b) = (p[0], p[p.len() - 1]);
    let off = |q: &smartnotes::model::Point| ((b.x - a.x) * (q.y - a.y) - (b.y - a.y) * (q.x - a.x)).abs() / (b.x - a.x).hypot(b.y - a.y);
    assert!(p.iter().all(|q| off(q) < 0.1));
}

#[test]
fn rough_shapes_come_out_tidy() {
    let mut d = Desk::new();
    d.app.tool = Tool::Shape;
    d.path(Kind::Pen, &[[300.0, 300.0], [503.0, 296.0], [498.0, 452.0], [304.0, 447.0], [302.0, 304.0]]);
    let n = d.app.note().unwrap();
    let s = n.live_items().next().unwrap();
    let b = s.bounds;
    let on_edge = |x: f32, y: f32| (x - b.x).abs() < 0.1 || (x - b.right()).abs() < 0.1 || (y - b.y).abs() < 0.1 || (y - b.bottom()).abs() < 0.1;
    assert!(s.points().iter().all(|p| on_edge(p.x, p.y)), "not a clean box");
}

#[test]
fn an_arrow_is_one_undo() {
    let mut d = Desk::new();
    d.app.tool = Tool::Shape;
    d.app.tap(Hit::Shape(Shape::Arrow));
    d.drag(Kind::Pen, [300.0, 300.0], [500.0, 400.0]);
    assert_eq!(d.ink(), 2);
    d.app.undo();
    assert_eq!(d.ink(), 0);
}

#[test]
fn harder_presses_make_wider_fountain_lines() {
    let wide = |press: f32| {
        let mut d = Desk::new();
        d.app.tap(Hit::Nib(Nib::Fountain));
        for (i, phase) in [Phase::Down].into_iter().chain([Phase::Move; 20]).chain([Phase::Up]).enumerate() {
            d.app.pointer(&Pointer { id: 1, kind: Kind::Pen, phase, x: 300.0 + i as f32 * 6.0, y: 300.0, pressure: press, time: 1.1 + i as f64 * 0.01 });
        }
        d.app.note().unwrap().items()[0].points()[15].r
    };
    assert!(wide(0.9) > wide(0.1) * 1.8);
}

/// Draws a shaky arc around screen (600, 400) and returns the stroke kept,
/// with how far its points sit, on average, from the arc that was meant.
fn shaky_arc(d: &mut Desk) -> (Vec<smartnotes::model::Point>, f32) {
    let (c, r) = ([600.0f32, 400.0f32], 120.0f32);
    let at = |i: usize, shake: f32| {
        let t = i as f32 / 80.0 * 2.8;
        let k = i as f32;
        let e = shake * ((k * 2.3).sin() * 0.7 + (k * 5.1 + 1.0).sin() * 0.5 + (k * 0.9).cos() * 0.3);
        [c[0] + (r + e) * t.cos(), c[1] + (r + e) * t.sin()]
    };
    let p0 = at(0, 3.0);
    d.send(1, Kind::Pen, Phase::Down, p0[0], p0[1]);
    for i in 1..=80 {
        let p = at(i, 3.0);
        d.send(1, Kind::Pen, Phase::Move, p[0], p[1]);
    }
    let end = at(80, 3.0);
    d.send(1, Kind::Pen, Phase::Up, end[0], end[1]);
    d.wait(1.0);
    let points = d.app.note().unwrap().live_items().next().unwrap().points().to_vec();
    let centre = d.page(c[0], c[1]);
    let edge = d.page(c[0] + r, c[1]);
    let radius = (edge[0] - centre[0]).hypot(edge[1] - centre[1]);
    let off = points.iter().map(|p| ((p.x - centre[0]).hypot(p.y - centre[1]) - radius).abs()).sum::<f32>() / points.len() as f32;
    (points, off)
}

#[test]
fn a_shaky_pen_stroke_is_neatened_as_the_pen_lifts() {
    use smartnotes::settings::Set;
    let mut neat = Desk::new();
    assert_eq!(neat.app.shelf.prefs.neaten, smartnotes::neaten::DEFAULT, "neatening starts on");
    let (kept, wobble) = shaky_arc(&mut neat);
    let mut plain = Desk::new();
    plain.app.tap(Hit::Set(Set::Neaten(0)));
    let (drawn, raw) = shaky_arc(&mut plain);
    assert_eq!(kept.len(), drawn.len(), "no point is added or taken away");
    assert_eq!((kept[0], kept[kept.len() - 1]), (drawn[0], drawn[drawn.len() - 1]), "the ends stay where the pen put them");
    assert!(kept.iter().zip(&drawn).all(|(a, b)| a.r == b.r), "widths are the pen's own");
    assert!(wobble < raw * 0.8, "neatened {wobble} is not much closer to the arc than {raw}");
    // The neatened stroke is still one stroke: one undo takes it away.
    neat.app.undo();
    assert_eq!(neat.ink(), 0);
}

#[test]
fn neatening_leaves_highlighter_alone() {
    use smartnotes::settings::Set;
    let marker = |level: u8| {
        let mut d = Desk::new();
        d.app.tap(Hit::Set(Set::Neaten(level)));
        d.app.tap(Hit::Tool(Tool::Marker));
        d.path(Kind::Pen, &[[300.0, 300.0], [340.0, 306.0], [380.0, 297.0], [420.0, 305.0], [460.0, 299.0]]);
        let item = d.app.note().unwrap().live_items().next().unwrap();
        assert!(matches!(item.body, Body::Ink { nib: Nib::Marker, .. }), "drew with the highlighter");
        item.points().to_vec()
    };
    assert_eq!(marker(3), marker(0));
}

#[test]
fn the_neaten_setting_is_in_writing_and_is_kept() {
    use smartnotes::settings::{Set, Topic};
    let dir = folder("neaten-setting");
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |_| {});
    d.app.tap(Hit::Settings(Topic::Writing));
    d.wait(1.0);
    d.press(Hit::Set(Set::Neaten(3)));
    assert_eq!(d.app.shelf.prefs.neaten, 3);
    d.app.save();
    drop(d);
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    assert_eq!(app.shelf.prefs.neaten, 3);
    // A shelf saved before the setting existed starts at the default.
    let shelf = dir.join("library.json");
    let mut json: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&shelf).unwrap()).unwrap();
    assert!(json["prefs"].as_object_mut().unwrap().remove("neaten").is_some());
    std::fs::write(&shelf, json.to_string()).unwrap();
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    assert_eq!(app.shelf.prefs.neaten, smartnotes::neaten::DEFAULT);
    std::fs::remove_dir_all(dir).unwrap();
}

// ---- selecting ----

#[test]
fn lassoed_ink_moves_grows_recolors_and_comes_back() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.drag(Kind::Pen, [900.0, 300.0], [1000.0, 300.0]);
    d.wait(2.0);
    d.app.tool = Tool::Lasso;
    d.path(Kind::Pen, &[[360.0, 250.0], [560.0, 250.0], [560.0, 350.0], [360.0, 350.0], [360.0, 260.0]]);
    let at = |d: &Desk, i: usize| d.app.note().unwrap().items()[i].bounds;
    let (before, other) = (at(&d, 0), at(&d, 1));
    d.wait(2.0);
    d.drag(Kind::Pen, [450.0, 300.0], [450.0, 500.0]);
    let z = d.app.scene.camera.zoom;
    assert!((at(&d, 0).y - before.y - 200.0 / z).abs() < 1.0);
    assert_eq!(at(&d, 1), other);
    d.app.tap(Hit::Menu(Menu::Recolor));
    d.app.tap(Hit::Color(6));
    assert!(matches!(d.app.note().unwrap().items()[0].body, Body::Ink { color, .. } if color == smartnotes::theme::PALETTE[6]));
    d.app.undo();
    d.app.undo();
    assert_eq!(at(&d, 0), before);
}

#[test]
fn tidying_a_line_moves_points_and_undo_restores_them_exactly() {
    let mut d = Desk::new();
    let tops = [-2.0, 1.0, -1.0, 2.0];
    for (k, dy) in tops.iter().enumerate() {
        let x = 340.0 + 60.0 * k as f32;
        d.drag(Kind::Pen, [x, 300.0 + dy], [x + 22.0, 334.0 + dy]);
    }
    d.app.tool = Tool::Lasso;
    d.path(Kind::Pen, &[[310.0, 260.0], [600.0, 260.0], [600.0, 380.0], [310.0, 380.0], [310.0, 270.0]]);
    d.wait(0.6);
    let before: Vec<_> = d.app.note().unwrap().items().iter().map(|i| (i.bounds, i.points().to_vec())).collect();
    // The action is on screen, and it moves existing points only.
    d.press(Hit::Tidy);
    let n = d.app.note().unwrap();
    assert_eq!(n.items().len(), before.len());
    let bottoms: Vec<f32> = n.items().iter().map(|i| i.bounds.bottom()).collect();
    assert!(bottoms.iter().all(|b| (b - bottoms[0]).abs() < 0.01), "{bottoms:?}");
    for (i, (_, points)) in before.iter().enumerate() {
        let now = n.items()[i].points();
        assert_eq!(now.len(), points.len());
        assert!(now.iter().zip(points).all(|(new, old)| new.x == old.x && new.r == old.r));
    }
    // One undo puts every point back exactly, and one redo tidies again.
    d.app.undo();
    let undone: Vec<_> = d.app.note().unwrap().items().iter().map(|i| (i.bounds, i.points().to_vec())).collect();
    assert_eq!(undone, before);
    d.app.redo();
    let redone: Vec<f32> = d.app.note().unwrap().items().iter().map(|i| i.bounds.bottom()).collect();
    assert!(redone.iter().all(|b| (b - redone[0]).abs() < 0.01));
}

#[test]
fn tidying_leaves_an_unclear_selection_alone() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [420.0, 336.0]);
    d.drag(Kind::Pen, [470.0, 302.0], [492.0, 338.0]);
    d.app.tool = Tool::Lasso;
    d.path(Kind::Pen, &[[370.0, 260.0], [540.0, 260.0], [540.0, 380.0], [370.0, 380.0], [370.0, 270.0]]);
    let before: Vec<_> = d.app.note().unwrap().items().iter().map(|i| i.points().to_vec()).collect();
    let steps = d.app.note().unwrap().done.len();
    // Two strokes are not a line: no movement, and no undo step to explain.
    assert!(!d.app.tidy_selection());
    assert_eq!(d.app.note().unwrap().done.len(), steps);
    let after: Vec<_> = d.app.note().unwrap().items().iter().map(|i| i.points().to_vec()).collect();
    assert_eq!(after, before);
}

#[test]
fn copied_ink_pastes_into_another_note() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.wait(2.0);
    d.app.tool = Tool::Lasso;
    d.tap(450.0, 300.0);
    d.app.tap(Hit::Copy);
    d.app.new_note();
    d.wait(1.0);
    assert_eq!(d.ink(), 0);
    d.app.tap(Hit::Paste);
    assert_eq!(d.ink(), 1);
    d.app.tap(Hit::Cut);
    assert_eq!(d.ink(), 0);
}

#[test]
fn duplicating_a_demo_note_makes_an_ordinary_note() {
    let mut d = Desk::new();
    d.app.notes[0].demo = true;
    d.app.tap(Hit::CopyNote(0));
    let copy = d.app.notes.last().expect("the copy");
    assert!(!copy.demo, "the copy is an ordinary note");
    assert!(copy.name.ends_with(" copy"));
}

#[test]
fn clearing_a_page_drops_its_selection() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.wait(2.0);
    d.app.tool = Tool::Lasso;
    d.tap(450.0, 300.0);
    d.app.tap(Hit::ClearPage);
    assert_eq!(d.ink(), 0, "the page is empty");
    d.app.tap(Hit::Copy);
    d.app.new_note();
    d.wait(1.0);
    d.app.tap(Hit::Paste);
    assert_eq!(d.ink(), 0, "cleared ink is not still on the clipboard");
}

// Set up an older clipboard, then simulate a selection whose item was
// erased before its pending Copy or Duplicate action reached the app.
fn desk_with_stale_selection() -> Desk {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.wait(2.0);
    d.app.tool = Tool::Lasso;
    d.tap(450.0, 300.0);
    d.app.tap(Hit::Copy);
    assert_eq!(d.app.shown_toast(), Some("Copied"));
    d.app.new_note();
    d.wait(5.0);
    d.app.tool = Tool::Pen;
    d.drag(Kind::Pen, [400.0, 300.0], [450.0, 300.0]);
    d.wait(2.0);
    d.app.tool = Tool::Lasso;
    d.tap(425.0, 300.0);
    let Screen::Note(i) = d.app.screen else { panic!("a note is open") };
    d.app.notes[i].items_mut()[0].alive = false;
    assert_eq!(d.ink(), 0);
    d
}

#[test]
fn stale_duplicate_does_not_paste_the_older_clipboard() {
    let mut d = desk_with_stale_selection();
    d.app.tap(Hit::Twin);
    assert_eq!(d.ink(), 0, "duplicate must never paste unrelated old ink");
    d.app.tap(Hit::Paste);
    assert_eq!(d.ink(), 1, "the older clipboard is still available for Paste");
    d.app.tap(Hit::Twin);
    assert_eq!(d.ink(), 2, "duplicate still works for a live selection");
}

#[test]
fn stale_copy_does_not_claim_to_have_copied() {
    let mut d = desk_with_stale_selection();
    d.app.tap(Hit::Copy);
    assert_ne!(d.app.shown_toast(), Some("Copied"));
    d.app.tap(Hit::Paste);
    assert_eq!(d.ink(), 1, "failed Copy does not destroy the older clipboard");
}

// ---- text ----

/// The note's only text box.
fn typed_box(d: &Desk) -> smartnotes::model::Item {
    d.app.note().unwrap().live_items().find(|i| matches!(i.body, Body::Words { .. })).unwrap().clone()
}

#[test]
fn typed_lines_past_the_last_page_get_one_of_their_own() {
    let dir = folder("long-words");
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    d.app.tool = Tool::Words;
    (0..60).for_each(|_| d.app.scroll(600.0, 400.0, 0.0, -20.0));
    d.tap(400.0, 300.0);
    let lines = |n: usize| (1..=n).map(|i| format!("line {i}")).collect::<Vec<_>>().join("\n");
    let fits = ((d.app.note().unwrap().bottom() - typed_box(&d).bounds.y) / typed_box(&d).bounds.h) as usize;
    d.write(&lines(fits));
    assert_eq!(d.app.note().unwrap().pages.len(), 1);
    // Most of it is still on the first page.
    d.write("\nand\nthree\nmore");
    d.app.key('\u{1b}');
    let n = d.app.note().unwrap();
    assert_eq!((n.pages.len(), page_at(typed_box(&d).middle()[1])), (2, 0));
    // The last line can be scrolled to, and is on a page that's exported.
    (0..200).for_each(|_| d.app.scroll(600.0, 400.0, 0.0, -100.0));
    d.wait(0.5);
    assert!(screen(&d, 0.0, typed_box(&d).bounds.bottom())[1] < 600.0);
    d.app.tap(Hit::Export);
    let Some(Ask::Export(path, _)) = d.app.asks.last().cloned() else { panic!("nothing to save") };
    assert!(String::from_utf8_lossy(&std::fs::read(path).unwrap()).contains("/Count 2"));
    // Its page can't be taken from under it.
    d.app.tap(Hit::PageGone(1));
    assert_eq!((d.words().len(), d.app.note().unwrap().pages.len()), (1, 2));
    d.app.undo();
    d.app.undo();
    assert!(d.words().is_empty());
    d.app.redo();
    // A note saved without that page has it when it opens again.
    let mut n = d.app.note().unwrap().clone();
    n.pages.truncate(1);
    smartnotes::store::save_note(&dir, &n).unwrap();
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    let back = app.notes.iter().find(|b| b.id == n.id).unwrap();
    assert_eq!((back.pages.len(), back.items() == n.items()), (2, true));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn the_view_follows_the_line_being_typed() {
    let caret = |d: &Desk| screen(d, 0.0, typed_box(d).bounds.bottom())[1];
    let write = |d: &mut Desk, s: &str| {
        d.write(s);
        d.wait(0.1);
    };
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(400.0, 200.0);
    let start = d.app.scene.camera;
    write(&mut d, "one\ntwo");
    assert_eq!(d.app.scene.camera, start, "there is room for these");
    for _ in 0..40 {
        write(&mut d, "\nmore");
        assert!((200.0..360.0).contains(&caret(&d)), "{}", caret(&d));
    }
    // The pen takes over from the keyboard, and the page holds still for it.
    let held = d.app.scene.camera;
    d.app.tool = Tool::Pen;
    d.send(1, Kind::Pen, Phase::Down, 300.0, 500.0);
    write(&mut d, "\nmore");
    d.send(1, Kind::Pen, Phase::Move, 350.0, 500.0);
    d.send(1, Kind::Pen, Phase::Up, 350.0, 500.0);
    d.wait(0.1);
    assert_eq!((d.ink(), d.app.is_typing(), d.app.scene.camera), (2, false, held));
    // A tall box opens at its last line, wherever it was tapped, and typing
    // brings that line back after a scroll.
    let up = |d: &mut Desk| (0..40).for_each(|_| d.app.scroll(600.0, 400.0, 0.0, 100.0));
    up(&mut d);
    d.app.tool = Tool::Words;
    d.tap(410.0, 300.0);
    assert!(d.app.is_typing() && (200.0..360.0).contains(&caret(&d)), "{}", caret(&d));
    up(&mut d);
    write(&mut d, "!");
    assert!(d.words()[0].ends_with("more!") && (200.0..360.0).contains(&caret(&d)), "{}", caret(&d));
}

#[test]
fn typing_makes_a_text_box_that_can_be_edited_again() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(400.0, 300.0);
    d.write("helo\u{8}lo");
    d.tap(800.0, 200.0);
    d.app.key('\u{1b}');
    assert_eq!(d.words(), ["hello"]);
    // Tapping it opens it again instead of starting another.
    d.tap(410.0, 300.0);
    d.write(" there");
    d.app.tap(Hit::Tool(Tool::Pen));
    assert_eq!(d.words(), ["hello there"]);
    d.app.undo();
    assert_eq!(d.words(), ["hello"]);
}

#[test]
fn a_tap_on_a_drawn_checkbox_ticks_that_line() {
    let mut d = Desk::new();
    d.app.shelf.kit.look.list = smartnotes::model::List::Checks;
    d.app.tool = Tool::Words;
    d.tap(300.0, 300.0);
    // Fractions and powers would be set taller than the rows are drawn.
    d.write("x = 1/2\ny = 3/4\nz = 5^2\nw = 6");
    d.app.key('\u{1b}');
    d.wait(0.1);
    let item = d.app.note().unwrap().items()[0].clone();
    let Body::Words { size, .. } = item.body else { panic!("a text box") };
    for row in 0..4 {
        let y = item.bounds.y + (row as f32 * smartnotes::words::LEAD + 0.67) * size;
        let c = d.app.scene.camera;
        d.tap((item.bounds.x + size * 0.5) * c.zoom + c.x, y * c.zoom + c.y);
        let Body::Words { ticks, .. } = d.app.note().unwrap().items()[0].body else { panic!("a text box") };
        assert_eq!(ticks, (2 << row) - 1, "row {row}");
    }
}

#[test]
fn typed_derivations_are_checked_after_a_restart() {
    let dir = folder("typed-check");
    let start = || App::load(1200.0, 750.0, 2.0, &dir);
    let mut d = Desk::of(start(), |a| a.new_note());
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("(x^2-1)/(x-1)=2\n0=1\nx=1\nx^0.5=2");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let id = d.app.note().unwrap().id;
    drop(d);
    // The verdict is not stored: it comes back from the saved text.
    let app = start();
    let n = app.notes.iter().find(|n| n.id == id).unwrap();
    let (text, size, look, ticks, w) = n
        .live_items()
        .find_map(|i| match &i.body {
            Body::Words { text, size, look, ticks, .. } => Some((text.clone(), *size, *look, *ticks, i.bounds.w)),
            _ => None,
        })
        .unwrap();
    let states = smartnotes::words::checks(&text);
    assert_eq!(states.len(), 4);
    assert_eq!(states[0], Some(LineState::Premise));
    assert_eq!(states[1], Some(LineState::Proven));
    assert_eq!(states[2], Some(LineState::Wrong { counterexample: Counterexample::x(Rational::from_int(1)) }));
    assert!(matches!(states[3], Some(LineState::Unsupported(_))));
    // What drawing gets is the same recomputed state.
    let runs = smartnotes::words::runs(&app.scene.text, &text, size, &look, ticks, w, false);
    let shown: Vec<_> = runs.iter().filter_map(|r| r.state.as_ref()).collect();
    assert!(shown.iter().any(|s| matches!(s, LineState::Proven)));
    assert!(shown.iter().any(|s| matches!(s, LineState::Wrong { .. })));
    assert!(shown.iter().any(|s| matches!(s, LineState::Unsupported(_))));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn typed_radical_and_exponential_lines_are_checked() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("sqrt(x+1)=x-1\nx=3\n2^x=8\nx=4");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert_eq!(states[0], Some(LineState::Premise));
    assert_eq!(states[1], Some(LineState::Proven));
    assert_eq!(states[2], Some(LineState::Proven));
    assert_eq!(states[3], Some(LineState::Wrong { counterexample: Counterexample::x(Rational::from_int(4)) }));
}

#[test]
fn typed_constant_radical_claims_are_checked_on_their_own() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("sqrt(2)=1.414\nsqrt(2)<3/2");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert!(matches!(states[0], Some(LineState::Wrong { .. })));
    assert_eq!(states[1], Some(LineState::Proven));
    // A lone claim is checked too, not left as an unmarked premise.
    assert!(matches!(
        smartnotes::words::checks("sqrt(2)=1.414")[0],
        Some(LineState::Wrong { .. })
    ));
    assert_eq!(
        smartnotes::words::checks("sqrt(2)<3/2")[0],
        Some(LineState::Proven)
    );
}

#[test]
fn typed_isolation_fraction_and_relation_lines_are_checked() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("sqrt(x)+1=2\nx=1\nx=2");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert_eq!(states[0], Some(LineState::Premise));
    assert_eq!(states[1], Some(LineState::Proven));
    assert_eq!(states[2], Some(LineState::Wrong { counterexample: Counterexample::x(Rational::from_int(2)) }));
    assert_eq!(
        smartnotes::words::checks("2^x+1=9\nx=3\nx=4")[1],
        Some(LineState::Proven)
    );
    assert_eq!(
        smartnotes::words::checks("2^x+1=9\nx=3\nx=4")[2],
        Some(LineState::Wrong { counterexample: Counterexample::x(Rational::from_int(4)) })
    );
    assert_eq!(
        smartnotes::words::checks("log_2(x+3)+log_2(x-1)=5\nx=5")[1],
        Some(LineState::Proven)
    );
    assert_eq!(
        smartnotes::words::checks("x^(1/2)=2\nx=4")[1],
        Some(LineState::Proven)
    );
    assert_eq!(
        smartnotes::words::checks("x!=2\nx<2 or x>2")[1],
        Some(LineState::Proven)
    );
    assert_eq!(
        smartnotes::words::checks("x=2=2\nx=2")[1],
        Some(LineState::Proven)
    );
    assert_eq!(
        smartnotes::words::checks("x<1 and x>0\n0<x<1")[1],
        Some(LineState::Proven)
    );
    assert!(matches!(
        smartnotes::words::checks("2^x+1=8\nx=2")[1],
        Some(LineState::Wrong { .. })
    ));
    for wrong in [
        "log_2(x+3)+log_2(x-1)=5\nx=4",
        "x^(1/2)=2\nx=2",
        "x!=2\nx<2",
        "x=2=2\nx=3",
        "x<1 and x>0\n0<x<2",
    ] {
        assert!(
            matches!(
                smartnotes::words::checks(wrong)[1],
                Some(LineState::Wrong { .. })
            ),
            "{wrong}"
        );
    }
}

#[test]
fn typed_linear_systems_are_checked_as_solution_sets() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("x+y=3 and x-y=1\nx=2 and y=1\nx=2 and y=2");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert_eq!(states[0], Some(LineState::Premise));
    assert_eq!(states[1], Some(LineState::Proven));
    assert_eq!(
        states[2],
        Some(LineState::Wrong {
            counterexample: Counterexample::point(vec![
                ('x', Rational::from_int(2)),
                ('y', Rational::from_int(1)),
            ]),
        })
    );
}

#[test]
fn typed_identity_rewrites_are_checked_and_marked() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("(x+1)(x-1)\nx^2-1\n(x+1)^2");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert_eq!(states[0], Some(LineState::Premise));
    assert_eq!(states[1], Some(LineState::Proven));
    assert!(matches!(states[2], Some(LineState::Wrong { .. })));
    // What drawing gets carries the same marks.
    let n = d.app.note().unwrap();
    let (size, look, ticks, w) = n
        .live_items()
        .find(|i| matches!(i.body, Body::Words { .. }))
        .map(|i| {
            let Body::Words { size, look, ticks, .. } = &i.body else { unreachable!() };
            (*size, *look, *ticks, i.bounds.w)
        })
        .unwrap();
    let runs = smartnotes::words::runs(&d.app.scene.text, &text, size, &look, ticks, w, false);
    let seen: Vec<_> = runs.iter().filter_map(|r| r.state.as_ref()).collect();
    assert!(seen.iter().any(|s| matches!(s, LineState::Proven)));
    assert!(seen.iter().any(|s| matches!(s, LineState::Wrong { .. })));
}

#[test]
fn typed_limit_claims_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "lim_{x->1} (x^2-1)/(x-1) = 2\n\
         lim_{x->1} (x^2-1)/(x-1) = 3\n\
         lim_{x->0} sin(x)/x = 1\n\
         lim_{x->0} sin(2x)/x = 2",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert_eq!(
        states[0],
        Some(LineState::Limit {
            value: smartnotes::math::LimitValue::Finite(Rational::from_int(2)),
            continuity: smartnotes::math::Continuity::NotContinuousAt(Rational::from_int(1)),
        }),
        "a removable hole has a limit without being continuous"
    );
    let Some(LineState::Wrong { counterexample }) = &states[1] else {
        panic!("a false limit claim must be red: {states:?}");
    };
    assert_eq!(
        counterexample.limit_pair(),
        Some((
            smartnotes::math::LimitValue::Finite(Rational::from_int(2)),
            smartnotes::math::LimitValue::Finite(Rational::from_int(3)),
        ))
    );
    assert_eq!(
        states[2],
        Some(LineState::Limit {
            value: smartnotes::math::LimitValue::Finite(Rational::ONE),
            continuity: smartnotes::math::Continuity::NotContinuousAt(Rational::ZERO),
        }),
        "the documented special limit is proven"
    );
    assert_eq!(
        states[3],
        Some(LineState::Limit {
            value: smartnotes::math::LimitValue::Finite(Rational::from_int(2)),
            continuity: smartnotes::math::Continuity::NotContinuousAt(Rational::ZERO),
        }),
        "the bounded L'Hopital lane proves an ordinary trigonometric quotient"
    );
}

#[test]
fn typed_radical_and_lhopital_limit_claims_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "lim_{x->1} (sqrt(x)-1)/(x-1) = 1/2\n\
         lim_{x->1} (sqrt(x)-1)/(x-1) = 1/3\n\
         lim_{x->0} (e^x-1-x)/x^2 = 1/2\n\
         lim_{x->0} (e^x-1-x)/x^2 = 1\n\
         lim_{x->1} sqrt(x^2+1) = 1",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert_eq!(
        states[0],
        Some(LineState::Limit {
            value: smartnotes::math::LimitValue::Finite(Rational::new(1, 2).unwrap()),
            continuity: smartnotes::math::Continuity::NotContinuousAt(Rational::from_int(1)),
        }),
        "a radical limit is proven by exact rationalization"
    );
    let Some(LineState::Wrong { counterexample }) = &states[1] else {
        panic!("a false radical limit claim must be red: {states:?}");
    };
    assert_eq!(
        counterexample.limit_pair(),
        Some((
            smartnotes::math::LimitValue::Finite(Rational::new(1, 2).unwrap()),
            smartnotes::math::LimitValue::Finite(Rational::new(1, 3).unwrap()),
        ))
    );
    assert_eq!(
        states[2],
        Some(LineState::Limit {
            value: smartnotes::math::LimitValue::Finite(Rational::new(1, 2).unwrap()),
            continuity: smartnotes::math::Continuity::NotContinuousAt(Rational::ZERO),
        }),
        "a bounded L'Hopital limit is proven with its preconditions"
    );
    let Some(LineState::Wrong { counterexample }) = &states[3] else {
        panic!("a false L'Hopital limit claim must be red: {states:?}");
    };
    assert_eq!(
        counterexample.limit_pair(),
        Some((
            smartnotes::math::LimitValue::Finite(Rational::new(1, 2).unwrap()),
            smartnotes::math::LimitValue::Finite(Rational::ONE),
        ))
    );
    // A quadratic radicand at a point where it is continuous and
    // positive is decided by exact substitution: the value is
    // `sqrt(2)`, so the claim `= 1` is red, not grey.
    let Some(LineState::Wrong { counterexample }) = &states[4] else {
        panic!("a continuous quadratic radicand must be decided exactly: {states:?}");
    };
    let (actual, claimed) = counterexample.limit_pair().expect("limit evidence");
    assert_ne!(actual, claimed, "the exact value sqrt(2) is not 1");
}

#[test]
fn typed_discrete_claims_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "2x+6=14\n\
         2x=8\n\
         (p ∧ q) ↔ (q ∧ p)\n\
         ¬(p ∧ q) ↔ (¬p ∧ ¬q)\n\
         {1,2} ∪ {3} = {1,2,3}\n\
         {1,2} ⊆ {1,3}\n\
         17 ≡ 5 (mod 6)\n\
         17 ≡ 4 (mod 6)\n\
         C(5,2) = 10\n\
         C(5,2) = 12\n\
         3n^2+2n+1 ∈ O(n^2)\n\
         n^3 ∈ O(n^2)\n\
         A' = B",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert_eq!(states[0], Some(LineState::Premise), "algebra keeps its chain: {states:?}");
    assert_eq!(states[1], Some(LineState::Proven));
    assert_eq!(states[2], Some(LineState::Discrete), "a true equivalence is green: {states:?}");
    let Some(LineState::Wrong { counterexample }) = &states[3] else {
        panic!("a false equivalence must be red: {states:?}");
    };
    assert_eq!(
        counterexample.discrete_evidence(),
        Some(&smartnotes::math::DiscreteEvidence::Logic {
            assignment: vec![('p', true), ('q', false)],
            left: true,
            right: false,
        }),
        "the truth-table assignment is the exact evidence"
    );
    assert_eq!(states[4], Some(LineState::Discrete));
    let Some(LineState::Wrong { counterexample }) = &states[5] else {
        panic!("a false subset claim must be red: {states:?}");
    };
    assert_eq!(
        counterexample.discrete_evidence(),
        Some(&smartnotes::math::DiscreteEvidence::SetWitness {
            element: smartnotes::math::DiscreteElement::Integer(2),
            assignment: vec![],
            in_left: true,
            in_right: false,
        })
    );
    assert_eq!(states[6], Some(LineState::Discrete));
    let Some(LineState::Wrong { counterexample }) = &states[7] else {
        panic!("a false congruence must be red: {states:?}");
    };
    assert_eq!(
        counterexample.discrete_evidence(),
        Some(&smartnotes::math::DiscreteEvidence::Congruence {
            at: 0,
            modulus: 6,
            left: 5,
            right: 4,
        })
    );
    assert_eq!(states[8], Some(LineState::Discrete));
    let Some(LineState::Wrong { counterexample }) = &states[9] else {
        panic!("a false counting claim must be red: {states:?}");
    };
    assert_eq!(
        counterexample.discrete_evidence(),
        Some(&smartnotes::math::DiscreteEvidence::Values {
            left: Rational::from_int(10),
            right: Rational::from_int(12),
        })
    );
    assert_eq!(states[10], Some(LineState::Discrete));
    let Some(LineState::Wrong { counterexample }) = &states[11] else {
        panic!("a false Big-O claim must be red: {states:?}");
    };
    assert_eq!(
        counterexample.discrete_evidence(),
        Some(&smartnotes::math::DiscreteEvidence::BigO {
            numerator_degree: 3,
            denominator_degree: 2,
        })
    );
    assert_eq!(
        states[12],
        Some(LineState::Unsupported(smartnotes::math::StepError::UnsupportedDiscrete)),
        "a complement with no universe stays grey: {states:?}"
    );
}

#[test]
fn typed_discrete_scope_stays_in_its_box() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "U = {1,2,3}\n\
         {1}' = {2,3}\n\
         A = {1,2}\n\
         A ⊆ {1,2,3}\n\
         B ⊆ {1,2,3}",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert_eq!(states[0], None, "a set definition is context, not a claim: {states:?}");
    assert_eq!(states[1], Some(LineState::Discrete), "the complement uses this box's universe");
    assert_eq!(states[2], None);
    assert_eq!(states[3], Some(LineState::Discrete), "a defined set can be checked finitely");
    assert_eq!(
        states[4],
        Some(LineState::Unsupported(smartnotes::math::StepError::UnsupportedDiscrete)),
        "an undefined set is not guessed about"
    );

    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("U = {1,2,3}\nU = {1,2}\n{1}' = {2,3}");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    for state in &states {
        assert_eq!(
            *state,
            Some(LineState::Unsupported(
                smartnotes::math::StepError::ConflictingDiscreteSet
            )),
            "conflicting universes stay grey everywhere they are used: {states:?}"
        );
    }
}

#[test]
fn typed_derivative_claims_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "d/dx (x^2+1) = 2x\n\
         d/dx (x^2) = 3x\n\
         d/dx (1/x) = -1/x^2\n\
         d/dx (sin(x)) = cos(x)\n\
         d/dx (tan(x)) = sec(x)^2",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert!(
        matches!(states[0], Some(LineState::Derivative { domain: DerivativeDomain::AllReals })),
        "a correct derivative claim is green: {states:?}"
    );
    assert!(
        matches!(states[1], Some(LineState::Wrong { .. })),
        "a wrong derivative claim is red: {states:?}"
    );
    assert!(
        matches!(
            states[2],
            Some(LineState::Derivative { domain: DerivativeDomain::Excludes(ref points) })
                if points == &[Rational::from_int(0)]
        ),
        "a reciprocal derivative keeps its domain: {states:?}"
    );
    assert!(
        matches!(states[3], Some(LineState::Derivative { domain: DerivativeDomain::AllReals })),
        "an elementary trig derivative is green: {states:?}"
    );
    assert!(
        matches!(states[4], Some(LineState::Derivative { domain: DerivativeDomain::Unlisted })),
        "a tangent derivative reports its unlisted domain: {states:?}"
    );
}

#[test]
fn wrong_trig_derivatives_report_exact_angle_evidence() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "d/dx (sin(x)) = -cos(x)\n\
         d/dx (sin(2x)) = cos(2x)\n\
         d/dx (sin(x)) = cos(x) + 0/sin(x)",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    let Some(LineState::Wrong { counterexample }) = &states[0] else {
        panic!("a sign error must be red: {states:?}");
    };
    assert!(
        matches!(
            counterexample.derivative_evidence(),
            Some(DerivativeEvidence::TrigValue { at, .. }) if at.turns() == Rational::ZERO
        ),
        "the exact differing angle is named: {counterexample:?}"
    );
    let Some(LineState::Wrong { counterexample }) = &states[1] else {
        panic!("a chain-factor error must be red: {states:?}");
    };
    assert!(
        matches!(
            counterexample.derivative_evidence(),
            Some(DerivativeEvidence::TrigValue { at, .. }) if at.turns() == Rational::ZERO
        ),
        "the exact chain-factor angle is named: {counterexample:?}"
    );
    let Some(LineState::TrigDomainOnly { evidence }) = &states[2] else {
        panic!("a true derivative with a hole must be yellow: {states:?}");
    };
    assert!(
        matches!(&**evidence, smartnotes::math::TrigEvidence::Undefined { at } if at == "0"),
        "the exact missing-domain angle is named: {evidence:?}"
    );
}

#[test]
fn typed_inverse_and_mixed_trig_claims_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "asin(1/2) = pi/6\n\
         d/dx (x*sin(x)) = sin(x) + x*cos(x)\n\
         d/dx (atan(x)) = 1/(1+x^2)\n\
         int sin(x)^2 dx = x/2 - sin(2x)/4\n\
         d/dx (sin(x)/x) = cos(x)/x\n\
         asin(1/2) = pi/3",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert!(
        matches!(states[0], Some(LineState::Trig { .. })),
        "an inverse special value is green: {states:?}"
    );
    assert!(
        matches!(states[1], Some(LineState::Derivative { domain: DerivativeDomain::AllReals })),
        "a mixed product derivative is green: {states:?}"
    );
    assert!(
        matches!(states[2], Some(LineState::Derivative { domain: DerivativeDomain::AllReals })),
        "an inverse derivative is green: {states:?}"
    );
    assert!(
        matches!(
            states[3],
            Some(LineState::Integral { family: false, .. })
        ),
        "a trig antiderivative is green: {states:?}"
    );
    assert!(
        matches!(states[4], Some(LineState::Wrong { .. })),
        "a wrong mixed derivative twin is red: {states:?}"
    );
    assert!(
        matches!(states[5], Some(LineState::Wrong { .. })),
        "a wrong inverse angle is red: {states:?}"
    );
}

#[test]
fn typed_bounded_trig_solution_sets_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "sin(x) = 1/2 for 0 <= x <= 2pi\n\
         x = pi/6 or x = 5pi/6\n\
         Tangent:\n\
         tan(x) = 1 for 0 <= x < 2pi\n\
         x = pi/4\n\
         x = pi/4 or x = 5pi/4\n\
         Cosine:\n\
         cos(x) = 1/2 for 0 <= x <= 2pi\n\
         x = pi/3\n\
         x = pi/3 or x = 5pi/3",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert_eq!(
        states[0],
        Some(LineState::Premise),
        "the bounded equation starts its own chain: {states:?}"
    );
    assert_eq!(
        states[1],
        Some(LineState::Proven),
        "the complete sine family is proven: {states:?}"
    );
    assert_eq!(states[2], None, "prose breaks the chain: {states:?}");
    assert_eq!(
        states[3],
        Some(LineState::Premise),
        "the tangent equation starts its own chain: {states:?}"
    );
    assert_eq!(
        states[4],
        Some(LineState::Unsupported(smartnotes::math::StepError::IncompleteSolutions)),
        "a missing tangent period is grey as incomplete: {states:?}"
    );
    assert_eq!(
        states[5],
        Some(LineState::Proven),
        "the corrected tangent family follows: {states:?}"
    );
    assert_eq!(states[6], None, "prose breaks the chain: {states:?}");
    assert_eq!(
        states[7],
        Some(LineState::Premise),
        "the cosine equation starts its own chain: {states:?}"
    );
    assert_eq!(
        states[8],
        Some(LineState::Unsupported(smartnotes::math::StepError::IncompleteSolutions)),
        "a missing cosine quadrant is grey as incomplete: {states:?}"
    );
    assert_eq!(
        states[9],
        Some(LineState::Proven),
        "the corrected cosine family follows: {states:?}"
    );
}

#[test]
fn a_grey_trig_line_before_a_bounded_equation_does_not_hide_its_solution_set() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "sin(pi/4) = 0.707\n\
         sin(x) = 1/2 for 0 <= x <= 2pi\n\
         x = pi/6\n\
         x = pi/6 or x = 5pi/6",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert!(
        matches!(states[0], Some(LineState::Unsupported(_))),
        "the approximation stays grey: {states:?}"
    );
    assert_eq!(
        states[1],
        Some(LineState::Premise),
        "the bounded equation is its own premise despite the grey line: {states:?}"
    );
    assert_eq!(
        states[2],
        Some(LineState::Unsupported(smartnotes::math::StepError::IncompleteSolutions)),
        "a missing quadrant is grey as incomplete: {states:?}"
    );
    assert_eq!(
        states[3],
        Some(LineState::Proven),
        "the complete set follows inside its own exercise: {states:?}"
    );
}

#[test]
fn typed_calculus_applications_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "tangent of x^2 at x = 3 is y = 6x - 8\n\
         x^2 - 4x + 3 increases on x >= 2\n\
         x^3 has a minimum at x = 0\n\
         x^2 - 4x + 3 on [0, 2] has maximum 4 at x = 0\n\
         tangent of 1/x at x = 0 is y = 1",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let states = smartnotes::words::checks(&d.words().join("\n"));
    let Some(LineState::Wrong { counterexample }) = &states[0] else {
        panic!("a wrong tangent must be red: {states:?}");
    };
    assert_eq!(
        counterexample.application_evidence(),
        Some(&ApplicationEvidence::Tangent {
            at: Rational::from_int(3),
            slope: Rational::from_int(6),
            intercept: Rational::from_int(-9),
        })
    );
    assert_eq!(
        states[1],
        Some(LineState::Application),
        "the complete monotonic interval is proven: {states:?}"
    );
    let Some(LineState::Wrong { counterexample }) = &states[2] else {
        panic!("a zero derivative without a sign change is red: {states:?}");
    };
    assert_eq!(
        counterexample.application_evidence(),
        Some(&ApplicationEvidence::NoExtremum {
            at: Rational::ZERO
        })
    );
    let Some(LineState::Wrong { counterexample }) = &states[3] else {
        panic!("a wrong absolute maximum must be red: {states:?}");
    };
    assert_eq!(
        counterexample.application_evidence(),
        Some(&ApplicationEvidence::ExtremumValue {
            kind: ExtremumKind::Maximum,
            value: Rational::from_int(3),
        })
    );
    // A pole has no tangent to check, so it stays grey rather than red.
    assert_eq!(
        states[4],
        Some(LineState::Unsupported(
            smartnotes::math::StepError::Undefined
        ))
    );
}

#[test]
fn a_lone_division_claim_is_judged_on_its_own() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("quotient of x^3 - 1 by x - 1 is x^2 + x + 1 remainder 0 for x != 1");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    let states = smartnotes::words::checks(&d.words().join("\n"));
    assert_eq!(
        states[0],
        Some(LineState::Proven),
        "a lone correct claim is green: {states:?}"
    );
    d.app.tool = Tool::Words;
    d.tap(300.0, 640.0);
    d.write("quotient of x^2 + 2 by x + 1 is x - 1 remainder 3 for x != 2");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    let boxes = d.words();
    let states = smartnotes::words::checks(&boxes[1]);
    assert!(
        matches!(states[0], Some(LineState::Wrong { .. })),
        "a lone false claim is red on its own: {states:?}"
    );
    // A claim with no exclusion clause is graded on its own too, both ways.
    d.app.tool = Tool::Words;
    d.tap(300.0, 900.0);
    d.write("quotient of x^2 + x by x^2 + 1 is 1 remainder x - 1");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    d.app.tool = Tool::Words;
    d.tap(1150.0, 900.0);
    d.write("quotient of x^2 - 1 by x - 1 is x + 1 remainder 0");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    let boxes = d.words();
    assert_eq!(
        smartnotes::words::checks(&boxes[2]),
        vec![Some(LineState::Proven)],
        "a plain correct claim is green: {:?}",
        smartnotes::words::checks(&boxes[2])
    );
    let dropped = smartnotes::words::checks(&boxes[3]);
    assert!(
        matches!(dropped[0], Some(LineState::Wrong { .. })),
        "a plain claim that drops the divisor zero is red: {dropped:?}"
    );
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typed_integration_method_steps_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "by parts int x*e^x dx = x*e^x - int e^x dx\n\
         by parts int x*e^x dx = x*e^x + int e^x dx\n\
         partial fractions 1/(x^2-1) = 1/(2x-2) - 1/(2x+2)",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let states = smartnotes::words::checks(&d.words().join("\n"));
    assert_eq!(
        states[0],
        Some(LineState::Proven),
        "the correct by-parts step is green: {states:?}"
    );
    let Some(LineState::Wrong { counterexample }) = &states[1] else {
        panic!("the sign swap must be red: {states:?}");
    };
    assert!(
        matches!(
            counterexample.integral_evidence(),
            Some(smartnotes::math::IntegralEvidence::Method { .. })
        ),
        "the witness is an exact point: {states:?}"
    );
    assert_eq!(
        states[2],
        Some(LineState::Proven),
        "a decomposition is judged on its own: {states:?}"
    );
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typed_customary_units_and_temperatures_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "5 ft = 60 in\n\
         1 lb = 16 oz\n\
         1 gal = 128 fl oz\n\
         5 ft = 2 m\n\
         1 kg = 1 L\n\
         100 °C = 212 °F\n\
         32 °F = 0 °C\n\
         100 °C = 32 °F\n\
         1 fl oz = 29.5735295625 mL",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let states = smartnotes::words::checks(&d.words().join("\n"));
    assert_eq!(states.len(), 9, "one verdict per typed line: {states:?}");
    for at in [0, 1, 2, 5, 6, 8] {
        assert_eq!(states[at], Some(LineState::Unit), "line {at}: {states:?}");
    }
    assert!(
        matches!(states[3], Some(LineState::Wrong { .. })),
        "the metric-customary mix has equal dimensions: {states:?}"
    );
    assert_eq!(
        states[4],
        Some(LineState::Unsupported(StepError::UnsupportedUnit)),
        "mass to volume needs a density: {states:?}"
    );
    assert!(
        matches!(states[7], Some(LineState::Wrong { .. })),
        "the wrong temperature conversion is red: {states:?}"
    );
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typed_vector_claims_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "[1, 2] + [3, 4] = [4, 6]\n\
         [1, 2] . [3, 4] = 11\n\
         [1, 2, 3] x [4, 5, 6] = [-3, 6, -3]\n\
         [1, 2, 3] x [4, 5, 6] = [3, 6, -3]\n\
         |[1, 2]| = 2",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let states = smartnotes::words::checks(&d.words().join("\n"));
    assert_eq!(
        states[0],
        Some(LineState::Proven),
        "the sum is green: {states:?}"
    );
    assert_eq!(
        states[1],
        Some(LineState::Proven),
        "the dot product is green: {states:?}"
    );
    assert_eq!(
        states[2],
        Some(LineState::Proven),
        "the crossed product is green: {states:?}"
    );
    assert!(
        matches!(states[3], Some(LineState::Wrong { .. })),
        "the sign swap is red: {states:?}"
    );
    assert!(
        matches!(states[4], Some(LineState::Unsupported(_))),
        "an irrational magnitude is grey: {states:?}"
    );
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typed_matrix_claims_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "[[1, 2], [3, 4]] + [[1, 1], [1, 1]] = [[2, 3], [4, 5]]\n\
         [[1, 2], [3, 4]] - [[1, 1], [1, 1]] = [[0, 1], [2, 3]]\n\
         2*[[1, 2], [3, 4]] = [[2, 4], [6, 8]]\n\
         [[1, 2], [3, 4]] * [[5, 6], [7, 8]] = [[19, 22], [43, 50]]\n\
         [[1, 2], [3, 4]] + [[1, 1], [1, 1]] = [[3, 3], [4, 5]]\n\
         [[1, 2], [3, 4]] + [[1, 1]] = [[2, 3], [4, 5]]",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let states = smartnotes::words::checks(&d.words().join("\n"));
    assert_eq!(
        states[0],
        Some(LineState::Proven),
        "the sum is green: {states:?}"
    );
    assert_eq!(
        states[1],
        Some(LineState::Proven),
        "the difference is green: {states:?}"
    );
    assert_eq!(
        states[2],
        Some(LineState::Proven),
        "the scalar multiple is green: {states:?}"
    );
    assert_eq!(
        states[3],
        Some(LineState::Proven),
        "the product is green: {states:?}"
    );
    assert!(
        matches!(states[4], Some(LineState::Wrong { .. })),
        "the wrong entry is red: {states:?}"
    );
    assert!(
        matches!(states[5], Some(LineState::Unsupported(_))),
        "a size mismatch is grey: {states:?}"
    );
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typed_two_variable_identities_and_givens_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "given f(x, y) = x^2 + y\n\
         f(2, 3) = 7\n\
         f(2, 3) = 8\n\
         (x+y)^2\n\
         x^2 + 2xy + y^2",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let states = smartnotes::words::checks(&d.words().join("\n"));
    assert_eq!(
        states[0], None,
        "a definition is context, not a claim: {states:?}"
    );
    assert_eq!(
        states[1],
        Some(LineState::Given),
        "the exact evaluation is green: {states:?}"
    );
    let Some(LineState::Wrong { counterexample }) = &states[2] else {
        panic!("the wrong evaluation is red: {states:?}");
    };
    assert_eq!(
        counterexample.number_pair(),
        Some((Rational::from_int(7), Rational::from_int(8))),
        "both exact values are the evidence: {states:?}"
    );
    assert_eq!(
        states[3],
        Some(LineState::Premise),
        "the first expression is the premise: {states:?}"
    );
    assert_eq!(
        states[4],
        Some(LineState::Proven),
        "the expansion is proven: {states:?}"
    );
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typed_two_variable_claims_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "partial dx of x^2*y = 2x*y\n\
         gradient of x^2*y at (2, 3) = (12, 4)\n\
         gradient of x^2*y at (2, 3) = (12, 3)\n\
         directional derivative of x^2*y at (2, 3) along (3, 4) = 12",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let states = smartnotes::words::checks(&d.words().join("\n"));
    assert_eq!(
        states[0],
        Some(LineState::Proven),
        "the partial derivative is green: {states:?}"
    );
    assert_eq!(
        states[1],
        Some(LineState::Proven),
        "the gradient is green: {states:?}"
    );
    let Some(LineState::Wrong { counterexample }) = &states[2] else {
        panic!("the wrong gradient is red: {states:?}");
    };
    assert!(
        matches!(
            counterexample.integral_evidence(),
            Some(smartnotes::math::IntegralEvidence::TwoVariable { .. })
        ),
        "the witness is exact: {states:?}"
    );
    assert!(
        matches!(states[3], Some(LineState::Unsupported(_))),
        "a non-unit direction is grey: {states:?}"
    );
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typed_division_claims_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "quotient of x^3 - 1 by x - 1 is x^2 + x + 1 remainder 0 for x != 1\n\
         quotient of x^2 + 1 by x + 1 is x - 1 remainder 2 for x != -1\n\
         quotient of x^3 - 1 by x - 1 is x^2 + 3x + 3 remainder 0 for x != 1",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let states = smartnotes::words::checks(&d.words().join("\n"));
    assert_eq!(
        states[1],
        Some(LineState::Proven),
        "the correct quotient and remainder are green: {states:?}"
    );
    let Some(LineState::Wrong { counterexample }) = &states[2] else {
        panic!("the wrong quotient must be red: {states:?}");
    };
    assert_eq!(
        counterexample.division_evidence(),
        Some(&smartnotes::math::DivisionEvidence::Point(
            smartnotes::math::Rational::from_int(0)
        ))
    );
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typed_integrals_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "int x^2 dx = x^3/3 + C\n\
         int sin(x) dx = cos(x)\n\
         int_0^1 x^2 dx = 1/3\n\
         int_-1^1 1/x^2 dx = -2\n\
         int_-1^1 1/(x-1) dx = 0\n\
         area under x^2 from 0 to 1 = 1/3",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let states = smartnotes::words::checks(&d.words().join("\n"));
    assert_eq!(
        states[0],
        Some(LineState::Integral {
            family: true,
            domain: DerivativeDomain::AllReals,
        }),
        "the explicit family is proven by differentiation: {states:?}"
    );
    let Some(LineState::Wrong { counterexample }) = &states[1] else {
        panic!("a wrong antiderivative must be red: {states:?}");
    };
    assert!(
        matches!(
            counterexample.integral_evidence(),
            Some(smartnotes::math::IntegralEvidence::Antiderivative(_))
        ),
        "the evidence comes from exact differentiation: {states:?}"
    );
    assert_eq!(
        states[2],
        Some(LineState::Definite),
        "the proper definite integral is exact: {states:?}"
    );
    let Some(LineState::Wrong { counterexample }) = &states[3] else {
        panic!("a pole inside the interval must be red with divergence: {states:?}");
    };
    assert_eq!(
        counterexample.integral_evidence(),
        Some(&smartnotes::math::IntegralEvidence::Improper(
            smartnotes::math::ImproperEvidence::Verdict {
                actual: smartnotes::math::ImproperVerdict::Diverges,
                claimed: smartnotes::math::ImproperClaim::Value(Rational::from_int(-2)),
            }
        )),
        "the tempting proper value is rejected by the divergent verdict: {states:?}"
    );
    let Some(LineState::Wrong { counterexample }) = &states[4] else {
        panic!("a pole at the end of the interval leaves no value: {states:?}");
    };
    assert_eq!(
        counterexample.integral_evidence(),
        Some(&smartnotes::math::IntegralEvidence::Unbounded { at: "1".into() }),
    );
    assert_eq!(
        states[5],
        Some(LineState::Area),
        "the area is its own claim: {states:?}"
    );
}

#[test]
fn typed_symbolic_sums_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "sum_{k=1}^n k = n(n+1)/2\n\
         sum_{k=1}^n k = n(n-1)/2\n\
         sum_{k=1}^n k^2 = n(n+1)(2n+1)/6\n\
         sum_{k=a}^n k = n(n+1)/2",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let states = smartnotes::words::checks(&d.words().join("\n"));
    assert_eq!(
        states[0],
        Some(LineState::Series {
            result: smartnotes::math::SeriesResult::ClosedForm {
                index: 'k',
                bound: 'n',
            },
        }),
        "the triangular closed form is exact: {states:?}"
    );
    let Some(LineState::Wrong { counterexample }) = &states[1] else {
        panic!("a wrong closed form must be red: {states:?}");
    };
    assert_eq!(
        counterexample.series_evidence(),
        Some(&smartnotes::math::SeriesEvidence::ClosedForm {
            at: 1,
            actual: Rational::ONE,
            claimed: Rational::new(0, 1).unwrap(),
        })
    );
    assert!(
        matches!(
            states[2],
            Some(LineState::Series {
                result: smartnotes::math::SeriesResult::ClosedForm { .. }
            })
        ),
        "the square closed form is exact: {states:?}"
    );
    assert_eq!(
        states[3],
        Some(LineState::Unsupported(
            smartnotes::math::StepError::SeriesVariable
        )),
        "a variable lower bound stays grey: {states:?}"
    );
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typed_series_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "sum_{n=1}^inf 1/2^n = 1\n\
         sum_{n=1}^inf 1/n diverges\n\
         sum_{n=1}^inf (-1)^(n+1)/n converges conditionally\n\
         sum_{n=1}^inf 1/n^2 = 1\n\
         sequence 1/n converges to 0\n\
         sum_{n=1}^inf n^2/2^n converges\n\
         sum_{n=1}^inf 2^n/n converges\n\
         sum_{n=1}^inf 1/(n(n+1)) = 1\n\
         sum_{n=1}^inf 1/(n(n+1)) = 3/2\n\
         maclaurin sin(2x) degree 3 = 2x - 4x^3/3\n\
         power series for ln(1+2x) has radius 1/2",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let states = smartnotes::words::checks(&d.words().join("\n"));
    assert_eq!(
        states[0],
        Some(LineState::Series {
            result: smartnotes::math::SeriesResult::Series {
                verdict: smartnotes::math::SeriesVerdict::ConvergesAbsolutely,
                sum: Some(Rational::ONE),
            },
        }),
        "the geometric series has an exact sum: {states:?}"
    );
    assert_eq!(
        states[1],
        Some(LineState::Series {
            result: smartnotes::math::SeriesResult::Series {
                verdict: smartnotes::math::SeriesVerdict::Diverges,
                sum: None,
            },
        }),
        "the p-series divergence is exact: {states:?}"
    );
    assert_eq!(
        states[2],
        Some(LineState::Series {
            result: smartnotes::math::SeriesResult::Series {
                verdict: smartnotes::math::SeriesVerdict::ConvergesConditionally,
                sum: None,
            },
        }),
        "the alternating series is conditional: {states:?}"
    );
    assert_eq!(
        states[3],
        Some(LineState::Unsupported(
            smartnotes::math::StepError::UnsupportedSeriesSum
        )),
        "a valid convergence proof cannot supply a guessed sum: {states:?}"
    );
    assert_eq!(
        states[4],
        Some(LineState::Series {
            result: smartnotes::math::SeriesResult::Sequence {
                limit: smartnotes::math::LimitValue::Finite(Rational::ZERO),
            },
        }),
        "the sequence limit is exact: {states:?}"
    );
    assert_eq!(
        states[5],
        Some(LineState::Series {
            result: smartnotes::math::SeriesResult::Series {
                verdict: smartnotes::math::SeriesVerdict::ConvergesAbsolutely,
                sum: None,
            },
        }),
        "the ratio test proves convergence without a sum: {states:?}"
    );
    assert!(
        matches!(states[6], Some(LineState::Wrong { .. })),
        "a convergence claim for a ratio-divergent series is red: {states:?}"
    );
    assert_eq!(
        states[7],
        Some(LineState::Series {
            result: smartnotes::math::SeriesResult::Series {
                verdict: smartnotes::math::SeriesVerdict::ConvergesAbsolutely,
                sum: Some(Rational::ONE),
            },
        }),
        "the telescoping sum is exact: {states:?}"
    );
    assert!(
        matches!(states[8], Some(LineState::Wrong { .. })),
        "a wrong telescoping value is red: {states:?}"
    );
    assert!(
        matches!(
            states[9],
            Some(LineState::Series {
                result: smartnotes::math::SeriesResult::Taylor { .. },
            })
        ),
        "the scaled Maclaurin polynomial is exact: {states:?}"
    );
    assert_eq!(
        states[10],
        Some(LineState::Series {
            result: smartnotes::math::SeriesResult::PowerSeriesRadius {
                radius: smartnotes::math::RadiusValue::Finite(Rational::new(1, 2).unwrap()),
            },
        }),
        "the scaled radius is exact: {states:?}"
    );
}

#[test]
fn typed_trig_values_and_identities_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "sin(pi/6) = 1/2\n\
         sin(pi/6) = sqrt(3)/2\n\
         sin(x)^2 + cos(x)^2 = 1\n\
         sin(x)/cos(x) = 1\n\
         sin(pi/4) = 0.707",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert!(
        matches!(
            &states[0],
            Some(LineState::Trig { proof: TrigProof::Value(value) }) if value.display() == "1/2"
        ),
        "a special-angle value is exact: {states:?}"
    );
    let Some(LineState::Wrong { counterexample }) = &states[1] else {
        panic!("a false exact value must be red: {states:?}");
    };
    assert!(
        matches!(counterexample.trig_evidence(), Some(TrigEvidence::Value { .. })),
        "the evidence names both exact values: {counterexample:?}"
    );
    assert_eq!(
        states[2],
        Some(LineState::Trig {
            proof: TrigProof::Identity { exclusions: false },
        })
    );
    assert!(
        matches!(states[3], Some(LineState::Unsupported(_))),
        "a trig equation is not an identity claim: {states:?}"
    );
    assert!(
        matches!(states[4], Some(LineState::Unsupported(_))),
        "an irrational approximation stays grey: {states:?}"
    );
}

#[test]
fn typed_givens_stay_inside_their_own_text_box() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "given f(x) = x^2 + 1\n\
         given g(x) = x + 1\n\
         f(2) = 5\n\
         f(g(x)) = x^2 + 2x + 2\n\
         f(2) = 6",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.app.tool = Tool::Words;
    d.tap(300.0, 700.0);
    d.write("f(2) = 5");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let boxes = d.words();
    assert_eq!(boxes.len(), 2);
    let first = smartnotes::words::checks(&boxes[0]);
    assert_eq!(first[0], None);
    assert_eq!(first[1], None);
    assert_eq!(first[2], Some(LineState::Given));
    assert_eq!(first[3], Some(LineState::Given));
    let Some(LineState::Wrong { counterexample }) = &first[4] else {
        panic!("a wrong given value must be red: {first:?}");
    };
    assert_eq!(
        counterexample.number_pair(),
        Some((Rational::from_int(5), Rational::from_int(6)))
    );
    // The second box has no definition, so its line must stay grey.
    assert_eq!(
        smartnotes::words::checks(&boxes[1]),
        [Some(LineState::Unsupported(
            smartnotes::math::StepError::UnknownGiven
        ))]
    );
}

#[test]
fn typed_givens_check_a_restricted_inverse_branch() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "given f(x) = x^2, x >= 0\n\
         f(3) = 9\n\
         f^-1(9) = 3\n\
         f^-1(9) = -3\n\
         f(3) = 8",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let states = smartnotes::words::checks(&d.words().join("\n"));
    assert_eq!(states[0], None, "the definition is context: {states:?}");
    assert_eq!(states[1], Some(LineState::Given));
    assert_eq!(
        states[2],
        Some(LineState::Given),
        "the restricted inverse is green: {states:?}"
    );
    // The other branch is outside the written domain, so the claim is red
    // with that exact point, not green by evaluation.
    let Some(LineState::Wrong { counterexample }) = &states[3] else {
        panic!("an inverse outside the branch must be red: {states:?}");
    };
    assert_eq!(counterexample.domain_point(), Some(Rational::from_int(-3)));
    let Some(LineState::Wrong { counterexample }) = &states[4] else {
        panic!("a wrong value must be red: {states:?}");
    };
    assert_eq!(
        counterexample.number_pair(),
        Some((Rational::from_int(9), Rational::from_int(8)))
    );
    // Without the written branch the quadratic inverse has two answers and
    // stays grey.
    assert_eq!(
        smartnotes::words::checks("given g(x) = x^2\ng^-1(4) = 2"),
        [
            None,
            Some(LineState::Unsupported(
                smartnotes::math::StepError::UnsupportedGiven
            ))
        ]
    );
    // The settled app goes idle.
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typed_quadratic_roots_and_bounds_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "x^2 = 2\n\
         x = sqrt(2) or x = -sqrt(2)\n\
         x = 1.414",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.app.tool = Tool::Words;
    d.tap(300.0, 640.0);
    d.write(
        "x^2 <= 2\n\
         -sqrt(2) <= x <= sqrt(2)\n\
         -sqrt(2) < x < sqrt(2)",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let boxes = d.words();
    assert_eq!(boxes.len(), 2, "each box keeps its own chain: {boxes:?}");
    let roots = smartnotes::words::checks(&boxes[0]);
    assert_eq!(
        roots[0],
        Some(LineState::Premise),
        "the equation is context: {roots:?}"
    );
    assert_eq!(roots[1], Some(LineState::Proven));
    // A rounded decimal is not the exact root, so the mark names that
    // exact false value.
    let Some(LineState::Wrong { counterexample }) = &roots[2] else {
        panic!("a rounded root must be red: {roots:?}");
    };
    let Some(smartnotes::math::AlgebraicEvidence::Point { at, missing: false }) =
        counterexample.algebraic()
    else {
        panic!("the false exact value must be named: {roots:?}");
    };
    assert_eq!(at.text(), "707/500");
    let bounds = smartnotes::words::checks(&boxes[1]);
    assert_eq!(
        bounds[0],
        Some(LineState::Premise),
        "the inequality is context: {bounds:?}"
    );
    assert_eq!(bounds[1], Some(LineState::Proven));
    // The strict chain drops both endpoints, so the closed one is red with
    // the exact endpoint it leaves out.
    let Some(LineState::Wrong { counterexample }) = &bounds[2] else {
        panic!("a strict chain must be red: {bounds:?}");
    };
    let Some(smartnotes::math::AlgebraicEvidence::Point { at, missing: true }) =
        counterexample.algebraic()
    else {
        panic!("the exact endpoint must be named: {bounds:?}");
    };
    assert_eq!(at.text(), "-√2");
    // The hint names the exact false value in a form the writer can
    // type back.
    d.app.tap(Hit::Word(0, 2));
    let hint = d.app.shown_hint().unwrap_or_default().to_string();
    assert!(
        hint.contains("x = 707/500 does not solve the line above"),
        "{hint}"
    );
    // Closing the card leaves the app idle.
    d.app.tap(Hit::Ignore);
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_typed_constant_radical_claim_names_both_exact_values() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("sqrt(2) = sqrt(2)\nsqrt(2) = 1.414");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    let state = d.app.paragraph_state(0, 1);
    assert!(
        matches!(state, Some(LineState::Wrong { .. })),
        "the rounded claim must be red: {state:?}"
    );
    d.app.tap(Hit::Word(0, 1));
    let hint = d.app.shown_hint().unwrap_or_default().to_string();
    assert!(hint.contains("sqrt(2) is not 707/500"), "{hint}");
    d.app.tap(Hit::Ignore);
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typed_binomial_models_check_exact_probabilities_in_their_own_box() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "X ~ Binomial(10, 1/2)\n\
         E[X] = np\n\
         Var(X) = np(1-p)\n\
         P(X = 2) = binom(n, 2)*p^2*(1-p)^(n-2)\n\
         P(X <= 1) = 11/1024\n\
         P(X = 2) = binom(n, 2)*p^8*(1-p)^2\n\
         E[X] = n*q",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.app.tool = Tool::Words;
    d.tap(300.0, 700.0);
    d.write("E[X] = 5");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let boxes = d.words();
    assert_eq!(boxes.len(), 2);
    let first = smartnotes::words::checks(&boxes[0]);
    assert_eq!(first[0], None);
    assert_eq!(first[1], Some(LineState::Probability));
    assert_eq!(first[2], Some(LineState::Probability));
    assert_eq!(first[3], Some(LineState::Probability));
    assert_eq!(first[4], Some(LineState::Probability));
    let Some(LineState::Wrong { counterexample }) = &first[5] else {
        panic!("swapped powers must be red with formula evidence: {first:?}");
    };
    assert!(matches!(
        counterexample.probability_evidence(),
        Some(ProbabilityEvidence::Formula { .. })
    ));
    let Some(LineState::Wrong { counterexample }) = &first[6] else {
        panic!("a coincidental wrong mean formula must be red: {first:?}");
    };
    assert_eq!(
        counterexample.probability_evidence(),
        Some(&ProbabilityEvidence::Formula {
            expected: "np".to_string(),
            claimed: "n*q".to_string(),
        })
    );
    // The second box has no model, so its claim must stay grey.
    assert_eq!(
        smartnotes::words::checks(&boxes[1]),
        [Some(LineState::Unsupported(
            smartnotes::math::StepError::UnknownProbability
        ))]
    );
}

#[test]
fn a_page_mixes_all_checker_lanes_without_conflicts() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "(x+1)(x-1)\n\
         x^2-1\n\
         sin(x)^2 + cos(x)^2 = 1\n\
         lim_{x->0} sin(x)/x = 1\n\
         d/dx (tan(x)) = sec(x)^2\n\
         d/dx (2^x) = 2^x ln(2)\n\
         d/dx (ln(x)) = 2/x\n\
         100 cm = 1 m\n\
         1 m = 1 s\n\
         sin(pi/6) = sqrt(3)/2\n\
         d/dx (x^2) = 3x\n\
         given f(x) = x^2\n\
         f(2) = 4\n\
         1/(x-1) < 0\n\
         x < 1\n\
         Rational and absolute:\n\
         |x-1| = 2\n\
         x = 3 or x = -1\n\
         Interval absolute:\n\
         |x| = x\n\
         x >= 0\n\
         Bounded trig:\n\
         sin(x) = 1/2 for 0 <= x <= 2pi\n\
         x = pi/6 or x = 5pi/6\n\
         Calculus applications:\n\
         tangent of x^2 at x = 1 is y = 2x - 1\n\
         x^2 - 4x + 3 increases on x > 2\n\
         x^2 - 4x + 3 on [0, 2] has maximum 4 at x = 0\n\
         Integrals:\n\
         int x^2 dx = x^3/3 + C\n\
         int_0^1 x^2 dx = 1/3\n\
         int_-1^1 1/x^2 dx = -2\n\
         area under x^2 from 0 to 1 = 1/3\n\
         Series:\n\
         sum_{n=1}^inf 1/2^n = 1\n\
         sum_{n=1}^inf 1/n diverges\n\
         sum_{n=1}^inf 1/n^2 = 1\n\
         sequence 1/n converges to 0\n\
         Taylor and power series:\n\
         taylor x^2 at 1 degree 2 = 1 + 2(x-1) + (x-1)^2\n\
         maclaurin e^x degree 3 = 1 + x + x^2/2 + x^3/3\n\
         power series for ln(1+x) has radius 2\n\
         power series for ln(1+x) converges at x = 1\n\
         Improper integrals:\n\
         int_1^inf 1/x^2 dx = 1\n\
         int_0^1 1/x dx diverges\n\
         int_-1^1 1/x dx = 0",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert_eq!(states[0], Some(LineState::Premise));
    assert_eq!(states[1], Some(LineState::Proven));
    assert_eq!(
        states[2],
        Some(LineState::Trig {
            proof: TrigProof::Identity { exclusions: false },
        }),
        "the trig identity is judged by its own lane: {states:?}"
    );
    assert!(
        matches!(
            states[3],
            Some(LineState::Limit {
                value: smartnotes::math::LimitValue::Finite(Rational::ONE),
                ..
            })
        ),
        "a limit that contains trig stays in the limit lane: {states:?}"
    );
    assert!(
        matches!(states[4], Some(LineState::Derivative { domain: DerivativeDomain::Unlisted })),
        "the derivative with trig stays in the derivative lane: {states:?}"
    );
    assert_eq!(
        states[5],
        Some(LineState::Derivative {
            domain: DerivativeDomain::AllReals
        }),
        "the exponential derivative is judged by its own lane: {states:?}"
    );
    assert!(
        matches!(states[6], Some(LineState::Wrong { .. })),
        "the logarithmic derivative has exact rational evidence: {states:?}"
    );
    assert_eq!(
        states[7],
        Some(LineState::Unit),
        "the exact unit conversion is judged by its own lane: {states:?}"
    );
    assert!(
        matches!(states[8], Some(LineState::Wrong { .. })),
        "the dimension mismatch is red: {states:?}"
    );
    assert!(matches!(states[9], Some(LineState::Wrong { .. })), "{states:?}");
    assert!(matches!(states[10], Some(LineState::Wrong { .. })), "{states:?}");
    assert_eq!(states[11], None, "a given is context, not a claim: {states:?}");
    assert_eq!(
        states[12],
        Some(LineState::Given),
        "the given-dependent line is judged by its own lane: {states:?}"
    );
    assert_eq!(
        states[13],
        Some(LineState::Premise),
        "the rational inequality starts its own chain: {states:?}"
    );
    assert_eq!(
        states[14],
        Some(LineState::Proven),
        "the rational sign interval is judged by its own lane: {states:?}"
    );
    assert_eq!(states[15], None, "prose breaks the chain: {states:?}");
    assert_eq!(
        states[16],
        Some(LineState::Premise),
        "the absolute-value equation starts its own chain: {states:?}"
    );
    assert_eq!(
        states[17],
        Some(LineState::Proven),
        "both absolute-value branches reconcile exactly: {states:?}"
    );
    assert_eq!(states[18], None, "prose breaks the chain: {states:?}");
    assert_eq!(
        states[19],
        Some(LineState::Premise),
        "an interval-valued absolute equation starts its own chain: {states:?}"
    );
    assert_eq!(
        states[20],
        Some(LineState::Proven),
        "the identity branch reconciles as an exact half-line: {states:?}"
    );
    assert_eq!(states[21], None, "prose breaks the chain: {states:?}");
    assert_eq!(
        states[22],
        Some(LineState::Premise),
        "the bounded trig equation starts its own chain: {states:?}"
    );
    assert_eq!(
        states[23],
        Some(LineState::Proven),
        "the complete bounded trig solution set is proven: {states:?}"
    );
    assert_eq!(states[24], None, "prose breaks the chain: {states:?}");
    assert_eq!(
        states[25],
        Some(LineState::Application),
        "the tangent is judged by its own lane: {states:?}"
    );
    assert_eq!(
        states[26],
        Some(LineState::Application),
        "the monotonic interval is judged by its own lane: {states:?}"
    );
    assert!(
        matches!(states[27], Some(LineState::Wrong { .. })),
        "the wrong absolute maximum is red: {states:?}"
    );
    assert_eq!(states[33], None, "prose breaks the chain: {states:?}");
    assert_eq!(
        states[34],
        Some(LineState::Series {
            result: smartnotes::math::SeriesResult::Series {
                verdict: smartnotes::math::SeriesVerdict::ConvergesAbsolutely,
                sum: Some(Rational::ONE),
            },
        }),
        "the geometric series is judged by its own lane: {states:?}"
    );
    assert_eq!(
        states[35],
        Some(LineState::Series {
            result: smartnotes::math::SeriesResult::Series {
                verdict: smartnotes::math::SeriesVerdict::Diverges,
                sum: None,
            },
        }),
        "the p-series divergence is judged by its own lane: {states:?}"
    );
    assert_eq!(
        states[36],
        Some(LineState::Unsupported(
            smartnotes::math::StepError::UnsupportedSeriesSum
        )),
        "a convergence proof never supplies a guessed sum: {states:?}"
    );
    assert_eq!(
        states[37],
        Some(LineState::Series {
            result: smartnotes::math::SeriesResult::Sequence {
                limit: smartnotes::math::LimitValue::Finite(Rational::ZERO),
            },
        }),
        "the sequence is judged by its own lane: {states:?}"
    );
    assert_eq!(states[38], None, "prose breaks the chain: {states:?}");
    assert!(
        matches!(
            states[39],
            Some(LineState::Series {
                result: smartnotes::math::SeriesResult::Taylor { .. },
            })
        ),
        "the Taylor polynomial is judged by its own lane: {states:?}"
    );
    assert!(
        matches!(states[40], Some(LineState::Wrong { .. })),
        "an omitted factorial is red with exact evidence: {states:?}"
    );
    assert!(
        matches!(states[41], Some(LineState::Wrong { .. })),
        "a wrong radius is red with exact evidence: {states:?}"
    );
    assert!(
        matches!(
            states[42],
            Some(LineState::Series {
                result: smartnotes::math::SeriesResult::PowerSeriesEndpoint {
                    verdict: smartnotes::math::SeriesVerdict::ConvergesConditionally,
                    ..
                },
            })
        ),
        "the endpoint is judged separately from the radius: {states:?}"
    );
    assert_eq!(states[43], None, "prose breaks the chain: {states:?}");
    assert_eq!(
        states[44],
        Some(LineState::Improper {
            verdict: smartnotes::math::ImproperVerdict::Converges {
                value: Rational::ONE,
            },
        }),
        "the convergent improper integral is judged by its own lane: {states:?}"
    );
    assert_eq!(
        states[45],
        Some(LineState::Improper {
            verdict: smartnotes::math::ImproperVerdict::Diverges,
        }),
        "the divergent endpoint singularity is judged by its own lane: {states:?}"
    );
    assert!(
        matches!(states[46], Some(LineState::Wrong { .. })),
        "the principal value is red, not green: {states:?}"
    );
    assert!(
        !matches!(states[0], Some(LineState::Wrong { .. }))
            && !matches!(states[1], Some(LineState::Wrong { .. }))
            && !matches!(states[2], Some(LineState::Wrong { .. }))
            && !matches!(states[3], Some(LineState::Wrong { .. }))
            && !matches!(states[4], Some(LineState::Wrong { .. }))
            && !matches!(states[5], Some(LineState::Wrong { .. }))
            && !matches!(states[7], Some(LineState::Wrong { .. }))
            && !matches!(states[11], Some(LineState::Wrong { .. }))
            && !matches!(states[12], Some(LineState::Wrong { .. }))
            && !matches!(states[13], Some(LineState::Wrong { .. }))
            && !matches!(states[14], Some(LineState::Wrong { .. }))
            && !matches!(states[16], Some(LineState::Wrong { .. }))
            && !matches!(states[17], Some(LineState::Wrong { .. }))
            && !matches!(states[19], Some(LineState::Wrong { .. }))
            && !matches!(states[20], Some(LineState::Wrong { .. }))
            && !matches!(states[22], Some(LineState::Wrong { .. }))
            && !matches!(states[23], Some(LineState::Wrong { .. }))
            && !matches!(states[25], Some(LineState::Wrong { .. }))
            && !matches!(states[26], Some(LineState::Wrong { .. }))
            && !matches!(states[29], Some(LineState::Wrong { .. }))
            && !matches!(states[30], Some(LineState::Wrong { .. }))
            && !matches!(states[32], Some(LineState::Wrong { .. }))
            && !matches!(states[34], Some(LineState::Wrong { .. }))
            && !matches!(states[35], Some(LineState::Wrong { .. }))
            && !matches!(states[37], Some(LineState::Wrong { .. }))
            && !matches!(states[39], Some(LineState::Wrong { .. }))
            && !matches!(states[42], Some(LineState::Wrong { .. }))
            && !matches!(states[44], Some(LineState::Wrong { .. }))
            && !matches!(states[45], Some(LineState::Wrong { .. })),
        "one lane's claim must not turn another lane red: {states:?}"
    );
}

#[test]
fn typed_numeric_work_is_checked_exactly_and_names_both_sides() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("1/2 + 1/4 = 3/4\n3/4 = 0.75\n3/4 = 0.7\n0.75 = 75%");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert_eq!(states[0], Some(LineState::Premise));
    assert_eq!(states[1], Some(LineState::Proven));
    let wrong = Counterexample::numbers(Rational::new(3, 4).unwrap(), Rational::new(7, 10).unwrap());
    assert_eq!(states[2], Some(LineState::Wrong { counterexample: wrong.clone() }));
    assert_eq!(states[3], Some(LineState::Recovered));
    // The evidence is two exact values, not a variable's solution.
    assert_eq!(wrong.number_pair(), Some((Rational::new(3, 4).unwrap(), Rational::new(7, 10).unwrap())));
    assert!(wrong.values().is_empty());
}

#[test]
fn typed_inequalities_are_checked_at_exact_boundaries() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("2x+3<7\n2x<4\nx<2\nx<3");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    assert_eq!(states[0], Some(LineState::Premise));
    assert_eq!(states[1], Some(LineState::Proven));
    assert_eq!(states[2], Some(LineState::Proven));
    assert_eq!(states[3], Some(LineState::Wrong { counterexample: Counterexample::x(Rational::from_int(2)) }));
}

#[test]
fn a_finger_can_type_and_move_things() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    let touch = |d: &mut Desk, x: f32, y: f32| {
        d.send(1, Kind::Finger, Phase::Down, x, y);
        d.send(1, Kind::Finger, Phase::Up, x, y);
        d.wait(1.0);
    };
    touch(&mut d, 400.0, 250.0);
    d.write("hi");
    // The first tap away only finishes.
    touch(&mut d, 900.0, 250.0);
    assert!(!d.app.is_typing());
    assert_eq!(d.words(), ["hi"]);
    d.app.tool = Tool::Lasso;
    touch(&mut d, 410.0, 250.0);
    let before = d.app.note().unwrap().items()[0].bounds;
    d.drag(Kind::Finger, [410.0, 250.0], [410.0, 350.0]);
    let moved = d.app.note().unwrap().items()[0].bounds.y - before.y;
    assert!((moved - 100.0 / d.app.scene.camera.zoom).abs() < 1.0, "{moved}");
}

#[test]
fn empty_text_boxes_leave_nothing() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(400.0, 300.0);
    d.app.tap(Hit::Tool(Tool::Pen));
    assert_eq!(d.ink(), 0);
    assert!(d.app.note().unwrap().done.is_empty());
}

// ---- pages ----

#[test]
fn pages_can_be_added_moved_copied_and_removed() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.app.tap(Hit::AddPage);
    d.app.tap(Hit::PageDown(0));
    let page = |d: &Desk| page_at(d.app.note().unwrap().live_items().next().unwrap().middle()[1]);
    assert_eq!(page(&d), 1);
    d.app.tap(Hit::PageCopy(1));
    assert_eq!((d.ink(), d.app.note().unwrap().pages.len()), (2, 3));
    d.app.tap(Hit::PageGone(0));
    assert_eq!(page(&d), 0);
    d.app.undo();
    d.app.redo();
    assert_eq!(d.ink(), 2, "redo restores the ink of the page it removed");
    for _ in 0..4 {
        d.app.undo();
    }
    assert_eq!((d.ink(), d.app.note().unwrap().pages.len(), page(&d)), (1, 1, 0));
}

/// Two boxes on two pages, the panel open for the first.
fn panel_desk() -> Desk {
    let mut d = Desk::with(|a| {
        let mut n = live_note();
        let mut below = n.questions[0].clone();
        below.frame.y += 1528.0;
        n.pages.push(Default::default());
        n.questions.push(below);
        a.notes.push(n);
        a.open(a.notes.len() - 1);
    });
    d.app.look_at(Some(0));
    d.wait(0.5);
    d.press(Hit::QuestionPanel(0));
    assert_eq!(d.app.shown_question_panel(), Some(0));
    d
}

#[test]
fn the_question_panel_never_turns_to_another_question() {
    let mut d = panel_desk();
    // More room, given or taken back, leaves the box where it is.
    d.app.tap(Hit::QuestionRoom(0));
    d.wait(0.5);
    d.app.undo();
    d.wait(0.5);
    assert_eq!(d.app.shown_question_panel(), Some(0));
    assert!(d.app.place(Hit::QuestionRoom(0)).is_some(), "the question is still in focus");

    // The page moves down, and its number goes to the other page's box.
    d.app.tap(Hit::PageUp(1));
    d.wait(0.5);
    assert_eq!(d.app.shown_question_panel(), None);

    // Undoing a page put before moves the numbers' boxes the same way.
    d.app.tap(Hit::PageBefore(0));
    d.app.look_at(Some(0));
    d.wait(0.5);
    d.press(Hit::QuestionPanel(0));
    d.app.undo();
    d.wait(0.5);
    assert_eq!(d.app.shown_question_panel(), None);
    assert_eq!(d.app.place(Hit::QuestionRoom(0)), None, "nor is another question in focus");

    // Swapped pages with a box at the same spot trade the number itself.
    d.app.tap(Hit::PageUp(1));
    d.app.look_at(Some(0));
    d.wait(0.5);
    d.press(Hit::QuestionPanel(0));
    // Writing in it, and taking that back, is no page change.
    draw_line(&mut d, 180.0);
    d.app.undo();
    assert_eq!(d.app.shown_question_panel(), Some(0));
    d.app.undo();
    d.wait(0.5);
    assert_eq!(d.app.shown_question_panel(), None);
    assert_eq!(d.app.place(Hit::QuestionRoom(0)), None);
}

#[test]
fn back_puts_the_question_panel_away_first() {
    let mut d = panel_desk();
    assert!(d.app.back());
    d.wait(0.5);
    assert_eq!(d.app.shown_question_panel(), None);
    assert!(d.app.place(Hit::QuestionPanel(0)).is_some(), "the question is still in focus");
}

#[test]
fn the_pages_and_the_question_panel_take_turns() {
    let mut d = panel_desk();
    d.app.tap(Hit::Panel);
    d.wait(0.5);
    assert_eq!(d.app.shown_question_panel(), None);
    assert!(d.app.place(Hit::GoPage(0)).is_some(), "the pages can be reached");
    d.app.tap(Hit::QuestionPanel(0));
    d.wait(0.5);
    assert_eq!(d.app.shown_question_panel(), Some(0));
    assert_eq!(d.app.place(Hit::GoPage(0)), None);
}

#[test]
fn each_mistake_waits_behind_the_panels_button() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let read = |d: &mut Desk, lines: [&str; 3]| {
        let n = d.app.note().unwrap().clone();
        assert!(d.app.read_due(&mut Fixture::for_lines(&n, 0, &lines.map(strong_read))));
        d.wait(0.5);
    };
    read(&mut d, ["2x+6=14", "2x=8", "x=5"]);
    d.app.tap(Hit::QuestionPanel(0));
    d.wait(0.5);
    d.press(Hit::QuestionPanelShow);
    assert_eq!(d.app.place(Hit::QuestionPanelShow), None, "the corrected step is shown");

    // Writing on and taking it back reads the same mistake again. It stays
    // shown; the next mistake doesn't.
    draw_line(&mut d, 380.0);
    d.app.undo();
    d.wait(0.5);
    read(&mut d, ["2x+6=14", "2x=8", "x=5"]);
    assert_eq!(d.app.place(Hit::QuestionPanelShow), None);
    d.app.undo();
    draw_line(&mut d, 300.0);
    read(&mut d, ["2x+6=14", "2x=8", "2x=9"]);
    assert!(d.app.place(Hit::QuestionPanelShow).is_some(), "the next corrected step waits to be asked for");
}

#[test]
fn the_wheel_scrolls_the_pages_panel_under_the_pointer() {
    use smartnotes::model::{Note, Page};
    let mut n = Note::blank(985, "many pages", smartnotes::theme::INK);
    for _ in 0..8 {
        n.pages.push(Page::default());
    }
    let mut d = desk_with_note(n);
    d.app.tap(Hit::Panel);
    d.wait(1.0);
    assert!(d.app.panel, "the pages panel is open");
    let camera = d.app.scene.camera;
    let page = d.app.place(Hit::GoPage(1)).expect("page 2 is in the panel");
    d.app.scroll(d.app.w - 40.0, 300.0, 0.0, -120.0);
    d.wait(1.0);
    assert_eq!(d.app.scene.camera, camera, "the page stays still under the wheel");
    let moved = d.app.place(Hit::GoPage(1)).expect("page 2 is still in the panel");
    assert!(moved[1] < page[1], "the panel scrolled up: {page:?} -> {moved:?}");
}

/// Pages can go while the panel is scrolled to the bottom; what is left
/// must still be reachable, including the first page and Add page.
#[test]
fn the_pages_panel_keeps_its_foot_in_view_after_pages_go() {
    use smartnotes::model::{Note, Page};
    let mut n = Note::blank(986, "many pages", smartnotes::theme::INK);
    for _ in 0..12 {
        n.pages.push(Page::default());
    }
    let mut d = desk_with_note(n);
    d.app.tap(Hit::Panel);
    d.wait(1.0);
    d.app.scroll(d.app.w - 40.0, 300.0, 0.0, -100000.0);
    d.wait(0.5);
    let count = d.app.note().unwrap().pages.len();
    for p in (0..count).rev() {
        d.app.tap(Hit::PageGone(p));
    }
    d.wait(0.5);
    assert!(d.app.place(Hit::GoPage(0)).is_some(), "the first page row is reachable again");
    assert!(d.app.place(Hit::AddPage).is_some(), "and so is Add page");
}

/// Deleting the last page pulls the view back inside the note at once.
#[test]
fn deleting_a_page_pulls_the_view_back_to_the_note() {
    let mut d = Desk::new();
    for _ in 0..6 {
        d.app.tap(Hit::AddPage);
    }
    d.wait(2.0);
    d.app.scroll(600.0, 375.0, 0.0, -100000.0);
    d.wait(0.5);
    let last = d.app.note().unwrap().pages.len() - 1;
    d.app.tap(Hit::PageGone(last));
    d.wait(0.3);
    let after = d.app.scene.camera.y;
    d.app.scroll(600.0, 375.0, 0.0, 0.0);
    assert_eq!(d.app.scene.camera.y, after, "the view is already inside the note's new end");
}

#[test]
fn the_wheel_over_the_page_still_moves_it() {
    let mut d = Desk::new();
    let before = d.app.scene.camera;
    d.app.scroll(600.0, 375.0, 0.0, -120.0);
    d.wait(0.5);
    assert!(d.app.scene.camera.y < before.y, "the page moved up");
}

/// Two complete taps can be queued before the next frame. Each reaches its
/// own button, no tap becomes ink, and one button cannot act twice.
#[test]
fn queued_taps_reach_their_buttons_without_acting_twice() {
    let mut d = Desk::new();
    d.wait(1.0);
    let pen = d.find(Hit::Tool(Tool::Pen));
    let words = d.find(Hit::Tool(Tool::Words));
    for at in [pen, words] {
        d.send(1, Kind::Pen, Phase::Down, at[0], at[1]);
        d.send(1, Kind::Pen, Phase::Up, at[0], at[1]);
    }
    assert_eq!(d.app.tool, Tool::Words, "the second tap reaches its button");
    assert_eq!(d.ink(), 0, "no tap became ink");

    let mut d = Desk::new();
    d.wait(1.0);
    d.app.tap(Hit::Panel);
    d.wait(0.3);
    let add = d.find(Hit::AddPage);
    let pages = d.app.note().unwrap().pages.len();
    for _ in 0..2 {
        d.send(1, Kind::Pen, Phase::Down, add[0], add[1]);
        d.send(1, Kind::Pen, Phase::Up, add[0], add[1]);
    }
    assert_eq!(d.app.note().unwrap().pages.len(), pages + 1, "one press of a button per layout");
}

/// A hit whose target has gone is ignored, not an index panic.
#[test]
fn a_hit_whose_target_is_gone_is_ignored() {
    let mut d = Desk::new();
    d.app.tap(Hit::DropFolder(99));
    d.app.tap(Hit::StarPage(999));
    d.app.tap(Hit::Clip(999));
    d.app.tap(Hit::Word(999, 0));
    d.app.tap(Hit::Destroy(9999));
    assert!(!d.app.notes.is_empty(), "no note was destroyed by a hit past the end");
}

#[test]
fn a_page_move_carries_its_check_marks() {
    use smartnotes::reader::Fixture;
    let mut d = Desk::with(|a| {
        let mut n = smartnotes::model::Note::blank(902, "checked pages", smartnotes::theme::INK);
        n.questions.push(smartnotes::model::Question {
            frame: smartnotes::draw::rect(20.0, 20.0, 700.0, 500.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
            auto: false,
        });
        n.pages.push(Default::default());
        n.questions.push(smartnotes::model::Question {
            frame: smartnotes::draw::rect(20.0, smartnotes::model::STRIDE + 20.0, 700.0, 500.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
            auto: false,
        });
        let mut ink = smartnotes::model::Item::ink(
            vec![
                smartnotes::model::Point { x: 40.0, y: smartnotes::model::STRIDE + 80.0, r: 2.0 },
                smartnotes::model::Point { x: 240.0, y: smartnotes::model::STRIDE + 83.0, r: 2.0 },
            ],
            Nib::Ball,
            smartnotes::theme::INK,
        );
        ink.question = Some(1);
        n.items_mut().push(ink);
        a.notes.push(n);
        a.open(a.notes.len() - 1);
    });
    d.app.set_read_pause(0.1);
    let c = d.app.scene.camera;
    for page_y in [80.0f32, 180.0] {
        let (x, y) = (c.x + c.zoom * 40.0, c.y + c.zoom * page_y);
        d.path(Kind::Pen, &[[x, y], [x + 200.0, y - 3.0], [x + 400.0, y + 2.0]]);
    }
    d.wait(0.3);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8")]);
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.note().unwrap().line_states()[&0][1], LineState::Proven);

    d.app.tap(Hit::Question(0));
    assert_eq!(d.app.focus, Some(0));
    d.app.tap(Hit::PageDown(0));
    assert_eq!(d.app.focus, None, "a page move closes the old question's panel");
    let n = d.app.note().unwrap();
    assert!(!n.line_states().contains_key(&0), "the unread box has no verdicts");
    assert_eq!(n.line_states()[&1], [LineState::Premise, LineState::Proven], "verdicts follow the ink");
    assert_eq!(n.lines(1)[1].state, State::Right, "the mark is on its own line");

    d.app.undo();
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states()[&0], [LineState::Premise, LineState::Proven], "undo puts the verdicts back");
    assert!(!n.line_states().contains_key(&1));

    d.app.redo();
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states()[&1], [LineState::Premise, LineState::Proven], "redo moves them again");
    assert!(!n.line_states().contains_key(&0));

    d.app.tap(Hit::PageCopy(1));
    let n = d.app.note().unwrap();
    assert_eq!(n.pages.len(), 3);
    assert_eq!(n.line_states()[&2], [LineState::Premise, LineState::Proven], "the copy gets the marks");
}

#[test]
fn a_note_always_has_a_page() {
    let mut d = Desk::new();
    d.app.tap(Hit::PageGone(0));
    assert_eq!(d.app.note().unwrap().pages.len(), 1);
}

#[test]
fn recording_time_starts_when_the_recorder_does() {
    let mut d = Desk::new();
    d.app.tap(Hit::Record);
    let id = match d.app.asks.last() {
        Some(Ask::Record(id)) => *id,
        ask => panic!("expected a recording request, got {ask:?}"),
    };
    d.wait(5.0);
    d.app.recording_started(id, d.t);
    d.wait(2.0);
    d.app.tap(Hit::StopRecording);
    assert_eq!(d.app.note().unwrap().clips.last().unwrap().seconds, 2, "the permission or setup wait is not part of the clip");
}

#[test]
fn stopping_before_the_recorder_starts_keeps_no_clip() {
    let mut d = Desk::new();
    d.app.tap(Hit::Record);
    let id = match d.app.asks.last() {
        Some(Ask::Record(id)) => *id,
        ask => panic!("expected a recording request, got {ask:?}"),
    };
    d.wait(3.0);
    d.app.tap(Hit::StopRecording);
    assert!(d.app.note().unwrap().clips.is_empty(), "nothing was recorded, so nothing is kept");
    d.app.recording_started(id, d.t);
    assert!(d.app.note().unwrap().clips.is_empty(), "a late start answer cannot revive the cancelled recording");
}

#[test]
fn a_late_refusal_leaves_the_recording_running_now_alone() {
    let mut d = Desk::new();
    let record = |d: &mut Desk| {
        d.app.tap(Hit::Record);
        match d.app.asks.last() {
            Some(Ask::Record(id)) => *id,
            ask => panic!("expected a recording request, got {ask:?}"),
        }
    };
    let first = record(&mut d);
    d.app.tap(Hit::StopRecording);
    let second = record(&mut d);
    d.app.recording_started(second, d.t);
    d.app.recording_failed(first);
    d.wait(3.0);
    d.app.tap(Hit::StopRecording);
    assert_eq!(d.app.note().unwrap().clips.last().map(|c| (c.id, c.seconds)), Some((second, 3)));

    let third = record(&mut d);
    d.app.recording_failed(third);
    assert_eq!(d.app.note().unwrap().clips.len(), 1, "a refused recording leaves no clip");
    d.wait(6.0);
    assert_eq!(d.app.wake(), None, "and the app comes to rest");
}

/// The app went out of view and was then killed: no frame came between.
fn killed_unseen(d: Desk, dir: &Path) -> App {
    drop(d);
    App::load(1200.0, 750.0, 2.0, dir)
}

#[test]
fn a_recording_stopped_by_leaving_the_app_survives_a_kill() {
    let dir = folder("leave-recording");
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    let note = d.app.note().unwrap().id;
    d.app.tap(Hit::Record);
    let id = match d.app.asks.last() {
        Some(Ask::Record(id)) => *id,
        ask => panic!("expected a recording request, got {ask:?}"),
    };
    d.app.recording_started(id, d.t);
    let clip = dir.join(format!("clip-{id}.m4a"));
    std::fs::write(&clip, b"sound").unwrap();
    d.wait(9.0);
    // Android pauses the app, which saves it, and only then stops the recorder.
    d.app.hide();
    d.app.recording_stopped();
    let app = killed_unseen(d, &dir);
    let n = app.notes.iter().find(|n| n.id == note).expect("the note");
    assert_eq!(n.clips.iter().map(|c| (c.id, c.seconds)).collect::<Vec<_>>(), vec![(id, 9)]);
    assert!(clip.exists(), "the sound is not collected as an orphan");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_pdf_that_finishes_importing_out_of_view_survives_a_kill() {
    let dir = folder("leave-import");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    let note = d.app.note().unwrap().id;
    d.app.import_pdf();
    let id = pdf_ask(&d.app);
    stage_page(&dir, id, "1. Solve x + 2 = 3");
    d.wait(1.0);
    d.app.hide();
    d.app.pdf_ready(id, 1, 1, "Algebra sheet");
    let app = killed_unseen(d, &dir);
    let n = app.notes.iter().find(|n| n.id == note).expect("the note");
    assert_eq!((n.name.as_str(), n.pages.len()), ("Algebra sheet", 2));
    for p in &n.pages {
        assert!(dir.join(format!("asset-{}.png", p.back.expect("a printed page"))).exists(), "its pages are kept too");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_change_with_no_frame_to_come_can_be_saved_at_once() {
    let dir = folder("leave-pending");
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    let note = d.app.note().unwrap().id;
    d.wait(1.0);
    d.drag(Kind::Pen, [300.0, 300.0], [420.0, 300.0]);
    d.app.save_pending();
    let app = killed_unseen(d, &dir);
    let n = app.notes.iter().find(|n| n.id == note).expect("the note");
    assert_eq!(n.live_items().count(), 1);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn dropping_a_recording_asks_first() {
    let mut d = Desk::new();
    let i = match d.app.screen {
        Screen::Note(i) => i,
        _ => panic!("a note is open"),
    };
    d.app.notes[i].clips.push(smartnotes::model::Clip { id: 77, seconds: 5 });
    d.app.tap(Hit::DropClip(0));
    assert_eq!(d.app.notes[i].clips.len(), 1, "one tap must not delete a recording");
    d.app.tap(Hit::DropClipSure(i, 0));
    assert!(d.app.notes[i].clips.is_empty(), "the confirmed delete removes it");
}

#[test]
fn a_pdf_takes_over_a_blank_note_but_not_a_used_one() {
    let mut d = Desk::new();
    d.app.pages_ready(500, 3, "Homework");
    let n = d.app.note().unwrap();
    assert_eq!((n.pages.len(), n.name.as_str()), (3, "Homework"));
    assert_eq!(n.pages[2].back, Some(502));
    d.app.pages_ready(900, 2, "More");
    let n = d.app.note().unwrap();
    assert_eq!((n.pages.len(), n.pages[3].back), (5, Some(900)));
}

#[test]
fn an_import_into_a_used_note_boxes_the_first_question_on_its_first_page() {
    let dir = folder("import-first-row");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| {
        a.new_note();
        // Room would split the sheet into bands; this test is about the
        // title rule on an appended page, so import the page as it was.
        a.tap(Hit::Set(smartnotes::settings::Set::Room));
    });
    stage_page(&dir, 500, "1. First sheet");
    d.app.pages_ready(500, 1, "First");
    let i = match d.app.screen {
        Screen::Note(i) => i,
        _ => panic!("a note is open"),
    };
    let before = d.app.notes[i].alive().count();
    let sheet = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "Solve x + 2 = 3"),
            smartnotes::print::print(65., 300., 24., "Solve x + 1 = 5"),
            smartnotes::print::print(65., 400., 24., "Solve x - 2 = 6"),
        ],
        &[],
    );
    smartnotes::store::save_picture(&dir, 600, &sheet).unwrap();
    d.app.pages_ready(600, 1, "Second");
    let n = &d.app.notes[i];
    let on_second = n.alive().filter(|&q| smartnotes::model::page_at(n.questions[q].frame.y) == 1).count();
    assert_eq!(on_second, 3, "every printed row on the appended page is boxed");
    assert_eq!(n.alive().count(), before + 3);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn an_import_settles_a_text_edit_before_items_are_renumbered() {
    let mut d = Desk::new();
    let i = match d.app.screen {
        Screen::Note(i) => i,
        _ => panic!("a note is open"),
    };
    let note = &mut d.app.notes[i];
    let mut dead = smartnotes::model::Item::ink(
        vec![smartnotes::model::Point { x: 40.0, y: 80.0, r: 2.0 }, smartnotes::model::Point { x: 140.0, y: 80.0, r: 2.0 }],
        Nib::Ball,
        smartnotes::theme::INK,
    );
    dead.alive = false;
    note.items_mut().push(dead);
    note.items_mut().push(smartnotes::model::Item::new(
        Body::Words { text: "hello".into(), size: 24.0, color: smartnotes::theme::INK, look: Default::default(), ticks: 0 },
        smartnotes::draw::rect(100.0, 300.0, 500.0, 50.0),
    ));
    d.app.tool = Tool::Words;
    let b = d.app.notes[i].items()[1].bounds;
    let c = d.app.scene.camera;
    d.tap(c.x + c.zoom * (b.x + b.w / 2.0), c.y + c.zoom * (b.y + b.h / 2.0));
    d.write("!");
    assert!(d.app.is_typing());
    d.app.pages_ready(900, 1, "More");
    assert_eq!(d.app.notes[i].items().len(), 1, "the dead item is gone");
    d.app.tap(Hit::Tool(Tool::Pen));
    let Body::Words { text, .. } = &d.app.notes[i].items()[0].body else { panic!("the text box survives") };
    assert_eq!(text, "hello!", "the edit lands before the text box moves");
}
/// Scrolls to the foot of the last page and says where it is on screen.
fn page_foot(d: &mut Desk) -> f32 {
    for _ in 0..40 {
        d.app.scroll(600.0, 400.0, 0.0, -100.0);
    }
    d.wait(0.5);
    screen(d, 0.0, d.app.note().unwrap().bottom())[1]
}

/// Lassoes everything around a rectangle on screen.
fn lasso_round(d: &mut Desk, [x, y]: [f32; 2], [r, b]: [f32; 2]) {
    d.app.tool = Tool::Lasso;
    d.path(Kind::Pen, &[[x, y], [r, y], [r, b], [x, b], [x, y]]);
    d.wait(0.3);
}

#[test]
fn ink_dragged_below_the_last_page_survives_a_page_change() {
    let mut d = Desk::new();
    let foot = page_foot(&mut d);
    d.drag(Kind::Pen, [300.0, foot - 60.0], [500.0, foot - 55.0]);
    lasso_round(&mut d, [250.0, foot - 100.0], [550.0, foot - 30.0]);
    d.drag(Kind::Pen, [400.0, foot - 58.0], [400.0, foot + 50.0]);
    assert!(page_at(d.app.note().unwrap().items()[0].middle()[1]) == 1);
    assert_eq!(d.app.note().unwrap().pages.len(), 2, "a page grows under it, as it does under a stroke");
    d.app.tap(Hit::AddPage);
    assert_eq!(d.ink(), 1);
    d.app.tap(Hit::PageGone(0));
    assert_eq!(d.ink(), 1, "it went with the page it is on");
}

#[test]
fn a_text_box_that_outgrows_the_last_page_survives_a_page_change() {
    let mut d = Desk::new();
    let foot = page_foot(&mut d);
    d.app.tool = Tool::Words;
    d.tap(400.0, foot - 40.0);
    d.write("one\ntwo\nthree\nfour\nfive\nsix\nseven\neight\nnine\nten");
    d.app.tap(Hit::AddPage);
    assert_eq!(d.words().len(), 1);
}

#[test]
fn what_an_older_note_left_below_its_last_page_stays_with_that_page() {
    use smartnotes::model::{Item, Note, Point, STRIDE};
    let mut n = Note::blank(903, "old", smartnotes::theme::INK);
    let y = STRIDE + 40.0;
    n.items_mut().push(Item::ink(vec![Point { x: 40.0, y, r: 2.0 }, Point { x: 90.0, y, r: 2.0 }], Nib::Ball, smartnotes::theme::INK));
    n.arrange(&[None, Some(0)]);
    assert_eq!(n.live_items().map(|i| i.middle()[1]).collect::<Vec<_>>(), [y + STRIDE]);
}

#[test]
fn insert_equation_leaves_the_title_beside_it_alone() {
    for (typed, left) in [("2x+1", vec!["Homework 3 due Friday", "y = 2x+1"]), ("", vec!["Homework 3 due Friday"])] {
        let mut d = Desk::new();
        d.app.tool = Tool::Words;
        let [x, y] = screen(&d, 60.0, 90.0);
        d.tap(x, y);
        d.write("Homework 3 due Friday");
        d.app.tap(Hit::Equation);
        assert_eq!(d.words(), ["Homework 3 due Friday", "y = "]);
        d.write(typed);
        d.app.back();
        assert_eq!(d.words(), left);
    }
}

#[test]
fn a_pen_landing_while_a_finger_rubs_out_brings_the_ink_back() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [300.0, 300.0], [600.0, 300.0]);
    d.wait(1.0);
    d.app.shelf.kit.finger = true;
    d.app.tool = Tool::Eraser;
    d.send(5, Kind::Finger, Phase::Down, 400.0, 280.0);
    d.send(5, Kind::Finger, Phase::Move, 400.0, 310.0);
    assert_eq!(d.ink(), 0);
    d.send(1, Kind::Pen, Phase::Down, 800.0, 600.0);
    assert_eq!(d.ink(), 1, "the pen takes over from the palm");
    d.send(1, Kind::Pen, Phase::Up, 800.0, 600.0);
    d.send(5, Kind::Finger, Phase::Up, 400.0, 310.0);
    assert_eq!(d.ink(), 1);
    // A button pressed meanwhile keeps the rubbing out, as one undo step.
    d.wait(1.0);
    d.send(5, Kind::Finger, Phase::Down, 400.0, 280.0);
    d.send(5, Kind::Finger, Phase::Move, 400.0, 310.0);
    d.app.tap(Hit::AddPage);
    d.send(5, Kind::Finger, Phase::Up, 400.0, 310.0);
    assert_eq!(d.ink(), 0);
    d.app.undo();
    d.app.undo();
    assert_eq!(d.ink(), 1);
}

#[test]
fn a_pen_landing_while_a_finger_drags_the_selection_can_still_be_undone() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [300.0, 300.0], [600.0, 310.0]);
    lasso_round(&mut d, [250.0, 250.0], [650.0, 360.0]);
    d.wait(1.0);
    let bounds = |d: &Desk| d.app.note().unwrap().items()[0].bounds;
    let start = bounds(&d);
    d.send(5, Kind::Finger, Phase::Down, 450.0, 305.0);
    d.send(5, Kind::Finger, Phase::Move, 640.0, 305.0);
    assert_ne!(bounds(&d), start);
    // The pen takes hold of the same selection and moves it for good.
    d.send(1, Kind::Pen, Phase::Down, 450.0, 305.0);
    d.send(1, Kind::Pen, Phase::Move, 450.0, 405.0);
    d.send(5, Kind::Finger, Phase::Up, 640.0, 305.0);
    d.send(1, Kind::Pen, Phase::Up, 450.0, 405.0);
    assert_eq!(bounds(&d).x, start.x);
    assert!(bounds(&d).y > start.y);
    d.app.undo();
    assert_eq!(bounds(&d), start);
    assert_eq!(d.ink(), 1);
}

#[test]
fn a_palm_lifting_off_a_checked_line_never_cuts_the_pen_short() {
    for drag in [false, true] {
        let mut d = checked_step_desk(vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]);
        dismiss_step_tip(&mut d, 2);
        // Three short strokes on blank paper, for the pen to rub out or move.
        for x in [500.0, 600.0, 700.0] {
            d.drag(Kind::Pen, [x, 600.0], [x, 640.0]);
        }
        if drag {
            lasso_round(&mut d, [450.0, 560.0], [750.0, 680.0]);
        }
        d.wait(1.0);
        let before = d.ink();
        let last = |d: &Desk| d.app.note().unwrap().items().last().unwrap().bounds;
        let start = last(&d);
        let palm = step_screen(&d, 1);
        d.send(5, Kind::Finger, Phase::Down, palm[0], palm[1]);
        let (kind, [x, y], [bx, by]) = if drag { (Kind::Pen, [600.0, 620.0], [0.0, 60.0]) } else { (Kind::Eraser, [460.0, 620.0], [280.0, 0.0]) };
        d.send(1, kind, Phase::Down, x, y);
        for i in 1..=20 {
            let k = i as f32 / 20.0;
            d.send(1, kind, Phase::Move, x + bx * k, y + by * k);
            if i == 8 {
                d.send(5, Kind::Finger, Phase::Up, palm[0], palm[1]);
            }
        }
        d.send(1, kind, Phase::Up, x + bx, y + by);
        d.app.frame(d.t);
        assert_eq!(d.app.shown_live_tip(), None);
        if drag {
            let moved = (last(&d).y - start.y) * d.app.scene.camera.zoom;
            assert!((moved - 60.0).abs() < 1.0, "the drag went all the way: {moved}");
        } else {
            assert_eq!(d.ink(), before - 3, "all three are rubbed out");
        }
        d.app.undo();
        assert_eq!((d.ink(), last(&d)), (before, start), "in one undo step");
    }
}

#[test]
fn a_stroke_started_during_a_page_jump_stays_where_it_is_drawn() {
    let mut d = Desk::new();
    d.app.tap(Hit::AddPage);
    d.wait(1.0);
    d.app.tap(Hit::GoPage(0));
    d.t += 0.1;
    d.app.frame(d.t);
    d.send(1, Kind::Pen, Phase::Down, 400.0, 400.0);
    for i in 1..=20 {
        d.send(1, Kind::Pen, Phase::Move, 400.0 + i as f32 * 10.0, 400.0);
        d.app.frame(d.t);
    }
    d.send(1, Kind::Pen, Phase::Up, 600.0, 400.0);
    assert!(d.app.note().unwrap().items()[0].bounds.h < 10.0, "a level stroke is level");
}

// ---- library ----

#[test]
fn blocks_view_builds_only_the_blocks_that_can_show() {
    let d = Desk::of(App::new(800.0, 400.0, 2.0), |a| {
        a.shelf.view = smartnotes::store::View::Blocks;
        a.shelf.sort = smartnotes::store::Sort::Name;
        for i in 0..60 {
            let mut n = smartnotes::model::Note::blank(1000 + i as u64, &format!("Note {i:04}"), smartnotes::theme::INK);
            (n.edited, n.made) = (1, 1);
            a.notes.push(n);
        }
    });
    assert!(d.app.place(Hit::Card(1)).is_some(), "a visible card keeps its tap target");
    // The grid overflows this short window. Nothing may be built far
    // below it, where no pixel can reach.
    let low = d.app.scene.mid.shapes.iter().map(|s| s.a[1]).fold(f32::MIN, f32::max);
    assert!(low < d.app.h + 120.0, "a block below the window was built at {low}");
}

#[test]
fn a_pdf_import_stays_with_the_note_it_started_in() {
    let dir = folder("import-bound");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    let first = d.app.note().unwrap().id;
    d.app.import_pdf();
    let id = pdf_ask(&d.app);
    stage_page(&dir, id, "1. Solve x + 2 = 3");
    d.app.new_note();
    let other = d.app.note().unwrap().id;
    d.app.pdf_ready(id, 1, 1, "Algebra sheet");
    let a = d.app.notes.iter().find(|n| n.id == first).expect("the first note");
    assert_eq!(a.name, "Algebra sheet", "the importing note is named");
    // Room on import lays this two-question sheet out over exactly two
    // band pages, in source order, with fresh pictures.
    assert_eq!(a.pages.len(), 2, "the laid-out page count is exact");
    assert!(a.pages.iter().all(|p| p.back.is_some() && p.back != Some(id)), "the sheet's pages landed in the first note");
    assert_eq!(a.alive().count(), 2, "the printed questions are boxed");
    let b = d.app.notes.iter().find(|n| n.id == other).expect("the second note");
    assert_eq!(b.pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![None], "the open note is untouched");
    assert!(
        matches!(d.app.screen, Screen::Note(i) if d.app.notes[i].id == other),
        "a late import does not pull the writer back"
    );
    // One undo takes back the page and its box together.
    let at = d.app.notes.iter().position(|n| n.id == first).unwrap();
    d.app.open(at);
    d.app.undo();
    let a = d.app.note().unwrap();
    assert_eq!(a.pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![None]);
    assert_eq!(a.alive().count(), 0);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn overlapping_pdf_imports_keep_their_own_notes_and_names() {
    let dir = folder("import-overlap");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    let first_note = d.app.note().unwrap().id;
    d.app.import_pdf();
    let first = pdf_ask(&d.app);
    stage_page(&dir, first, "1. First sheet");
    d.app.new_note();
    let second_note = d.app.note().unwrap().id;
    d.app.import_pdf();
    let second = pdf_ask(&d.app);
    stage_page(&dir, second, "1. Second sheet");
    // The later request finishes first; neither may borrow the other's name.
    d.app.pdf_ready(second, 1, 1, "Second sheet");
    d.app.pdf_ready(first, 1, 1, "First sheet");
    let one = d.app.notes.iter().find(|n| n.id == first_note).unwrap();
    let two = d.app.notes.iter().find(|n| n.id == second_note).unwrap();
    assert_eq!(one.name, "First sheet");
    assert_eq!(two.name, "Second sheet");
    // Each two-question sheet lays out over exactly two band pages.
    assert_eq!((one.pages.len(), two.pages.len()), (2, 2), "the laid-out page counts are exact");
    let ones_backs: Vec<_> = one.pages.iter().filter_map(|p| p.back).collect();
    let two_backs: Vec<_> = two.pages.iter().filter_map(|p| p.back).collect();
    assert_eq!((ones_backs.len(), two_backs.len()), (2, 2), "each note holds its own sheet's pages");
    assert!(ones_backs.iter().all(|b| !two_backs.contains(b)), "no page is shared between the two imports");
    assert!(!ones_backs.contains(&first) && !two_backs.contains(&second), "the sheets were laid out into band pictures");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_shared_pdf_does_not_land_in_the_note_open_when_it_finishes() {
    let dir = folder("import-share");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    let first = d.app.note().unwrap().id;
    d.app.worksheet_in();
    let id = pdf_ask(&d.app);
    stage_page(&dir, id, "1. Shared sheet");
    let at = d.app.notes.iter().position(|n| n.id == first).unwrap();
    d.app.open(at);
    d.app.pdf_ready(id, 1, 1, "Shared sheet");
    let a = d.app.notes.iter().find(|n| n.id == first).unwrap();
    assert_eq!(a.pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![None], "the open note is not the destination");
    let imported = d.app.notes.iter().find(|n| n.name == "Shared sheet").expect("a new worksheet note");
    assert_eq!(imported.pages.len(), 2, "the laid-out page count is exact");
    assert!(imported.pages.iter().all(|p| p.back.is_some() && p.back != Some(id)), "the shared sheet landed in its own note");
    assert_eq!(imported.alive().count(), 2, "the shared questions are boxed");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn one_scan_tap_asks_for_one_photo_and_makes_at_most_one_note() {
    let cameras = |d: &Desk| d.app.asks.iter().filter(|a| matches!(a, Ask::Camera(_))).count();
    let mut d = Desk::new();
    let notes = d.app.notes.len();
    let before = cameras(&d);
    d.app.tap(Hit::Scan);
    assert_eq!(cameras(&d) - before, 1, "one tap, one camera request");
    assert_eq!(d.app.notes.len(), notes, "scanning inside a note keeps it");
    d.app.go_home();
    let notes = d.app.notes.len();
    let before = cameras(&d);
    d.app.tap(Hit::Scan);
    assert_eq!(cameras(&d) - before, 1, "one tap, one camera request from the library");
    assert_eq!(d.app.notes.len(), notes + 1, "a library scan starts one note");
}

#[test]
fn a_worksheet_photo_stays_with_the_note_that_took_it() {
    let dir = folder("scan-bound");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    d.app.tap(Hit::Scan);
    let first = d.app.note().unwrap().id;
    let id = camera_ask(&d.app);
    stage_page(&dir, id, "1. Photographed sheet");
    d.app.new_note();
    let other = d.app.note().unwrap().id;
    // Room on import would split this two-question photo over two pages;
    // this test is about which note the photo lands in.
    d.app.tap(Hit::Set(smartnotes::settings::Set::Room));
    d.app.picture_ready(id);
    let a = d.app.notes.iter().find(|n| n.id == first).expect("the first note");
    assert_eq!(a.pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![Some(id)]);
    assert_eq!(a.alive().count(), 2, "the photographed questions are boxed");
    let b = d.app.notes.iter().find(|n| n.id == other).expect("the second note");
    assert_eq!(b.pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![None], "the open note is untouched");
    assert!(matches!(d.app.screen, Screen::Note(i) if d.app.notes[i].id == other));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_failed_pdf_request_is_cleaned_up() {
    let dir = folder("import-failed");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    d.app.import_pdf();
    let id = pdf_ask(&d.app);
    stage_page(&dir, id, "1. Failed sheet");
    d.app.pdf_failed(id, PdfProblem::Tools);
    assert_eq!(d.app.note().unwrap().pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![None]);
    assert!(!smartnotes::store::asset(&dir, id).exists());
    assert_eq!(d.app.shown_toast(), Some("This desktop needs Poppler's pdfinfo and pdftoppm to open PDFs."));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_failed_pdf_save_is_explained() {
    let mut d = Desk::demo();
    d.app.export_failed(SaveProblem::NoFolder);
    assert_eq!(d.app.shown_toast(), Some("That folder isn't there."));
}

#[test]
fn a_cancelled_or_late_pdf_changes_nothing() {
    let dir = folder("import-cancel");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    d.app.import_pdf();
    let id = pdf_ask(&d.app);
    stage_page(&dir, id, "1. Cancel me");
    d.app.pdf_cancelled(id);
    assert_eq!(d.app.note().unwrap().pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![None]);
    assert!(!smartnotes::store::asset(&dir, id).exists(), "staged pages are cleaned");
    // A callback that arrives after cancellation is late, not a new import.
    d.app.pdf_ready(id, 1, 1, "Late sheet");
    assert_eq!(d.app.note().unwrap().pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![None]);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn partial_over_limit_and_missing_page_imports_change_nothing() {
    let dir = folder("import-atomic");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    let note = d.app.note().unwrap().id;
    let unchanged = |d: &Desk| {
        let n = d.app.notes.iter().find(|n| n.id == note).unwrap();
        (n.pages.iter().map(|p| p.back).collect::<Vec<_>>(), n.alive().count())
    };
    let before = unchanged(&d);

    d.app.import_pdf();
    let short = pdf_ask(&d.app);
    stage_page(&dir, short, "1. First page");
    stage_page(&dir, short + 1, "2. Second page");
    d.app.pdf_ready(short, 2, 3, "Broken sheet");
    assert_eq!(unchanged(&d), before, "a partial import changes nothing");
    assert!(!smartnotes::store::asset(&dir, short).exists() && !smartnotes::store::asset(&dir, short + 1).exists());
    assert!(d.app.shown_toast().unwrap().contains("2 of 3"));

    d.app.import_pdf();
    let huge = pdf_ask(&d.app);
    stage_page(&dir, huge, "1. Capped page");
    stage_page(&dir, huge + 1, "2. Capped page");
    d.app.pdf_ready(huge, 2, smartnotes::app::MAX_IMPORT_PAGES + 1, "Huge sheet");
    assert_eq!(unchanged(&d), before, "an over-limit import changes nothing");
    assert!(!smartnotes::store::asset(&dir, huge).exists() && !smartnotes::store::asset(&dir, huge + 1).exists());
    assert!(d.app.shown_toast().unwrap().contains("limit is 1000"));

    d.app.import_pdf();
    let missing = pdf_ask(&d.app);
    stage_page(&dir, missing, "1. Only page");
    d.app.pdf_ready(missing, 2, 2, "Missing sheet");
    assert_eq!(unchanged(&d), before, "a missing page changes nothing");
    assert!(!smartnotes::store::asset(&dir, missing).exists());
    assert!(d.app.shown_toast().unwrap().contains("couldn't be read"));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn notes_go_in_folders_and_search_finds_typed_words() {
    let mut d = Desk::with(|_| {});
    d.app.tap(Hit::NewFolder);
    d.write("Chemistry\n");
    let id = d.app.shelf.folders.last().unwrap().id;
    d.app.tap(Hit::MoveNote(5));
    d.app.tap(Hit::MoveTo(Some(id)));
    d.app.tap(Hit::Section(Section::Folder(id)));
    assert_eq!(d.app.shown(), [5]);
    d.app.tap(Hit::Section(Section::All));
    d.app.tap(Hit::Search);
    d.write("QUIZ");
    assert_eq!(d.app.shown().len(), 1);
    d.app.key('\u{1b}');
    assert_eq!(d.app.shown().len(), 7);
    // Removing a folder never removes notes.
    let at = d.app.shelf.folders.len() - 1;
    d.app.tap(Hit::DropFolder(at));
    assert_eq!(d.app.shown().len(), 7);
}

#[test]
fn a_search_follows_typed_text_and_ignores_handwriting() {
    use smartnotes::model::{Item, Point};
    let mut d = Desk::new();
    let i = d.app.notes.len() - 1;
    let k = d.app.notes[i].items_mut().len();
    for (row, text) in ["ZEBRA", "ÉCOLE"].into_iter().enumerate() {
        d.app.notes[i].items_mut().push(Item::new(
            Body::Words { text: text.into(), size: 24.0, color: smartnotes::theme::INK, look: Default::default(), ticks: 0 },
            smartnotes::draw::rect(100.0, 100.0 + row as f32 * 70.0, 500.0, 50.0),
        ));
    }
    d.app.search = "zebra".into();
    assert!(d.app.shown().contains(&i), "the first text is found in any case");
    d.app.search = "école".into();
    assert!(d.app.shown().contains(&i), "typed non-ASCII text is lowered");
    d.app.search = "ZEBRAÉCOLE".into();
    assert!(!d.app.shown().contains(&i), "a word cannot span two text boxes");
    let Body::Words { text, .. } = &mut d.app.notes[i].items_mut()[k].body else { unreachable!() };
    *text = "Quokka".into();
    d.app.search = "zebra".into();
    assert!(!d.app.shown().contains(&i), "an edit drops the old cached text");
    d.app.search = "QUOKKA".into();
    assert!(d.app.shown().contains(&i), "the new text is found");
    // A drawn stroke is an ink edit and changes no typed word.
    d.app.notes[i].add(Item::ink(
        vec![Point { x: 20.0, y: 20.0, r: 1.0 }, Point { x: 90.0, y: 40.0, r: 1.0 }],
        Nib::Ball,
        smartnotes::theme::INK,
    ));
    assert!(d.app.shown().contains(&i), "handwriting does not hide typed words");
    d.app.search = "zebra".into();
    assert!(!d.app.shown().contains(&i), "handwriting does not bring back old text");
}
#[test]
fn a_tag_section_shows_every_note_that_wears_that_tag() {
    let mut d = Desk::with(|_| {});
    d.app.notes[2].tags = vec!["beta".into(), "alpha".into()];
    d.app.notes[3].tags = vec!["alpha".into(), "alpha".into()];
    d.app.notes[4].tags = vec!["alpha".into()];
    // The drawer lists tags in sorted order, and a section names its tag.
    assert_eq!(d.app.tags(), ["alpha", "beta"]);
    let shown = |d: &mut Desk, tag: &str| {
        (d.app.section, d.app.tag) = (Section::Tag, Some(tag.into()));
        let mut v = d.app.shown();
        v.sort_unstable();
        v
    };
    assert_eq!(shown(&mut d, "alpha"), [2, 3, 4]);
    assert_eq!(shown(&mut d, "beta"), [2]);
    // A note in the trash leaves the tag it wore, and the row stays.
    (d.app.section, d.app.tag) = (Section::Tag, Some("alpha".into()));
    d.app.tap(Hit::Trash(3));
    assert_eq!(shown(&mut d, "alpha"), [2, 4]);
}
#[test]
fn trashing_the_last_note_of_a_tag_leaves_that_tag_section() {
    let mut d = Desk::with(|_| {});
    d.app.notes[2].tags = vec!["beta".into()];
    d.app.notes[3].tags = vec!["alpha".into()];
    assert_eq!(d.app.tags(), ["alpha", "beta"]);
    d.app.tap(Hit::Tag(0));
    assert_eq!((d.app.section, d.app.tag.as_deref()), (Section::Tag, Some("alpha")));
    d.app.tap(Hit::Trash(3));
    assert_eq!(d.app.tags(), ["beta"], "the last alpha note left the live set");
    d.wait(0.1);
    assert_eq!((d.app.section, d.app.tag.as_deref()), (Section::All, None), "the view must not become another tag");
}
#[test]
fn leaving_a_tag_section_clears_the_tag_name() {
    let mut d = Desk::with(|a| {
        a.notes[2].tags = vec!["alpha".into()];
        a.notes[3].tags = vec!["alpha".into()];
    });
    d.app.tap(Hit::Tag(0));
    assert_eq!((d.app.section, d.app.tag.as_deref()), (Section::Tag, Some("alpha")));
    d.app.tap(Hit::Section(Section::All));
    assert_eq!((d.app.section, d.app.tag.as_deref()), (Section::All, None), "All notes leaves no tag behind");
}
#[test]
fn back_from_a_tag_section_clears_the_tag_name() {
    let mut d = Desk::with(|a| {
        a.notes[2].tags = vec!["alpha".into()];
        a.notes[3].tags = vec!["alpha".into()];
    });
    d.app.tap(Hit::Tag(0));
    assert_eq!((d.app.section, d.app.tag.as_deref()), (Section::Tag, Some("alpha")));
    assert!(d.app.back());
    assert_eq!((d.app.section, d.app.tag.as_deref()), (Section::All, None), "back leaves no tag behind");
}
#[test]
fn a_tag_section_names_its_tag_and_highlights_its_row() {
    let mut d = Desk::with(|a| {
        a.notes[2].tags = vec!["alpha".into()];
        a.notes[3].tags = vec!["alpha".into()];
    });
    d.app.tap(Hit::Tag(0));
    d.app.scene.text.record_text(true);
    d.wait(0.1);
    let drawn = d.app.scene.text.drawn_text();
    assert!(drawn.iter().any(|s| s == "#alpha"), "the header names the tag: {drawn:?}");
    let [x, y] = d.app.place(Hit::Tag(0)).expect("the tag row is on screen");
    let picked = d.app.scene.ui.shapes.iter().any(|s| {
        s.fill == smartnotes::theme::PICK && s.a[0] <= x && x <= s.a[0] + s.a[2] && s.a[1] <= y && y <= s.a[1] + s.a[3]
    });
    assert!(picked, "the tag row is the selected one");
}
#[test]
fn an_action_drops_a_picked_note_that_leaves_the_filter() {
    let mut d = Desk::with(|a| {
        (a.notes[0].starred, a.notes[1].starred) = (true, true);
        a.section = Section::Starred;
    });
    d.app.tap(Hit::Select(0));
    d.app.tap(Hit::Card(1));
    d.app.tap(Hit::Star(0));
    d.app.tap(Hit::StarPicked);
    assert!(!d.app.notes[0].starred, "the hidden note stays untouched");
    assert!(!d.app.notes[1].starred, "the visible note was toggled off");
}
#[test]
fn closing_the_keyboard_drops_picked_notes_that_leave_the_search() {
    let mut d = Desk::with(|a| a.notes[2].name = "alpha".into());
    d.app.tap(Hit::Select(2));
    d.app.tap(Hit::Search);
    d.write("beta");
    d.app.keyboard_gone();
    d.app.tap(Hit::TrashPicked);
    assert_eq!(d.app.notes[2].trashed, None, "the hidden note is not in the selection");
}
#[test]
fn a_note_that_cannot_be_deleted_stays_in_the_library() {
    let dir = folder("delete-locked-app");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    let i = d.app.notes.len() - 1;
    let id = d.app.notes[i].id;
    d.app.save();
    let path = dir.join(format!("note-{id}.bin"));
    std::fs::remove_file(&path).unwrap();
    std::fs::create_dir(&path).unwrap();
    let before = d.app.notes.len();
    d.app.tap(Hit::Destroy(i));
    assert_eq!(d.app.notes.len(), before, "the note stays when its file cannot be removed");
    assert!(d.app.notes.iter().any(|n| n.id == id));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn the_trash_gives_notes_back() {
    let mut d = Desk::with(|_| {});
    d.app.tap(Hit::Trash(2));
    assert!(!d.app.shown().contains(&2));
    d.app.tap(Hit::Section(Section::Trash));
    assert_eq!(d.app.shown(), [2]);
    d.app.tap(Hit::Restore(2));
    d.app.tap(Hit::Section(Section::All));
    assert_eq!(d.app.shown().len(), 7);
    d.app.tap(Hit::Trash(2));
    d.app.tap(Hit::EmptyTrash);
    assert_eq!(d.app.notes.len(), 6);
}

#[test]
fn deleting_picked_notes_in_the_trash_removes_them_for_good() {
    let dir = folder("trash-picked");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    let i = d.app.notes.len() - 1;
    d.app.go_home();
    d.app.tap(Hit::Trash(i));
    d.app.tap(Hit::Section(Section::Trash));
    d.app.tap(Hit::Select(i));
    d.app.tap(Hit::TrashPicked);
    d.wait(0.1);
    d.press(Hit::DestroyPicked);
    assert_eq!(d.app.notes.len(), i, "the picked trashed note is gone");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn deleting_picked_notes_in_the_trash_asks_first() {
    let dir = folder("trash-picked-ask");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    let i = d.app.notes.len() - 1;
    d.app.go_home();
    d.app.tap(Hit::Trash(i));
    d.app.tap(Hit::Section(Section::Trash));
    d.app.tap(Hit::Select(i));
    d.app.tap(Hit::TrashPicked);
    assert_eq!(d.app.notes.len(), i + 1, "the notes stay until the question is answered");
    d.wait(0.1);
    d.press(Hit::DestroyPicked);
    assert_eq!(d.app.notes.len(), i, "the picked trashed note is gone");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_note_file_with_no_pages_gets_a_blank_page() {
    let dir = folder("zero-pages");
    std::fs::create_dir_all(&dir).unwrap();
    let mut n = smartnotes::model::Note::blank(1, "No pages", smartnotes::theme::INK);
    n.pages.clear();
    smartnotes::store::save_note(&dir, &n).unwrap();
    let d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |_| {});
    assert_eq!(d.app.notes.len(), 1);
    assert_eq!(d.app.notes[0].pages.len(), 1, "a note with no pages gets a blank one");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn the_trash_selection_bar_says_delete_forever() {
    let mut d = Desk::with(|a| {
        a.notes[2].trashed = Some(1);
        a.section = Section::Trash;
    });
    d.app.tap(Hit::Select(2));
    d.app.scene.text.record_text(true);
    d.wait(0.1);
    let drawn = d.app.scene.text.drawn_text();
    assert!(drawn.iter().any(|s| s == "Favorite"), "an unstarred pick offers Favorite: {drawn:?}");
    assert!(drawn.iter().any(|s| s == "Delete forever"), "the trash says delete forever: {drawn:?}");
}
#[test]
fn the_selection_bar_says_unfavorite_when_every_picked_note_is_starred() {
    let mut d = Desk::with(|a| {
        a.notes[2].starred = true;
        a.notes[3].starred = true;
        a.section = Section::Starred;
    });
    d.app.tap(Hit::Select(2));
    d.app.tap(Hit::Card(3));
    d.app.scene.text.record_text(true);
    d.wait(0.1);
    let drawn = d.app.scene.text.drawn_text();
    assert!(drawn.iter().any(|s| s == "Unfavorite"), "the bar names the action it will take: {drawn:?}");
    d.app.tap(Hit::StarPicked);
    assert!(!d.app.notes[2].starred, "the action clears the first star");
    assert!(!d.app.notes[3].starred, "the action clears the second star");
}
#[test]
fn tapping_a_picked_note_again_unpicks_it_and_the_last_one_closes_the_bar() {
    let mut d = Desk::with(|_| {});
    d.app.tap(Hit::Select(2));
    d.app.tap(Hit::Card(3));
    d.app.scene.text.record_text(true);
    d.wait(0.1);
    assert!(d.app.scene.text.drawn_text().iter().any(|s| s == "2 selected"), "both notes are picked");
    d.app.tap(Hit::Card(3));
    d.app.scene.text.record_text(true);
    d.wait(0.1);
    assert!(d.app.scene.text.drawn_text().iter().any(|s| s == "1 selected"), "the second tap unpicks the note");
    d.app.tap(Hit::Card(2));
    d.app.scene.text.record_text(true);
    d.wait(0.1);
    assert!(!d.app.scene.text.drawn_text().iter().any(|s| s.contains("selected")), "the last unpick closes the bar");
}
#[test]
fn an_empty_selection_bar_offers_only_select_all() {
    let mut d = Desk::with(|a| {
        a.notes[2].trashed = Some(1);
        a.section = Section::Trash;
    });
    d.app.tap(Hit::SelectNone);
    d.app.scene.text.record_text(true);
    d.wait(0.1);
    let drawn = d.app.scene.text.drawn_text();
    assert!(drawn.iter().any(|s| s == "Select all"), "select all is offered: {drawn:?}");
    assert!(!drawn.iter().any(|s| s == "Delete forever"), "nothing picked means no delete: {drawn:?}");
    assert!(d.find(Hit::PickAll)[0] > d.app.w / 2.0, "the only button spans the bar");
    d.app.tap(Hit::PickAll);
    d.app.scene.text.record_text(true);
    d.wait(0.1);
    let drawn = d.app.scene.text.drawn_text();
    assert!(drawn.iter().any(|s| s == "Delete forever"), "select all brings the actions back: {drawn:?}");
}
#[test]
fn tapping_the_empty_selection_bar_closes_it() {
    let mut d = Desk::with(|_| {});
    d.app.tap(Hit::SelectNone);
    d.app.scene.text.record_text(true);
    d.wait(0.1);
    assert!(d.app.scene.text.drawn_text().iter().any(|s| s == "0 selected"), "the empty bar is open first");
    assert!(d.app.place(Hit::PickAll).is_some(), "the select-all hit is there first");
    d.app.tap(Hit::Chrome);
    d.app.scene.text.record_text(true);
    d.wait(0.1);
    assert!(!d.app.scene.text.drawn_text().iter().any(|s| s == "0 selected"), "the empty bar closes on the next tap");
    assert!(d.app.place(Hit::PickAll).is_none(), "the select-all hit is gone");
}
#[test]
fn picking_a_note_from_the_empty_bar_keeps_it_open() {
    let mut d = Desk::with(|_| {});
    d.app.tap(Hit::SelectNone);
    d.app.tap(Hit::Card(2));
    d.app.scene.text.record_text(true);
    d.wait(0.1);
    assert!(d.app.scene.text.drawn_text().iter().any(|s| s == "1 selected"), "the picked note keeps the bar open");
}
#[test]
fn opening_the_drawer_closes_the_empty_selection_bar() {
    let mut d = Desk::of(App::new(800.0, 750.0, 2.0), |_| {});
    d.app.tap(Hit::SelectNone);
    d.app.tap(Hit::Drawer);
    d.app.scene.text.record_text(true);
    d.wait(0.1);
    assert!(!d.app.scene.text.drawn_text().iter().any(|s| s == "0 selected"), "the drawer closes the empty bar");
}
#[test]
fn select_all_with_no_results_keeps_the_bar_open() {
    let mut d = Desk::with(|_| {});
    d.app.tap(Hit::Search);
    d.write("zzz");
    d.app.tap(Hit::Save);
    d.app.tap(Hit::SelectNone);
    d.app.tap(Hit::PickAll);
    d.app.scene.text.record_text(true);
    d.wait(0.1);
    let drawn = d.app.scene.text.drawn_text();
    assert!(drawn.iter().any(|s| s == "0 selected"), "the bar stays open: {drawn:?}");
}

#[test]
fn deleting_all_picked_notes_in_the_trash_uses_their_indices_not_their_order() {
    let dir = folder("trash-picked-all");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |_| {});
    let n = d.app.notes.len();
    for (i, note) in d.app.notes.iter_mut().enumerate().take(n) {
        note.name = format!("note {}", n - i);
        note.trashed = Some(1);
    }
    d.app.shelf.sort = smartnotes::store::Sort::Name;
    d.app.shelf.flipped = false;
    d.app.section = Section::Trash;
    d.app.tap(Hit::PickAll);
    d.app.tap(Hit::TrashPicked);
    d.wait(0.1);
    d.press(Hit::DestroyPicked);
    assert_eq!(d.app.notes.len(), 0, "every picked trashed note is gone");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn holding_a_note_opens_its_menu_and_dragging_scrolls() {
    let mut d = Desk::with(|_| {});
    let open = |d: &Desk| d.app.screen != Screen::Library;
    d.send(1, Kind::Finger, Phase::Down, 400.0, 250.0);
    d.wait(0.8);
    d.send(1, Kind::Finger, Phase::Up, 400.0, 250.0);
    assert!(!open(&d));
    // The menu is up: a tap elsewhere only closes it.
    d.tap(1150.0, 250.0);
    assert!(!open(&d));
    d.wait(0.5);
    d.drag(Kind::Finger, [400.0, 500.0], [400.0, 200.0]);
    assert!(!open(&d));
    d.wait(1.0);
    d.drag(Kind::Finger, [400.0, 200.0], [400.0, 600.0]);
    d.wait(1.0);
    d.tap(400.0, 250.0);
    assert!(open(&d));
}

#[test]
fn on_a_small_screen_the_drawer_covers_the_notes_until_tapped_away() {
    let mut d = Desk::of(App::new(700.0, 1100.0, 2.0), |_| {});
    d.tap(36.0, 32.0);
    // This card is under the dimmed part, so tapping it only shuts the drawer.
    d.tap(500.0, 250.0);
    assert_eq!(d.app.screen, Screen::Library);
    d.tap(500.0, 250.0);
    assert_ne!(d.app.screen, Screen::Library);
}

#[test]
fn the_wheel_scrolls_the_library_sidebar_under_the_pointer() {
    let mut d = Desk::with(|a| {
        for k in 0..20 {
            a.shelf.folders.push(smartnotes::store::Folder {
                id: 500 + k,
                name: format!("Folder {k}"),
                color: smartnotes::theme::INK,
                parent: None,
            });
        }
        a.go_home();
    });
    let row = d.app.place(Hit::Section(Section::Folder(500))).expect("the first folder row");
    let card = d.app.place(Hit::Card(0)).expect("a note card");
    d.app.scroll(40.0, 400.0, 0.0, -120.0);
    d.wait(1.0);
    let moved = d.app.place(Hit::Section(Section::Folder(500))).expect("the first folder row is still drawn");
    assert!(moved[1] < row[1], "the sidebar scrolled up: {row:?} -> {moved:?}");
    assert_eq!(d.app.place(Hit::Card(0)), Some(card), "the notes grid stays still");
}

// ---- keeping things ----

#[test]
fn everything_is_there_after_a_restart() {
    let dir = folder("restart");
    let start = || App::load(1200.0, 750.0, 2.0, &dir);
    let mut d = Desk::of(start(), |a| a.new_note());
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.app.tap(Hit::Tool(Tool::Words));
    d.wait(1.5);
    d.tap(400.0, 500.0);
    d.write("keep me");
    d.app.tap(Hit::Nib(Nib::Pencil));
    // Nothing is told to save: it happens on its own.
    d.wait(2.0);
    let n = d.app.note().unwrap();
    let (id, items) = (n.id, n.items().to_vec());
    drop(d);
    let app = start();
    let n = app.notes.iter().find(|n| n.id == id).unwrap();
    assert_eq!(n.items(), items);
    assert_eq!(app.shelf.kit.nib, Nib::Pencil);
    assert_eq!(app.notes.len(), 8);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn overlapping_exports_get_their_own_pdf_files() {
    let dir = folder("pdf-overlap");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    d.app.tap(Hit::Export);
    d.app.tap(Hit::Export);
    let paths: Vec<_> = d.app.asks.iter().filter_map(|a| if let Ask::Export(path, _) = a { Some(path.clone()) } else { None }).collect();
    assert_eq!(paths.len(), 2);
    assert_ne!(paths[0], paths[1], "two exports share one file");
    assert!(paths.iter().all(|p| p.is_file()));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn an_export_never_replaces_one_from_an_earlier_launch() {
    let dir = folder("pdf-relaunch");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("export-1.pdf"), b"an earlier launch's copy").unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    d.app.tap(Hit::Export);
    let path = d.app.asks.iter().find_map(|a| if let Ask::Export(path, _) = a { Some(path.clone()) } else { None }).unwrap();
    assert_ne!(path, dir.join("export-1.pdf"));
    assert_eq!(std::fs::read(dir.join("export-1.pdf")).unwrap(), b"an earlier launch's copy");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_broken_file_never_loses_the_others() {
    let dir = folder("broken");
    App::load(1200.0, 750.0, 2.0, &dir);
    std::fs::write(dir.join("note-3.bin"), b"\x01nonsense").unwrap();
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    assert_eq!(app.notes.len(), 6);
    // The bad file is set aside, not thrown away.
    assert!(dir.join("note-3.unreadable").exists());
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_new_note_does_not_reuse_a_file_id() {
    let dir = folder("id-file");
    std::fs::create_dir_all(&dir).unwrap();
    let mut app = App::load(1200.0, 750.0, 2.0, &dir);
    app.shelf.next = 49;
    std::fs::write(dir.join("asset-50.png"), b"kept").unwrap();
    app.new_note();
    assert_ne!(app.notes.last().unwrap().id, 50, "the file keeps its number");
    assert!(app.notes.last().unwrap().id > 50);
    std::fs::remove_dir_all(dir).unwrap();
}
#[test]
fn one_unreadable_note_keeps_the_library_saveable_and_its_files() {
    let dir = folder("partial-load");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| {
        a.new_note();
        a.notes.last_mut().unwrap().name = "Readable note".into();
    });
    d.app.save();
    std::fs::write(dir.join("note-999.bin"), b"\x01nonsense").unwrap();
    std::fs::write(dir.join("asset-999.png"), b"only the broken note names this").unwrap();
    std::fs::write(dir.join("clip-999.m4a"), b"only the broken note names this").unwrap();
    let mut app = App::load(1200.0, 750.0, 2.0, &dir);
    assert!(app.notes.iter().any(|n| n.name == "Readable note"), "the readable notes still open");
    assert!(dir.join("note-999.unreadable").exists(), "the bad note is set aside");
    assert!(dir.join("asset-999.png").exists(), "its picture is kept");
    assert!(dir.join("clip-999.m4a").exists(), "its recording is kept");
    app.new_note();
    app.save();
    let again = App::load(1200.0, 750.0, 2.0, &dir);
    assert!(again.notes.iter().any(|n| n.name.starts_with("Untitled")), "a new note saved");
    assert!(dir.join("asset-999.png").exists());
    std::fs::remove_dir_all(dir).unwrap();
}
#[test]
fn a_second_unreadable_library_keeps_both_files() {
    let dir = folder("shelf-twice");
    App::load(1200.0, 750.0, 2.0, &dir);
    std::fs::write(dir.join("library.json"), b"not json").unwrap();
    std::fs::write(dir.join("library.unreadable"), b"earlier library").unwrap();
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    assert!(!app.notes.is_empty(), "the notes still open");
    assert_eq!(std::fs::read(dir.join("library.unreadable")).unwrap(), b"earlier library");
    assert_eq!(std::fs::read(dir.join("library-2.unreadable")).unwrap(), b"not json");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_second_set_aside_note_does_not_replace_the_first() {
    let dir = folder("set-aside-twice");
    App::load(1200.0, 750.0, 2.0, &dir);
    // A note already set aside for a recovery, then another bad file with
    // the same name (after an id was reused). Both must survive.
    std::fs::write(dir.join("note-3.unreadable"), b"earlier recovery").unwrap();
    std::fs::write(dir.join("note-3.bin"), b"\x01nonsense").unwrap();
    App::load(1200.0, 750.0, 2.0, &dir);
    assert_eq!(std::fs::read(dir.join("note-3.unreadable")).unwrap(), b"earlier recovery");
    assert_eq!(std::fs::read(dir.join("note-3-2.unreadable")).unwrap(), b"\x01nonsense");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_set_aside_note_keeps_its_pictures() {
    // A note that won't open is set aside, and opening must not collect
    // the pictures only it names, or it could never be recovered whole.
    let dir = folder("set-aside-pictures");
    App::load(1200.0, 750.0, 2.0, &dir);
    std::fs::write(dir.join("asset-999.png"), b"only the broken note names this").unwrap();
    std::fs::write(dir.join("note-999.bin"), b"\x01nonsense").unwrap();
    App::load(1200.0, 750.0, 2.0, &dir);
    assert!(dir.join("note-999.unreadable").exists());
    assert!(dir.join("asset-999.png").exists(), "the set-aside note's picture is kept");
    App::load(1200.0, 750.0, 2.0, &dir);
    assert!(dir.join("asset-999.png").exists(), "and kept on every later open while it is set aside");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_note_saves_as_a_pdf() {
    let dir = folder("pdf");
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.open(1));
    d.app.tap(Hit::Export);
    let Some(Ask::Export(path, name)) = d.app.asks.iter().find(|a| matches!(a, Ask::Export(..))).cloned() else { panic!("nothing to save") };
    assert_eq!(name, d.app.notes[1].name);
    let pdf = std::fs::read(path).unwrap();
    assert!(pdf.starts_with(b"%PDF-"));
    // Every entry in the table points at its object.
    let text = String::from_utf8_lossy(&pdf);
    let at: usize = text.trim_end().lines().rev().nth(1).unwrap().parse().unwrap();
    let table = String::from_utf8_lossy(&pdf[at..]).into_owned();
    for (i, line) in table.lines().skip(3).take_while(|l| l.ends_with(" n ")).enumerate() {
        let from: usize = line[..10].parse().unwrap();
        assert!(pdf[from..].starts_with(format!("{} 0 obj", i + 1).as_bytes()));
    }
    std::fs::remove_dir_all(dir).unwrap();
}

// ---- questions ----

#[test]
fn dragging_out_a_question_frames_the_ink_inside() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.wait(2.0);
    d.app.tool = Tool::Question;
    d.drag(Kind::Pen, [300.0, 200.0], [800.0, 400.0]);
    assert_eq!(d.app.note().unwrap().items()[0].question, Some(0));
    // A second frame may not cover the first.
    d.drag(Kind::Pen, [350.0, 250.0], [900.0, 450.0]);
    assert_eq!(d.app.note().unwrap().questions.len(), 1);
}

#[test]
fn framing_existing_ink_checks_it_after_the_pause_and_after_redo() {


    let mut d = Desk::new();
    d.app.reader_available();
    d.app.tap(Hit::Set(smartnotes::settings::Set::Find));
    d.app.pages_ready(smartnotes::demo::BUILT_IN, 1, "");
    d.path(Kind::Pen, &[[400.0, 280.0], [450.0, 270.0], [500.0, 290.0]]);
    d.path(Kind::Pen, &[[400.0, 330.0], [450.0, 320.0], [500.0, 340.0]]);
    d.wait(2.0);
    assert!(d.app.take_reader_batch().is_none());

    d.app.tool = Tool::Question;
    d.drag(Kind::Pen, [300.0, 200.0], [800.0, 410.0]);
    for restore in [false, true] {
        if restore {
            d.app.undo();
            d.wait(2.0);
            assert!(d.app.take_reader_batch().is_none());
            d.app.redo();
        }
        d.wait(2.0);
        let batch = d.app.take_reader_batch().expect("the new question is read");
        assert_eq!(batch.lines.len(), 2);
        assert!(batch.lines.iter().all(Option::is_some));
        assert!(d.app.finish_reader_batch(batch.id, vec![strong_read("2x=8"), strong_read("x=4")]));
        assert_eq!(d.app.note().unwrap().lines(0)[1].state, State::Right);
        d.wait(2.0);
        assert_eq!(d.app.wake(), None);
    }
}

#[test]
fn a_long_question_with_alternatives_is_checked_on_every_line() {
    use smartnotes::draw::rect;
    use smartnotes::model::{Item, Note, Point, Question};
    use smartnotes::reader::Read;
    use smartnotes::theme::INK;
    let mut n = Note::blank(902, "long", INK);
    n.questions.push(Question {
        frame: rect(20.0, 20.0, 700.0, 9000.0),
        alive: true,
        script: None,
        completed: false,
        formatted: false,
        premise: None,
        division: None,
        auto: false,
    });
    for k in 0..206 {
        let y = 40.0 + k as f32 * 40.0;
        let points = vec![Point { x: 40.0, y, r: 2.0 }, Point { x: 120.0, y: y - 4.0, r: 2.0 }, Point { x: 200.0, y: y + 3.0, r: 2.0 }];
        let mut item = Item::ink(points, Nib::Ball, INK);
        item.question = Some(0);
        n.items_mut().push(item);
    }
    let mut d = Desk::of(App::new(1200.0, 750.0, 2.0), |a| {
        a.notes.push(n.clone());
        a.reader_available();
        a.open(a.notes.len() - 1);
    });
    d.app.set_read_pause(0.1);
    d.wait(1.0);
    let batch = d.app.take_reader_batch().expect("a long question reaches the reader");
    assert_eq!(batch.lines.len(), 206, "every seen line is in the dispatched batch");
    assert_eq!(d.app.note().unwrap().lines(0).len(), 206);
    let mains = ["2+2=4", "4=2+2", "2*2=4", "4=2*2"];
    let alternatives = [
        "2+2=4".to_string(),
        "4=2+2".to_string(),
        "2+2=2*2".to_string(),
        "4=2*2".to_string(),
        "2*2=4".to_string(),
    ];
    let mut reads: Vec<Read> = (0..206)
        .map(|k| Read::sure_with_alternatives(mains[k % 4], alternatives.to_vec()))
        .collect();
    // Every line goes through the full derivation. The checker caches its
    // text-pair steps and each line's lane, so the 4,100 variants stay fast
    // without a cap. Line 100's fifth reading makes it a premise; without
    // comparing alternatives the line stays Proven and this test fails.
    let mut sentinel = alternatives.to_vec();
    sentinel.push("data = [1, 2]".to_string());
    reads[100] = Read::sure_with_alternatives(mains[0], sentinel);
    assert!(d.app.finish_reader_batch(batch.id, reads));
    let n = d.app.note().unwrap();
    let states = n.line_states().get(&0).expect("every line is claimed, not left unseen");
    assert_eq!(states.len(), 206, "every seen line gets a state");
    assert!(
        states.iter().all(|s| matches!(s, LineState::Proven | LineState::Premise)),
        "every line reached a real checked verdict: {states:?}"
    );
    assert_eq!(states[100], LineState::Premise, "the sentinel's alternative flips its verdict: {states:?}");
    assert!(
        !states.iter().any(|s| matches!(s, LineState::Unsupported(StepError::Unreadable | StepError::NoContext))),
        "no line is claimed but left unverdicted: {states:?}"
    );
}
#[test]
fn finding_questions_checks_the_ink_they_adopt() {


    let mut d = Desk::new();
    d.app.reader_available();
    d.app.tap(Hit::Set(smartnotes::settings::Set::Find));
    d.app.pages_ready(smartnotes::demo::BUILT_IN, 1, "");
    // Handwriting with no box around it is not read yet.
    for y in [260.0, 350.0, 440.0, 530.0, 620.0, 710.0, 800.0, 890.0, 980.0, 1070.0, 1160.0, 1250.0] {
        let (a, b) = (screen(&d, 300.0, y), screen(&d, 420.0, y + 8.0));
        d.path(Kind::Pen, &[a, b]);
    }
    d.wait(2.0);
    assert!(d.app.take_reader_batch().is_none(), "unboxed ink is not read");

    d.app.tap(Hit::FindQuestions);
    d.wait(2.0);
    let adopted: Vec<usize> = {
        let n = d.app.note().unwrap();
        n.alive().filter(|&q| !n.lines(q).is_empty()).collect()
    };
    assert!(!adopted.is_empty(), "the found boxes adopt some of the ink");

    // The adopted ink is read once the pause settles, question by question.
    let mut batches = 0;
    while let Some(batch) = d.app.take_reader_batch() {
        batches += 1;
        assert!(!batch.lines.is_empty() && batch.lines.iter().all(Option::is_some), "adopted lines reach the reader");
        let reads = vec![strong_read("x=4"); batch.lines.len()];
        assert!(d.app.finish_reader_batch(batch.id, reads));
    }
    assert!(batches >= 1, "adopted ink is checked, not primed as seen");
    let n = d.app.note().unwrap();
    for q in adopted {
        assert!(n.line_states().contains_key(&q), "the adopted question {q} was checked");
    }
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn empty_note_handwriting_is_checked_without_manual_boxing() {
    let mut d = Desk::new();
    d.app.reader_available();
    // Write 3 lines of math straight onto a blank note with no box tool.
    for y in [180.0, 260.0, 340.0] {
        let (a, b) = (screen(&d, 220.0, y), screen(&d, 380.0, y + 6.0));
        d.path(Kind::Pen, &[a, b]);
    }
    {
        let n = d.app.note().unwrap();
        assert_eq!(n.questions.len(), 1, "one invisible freeform region created");
        assert!(n.questions[0].auto, "region is auto/invisible, not a manual box");
    }
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("blank-note math reaches the reader");
    assert_eq!(batch.lines.len(), 3);
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")],
    ));
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states()[&0][0], LineState::Premise);
    assert_eq!(n.line_states()[&0][1], LineState::Proven);
    assert!(matches!(n.line_states()[&0][2], LineState::Wrong { .. }));
    assert_eq!(d.app.line_check(0, 1), Some(CheckState::Proven));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    // Wrong step auto-opens (or opens on tap) and names the witness.
    d.wait(0.1);
    if d.app.shown_live_tip().is_none() {
        tap_live_line(&mut d, 0, 2);
    }
    assert!(d.app.shown_live_tip().is_some_and(|t| t.contains("x = 5")));

    // A manual box is never blocked by the invisible auto region, and adopts ink inside it.
    d.app.tool = Tool::Question;
    let (p0, p1) = (screen(&d, 160.0, 130.0), screen(&d, 460.0, 390.0));
    d.drag(Kind::Pen, p0, p1);
    let n = d.app.note().unwrap();
    assert!(n.questions.iter().any(|q| q.alive && !q.auto), "manual box created over auto region");
    assert!(
        n.items().iter().any(|it| it.question.is_some_and(|q| !n.questions[q].auto)),
        "manual box adopts strokes inside it"
    );
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "app goes idle once settled");
}

/// A blank note with one line of maths on it, read as `x=4`.
fn blank_line_desk() -> Desk {
    let mut d = Desk::new();
    d.app.reader_available();
    d.drag(Kind::Pen, [220.0, 230.0], [380.0, 236.0]);
    d
}

/// Reads whatever is due, and says if the line has its mark.
fn blank_line_marked(d: &mut Desk) -> bool {
    d.wait(1.2);
    while let Some(batch) = d.app.take_reader_batch() {
        assert!(d.app.finish_reader_batch(batch.id, vec![strong_read("x=4"); batch.lines.len()]));
    }
    let n = d.app.note().unwrap();
    n.items()[0].question.is_some_and(|q| n.questions[q].alive && n.line_states().contains_key(&q))
}

#[test]
fn a_blank_page_is_checked_again_once_its_box_is_gone() {
    let boxes = |d: &Desk| {
        let n = d.app.note().unwrap();
        n.alive().map(|q| n.questions[q].auto).collect::<Vec<_>>()
    };
    let mut d = blank_line_desk();
    assert!(blank_line_marked(&mut d));
    // A box drawn elsewhere on the page by mistake.
    d.app.tool = Tool::Question;
    d.drag(Kind::Pen, [200.0, 400.0], [700.0, 550.0]);
    assert_eq!(boxes(&d), [false]);
    assert!(!blank_line_marked(&mut d), "boxes take over the page");
    d.app.undo();
    assert!(blank_line_marked(&mut d), "undone, the page checks itself again");
    assert_eq!(boxes(&d), [true]);
    d.app.redo();
    assert_eq!(boxes(&d), [false], "redone, the box takes over again");

    // The eraser on the box does the same, and so does its undo.
    d.app.tool = Tool::Eraser;
    let q = d.app.note().unwrap().alive().next().unwrap();
    d.app.tap(Hit::Question(q));
    assert!(blank_line_marked(&mut d));
    assert_eq!(boxes(&d), [true]);
    d.app.undo();
    assert_eq!(boxes(&d), [false]);
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn undoing_a_page_reads_a_line_whose_mark_came_after_it() {
    let mut d = blank_line_desk();
    // The page goes in before the line has been read.
    d.app.tap(Hit::AddPage);
    assert!(blank_line_marked(&mut d));
    d.app.undo();
    assert!(blank_line_marked(&mut d), "the line is read again");
    // With its mark in hand from before, nothing is read twice.
    d.app.tap(Hit::AddPage);
    d.wait(1.2);
    d.app.undo();
    d.wait(1.2);
    assert!(d.app.take_reader_batch().is_none());
    assert!(blank_line_marked(&mut d));
}

#[test]
fn a_page_added_before_a_line_is_read_does_not_leave_it_unread() {
    let mut d = Desk::new();
    d.app.reader_available();
    // An undone box holds the first number until a page change drops it, so
    // the line is read once under each number.
    d.app.tool = Tool::Question;
    d.drag(Kind::Pen, [200.0, 400.0], [700.0, 550.0]);
    d.app.undo();
    d.app.tool = Tool::Pen;
    d.drag(Kind::Pen, [220.0, 230.0], [380.0, 236.0]);
    assert!(blank_line_marked(&mut d));
    d.app.tap(Hit::AddPage);
    assert!(blank_line_marked(&mut d));
    d.app.undo();
    // More writing takes the mark off, and the page comes before the reader.
    d.app.tap(Hit::GoPage(0));
    d.wait(1.0);
    d.drag(Kind::Pen, [220.0, 330.0], [380.0, 336.0]);
    d.app.undo();
    d.app.tap(Hit::AddPage);
    assert!(blank_line_marked(&mut d));
}

#[test]
fn empty_note_ink_drawn_before_reader_is_ready_gets_checked() {
    let mut d = Desk::new();
    // Simulate cold start: reader provisioning hasn't finished yet when the user writes.
    d.app.can.reader_download = true;
    d.app.set_reader_installed(false);
    for y in [180.0, 260.0] {
        let (a, b) = (screen(&d, 220.0, y), screen(&d, 380.0, y + 6.0));
        d.path(Kind::Pen, &[a, b]);
    }
    assert!(
        d.app.note().unwrap().questions.is_empty(),
        "no auto region created while reader is not yet ready"
    );
    // Reader finishes provisioning on its background thread.
    d.app.set_reader_installed(true);
    {
        let n = d.app.note().unwrap();
        assert_eq!(n.questions.len(), 1, "existing blank-page ink is adopted once ready");
        assert!(n.questions[0].auto);
    }
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("ink drawn during startup race reaches the reader");
    assert_eq!(batch.lines.len(), 2);
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![strong_read("3x-5=10"), strong_read("3x=15")],
    ));
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states()[&0][0], LineState::Premise);
    assert_eq!(n.line_states()[&0][1], LineState::Proven);
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "app goes idle once settled");
}

#[test]
fn reopening_blank_note_with_unboxed_ink_checks_it() {
    let mut d = Desk::new();
    d.app.can.reader_download = true;
    d.app.set_reader_installed(false);
    for y in [180.0, 260.0] {
        let (a, b) = (screen(&d, 220.0, y), screen(&d, 380.0, y + 6.0));
        d.path(Kind::Pen, &[a, b]);
    }
    let idx = match d.app.screen {
        smartnotes::app::Screen::Note(i) => i,
        _ => panic!("expected open note"),
    };
    d.app.go_home();
    d.app.set_reader_installed(true);
    d.app.open(idx);
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("reopened blank note adopts and checks unboxed ink");
    assert_eq!(batch.lines.len(), 2);
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![strong_read("2x+4=10"), strong_read("x=3")],
    ));
    assert_eq!(d.app.line_check(0, 1), Some(CheckState::Proven));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "app goes idle once settled");
}

#[test]
fn empty_note_premise_and_unreadable_lines_show_tappable_grey_feedback() {
    let mut d = Desk::new();
    d.app.reader_available();
    let (a, b) = (screen(&d, 220.0, 180.0), screen(&d, 380.0, 186.0));
    d.path(Kind::Pen, &[a, b]);

    // Before the reader replies, the auto line shows a grey pending indicator and is tappable.
    d.wait(0.1);
    assert!(
        !d.app.scene.over.shapes.is_empty(),
        "blank-note line shows a pending indicator while waiting for the reader"
    );
    tap_live_line(&mut d, 0, 0);
    assert!(
        d.app.shown_live_tip().is_some_and(|t| t.contains("has not been checked yet")),
        "pending auto line explains its status on tap"
    );

    // A single premise line shows a grey dash and reports what was read.
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("single line reaches the reader");
    assert!(d.app.finish_reader_batch(batch.id, vec![strong_read("3x-5=10")]));
    d.wait(0.1);
    assert!(
        !d.app.scene.over.shapes.is_empty(),
        "premise line draws a subtle grey dash instead of disappearing"
    );
    tap_live_line(&mut d, 0, 0);
    assert!(
        d.app.shown_live_tip().is_some_and(|t| t.contains("Read as 3x-5=10")),
        "tapping a premise shows what was read: {:?}",
        d.app.shown_live_tip()
    );

    // A low-confidence / unreadable line shows a grey dash and explains why.
    let (c, e) = (screen(&d, 220.0, 260.0), screen(&d, 380.0, 266.0));
    d.path(Kind::Pen, &[c, e]);
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("second line reaches the reader");
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![smartnotes::reader::Read::unsure(), smartnotes::reader::Read::unsure()],
    ));
    d.wait(0.1);
    assert!(
        !d.app.scene.over.shapes.is_empty(),
        "unreadable auto line draws a grey dash instead of silent emptiness"
    );
    tap_live_line(&mut d, 0, 0);
    assert!(
        d.app.shown_live_tip().is_some_and(|t| t.contains("could not be read")),
        "tapping an unreadable auto line explains it: {:?}",
        d.app.shown_live_tip()
    );
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "app goes idle once settled");
}

#[test]
fn blank_note_side_by_side_arithmetic_checks_each_equation() {
    let mut d = Desk::new();
    d.app.reader_available();
    // Draw 6+2=6 on the left, 3+2=6 beside it (same row, ~1.6*H gap), and 4+4=8 below.
    let draw_eq = |d: &mut Desk, x: f32, y: f32| {
        for dx in [0.0, 22.0, 44.0, 66.0, 88.0] {
            let (a, b) = (screen(d, x + dx, y), screen(d, x + dx + 10.0, y + 40.0));
            d.path(Kind::Pen, &[a, b]);
        }
    };
    draw_eq(&mut d, 140.0, 200.0);
    draw_eq(&mut d, 320.0, 200.0);
    draw_eq(&mut d, 260.0, 320.0);

    let n = d.app.note().unwrap();
    assert_eq!(
        n.lines(0).len(),
        3,
        "side-by-side equations on a blank note stay separate lines"
    );
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("three arithmetic lines reach the reader");
    assert_eq!(batch.lines.len(), 3);
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![strong_read("6+2=6"), strong_read("3+2=6"), strong_read("4+4=8")],
    ));
    let n = d.app.note().unwrap();
    assert!(matches!(n.line_states()[&0][0], LineState::Wrong { .. }), "6+2=6 is false");
    assert!(matches!(n.line_states()[&0][1], LineState::Wrong { .. }), "3+2=6 is false");
    assert_eq!(n.line_states()[&0][2], LineState::Proven, "4+4=8 is true");
    assert_eq!(d.app.line_check(0, 0), Some(CheckState::Wrong));
    assert_eq!(d.app.line_check(0, 1), Some(CheckState::Wrong));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven));

    // After arithmetic checks, an algebra chain still starts cleanly with its own premise.
    let (states, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["6+2=6", "3+2=6", "4+4=8", "2x+6=14", "2x=8", "x=4"],
        &mut smartnotes::check::CheckCache::new(),
    );
    assert!(matches!(states.lines[0], LineState::Wrong { .. }));
    assert!(matches!(states.lines[1], LineState::Wrong { .. }));
    assert_eq!(states.lines[2], LineState::Proven);
    assert_eq!(states.lines[3], LineState::Premise);
    assert_eq!(states.lines[4], LineState::Proven);
    assert_eq!(states.lines[5], LineState::Proven);

    // Inside an algebra chain, 0=1 is still judged against the active premise.
    let (alg, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["x+1=x", "0=1"],
        &mut smartnotes::check::CheckCache::new(),
    );
    assert_eq!(alg.lines[0], LineState::Premise);
    assert_eq!(alg.lines[1], LineState::Proven);

    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "app goes idle once settled");
}

#[test]
fn blank_note_checks_polynomial_identities_and_contradictions() {
    let mut d = Desk::new();
    d.app.reader_available();
    for y in [140.0, 220.0, 300.0, 380.0] {
        let (a, b) = (screen(&d, 200.0, y), screen(&d, 460.0, y + 6.0));
        d.path(Kind::Pen, &[a, b]);
    }
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("four blank-note lines reach the reader");
    assert_eq!(batch.lines.len(), 4);
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![
            strong_read("4+4=8"),
            strong_read("2+2=4"),
            strong_read("3(x+2)=3x+3"),
            strong_read("3(x+2)=3x+3"),
        ],
    ));
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states()[&0][0], LineState::Proven);
    assert_eq!(n.line_states()[&0][1], LineState::Proven);
    assert!(matches!(n.line_states()[&0][2], LineState::Wrong { .. }), "{:?}", n.line_states()[&0]);
    assert!(matches!(n.line_states()[&0][3], LineState::Wrong { .. }), "{:?}", n.line_states()[&0]);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    assert_eq!(d.app.line_check(0, 3), Some(CheckState::Wrong));
    d.wait(0.1);
    tap_live_line(&mut d, 0, 2);
    assert!(
        d.app.shown_live_tip().is_some_and(|t| t.contains("x = 0")),
        "tap tip names the exact witness: {:?}",
        d.app.shown_live_tip()
    );

    let mut cache = smartnotes::check::CheckCache::new();
    // True polynomial identity is proven green; false one right below is red.
    let (id_mix, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["4+4=8", "3(x+2)=3x+6", "3(x+2)=3x+3"],
        &mut cache,
    );
    assert_eq!(id_mix.lines[0], LineState::Proven);
    assert_eq!(id_mix.lines[1], LineState::Proven);
    assert!(matches!(id_mix.lines[2], LineState::Wrong { .. }));

    // Two distinct false expansions stay independently red.
    let (two_wrong, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["3(x+2)=3x+3", "2(x+3)=2x+5"],
        &mut cache,
    );
    assert!(matches!(two_wrong.lines[0], LineState::Wrong { .. }));
    assert!(matches!(two_wrong.lines[1], LineState::Wrong { .. }));

    // Multi-line contradiction derivations keep their premise and prove each step.
    let (contra, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["3(x+2)=3x+3", "3x+6=3x+3", "6=3"],
        &mut cache,
    );
    assert_eq!(contra.lines[0], LineState::Premise);
    assert_eq!(contra.lines[1], LineState::Proven);
    assert_eq!(contra.lines[2], LineState::Proven);

    // Rational equations with x in the denominator stay untouched as Premise.
    let (rat, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["(x^2-1)/(x-1)=x+1"],
        &mut cache,
    );
    assert_eq!(rat.lines[0], LineState::Premise);

    // Non-x single unknown keeps its written name in the witness.
    let (t_bad, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["3(t+2)=3t+3"],
        &mut cache,
    );
    assert!(matches!(t_bad.lines[0], LineState::Wrong { .. }), "{:?}", t_bad.lines);

    // Single-variable `y` polynomial claims are checked standalone too.
    let (y_bad, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["3(y+2)=3y+3"],
        &mut cache,
    );
    assert!(matches!(y_bad.lines[0], LineState::Wrong { .. }), "{:?}", y_bad.lines);
    let (y_ok, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["3(y+2)=3y+6"],
        &mut cache,
    );
    assert_eq!(y_ok.lines[0], LineState::Proven);

    // Different single-variable equations on the same blank page both check,
    // including when one uses `y` with the same constant mismatch.
    let (two_vars, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["3(x+2)=3x+3", "3(a+2)=3a+3"],
        &mut cache,
    );
    assert!(matches!(two_vars.lines[0], LineState::Wrong { .. }), "{:?}", two_vars.lines);
    assert!(matches!(two_vars.lines[1], LineState::Wrong { .. }), "{:?}", two_vars.lines);
    let (xy_vars, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["3(x+2)=3x+3", "3(y+2)=3y+3"],
        &mut cache,
    );
    assert!(matches!(xy_vars.lines[0], LineState::Wrong { .. }), "{:?}", xy_vars.lines);
    assert!(matches!(xy_vars.lines[1], LineState::Wrong { .. }), "{:?}", xy_vars.lines);

    // Standalone arithmetic and polynomial identities/contradictions after an
    // active algebra chain must not turn false-red or grey.
    let (mixed_after, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["2x+6=14", "2x=8", "x=4", "2+2=4", "2+2=5", "3(x+2)=3x+6", "3(x+2)=3x+3"],
        &mut cache,
    );
    assert_eq!(mixed_after.lines[0], LineState::Premise);
    assert_eq!(mixed_after.lines[1], LineState::Proven);
    assert_eq!(mixed_after.lines[2], LineState::Proven);
    assert_eq!(mixed_after.lines[3], LineState::Proven, "2+2=4 after x=4");
    assert!(matches!(mixed_after.lines[4], LineState::Wrong { .. }), "2+2=5 after x=4");
    assert_eq!(mixed_after.lines[5], LineState::Proven, "3(x+2)=3x+6 after x=4 must not be false red");
    assert!(matches!(mixed_after.lines[6], LineState::Wrong { .. }), "3(x+2)=3x+3 after x=4");

    // Interleaved standalone claims inside an algebra chain leave the chain intact.
    let (interleaved, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["2x+6=14", "3(x+2)=3x+3", "2x=8", "4+4=8", "x=4"],
        &mut cache,
    );
    assert_eq!(interleaved.lines[0], LineState::Premise);
    assert!(matches!(interleaved.lines[1], LineState::Wrong { .. }));
    assert_eq!(interleaved.lines[2], LineState::Proven);
    assert_eq!(interleaved.lines[3], LineState::Proven);
    assert_eq!(interleaved.lines[4], LineState::Proven);

    // An unparsed line does not stop later standalone claims on a blank page.
    let (after_parse_err, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["not_math", "2+2=4", "3(x+2)=3x+3"],
        &mut cache,
    );
    assert!(matches!(after_parse_err.lines[0], LineState::Unsupported(_)));
    assert_eq!(after_parse_err.lines[1], LineState::Proven);
    assert!(matches!(after_parse_err.lines[2], LineState::Wrong { .. }));

    // Reserved constants (`e`, `i`) and multi-variable equations are not treated as polynomials.
    let (e_eq, _) = smartnotes::check::check_freeform_with_cache_and_deps(&["2e=2e+1"], &mut cache);
    assert!(!matches!(e_eq.lines[0], LineState::Proven));
    let (two_var_line, _) = smartnotes::check::check_freeform_with_cache_and_deps(&["y=2x+1"], &mut cache);
    assert_eq!(two_var_line.lines[0], LineState::Premise);

    // A contradiction followed by an unrelated solvable chain does not poison it.
    let (after, _) = smartnotes::check::check_freeform_with_cache_and_deps(
        &["3(x+2)=3x+3", "2x+6=14", "2x=8", "x=4"],
        &mut cache,
    );
    assert!(matches!(after.lines[0], LineState::Wrong { .. }));
    assert_eq!(after.lines[1], LineState::Premise);
    assert_eq!(after.lines[2], LineState::Proven);
    assert_eq!(after.lines[3], LineState::Proven);

    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "app goes idle once settled");
}

#[test]
fn blank_note_separates_gapped_and_column_algebra_chains() {
    let draw_line = |d: &mut Desk, x: f32, y: f32, w: f32| {
        let (a, b) = (screen(d, x, y), screen(d, x + w, y + 44.0));
        d.path(Kind::Pen, &[a, b]);
    };

    // 1. Two chains stacked vertically with a clear blank gap (> 2 * height).
    let mut d = Desk::new();
    d.app.reader_available();
    draw_line(&mut d, 180.0, 60.0, 220.0);  // 2x+6=14
    draw_line(&mut d, 180.0, 140.0, 160.0); // 2x=8 (gap = 36)
    draw_line(&mut d, 180.0, 220.0, 120.0); // x=4  (gap = 36)
    draw_line(&mut d, 180.0, 400.0, 220.0); // 3x-1=8 (gap = 136 > 88)
    draw_line(&mut d, 180.0, 480.0, 120.0); // x=3  (gap = 36)

    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("five gapped lines reach the reader");
    assert_eq!(batch.freeform_blocks.as_deref(), Some(&[0, 0, 0, 1, 1][..]));
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![
            strong_read("2x+6=14"),
            strong_read("2x=8"),
            strong_read("x=4"),
            strong_read("3x-1=8"),
            strong_read("x=3"),
        ],
    ));
    let states = d.app.note().unwrap().line_states()[&0].clone();
    assert_eq!(states[0], LineState::Premise);
    assert_eq!(states[1], LineState::Proven);
    assert_eq!(states[2], LineState::Proven);
    assert_eq!(states[3], LineState::Premise, "gapped second chain starts fresh: {states:?}");
    assert_eq!(states[4], LineState::Proven, "gapped second chain solves independently: {states:?}");

    // 2. Two chains side by side in separate columns; an error carried in
    //    column 2 must point to column 2's own line index, not column 1's.
    let mut d = Desk::new();
    d.app.reader_available();
    draw_line(&mut d, 140.0, 140.0, 200.0); // idx 0: left  2x+6=14
    draw_line(&mut d, 520.0, 140.0, 200.0); // idx 1: right 3x-1=8
    draw_line(&mut d, 140.0, 220.0, 160.0); // idx 2: left  2x=8
    draw_line(&mut d, 520.0, 220.0, 160.0); // idx 3: right 3x=10 (wrong!)
    draw_line(&mut d, 140.0, 300.0, 120.0); // idx 4: left  x=4
    draw_line(&mut d, 520.0, 300.0, 120.0); // idx 5: right x=10/3 (carried from idx 3)

    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("six column lines reach the reader");
    assert_eq!(batch.freeform_blocks.as_deref(), Some(&[0, 1, 0, 1, 0, 1][..]));
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![
            strong_read("2x+6=14"),
            strong_read("3x-1=8"),
            strong_read("2x=8"),
            strong_read("3x=10"),
            strong_read("x=4"),
            strong_read("x=10/3"),
        ],
    ));
    let states = d.app.note().unwrap().line_states()[&0].clone();
    assert_eq!(states[0], LineState::Premise);
    assert_eq!(states[1], LineState::Premise);
    assert_eq!(states[2], LineState::Proven);
    assert!(matches!(states[3], LineState::Wrong { .. }), "right column mistake: {states:?}");
    assert_eq!(states[4], LineState::Proven);
    assert!(
        matches!(states[5], LineState::Carried { root: 3, .. }),
        "carried root must remap to original right-column index 3: {states:?}"
    );

    // 3. A real mistake immediately below (no blank gap) stays in one block.
    let mut d = Desk::new();
    d.app.reader_available();
    draw_line(&mut d, 180.0, 140.0, 220.0); // 2x+6=14
    draw_line(&mut d, 180.0, 220.0, 160.0); // 2x=8
    draw_line(&mut d, 180.0, 300.0, 120.0); // x=4
    draw_line(&mut d, 180.0, 380.0, 120.0); // x=3 (wrong, gap = 36)

    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("four tight lines reach the reader");
    assert_eq!(batch.freeform_blocks.as_deref(), Some(&[0, 0, 0, 0][..]));
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![
            strong_read("2x+6=14"),
            strong_read("2x=8"),
            strong_read("x=4"),
            strong_read("x=3"),
        ],
    ));
    let states = d.app.note().unwrap().line_states()[&0].clone();
    assert_eq!(states[0], LineState::Premise);
    assert_eq!(states[1], LineState::Proven);
    assert_eq!(states[2], LineState::Proven);
    assert!(matches!(states[3], LineState::Wrong { .. }), "tight error stays red: {states:?}");

    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "app goes idle once settled");
}

/// A blank page with a line of ink at each place, top to bottom, read as
/// given, and the live answers it got. "?" is a narrow line nobody can read.
fn read_blank_page(lines: &[(f32, f32, &str)]) -> (Desk, Vec<Option<String>>) {
    let mut d = Desk::new();
    d.app.reader_available();
    for &(x, y, says) in lines {
        let wide = if says == "?" { 40.0 } else { 90.0 };
        let (a, b) = (screen(&d, x, y), screen(&d, x + wide, y + 44.0));
        d.path(Kind::Pen, &[a, b]);
    }
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("the page reaches the reader");
    assert_eq!(batch.lines.len(), lines.len(), "the gaps are past what joins a row");
    let read = |says: &str| if says == "?" { smartnotes::reader::Read::unsure() } else { strong_read(says) };
    let reads: Vec<_> = lines.iter().map(|line| read(line.2)).collect();
    let (format, mut cache) = (smartnotes::reader::TextFormat::Exact, smartnotes::check::CheckCache::new());
    let outcome = smartnotes::reader::outcome_from_batch_cached(&batch, &reads, format, &mut cache);
    let answers = outcome.answers.clone();
    assert!(d.app.apply_checked_batch(batch.id, outcome));
    (d, answers)
}

/// One row of a blank page, cut into these pieces by wide gaps.
fn read_row(pieces: &[&str]) -> (Desk, Vec<Option<String>>) {
    let mut x = 180.0;
    let mut row = Vec::new();
    for &says in pieces {
        row.push((x, 140.0, says));
        x += if says == "?" { 100.0 } else { 150.0 };
    }
    read_blank_page(&row)
}

/// A row with a wide gap reaches the reader as two pieces. Neither is a line
/// of its own, so neither is marked or answered; whole equations side by side
/// at the same distance still are.
#[test]
fn a_blank_page_row_cut_at_a_wide_gap_is_not_judged_in_pieces() {
    for row in [
        &["5+", "1=6"][..],
        &["5", "+1=6"],
        &["10", "-1=9"],
        &["6*", "2=12"],
        &["3=6", "-3"],
        &["10-", "1="],
        &["5+", "1=1"],
        &["x=5", "-3=2"],
        &["6+2=8", "-1=1"],
        &["10", "?", "1=9"],
        &["9=10", "?", "1"],
        &["5+1", "=6"],
    ] {
        let (d, answers) = read_row(row);
        assert!(first_states(&d).iter().all(|s| matches!(s, LineState::Unsupported(_))), "{row:?}: {:?}", first_states(&d));
        assert!(answers.iter().all(Option::is_none), "{row:?}: {answers:?}");
    }
    let states = first_states(&read_row(&["6+2=8", "3+2=6"]).0);
    assert!(matches!(states[..], [LineState::Proven, LineState::Wrong { .. }]), "{states:?}");
    let states = first_states(&read_row(&["6+2=8", "x=3"]).0);
    assert_eq!(states[0], LineState::Proven, "{states:?}");
    assert_ne!(states[1], LineState::Unsupported(StepError::TornRow));
    assert!(matches!(first_states(&read_row(&["2)", "-1=1"]).0)[1], LineState::Wrong { .. }), "a question number is no part of it");
    assert_eq!(read_row(&["5+1=", "3+4="]).1, [Some("6".to_string()), Some("7".to_string())]);
    // A second column goes on from its own line above.
    let column = |last| first_states(&read_blank_page(&[(330.0, 60.0, "12+4"), (180.0, 140.0, "x+1=30"), (330.0, 140.0, last)]).0);
    assert_eq!(column("=16")[2], LineState::Proven);
    assert!(matches!(column("=17")[2], LineState::Wrong { .. }));
}

/// The writer may type the whole row over one of its pieces: that line is
/// judged as typed, and the pieces it already says are not.
#[test]
fn a_whole_row_typed_over_one_piece_is_judged_once() {
    for (row, at, says) in [
        (&["5+", "1=6"][..], 0, "5 + 1 = 6"),
        (&["5+", "1=6"], 1, "5 + 1 = 6"),
        (&["5", "+1", "=6"], 0, "5+1=6"),
        (&["5", "+1", "=6"], 1, "5+1=6"),
        (&["5", "+1", "=6"], 2, "5+1=6"),
        (&["10", "?", "1=9"], 0, "10-1=9"),
        (&["10", "?", "1=9"], 1, "10-1=9"),
        (&["10", "?", "1=9"], 2, "10-1=9"),
    ] {
        let mut d = read_row(row).0;
        fix_reading(&mut d, at, row[at].trim_matches('?'), says);
        let states = first_states(&d);
        for (l, state) in states.iter().enumerate() {
            let expected = if l == at { *state == LineState::Proven } else { matches!(state, LineState::Unsupported(_)) };
            assert!(expected, "{says} typed over {l} of {row:?}: {states:?}");
        }
    }
    // A wrong row typed whole is wrong, and a piece typed as it stands is
    // still a piece.
    let mut d = read_row(&["5+", "1=7"]).0;
    fix_reading(&mut d, 1, "1=7", "5+1=7");
    assert!(matches!(first_states(&d)[..], [LineState::Unsupported(_), LineState::Wrong { .. }]), "{:?}", first_states(&d));
    let mut d = read_row(&["5+", "7=6"]).0;
    fix_reading(&mut d, 1, "7=6", "1=6");
    assert_eq!(first_states(&d)[1], LineState::Unsupported(StepError::TornRow));
}

#[test]
fn freeform_wrong_step_renders_seamlessly_without_opaque_card() {
    let mut d = Desk::new();
    d.app.reader_available();
    let (a, b) = (screen(&d, 200.0, 200.0), screen(&d, 460.0, 244.0));
    d.path(Kind::Pen, &[a, b]);
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("one line reaches the reader");
    assert!(d.app.finish_reader_batch(batch.id, vec![strong_read("3(x+2)=3x+3")]));
    d.wait(0.3);
    if d.app.shown_live_tip().is_none() {
        tap_live_line(&mut d, 0, 0);
        d.wait(0.3);
    }
    assert!(
        d.app.shown_live_tip().is_some_and(|t| t.contains("x = 0")),
        "freeform wrong step opens local tip: {:?}",
        d.app.shown_live_tip()
    );
    assert!(
        d.app.place(Hit::ExplainOnline).is_none(),
        "wrong math steps never show an unsolicited Explain online button"
    );
    // Seamless dot-grid paper: no opaque full-card rectangle in scene.over below the line.
    let has_opaque_card = d.app.scene.over.shapes.iter().any(|s| {
        s.kind == 0 && s.fill[3] == 255 && s.a[2] > 180.0 && s.a[3] > 30.0
    });
    assert!(
        !has_opaque_card,
        "freeform wrong tip integrates seamlessly on paper without an opaque card box"
    );
}

#[test]
fn blank_note_unreadable_line_does_not_block_later_equations() {
    let mut d = Desk::new();
    d.app.reader_available();
    for y in [140.0, 220.0, 300.0, 380.0, 460.0] {
        let (a, b) = (screen(&d, 200.0, y), screen(&d, 460.0, y + 6.0));
        d.path(Kind::Pen, &[a, b]);
    }
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("five blank-note lines reach the reader");
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![
            strong_read("2x+6=14"),
            smartnotes::reader::Read::unsure(),
            strong_read("2+2=4"),
            strong_read("3(x+2)=3x+3"),
            strong_read("x=5"),
        ],
    ));
    let states = d.app.note().unwrap().line_states()[&0].clone();
    assert_eq!(states[0], LineState::Premise);
    assert!(matches!(states[1], LineState::Unsupported(_)), "{states:?}");
    // After the unreadable gap, standalone claims are still checked, and
    // `x=5` starts fresh as a Premise instead of comparing across the gap.
    assert_eq!(states[2], LineState::Proven, "{states:?}");
    assert!(matches!(states[3], LineState::Wrong { .. }), "{states:?}");
    assert_eq!(states[4], LineState::Premise, "must not compare across gap: {states:?}");

    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "app goes idle once settled");
}

#[test]
fn blank_note_slanted_plus_and_equals_stay_one_line() {
    let mut d = Desk::new();
    d.app.reader_available();
    // Replicate tilted `4 + 4 = 8` where the `+` and `=` crossbars are slanted
    // (w/h < 3.0) and separated slightly from the left `4`.
    let stroke = |d: &mut Desk, pts: &[(f32, f32)]| {
        let s: Vec<[f32; 2]> = pts.iter().map(|&(x, y)| screen(d, x, y)).collect();
        d.path(Kind::Pen, &s);
    };
    // Left `4` (open top, 100dp tall, tilted slightly up-right)
    stroke(&mut d, &[(180.0, 200.0), (186.0, 250.0), (222.0, 240.0)]);
    stroke(&mut d, &[(220.0, 195.0), (236.0, 295.0)]);
    // Slanted `+` separated by ~28dp (~0.28 H) with crossbar w/h ≈ 2.0
    stroke(&mut d, &[(264.0, 232.0), (308.0, 212.0)]);
    stroke(&mut d, &[(284.0, 185.0), (298.0, 265.0)]);
    // Right `4`
    stroke(&mut d, &[(330.0, 180.0), (336.0, 228.0), (372.0, 218.0)]);
    stroke(&mut d, &[(368.0, 174.0), (384.0, 274.0)]);
    // Slanted `=` bars
    stroke(&mut d, &[(412.0, 200.0), (452.0, 182.0)]);
    stroke(&mut d, &[(416.0, 222.0), (456.0, 204.0)]);
    // `8`
    stroke(&mut d, &[(484.0, 152.0), (520.0, 160.0), (488.0, 238.0), (524.0, 228.0), (484.0, 152.0)]);

    let n = d.app.note().unwrap();
    assert_eq!(
        n.lines(0).len(),
        1,
        "slanted 4+4=8 with tilted + and = stays one line instead of splitting `4` off"
    );
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("one line reaches the reader");
    assert_eq!(batch.lines.len(), 1);
    assert!(d.app.finish_reader_batch(batch.id, vec![strong_read("4+4=8")]));
    assert_eq!(d.app.line_check(0, 0), Some(CheckState::Proven));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "app goes idle once settled");
}

#[test]
fn blank_note_calc_one_claims_are_checked() {
    let mut d = Desk::new();
    d.app.reader_available();
    // One line each: a limit, a right derivative, a wrong derivative, a
    // definite integral and an indefinite one, written straight onto a
    // blank page with no box tool.
    for y in [140.0, 220.0, 300.0, 380.0, 460.0] {
        let (a, b) = (screen(&d, 220.0, y), screen(&d, 500.0, y + 6.0));
        d.path(Kind::Pen, &[a, b]);
    }
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("blank-note calculus reaches the reader");
    assert_eq!(batch.lines.len(), 5, "one line per written claim");
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![
            strong_read("lim_{x->1} (x^2-1)/(x-1) = 2"),
            strong_read("d/dx (x^2) = 2x"),
            strong_read("d/dx (x^2) = 3x"),
            strong_read("int_0^1 x dx = 1/2"),
            strong_read("int x^2 dx = x^3/3"),
        ],
    ));
    let states = d.app.note().unwrap().line_states()[&0].clone();
    assert!(matches!(states[0], LineState::Limit { .. }), "limit: {:?}", states[0]);
    assert!(matches!(states[1], LineState::Derivative { .. }), "right derivative: {:?}", states[1]);
    assert!(matches!(states[2], LineState::Wrong { .. }), "wrong derivative: {:?}", states[2]);
    assert!(matches!(states[3], LineState::Definite), "definite integral: {:?}", states[3]);
    assert!(matches!(states[4], LineState::Integral { .. }), "indefinite integral: {:?}", states[4]);
    assert_eq!(d.app.line_check(0, 0), Some(CheckState::Proven));
    assert_eq!(d.app.line_check(0, 1), Some(CheckState::Proven));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    assert_eq!(d.app.line_check(0, 3), Some(CheckState::Proven));
    assert_eq!(d.app.line_check(0, 4), Some(CheckState::Proven));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "app goes idle once settled");
}

#[test]
fn empty_note_unparsed_line_with_text_shows_grey_dash_and_transcript() {
    let mut d = Desk::new();
    d.app.reader_available();
    let (a, b) = (screen(&d, 220.0, 180.0), screen(&d, 380.0, 186.0));
    d.path(Kind::Pen, &[a, b]);
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("line reaches reader");
    assert!(d.app.finish_reader_batch(batch.id, vec![strong_read("6+2=6 3+2=6")]));
    d.wait(0.1);
    assert!(
        !d.app.scene.over.shapes.is_empty(),
        "an unparsed line with non-empty text still shows a grey dash"
    );
    tap_live_line(&mut d, 0, 0);
    assert!(
        d.app.shown_live_tip().is_some_and(|t| t.contains("Read as 6+2=6 3+2=6")),
        "tapping an unparsed line shows what was read: {:?}",
        d.app.shown_live_tip()
    );
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "app goes idle once settled");
}

#[test]
fn boxing_around_a_checked_question_keeps_its_marks_on_its_ink() {


    let mut d = Desk::new();
    d.app.reader_available();
    d.app.tap(Hit::Set(smartnotes::settings::Set::Find));
    d.app.pages_ready(smartnotes::demo::BUILT_IN, 1, "");
    d.app.tool = Tool::Question;
    let (a, b) = (screen(&d, 300.0, 1000.0), screen(&d, 800.0, 1250.0));
    d.drag(Kind::Pen, a, b);
    d.app.tool = Tool::Pen;
    let (s1, s2) = (screen(&d, 400.0, 1060.0), screen(&d, 520.0, 1072.0));
    d.path(Kind::Pen, &[s1, s2]);
    let (s3, s4) = (screen(&d, 400.0, 1130.0), screen(&d, 520.0, 1142.0));
    d.path(Kind::Pen, &[s3, s4]);
    d.wait(2.0);
    let batch = d.app.take_reader_batch().expect("the boxed question is read");
    assert!(d.app.finish_reader_batch(batch.id, vec![strong_read("2x=8"), strong_read("x=4")]));
    let stroke_item = {
        let n = d.app.note().unwrap();
        assert_eq!(n.lines(0)[1].state, State::Right);
        n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the drawn stroke")
    };

    // Boxing the printed questions reorders the boxes; the checked
    // question keeps its marks, now under its new number.
    d.app.tap(Hit::FindQuestions);
    d.wait(2.0);
    let n = d.app.note().unwrap();
    let moved = n.items()[stroke_item].question.expect("the stroke stays boxed");
    assert_eq!(n.lines(moved)[1].state, State::Right, "marks follow the ink");
    assert!(n.line_states().contains_key(&moved), "verdicts survive the reorder");
    assert!(d.app.take_reader_batch().is_none(), "unchanged ink is not reread");
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_batch_out_over_a_boxing_reorder_still_lands_on_its_ink() {


    let mut d = Desk::new();
    d.app.reader_available();
    d.app.tap(Hit::Set(smartnotes::settings::Set::Find));
    d.app.pages_ready(smartnotes::demo::BUILT_IN, 1, "");
    d.app.tool = Tool::Question;
    let (a, b) = (screen(&d, 300.0, 1000.0), screen(&d, 800.0, 1250.0));
    d.drag(Kind::Pen, a, b);
    d.app.tool = Tool::Pen;
    let (s1, s2) = (screen(&d, 400.0, 1060.0), screen(&d, 520.0, 1072.0));
    d.path(Kind::Pen, &[s1, s2]);
    let (s3, s4) = (screen(&d, 400.0, 1130.0), screen(&d, 520.0, 1142.0));
    d.path(Kind::Pen, &[s3, s4]);
    d.wait(2.0);
    let batch = d.app.take_reader_batch().expect("the boxed question is read");
    let stroke_item = {
        let n = d.app.note().unwrap();
        n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the drawn stroke")
    };

    // Boxing the printed questions renumbers the manual box while its
    // batch is still out. The reply belongs to the ink, not the number
    // the box had when the batch left.
    d.app.tap(Hit::FindQuestions);
    assert!(d.app.finish_reader_batch(batch.id, vec![strong_read("2x=8"), strong_read("x=4")]), "the reply lands on its ink");
    let n = d.app.note().unwrap();
    let moved = n.items()[stroke_item].question.expect("the stroke stays boxed");
    assert_eq!(n.lines(moved)[1].state, State::Right);
    d.wait(3.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn frames_grow_and_push_the_next_one_down() {
    let mut d = Desk::new();
    d.app.tool = Tool::Question;
    d.drag(Kind::Pen, [200.0, 130.0], [900.0, 260.0]);
    d.drag(Kind::Pen, [200.0, 320.0], [900.0, 460.0]);
    d.app.tool = Tool::Pen;
    d.drag(Kind::Pen, [300.0, 240.0], [400.0, 256.0]);
    let q = &d.app.note().unwrap().questions;
    assert!(q[0].frame.bottom() > 190.0 && !q[0].frame.overlaps(&q[1].frame), "{q:?}");
}

#[test]
fn your_own_ink_is_never_marked() {
    let mut d = Desk::demo();
    // A stroke of yours on a line the demo calls right makes it unread.
    let n = d.app.note().unwrap();
    assert_eq!(n.state(0), State::Right);
    let l = n.lines(0)[1];
    let c = d.app.scene.camera;
    let (x, y) = (c.x + c.zoom * (l.left + l.right) / 2.0, c.y + c.zoom * (l.top + l.bottom) / 2.0);
    d.drag(Kind::Pen, [x, y], [x + 40.0, y]);
    let n = d.app.note().unwrap();
    assert_eq!(n.lines(0)[1].state, State::Unread);
    assert!(!n.solved(0));
}

#[test]
fn tapping_a_wrong_line_opens_its_hint_and_ignore_clears_it() {
    let mut d = Desk::demo();
    assert_eq!(d.app.note().unwrap().state(1), State::Wrong);
    let l = d.app.note().unwrap().lines(1)[1];
    let c = d.app.scene.camera;
    d.tap(c.x + c.zoom * 520.0, c.y + c.zoom * (l.top + l.bottom) / 2.0);
    // Writing under the open hint lands where it will be once the hint closes.
    d.drag(Kind::Pen, [720.0, 480.0], [760.0, 480.0]);
    let y = d.page(720.0, 480.0)[1];
    let s = d.app.note().unwrap().items().last().unwrap();
    assert!((s.bounds.y - (y - HINT)).abs() < 1.0, "{:?}", s.bounds);
    d.app.undo();
    d.app.tap(Hit::Ignore);
    assert_ne!(d.app.note().unwrap().state(1), State::Wrong);
}

#[test]
fn a_typed_wrong_line_opens_a_proven_hint_and_a_correction_closes_it() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("2x+6=14\n2x=8\nx=5");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    let (k, x, y) = {
        let n = d.app.note().unwrap();
        let k = (0..n.items().len()).find(|&i| n.items()[i].alive && matches!(n.items()[i].body, Body::Words { .. })).unwrap();
        let Body::Words { text, size, look, ticks, .. } = &n.items()[k].body else { unreachable!() };
        let runs = smartnotes::words::runs(&d.app.scene.text, text, *size, look, *ticks, n.items()[k].bounds.w, false);
        let r = runs.iter().find(|r| r.para == 2).unwrap();
        let line = runs.iter().position(|r| r.para == 2).unwrap();
        let b = n.items()[k].bounds;
        (k, b.x + r.x + r.w + size * 0.55, b.y + line as f32 * size * smartnotes::words::LEAD + size * 0.55)
    };
    let c = d.app.scene.camera;
    d.tap(c.x + c.zoom * x, c.y + c.zoom * y);
    assert_eq!(d.app.shown_hint(), Some("Check this number."));
    assert!(matches!(d.app.paragraph_state(k, 2), Some(LineState::Wrong { .. })));
    // The answer preference reveals the proven correction, nothing more.
    d.app.shelf.prefs.answers = true;
    assert_eq!(d.app.shown_hint(), Some("x=4"));
    d.app.shelf.prefs.answers = false;
    // Fixing the line closes the card and clears its mark.
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.app.key('\u{8}');
    d.app.key('4');
    d.wait(0.5);
    assert_eq!(d.app.shown_hint(), None);
    assert_eq!(d.app.paragraph_state(k, 2), Some(LineState::Proven));
}

#[test]
fn a_typed_domain_only_identity_is_yellow_with_its_tip() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("tan(x)cos(x) = sin(x)");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    let k = {
        let n = d.app.note().unwrap();
        (0..n.items().len()).find(|&i| n.items()[i].alive && matches!(n.items()[i].body, Body::Words { .. })).unwrap()
    };
    // Visible state: the line is yellow, and a settled app draws nothing.
    assert!(matches!(d.app.paragraph_state(k, 0), Some(LineState::TrigDomainOnly { .. })));
    assert_eq!(d.app.wake(), None);
    // The tip names the exact point and the undefined side.
    d.app.tap(Hit::Word(k, 0));
    assert_eq!(
        d.app.shown_hint(),
        Some("True wherever both sides are defined; the left side is undefined at x = π/2.")
    );
}

#[test]
fn a_typed_hint_can_be_ignored_back_to_grey() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("2x+6=14\n2x=8\nx=5");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.app.tap(Hit::Word(0, 2));
    assert_eq!(d.app.shown_hint(), Some("Check this number."));
    d.app.tap(Hit::Ignore);
    assert_eq!(d.app.shown_hint(), None);
    // Greyed, and it stays that way until the writer asks again elsewhere.
    assert_eq!(d.app.paragraph_state(0, 2), None);
    d.app.tap(Hit::Word(0, 2));
    assert_eq!(d.app.shown_hint(), None);
    // The work is still there, unchanged.
    let n = d.app.note().unwrap();
    let Body::Words { text, .. } = &n.items()[0].body else { panic!("the typed box is gone") };
    assert_eq!(text, "2x+6=14\n2x=8\nx=5");
}

#[test]
fn an_ignored_typed_hint_stays_grey_after_a_restart() {
    let dir = folder("typed-ignore");
    let start = || App::load(1200.0, 750.0, 2.0, &dir);
    let mut d = Desk::of(start(), |a| a.new_note());
    let id = d.app.note().unwrap().id;
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("2x+6=14\n2x=8\nx=5");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    d.app.tap(Hit::Word(0, 2));
    assert_eq!(d.app.shown_hint(), Some("Check this number."));
    d.app.tap(Hit::Ignore);
    // Leaving the note and coming back does not bring the red mark back.
    d.app.go_home();
    let back = d.app.notes.iter().position(|n| n.id == id).unwrap();
    d.app.open(back);
    assert_eq!(d.app.paragraph_state(0, 2), None);
    d.wait(2.0);
    drop(d);
    // The writer's choice is saved with the note, not just held in memory.
    let mut app = start();
    let i = app.notes.iter().position(|n| n.id == id).unwrap();
    app.open(i);
    assert_eq!(app.paragraph_state(0, 2), None);
    app.tap(Hit::Word(0, 2));
    assert_eq!(app.shown_hint(), None);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn an_ignore_never_mutes_a_different_line_after_an_edit() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("2x+6=14\n2x=8\nx=5");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.app.tap(Hit::Word(0, 2));
    d.app.tap(Hit::Ignore);
    assert_eq!(d.app.paragraph_state(0, 2), None);
    // Editing the paragraph changes what the ignore was about, so it stops
    // applying instead of silently muting whichever line now sits there.
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.app.key(' ');
    d.app.key('1');
    d.wait(0.5);
    assert!(d.app.paragraph_state(0, 2).is_some());
}

#[test]
fn only_an_integral_is_called_one() {
    for (page, para, want) in [
        ("r = 4cos(theta)\nr = 4sin(theta)", 1, "Not this polar claim: "),
        ("A = pi r^2\ndA/dt = 2pi r", 1, "Not right: "),
        ("[[1,2],[3,4]] + [[1,1],[1,1]] = [[2,3],[4,6]]", 0, "Not this matrix claim: "),
        ("int_0^1 x^2 dx = 1/2", 0, "Not the integral: "),
    ] {
        let mut d = Desk::new();
        d.app.tool = Tool::Words;
        d.tap(300.0, 240.0);
        d.write(page);
        d.app.tap(Hit::Tool(Tool::Pen));
        d.wait(1.0);
        d.app.tap(Hit::Word(0, para));
        assert!(d.app.shown_hint().is_some_and(|tip| tip.starts_with(want)), "{page}: {:?}", d.app.shown_hint());
    }
}

#[test]
fn typed_wrong_calculus_claims_open_exact_evidence_without_a_prior_line() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("lim_{x->1} (x+1) = 3\nd/dx (x^2) = 3x\nint_0^1 x^2 dx = 1/2");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    let expected = [
        "Not the limit: the limit is 2, not 3. It is defined at x = 1, so it is continuous there.",
        "Not the derivative: at x = 1, the derivative is 2, not 3.",
        "Not the integral: the integral is 1/3, not 1/2.",
    ];
    for (para, want) in expected.iter().enumerate() {
        assert!(
            matches!(d.app.paragraph_state(0, para), Some(LineState::Wrong { .. })),
            "paragraph {para} is proven wrong on its own"
        );
        d.app.tap(Hit::Word(0, para));
        assert_eq!(d.app.shown_hint(), Some(*want), "paragraph {para} shows its exact evidence");
        assert_eq!(d.app.shown_live_tip(), None, "a typed card never becomes a handwritten tip");
    }
}

#[test]
fn long_typed_evidence_keeps_ignore_reachable_near_the_page_edge() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(620.0, 240.0);
    d.write("lim_{x->1} (x+1) = 3");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    d.press(Hit::Word(0, 0));
    let [x, y] = d.find(Hit::Ignore);
    assert!((0.0..1200.0).contains(&x) && (0.0..750.0).contains(&y), "Ignore at ({x}, {y})");
    d.tap(x, y);
    assert_eq!(d.app.shown_hint(), None);
    assert_eq!(d.app.paragraph_state(0, 0), None);
}

#[test]
fn evidence_for_the_first_typed_claim_sits_below_the_remaining_paragraphs() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(620.0, 240.0);
    d.write("lim_{x->1} (x+1) = 3\nlim_{x->1} (x+1) = 2\nd/dx (x^2) = 3x");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    let last_row = d.find(Hit::Word(0, 2));
    d.press(Hit::Word(0, 0));
    let ignore = d.find(Hit::Ignore);
    assert!(ignore[1] - last_row[1] > 90.0 * d.app.scene.camera.zoom,
        "both wrapped witness rows must appear below the last paragraph");
}

#[test]
fn typed_evidence_follows_a_lassoed_box() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("lim_{x->1} (x+1) = 3");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    d.press(Hit::Word(0, 0));
    let [old_x, old_y] = d.find(Hit::Ignore);

    let bounds = d.app.scene.camera.to_screen(d.app.note().unwrap().items()[0].bounds);
    let (x, y) = (bounds.x + bounds.w / 2.0, bounds.y + bounds.h / 2.0);
    d.app.tool = Tool::Lasso;
    d.path(Kind::Pen, &[[x - 50.0, y - 40.0], [x + 50.0, y - 40.0],
        [x + 50.0, y + 40.0], [x - 50.0, y + 40.0], [x - 50.0, y - 39.0]]);
    d.drag(Kind::Pen, [x, y], [x + 200.0, y + 120.0]);
    d.wait(1.5);
    let [new_x, new_y] = d.find(Hit::Ignore);
    assert!(new_x > old_x + 100.0, "the card moved right with the note");
    assert!((new_y - old_y - 120.0).abs() < 1.0, "the card moved down with the note");
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typed_correct_and_unproved_calculus_claims_open_no_evidence_card() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("lim_{x->1} (x+1) = 2\nd/dx (x^2) = 2x\nsin(x) = 0");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    assert!(matches!(d.app.paragraph_state(0, 0), Some(LineState::Limit { .. })));
    assert!(matches!(d.app.paragraph_state(0, 1), Some(LineState::Derivative { .. })));
    assert!(matches!(d.app.paragraph_state(0, 2), Some(LineState::Unsupported(_))));
    for para in 0..3 {
        d.app.tap(Hit::Word(0, para));
        assert_eq!(d.app.shown_hint(), None, "paragraph {para} has no wrong evidence to show");
    }
}

#[test]
fn typed_calculus_evidence_card_never_outlives_its_line() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("lim_{x->1} (x+1) = 3");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    d.app.tap(Hit::Word(0, 0));
    assert_eq!(
        d.app.shown_hint(),
        Some("Not the limit: the limit is 2, not 3. It is defined at x = 1, so it is continuous there.")
    );
    // Fix the claim in a second typing session, so undo and redo each
    // swap the whole line under whatever card is open.
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.app.key('\u{8}');
    d.app.key('2');
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(0.5);
    assert!(matches!(d.app.paragraph_state(0, 0), Some(LineState::Limit { .. })));
    // Undoing the fix brings the wrong claim back; a fresh tap asks again.
    d.app.undo();
    d.wait(0.5);
    assert!(matches!(d.app.paragraph_state(0, 0), Some(LineState::Wrong { .. })));
    d.app.tap(Hit::Word(0, 0));
    assert_eq!(
        d.app.shown_hint(),
        Some("Not the limit: the limit is 2, not 3. It is defined at x = 1, so it is continuous there.")
    );
    // Redoing the fix changes the line under the open card, so the card
    // closes instead of naming a value the line no longer claims.
    d.app.redo();
    d.wait(0.5);
    assert_eq!(d.app.shown_hint(), None);
    assert!(matches!(d.app.paragraph_state(0, 0), Some(LineState::Limit { .. })));
    // Undoing again brings the wrong claim back, but not the closed card.
    d.app.undo();
    d.wait(0.5);
    assert_eq!(d.app.shown_hint(), None);
    assert!(matches!(d.app.paragraph_state(0, 0), Some(LineState::Wrong { .. })));
}

#[test]
fn typed_wrong_limit_evidence_survives_save_and_reopen() {
    let dir = folder("typed-calculus-evidence");
    let start = || App::load(1200.0, 750.0, 2.0, &dir);
    let mut d = Desk::of(start(), |a| a.new_note());
    let id = d.app.note().unwrap().id;
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("lim_{x->1} (x+1) = 3");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    d.app.tap(Hit::Word(0, 0));
    assert!(d.app.shown_hint().is_some(), "the evidence opens before saving");
    d.app.go_home();
    let back = d.app.notes.iter().position(|n| n.id == id).unwrap();
    d.app.open(back);
    assert!(matches!(d.app.paragraph_state(0, 0), Some(LineState::Wrong { .. })));
    drop(d);
    let mut app = start();
    let i = app.notes.iter().position(|n| n.id == id).unwrap();
    app.open(i);
    assert!(matches!(app.paragraph_state(0, 0), Some(LineState::Wrong { .. })));
    app.tap(Hit::Word(0, 0));
    assert_eq!(
        app.shown_hint(),
        Some("Not the limit: the limit is 2, not 3. It is defined at x = 1, so it is continuous there.")
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn tapping_a_marked_paragraph_opens_its_hint_and_editing_still_works() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("2x+6=14\n2x=8\nx=5");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    let (size, line, b) = {
        let n = d.app.note().unwrap();
        let Body::Words { text, size, look, ticks, .. } = &n.items()[0].body else { unreachable!() };
        let line = smartnotes::words::runs(&d.app.scene.text, text, *size, look, *ticks, n.items()[0].bounds.w, false)
            .iter()
            .position(|r| r.para == 2)
            .unwrap();
        (*size, line, n.items()[0].bounds)
    };
    d.app.tool = Tool::Words;
    d.wait(0.2);
    // Well away from the red mark, inside the wrong paragraph itself.
    let c = d.app.scene.camera;
    let at = (c.x + c.zoom * (b.x + 12.0), c.y + c.zoom * (b.y + line as f32 * size * smartnotes::words::LEAD + size * 0.55));
    d.tap(at.0, at.1);
    assert_eq!(d.app.shown_hint(), Some("Check this number."));
    // A second tap puts the card out of the way and edits as before.
    d.tap(at.0, at.1);
    assert!(d.app.is_typing());
    d.app.key('\u{8}');
    d.app.key('4');
    d.wait(0.5);
    assert_eq!(d.app.shown_hint(), None);
    assert_eq!(d.app.paragraph_state(0, 2), Some(LineState::Proven));
}

#[test]
fn tapping_a_wrong_middle_line_edits_that_line_not_the_end() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("2x+6=14\n2x=8\nx=5\nx^2=2");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    let (size, line, b, run) = {
        let n = d.app.note().unwrap();
        let Body::Words { text, size, look, ticks, .. } = &n.items()[0].body else { unreachable!() };
        let runs = smartnotes::words::runs(&d.app.scene.text, text, *size, look, *ticks, n.items()[0].bounds.w, false);
        let line = runs.iter().position(|r| r.para == 2).unwrap();
        (*size, line, n.items()[0].bounds, (runs[line].x, runs[line].w))
    };
    d.app.tool = Tool::Words;
    d.wait(0.2);
    // Inside the wrong paragraph's text, well away from its red mark.
    let c = d.app.scene.camera;
    let at = (
        c.x + c.zoom * (b.x + run.0 + run.1 * 0.5),
        c.y + c.zoom * (b.y + line as f32 * size * smartnotes::words::LEAD + size * 0.55),
    );
    d.tap(at.0, at.1);
    assert_eq!(d.app.shown_hint(), Some("Check this number."));
    // The second tap edits the line that was tapped, so its own error is the
    // one backspace fixes. A later line must not change.
    d.tap(at.0, at.1);
    assert!(d.app.is_typing());
    d.app.key('\u{8}');
    d.app.key('4');
    d.wait(0.5);
    let Body::Words { text, .. } = &d.app.note().unwrap().items()[0].body else { unreachable!() };
    assert_eq!(text, "2x+6=14\n2x=8\nx=4\nx^2=2");
    assert_eq!(d.app.paragraph_state(0, 2), Some(LineState::Proven));
}

#[test]
fn read_mode_closes_a_typed_hint_and_leaves_it_closed() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("2x+6=14\n2x=8\nx=5");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    d.app.tap(Hit::Word(0, 2));
    assert_eq!(d.app.shown_hint(), Some("Check this number."));
    d.wait(1.0);
    assert!(d.app.place(Hit::Ignore).is_some());

    d.app.tap(Hit::ReadMode);
    d.wait(0.6);
    assert_eq!(d.app.shown_hint(), None);
    assert_eq!(d.app.place(Hit::Ignore), None);
    // Read mode still shows the verdict itself.
    assert!(matches!(d.app.paragraph_state(0, 2), Some(LineState::Wrong { .. })));

    // A change made while reading must not let the old card come back.
    d.app.undo();
    d.wait(0.3);
    d.app.redo();
    d.wait(0.3);
    d.app.tap(Hit::ReadMode);
    d.wait(0.6);
    assert_eq!(d.app.shown_hint(), None);
    assert_eq!(d.app.place(Hit::Ignore), None);
    assert!(matches!(d.app.paragraph_state(0, 2), Some(LineState::Wrong { .. })));
}

#[test]
fn read_mode_closes_a_handwritten_hint_and_leaves_it_closed() {
    let mut d = Desk::demo();
    assert_eq!(d.app.note().unwrap().state(1), State::Wrong);
    let l = d.app.note().unwrap().lines(1)[1];
    let c = d.app.scene.camera;
    let line = [c.x + c.zoom * 520.0, c.y + c.zoom * (l.top + l.bottom) / 2.0];
    d.tap(line[0], line[1]);
    assert_eq!(d.app.shown_hint(), Some("hint"));
    let ignore = d.find(Hit::Ignore);

    d.press(Hit::ReadMode);
    d.wait(0.6);
    assert_eq!(d.app.shown_hint(), None);
    assert_eq!(d.app.place(Hit::Ignore), None);
    // Reading still shows the verdict.
    assert_eq!(d.app.note().unwrap().state(1), State::Wrong);

    // The old card's action is unreachable, not merely absent from the hit
    // list: a real tap where Ignore was must change nothing.
    d.tap(ignore[0], ignore[1]);
    assert_eq!(d.app.shown_hint(), None);
    assert_eq!(d.app.note().unwrap().state(1), State::Wrong);

    // Editing again must not restore the card that was closed.
    d.press(Hit::ReadMode);
    d.wait(0.6);
    assert_eq!(d.app.shown_hint(), None);
    assert_eq!(d.app.place(Hit::Ignore), None);
    assert_eq!(d.app.note().unwrap().state(1), State::Wrong);

    // Read mode must not permanently suppress the card.
    d.tap(line[0], line[1]);
    assert_eq!(d.app.shown_hint(), Some("hint"));
}

#[test]
fn the_demo_ends_solved_and_can_be_played_again() {
    let mut d = Desk::demo();
    for _ in 0..2 {
        d.app.replay();
        d.wait(20.0);
        assert!(d.app.note().unwrap().solved(1));
        assert_eq!(d.app.wake(), None);
    }
}

/// The sample note is a note too: what's written on it is never replayed over.
#[test]
fn playing_the_demo_keeps_what_was_written_on_it() {
    use smartnotes::settings::Topic;
    let dir = folder("demo-kept");
    let play = |d: &mut Desk| {
        d.app.tap(Hit::Settings(Topic::Ai));
        d.wait(1.0);
        d.press(Hit::PlayDemo);
    };
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.open(0));
    play(&mut d);
    d.wait(20.0);
    // Played or cut short, a sample that's only been watched is used again.
    d.app.replay();
    d.wait(3.0);
    play(&mut d);
    d.wait(20.0);
    assert_eq!((d.app.screen, d.app.notes.len()), (Screen::Note(0), 7));

    d.app.tap(Hit::AddPage);
    d.wait(1.0);
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    let kept = (d.ink(), d.app.notes[0].pages.len());
    d.app.replay();
    d.wait(20.0);
    assert_eq!((d.app.screen, d.app.note().unwrap().name.as_str()), (Screen::Note(7), "Equations 2"));
    assert!(d.app.note().unwrap().solved(1));
    // The new sample is the one to play from here on.
    play(&mut d);
    d.wait(1.0);
    assert_eq!((d.app.screen, d.app.notes.len()), (Screen::Note(7), 8));
    d.app.save();
    let notes = App::load(1200.0, 750.0, 2.0, &dir).notes;
    let named = |name: &str| notes.iter().find(|n| n.name == name).unwrap();
    assert_eq!((named("Equations").live_items().count(), named("Equations").pages.len()), kept);
    assert!(smartnotes::demo::untouched(named("Equations 2")));
}

#[test]
fn one_question_at_a_time() {
    let mut d = Desk::demo();
    let page = d.app.scene.camera.zoom;
    d.app.look_at(Some(1));
    d.wait(1.0);
    assert!(d.app.scene.camera.zoom > page * 1.2);
    d.app.look_at(None);
    d.wait(1.0);
    assert!((d.app.scene.camera.zoom - page).abs() < 0.01);
}

#[test]
fn a_colour_in_the_bar_goes_back_to_the_pen() {
    let mut d = Desk::new();
    d.app.tap(Hit::Tool(Tool::Eraser));
    d.app.tap(Hit::Color(4));
    d.wait(0.1);
    assert_eq!(d.app.tool, Tool::Pen);
    d.drag(Kind::Pen, [300.0, 300.0], [500.0, 400.0]);
    let n = d.app.note().unwrap();
    assert!(matches!(n.live_items().last().unwrap().body, Body::Ink { color, .. } if color == smartnotes::theme::COBALT));
}

#[test]
fn the_bar_below_steps_through_questions() {
    let mut d = Desk::demo();
    let all: Vec<usize> = d.app.note().unwrap().alive().collect();
    d.app.tap(Hit::Question(all[0]));
    d.wait(1.0);
    // Next, next again, then nowhere further to go.
    for at in [1, 2, 2] {
        d.tap(770.0, 614.0);
        assert_eq!(d.app.focus, Some(all[at]));
        // Its own writing is in full colour.
        let f = d.app.note().unwrap().questions[all[at]].frame;
        let mut ink = d.app.scene.ink.shapes.iter().filter(|s| f.has(s.a[0], s.a[1])).peekable();
        assert!(ink.peek().is_some());
        assert!(ink.all(|s| s.fill == smartnotes::theme::INK));
    }
    d.tap(722.0, 614.0);
    assert_eq!(d.app.focus, Some(all[1]));
    d.tap(818.0, 614.0);
    assert_eq!(d.app.focus, None);
}

#[test]
fn a_shell_only_sees_file_actions_it_offers() {
    let mut d = Desk::demo();
    d.app.can = Can { pdfs: true, export: true, ..Default::default() };
    d.app.tap(Hit::Menu(Menu::Share));
    d.wait(0.1);
    assert!(d.app.place(Hit::Export).is_some());
    assert!(d.app.place(Hit::Share).is_none());
    assert!(d.app.place(Hit::SavePicture).is_none());
    assert!(d.app.place(Hit::Print).is_none());
    d.app.can = Can { pdfs: true, export: true, share: true, shot: true, print: true, ..Default::default() };
    d.app.tap(Hit::Menu(Menu::Pen));
    d.wait(0.1);
    d.app.tap(Hit::Menu(Menu::Share));
    d.wait(0.1);
    for hit in [Hit::Share, Hit::Export, Hit::SavePicture, Hit::Print] {
        assert!(d.app.place(hit).is_some(), "{hit:?} should be offered");
    }
}

#[test]
fn a_menu_opens_then_the_app_rests() {
    let mut d = Desk::new();
    d.app.tap(Hit::Menu(Menu::Pen));
    d.app.frame(d.t + 0.02);
    assert!(d.app.wake().is_some_and(|w| w <= d.t + 0.03));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

// ---- settings ----

#[test]
fn settings_change_how_writing_works_and_stay_set() {
    use smartnotes::settings::{Button, Set};
    let dir = folder("settings");
    let start = || App::load(1200.0, 750.0, 2.0, &dir);
    let mut d = Desk::of(start(), |a| a.new_note());
    // Hiding defaults off, and the top bar stays put under the pen either way.
    assert!(!d.app.shelf.prefs.hide);
    d.send(1, Kind::Pen, Phase::Down, 400.0, 300.0);
    d.wait(0.4);
    assert!(d.app.place(Hit::Home).is_some(), "top bar stays visible while writing");
    d.send(1, Kind::Pen, Phase::Up, 500.0, 300.0);
    d.press(Hit::Tool(Tool::Eraser));
    assert_eq!(d.app.tool, Tool::Eraser);
    // Turning hiding on still leaves the top bar visible during drawing.
    d.app.tap(Hit::Set(Set::Hide));
    assert!(d.app.shelf.prefs.hide);
    d.app.tap(Hit::Tool(Tool::Pen));
    d.send(1, Kind::Pen, Phase::Down, 400.0, 350.0);
    d.wait(0.4);
    assert!(d.app.place(Hit::Home).is_some(), "top bar stays visible even with hide on");
    d.send(1, Kind::Pen, Phase::Up, 500.0, 350.0);
    d.app.tap(Hit::Set(Set::Hide));
    // The pen's button erases at first, then selects once asked to.
    d.app.tap(Hit::Tool(Tool::Pen));
    d.drag(Kind::Pen, [400.0, 400.0], [500.0, 400.0]);
    d.wait(1.0);
    assert_eq!(d.ink(), 3);
    d.drag(Kind::Button, [450.0, 380.0], [450.0, 420.0]);
    assert_eq!(d.ink(), 2);
    d.app.tap(Hit::Set(Set::Button(Button::Select)));
    d.path(Kind::Button, &[[300.0, 200.0], [600.0, 200.0], [600.0, 350.0], [300.0, 350.0], [300.0, 210.0]]);
    assert_eq!(d.ink(), 2);
    assert_eq!(d.app.tool, Tool::Pen);
    d.wait(2.0);
    drop(d);
    let app = start();
    assert!(!app.shelf.prefs.hide);
    assert_eq!(app.shelf.prefs.button, Button::Select);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_locked_note_needs_its_pin() {
    let mut d = Desk::new();
    d.app.tap(Hit::Tool(Tool::Words));
    d.wait(1.5);
    d.tap(400.0, 500.0);
    d.write("zebra");
    d.app.go_home();
    d.wait(1.0);
    let i = d.app.notes.iter().position(|n| n.mentions("zebra")).unwrap();
    // The first lock asks for a new PIN, twice.
    d.app.tap(Hit::LockNote(i));
    d.write("12341234");
    assert!(d.app.notes[i].locked);
    // Search can't see into it.
    assert!(!d.app.notes[i].mentions("zebra"));
    d.app.visit(i);
    d.write("0000");
    assert_eq!(d.app.screen, Screen::Library);
    d.write("1234");
    assert_eq!(d.app.screen, Screen::Note(i));
}

#[test]
fn a_forgotten_pin_can_go_with_the_tablets_own_lock() {
    let mut d = Desk::with(|a| a.can.owner = true);
    d.app.tap(Hit::LockNote(1));
    d.write("43214321");
    d.app.tap(Hit::DropPin);
    d.app.tap(Hit::Forgot);
    assert!(d.app.asks.contains(&Ask::Owner));
    d.app.owner_here();
    assert!(d.app.shelf.prefs.pin.is_none());
    assert!(!d.app.notes[1].locked);
}

/// A library that will not open loses its PIN. Keep the note but require
/// the writer to set a new screen PIN before opening it.
#[test]
fn a_lost_library_says_the_pin_is_gone() {
    let dir = folder("lost-pin");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    d.app.go_home();
    d.wait(0.5);
    let i = d.app.notes.len() - 1;
    d.app.tap(Hit::LockNote(i));
    d.write("12341234");
    assert!(d.app.shelf.prefs.pin.is_some() && d.app.notes[i].locked);
    d.app.save();
    std::fs::write(dir.join("library.json"), b"not json").unwrap();
    let mut recovered = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |_| {});
    let i = recovered.app.notes.iter().position(|n| n.locked).expect("the locked note is still here");
    assert!(recovered.app.shown_toast().is_some_and(|t| t.contains("PIN")), "{:?}", recovered.app.shown_toast());
    recovered.app.visit(i);
    assert_eq!(recovered.app.screen, Screen::Library, "a missing PIN never silently opens the note");
    recovered.app.tap(Hit::LockNote(i));
    assert!(recovered.app.notes[i].locked, "a missing PIN never silently removes the lock");
    recovered.app.tap(Hit::ChangePin);
    recovered.write("56785678");
    recovered.app.visit(i);
    recovered.write("5678");
    assert_eq!(recovered.app.screen, Screen::Note(i), "setting a replacement screen PIN recovers the note");
    drop(recovered);
    // The same when the library cannot be read at all, not just parsed.
    std::fs::remove_file(dir.join("library.json")).unwrap();
    std::fs::create_dir_all(dir.join("library.json")).unwrap();
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    assert!(app.shown_toast().is_some_and(|t| t.contains("PIN")), "{:?}", app.shown_toast());
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_backup_with_locked_notes_requires_its_pin_before_the_file_picker() {
    let dir = folder("locked-backup-export");
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    d.app.go_home();
    d.app.can.backup = true;
    d.app.tap(Hit::Settings(smartnotes::settings::Topic::Backup));
    d.app.scene.text.record_text(true);
    d.wait(0.1);
    assert!(d.app.scene.text.drawn_text().iter().any(|s| s.contains("Unencrypted ZIP")), "backup shows its privacy limits: {:?}", d.app.scene.text.drawn_text());
    d.app.asks.clear();
    d.press(Hit::Backup);
    assert!(d.app.asks.contains(&Ask::Backup), "unlocked notes need no PIN");
    d.app.asks.clear();

    d.app.go_home();
    let i = d.app.notes.len() - 1;
    d.app.tap(Hit::LockNote(i));
    d.wait(0.2);
    assert!(d.app.scene.text.drawn_text().iter().any(|s| s.contains("Not file or backup encryption")), "PIN creation discloses the screen-only lock");
    d.write("12341234");
    assert!(d.app.notes[i].locked);
    d.app.tap(Hit::Settings(smartnotes::settings::Topic::Backup));
    d.wait(1.0);
    d.press(Hit::Backup);
    assert!(!d.app.asks.contains(&Ask::Backup), "no archive picker before authentication");
    d.write("0000");
    assert!(!d.app.asks.contains(&Ask::Backup), "wrong PIN must not export");
    d.app.tap(Hit::Dismiss);
    assert!(!d.app.asks.contains(&Ask::Backup), "cancel must not export");
    d.app.tap(Hit::Backup);
    d.write("1234");
    assert!(d.app.asks.contains(&Ask::Backup), "correct PIN permits backup");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_backup_requires_a_configured_pin_even_when_the_only_locked_note_is_unreadable() {
    let dir = folder("locked-backup-unreadable");
    let mut source = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    source.app.go_home();
    let i = source.app.notes.len() - 1;
    let note_id = source.app.notes[i].id;
    // The unreadable note will be set aside, but its recording is retained
    // at its original path and is still selected by the Android ZIP writer.
    let clip = dir.join("clip-98765.m4a");
    std::fs::write(&clip, b"synthetic recording bytes").unwrap();
    source.app.notes[i].clips.push(smartnotes::model::Clip { id: 98765, seconds: 5 });
    source.app.tap(Hit::LockNote(i));
    source.write("12341234");
    source.app.save();
    drop(source);
    std::fs::write(dir.join(format!("note-{note_id}.bin")), b"not a note").unwrap();

    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |_| {});
    assert!(d.app.shelf.prefs.pin.is_some());
    assert!(d.app.notes.iter().all(|n| !n.locked), "the only locked note was set aside");
    assert!(dir.join(format!("note-{note_id}.unreadable")).exists());
    assert!(clip.exists(), "the recording must still be retained");
    d.app.asks.clear();
    d.app.tap(Hit::Backup);
    assert!(!d.app.asks.contains(&Ask::Backup));
    d.write("0000");
    assert!(!d.app.asks.contains(&Ask::Backup));
    d.write("1234");
    assert!(d.app.asks.contains(&Ask::Backup), "correct PIN permits the full backup");
    assert_eq!(std::fs::read(clip).unwrap(), b"synthetic recording bytes");
    std::fs::remove_dir_all(dir).unwrap();
}

fn stage_lock_backup(from: &Path, to: &Path) {
    std::fs::create_dir_all(to.join("restore")).unwrap();
    for e in std::fs::read_dir(from).unwrap().flatten() {
        if e.file_type().unwrap().is_file() {
            std::fs::copy(e.path(), to.join("restore").join(e.file_name())).unwrap();
        }
    }
}

#[test]
fn restoring_locked_notes_keeps_a_screen_pin_and_never_replaces_the_local_one() {
    let from = folder("locked-backup-source");
    let mut source = Desk::of(App::load(1200.0, 750.0, 2.0, &from), |a| a.new_note());
    source.app.go_home();
    let i = source.app.notes.len() - 1;
    source.app.notes[i].name = "Synthetic locked fixture".into();
    source.app.tap(Hit::LockNote(i));
    source.write("12341234");
    source.app.save();
    let source_pin = source.app.shelf.prefs.pin;
    assert!(source_pin.is_some());
    drop(source);

    for (name, local) in [("locked-backup-fresh", false), ("locked-backup-local", true)] {
        let to = folder(name);
        let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &to), |_| {});
        if local {
            d.app.tap(Hit::ChangePin);
            d.write("98769876");
        }
        let expected_pin = d.app.shelf.prefs.pin.or(source_pin);
        stage_lock_backup(&from, &to);
        d.app.restored();
        assert_eq!(d.app.shelf.prefs.pin, expected_pin);
        let i = d.app.notes.iter().position(|n| n.name == "Synthetic locked fixture").expect("restored note");
        assert!(d.app.notes[i].locked);
        d.app.visit(i);
        assert_eq!(d.app.screen, Screen::Library, "restoring locked notes must not open them");
        d.write("0000");
        assert_eq!(d.app.screen, Screen::Library);
        d.write(if local { "9876" } else { "1234" });
        assert_eq!(d.app.screen, Screen::Note(i));
        drop(d);

        let d = App::load(1200.0, 750.0, 2.0, &to);
        assert_eq!(d.shelf.prefs.pin, expected_pin, "the adopted or existing PIN persists on reopening");
        assert!(d.notes.iter().any(|n| n.name == "Synthetic locked fixture" && n.locked));
        std::fs::remove_dir_all(to).unwrap();
    }
    std::fs::remove_dir_all(from).unwrap();
}

#[test]
fn restoring_locked_notes_without_any_pin_requires_the_user_to_set_one() {
    let (from, to) = (folder("orphan-backup-source"), folder("orphan-backup-destination"));
    let mut source = Desk::of(App::load(1200.0, 750.0, 2.0, &from), |a| a.new_note());
    let i = source.app.notes.len() - 1;
    source.app.notes[i].name = "Synthetic orphan fixture".into();
    source.app.go_home();
    source.app.tap(Hit::LockNote(i));
    source.write("12341234");
    source.app.save();
    drop(source);
    std::fs::remove_file(from.join("library.json")).unwrap();

    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &to), |_| {});
    let had = d.app.notes.len();
    stage_lock_backup(&from, &to);
    d.app.restored();
    assert_eq!(d.app.notes.len(), had, "an archive without either PIN must not import locked notes");
    assert!(d.app.shelf.prefs.pin.is_none());
    assert!(d.app.shown_toast().is_some_and(|t| t.contains("Set a PIN")));
    assert!(!to.join("restore").exists());
    assert!(std::fs::read_dir(&from).unwrap().count() > 0, "original backup remains available");

    d.app.tap(Hit::ChangePin);
    d.write("76547654");
    stage_lock_backup(&from, &to);
    d.app.restored();
    let i = d.app.notes.iter().position(|n| n.name == "Synthetic orphan fixture").expect("same backup restored after choosing a PIN");
    assert!(d.app.notes[i].locked);
    d.app.visit(i);
    assert_eq!(d.app.screen, Screen::Library);
    d.write("7654");
    assert_eq!(d.app.screen, Screen::Note(i));
    std::fs::remove_dir_all(from).unwrap();
    std::fs::remove_dir_all(to).unwrap();
}

#[test]
fn a_backup_brings_back_only_what_is_missing() {
    let (from, to) = (folder("backup-from"), folder("backup-to"));
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &from), |a| a.new_note());
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.app.save();
    let mut app = App::load(1200.0, 750.0, 2.0, &to);
    let had = app.notes.len();
    for again in [false, true] {
        std::fs::create_dir_all(to.join("restore")).unwrap();
        for e in std::fs::read_dir(&from).unwrap().flatten() {
            std::fs::copy(e.path(), to.join("restore").join(e.file_name())).unwrap();
        }
        app.restored();
        // The sample notes are already here, so only the new one comes back, once.
        assert_eq!(app.notes.len(), had + 1, "restored again: {again}");
    }
    // A backup note whose question box moved is not the note already here.
    let mut notes = smartnotes::store::load(&from).unwrap().unwrap().1;
    let moved = notes.iter_mut().find(|n| !n.questions.is_empty()).expect("a backup note with a question");
    moved.questions[0].frame.y += 100.0;
    smartnotes::store::save_note(&from, moved).unwrap();
    std::fs::create_dir_all(to.join("restore")).unwrap();
    for e in std::fs::read_dir(&from).unwrap().flatten() {
        std::fs::copy(e.path(), to.join("restore").join(e.file_name())).unwrap();
    }
    let before = app.notes.len();
    app.restored();
    assert_eq!(app.notes.len(), before + 1, "a note whose boxes differ comes back too");
    assert!(!to.join("restore").exists());
    drop(app);
    assert_eq!(App::load(1200.0, 750.0, 2.0, &to).notes.len(), had + 2);
    std::fs::remove_dir_all(from).unwrap();
    std::fs::remove_dir_all(to).unwrap();
}

#[test]
fn a_failed_backup_copy_clears_the_unpacked_backup() {
    use smartnotes::model::{Item, Note};
    let to = folder("restore-clear-to");
    let restore = to.join("restore");
    std::fs::create_dir_all(&restore).unwrap();
    let mut n = Note::blank(1, "bad pic", smartnotes::theme::INK);
    n.items_mut().push(Item::new(Body::Picture(7), smartnotes::draw::rect(0.0, 0.0, 10.0, 10.0)));
    smartnotes::store::save_note(&restore, &n).unwrap();
    smartnotes::store::save_shelf(&restore, &smartnotes::store::Shelf::default()).unwrap();
    // A directory where the picture file belongs makes the copy fail.
    std::fs::create_dir_all(restore.join("asset-7.png")).unwrap();
    let mut app = App::load(1200.0, 750.0, 2.0, &to);
    let before = app.notes.len();
    app.restored();
    assert_eq!(app.notes.len(), before, "no note comes back");
    assert!(!restore.exists(), "the unpacked backup is cleared after the failed copy");
    std::fs::remove_dir_all(to).unwrap();
}

#[test]
fn notes_from_the_last_version_still_open() {
    let dir = folder("old");
    std::fs::create_dir_all(&dir).unwrap();
    for e in std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/old")).unwrap().flatten() {
        std::fs::copy(e.path(), dir.join(e.file_name())).unwrap();
    }
    let mut app = App::load(1200.0, 750.0, 2.0, &dir);
    let n = app.notes.iter().find(|n| n.name == "Old note").expect("the old note");
    assert!(n.live_items().any(|i| matches!(&i.body, Body::Words { text, .. } if text == "hello")));
    assert!(n.live_items().any(|i| matches!(i.body, Body::Ink { .. })));
    let names: Vec<_> = app.shelf.folders.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, ["Math", "Physics", "Personal"]);
    // Saved again in the new way, and read back the same.
    app.tap(Hit::Set(smartnotes::settings::Set::Party));
    app.save();
    assert!(dir.join("library.json").exists());
    let again = App::load(1200.0, 750.0, 2.0, &dir);
    assert_eq!(again.shelf.folders.len(), 3);
    assert!(again.notes.iter().any(|n| n.name == "Old note"));
    std::fs::remove_dir_all(dir).unwrap();
}

// ---- worksheets ----

/// Where page point (x, y) is on the screen.
fn screen(d: &Desk, x: f32, y: f32) -> [f32; 2] {
    let c = d.app.scene.camera;
    [x * c.zoom + c.x, y * c.zoom + c.y]
}

/// Two fingers from `a` to `a2` and `b` to `b2`, in `steps` moves each.
/// `pause` waits between moves: none is a flick, a breath is a slow drag.
fn pinch(d: &mut Desk, a: [f32; 2], a2: [f32; 2], b: [f32; 2], b2: [f32; 2], steps: usize, pause: f64) {
    d.send(1, Kind::Finger, Phase::Down, a[0], a[1]);
    d.send(2, Kind::Finger, Phase::Down, b[0], b[1]);
    for k in 1..=steps {
        let t = k as f32 / steps as f32;
        d.send(1, Kind::Finger, Phase::Move, a[0] + (a2[0] - a[0]) * t, a[1] + (a2[1] - a[1]) * t);
        d.send(2, Kind::Finger, Phase::Move, b[0] + (b2[0] - b[0]) * t, b[1] + (b2[1] - b[1]) * t);
        if pause > 0.0 {
            d.wait(pause);
        }
    }
    d.send(1, Kind::Finger, Phase::Up, a2[0], a2[1]);
    d.send(2, Kind::Finger, Phase::Up, b2[0], b2[1]);
    d.app.frame(d.t);
}

/// A three-question sheet laid out with room, like the grow-handle tests.
fn roomy_sheet() -> smartnotes::store::Bitmap {
    smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 600., 24., "2. Solve x + 1 = 5"),
            smartnotes::print::print(65., 1000., 24., "3. Solve x - 2 = 6"),
        ],
        &[],
    )
}

#[test]
fn the_finder_boxes_each_printed_question() {
    use smartnotes::demo::{built_in, BUILT_IN};
    use smartnotes::find::questions;
    // Four questions down the first page, under a title it leaves out.
    let one = questions(&built_in(BUILT_IN).unwrap(), true);
    assert_eq!(one.len(), 4);
    assert!(one[0].y > 200.0, "the title isn't a question");
    assert!(one.windows(2).all(|w| w[0].bottom() <= w[1].y), "boxes don't overlap");
    assert!(one.iter().all(|r| r.bottom() < 1450.0), "the page number stays out");
    // Two by two, then one across: read row by row.
    let two = questions(&built_in(BUILT_IN + 1).unwrap(), false);
    assert_eq!(two.len(), 5);
    assert!(two[0].x < two[1].x && (two[0].y - two[1].y).abs() < 10.0);
    assert!(two[0].right() <= two[1].x, "side by side, not on top of each other");
    assert!(two[4].w > 900.0, "the last one runs across the page");
    // The "y =" line to write on belongs to question 9, not a question of its own.
    assert!(two[4].bottom() > 1340.0);
}

#[test]
fn the_finder_reads_a_grey_photo_too() {
    use smartnotes::demo::{built_in, BUILT_IN};
    let mut page = built_in(BUILT_IN).unwrap();
    // Dim paper, uneven light and specks.
    let w = page.w as usize;
    for (i, p) in page.rgba.chunks_mut(4).enumerate() {
        let (x, y) = (i % w, i / w);
        let light = 0.72 + 0.1 * (x as f32 / w as f32);
        let speck = if (x * 7919 + y * 104729) % 4001 == 0 { 0.5 } else { 1.0 };
        for c in &mut p[..3] {
            *c = (*c as f32 * light * speck) as u8;
        }
    }
    assert_eq!(smartnotes::find::questions(&page, true).len(), 4);
}

#[test]
fn the_worksheet_finder_boxes_a_short_card() {
    use smartnotes::find::questions;
    use smartnotes::print::page;
    let sheet = page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 250., 24., "2. Solve x + 1 = 5"),
            smartnotes::print::print(65., 300., 24., "3. Solve x - 2 = 6"),
        ],
        &[],
    );
    let found = questions(&sheet, false);
    assert_eq!(found.len(), 3);
    assert!(found.iter().any(|r| r.h < 60.0), "a short card exists when the print fits");
    assert!(found.windows(2).all(|w| w[0].bottom() <= w[1].y), "boxes don't overlap");
    // The same sheet dimmed to a grey 185 on white: still three tight cards.
    let mut dim = sheet;
    for p in dim.rgba.chunks_mut(4) {
        for c in &mut p[..3] {
            *c = (*c as u16 * 185 / 255) as u8;
        }
    }
    let dim_found = questions(&dim, false);
    assert_eq!(dim_found.len(), 3);
    assert!(dim_found.iter().any(|r| r.h < 60.0), "a short card survives dim paper");
    assert!(dim_found.windows(2).all(|w| w[0].bottom() <= w[1].y), "dim boxes don't overlap");
}

#[test]
fn a_worksheet_comes_in_with_its_questions_boxed_as_one_step() {
    use smartnotes::demo::BUILT_IN;
    let mut d = Desk::new();
    d.app.pages_ready(BUILT_IN, 2, "Algebra sheet");
    let n = d.app.note().unwrap();
    assert_eq!((n.pages.len(), n.alive().count()), (2, 9));
    assert_eq!(n.name, "Algebra sheet");
    // Numbered in reading order.
    let tops: Vec<f32> = n.alive().map(|q| n.questions[q].frame.y).collect();
    assert!(tops.windows(2).all(|w| w[0] <= w[1] + 10.0));
    // One undo takes back the pages and the boxes together.
    d.app.undo();
    let n = d.app.note().unwrap();
    assert_eq!((n.pages.len(), n.alive().count()), (1, 0));
    d.app.redo();
    assert_eq!(d.app.note().unwrap().alive().count(), 9);
    // Looking again finds nothing new.
    d.app.tap(Hit::FindQuestions);
    assert_eq!(d.app.note().unwrap().alive().count(), 9);
}

#[test]
fn boxes_can_be_left_off_a_new_worksheet() {
    let mut d = Desk::new();
    d.app.tap(Hit::Set(smartnotes::settings::Set::Find));
    d.app.pages_ready(smartnotes::demo::BUILT_IN, 2, "");
    assert_eq!(d.app.note().unwrap().alive().count(), 0);
    // Asked for, they come.
    d.app.tap(Hit::FindQuestions);
    assert_eq!(d.app.note().unwrap().alive().count(), 9);
    d.app.undo();
    assert_eq!(d.app.note().unwrap().alive().count(), 0);
}

#[test]
fn writing_on_a_worksheet_never_moves_the_print() {
    let mut d = Desk::with(|a| a.open(6));
    let before: Vec<_> = { let n = d.app.note().unwrap(); n.alive().map(|q| n.questions[q].frame).collect() };
    // Down to the very bottom of question 1.
    let (a, b) = (screen(&d, 700.0, 440.0), screen(&d, 720.0, 512.0));
    d.drag(Kind::Pen, a, b);
    let n = d.app.note().unwrap();
    let after: Vec<_> = n.alive().map(|q| n.questions[q].frame).collect();
    assert!(after[0].bottom() > before[0].bottom() && after[0].bottom() < before[1].y, "grows only into the gap");
    assert_eq!(after[1..], before[1..], "nothing below moves");
    assert_eq!(n.pages.len(), 2);
}

#[test]
fn a_worksheet_stroke_grows_its_card_or_stays_unassigned() {
    use smartnotes::demo::BUILT_IN;
    let mut d = Desk::new();
    d.app.pages_ready(BUILT_IN, 1, "Tight sheet");
    d.wait(1.0);
    let i = match d.app.screen {
        Screen::Note(i) => i,
        _ => panic!("a worksheet note is open"),
    };
    // Tight cards with free room to the right of the first and a close neighbour below it.
    let tight = smartnotes::draw::rect(65.0, 180.0, 400.0, 80.0);
    let neighbour = smartnotes::draw::rect(65.0, 300.0, 400.0, 80.0);
    let adjacent = smartnotes::draw::rect(920.0, 180.0, 160.0, 80.0);
    let backs: Vec<_> = d.app.notes[i].pages.iter().map(|p| p.back).collect();
    d.app.notes[i].questions[0].frame = tight;
    d.app.notes[i].questions[1].frame = neighbour;
    d.app.notes[i].questions[2].frame = adjacent;
    let before_growth: Vec<_> = d.app.notes[i].questions.iter().map(|q| q.frame).collect();
    // Starts in question 1 and crosses its right and bottom edges into free room.
    let (a, b, c) = (screen(&d, 100.0, 200.0), screen(&d, 900.0, 240.0), screen(&d, 900.0, 285.0));
    d.path(Kind::Pen, &[a, b, c]);
    let (grown_item, grown) = {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the drawn stroke");
        let s = &n.items()[item];
        assert_eq!(s.question, Some(0), "the stroke keeps the question it starts in");
        let [mx, my] = s.middle();
        assert!(!tight.has(mx, my), "its old midpoint is outside the tight card");
        let f = n.questions[0].frame;
        assert!(f.right() > tight.right() && f.bottom() > tight.bottom(), "the card grows into free room");
        assert_eq!((f.x, f.y), (tight.x, tight.y), "the printed prompt stays anchored");
        assert!(
            f.x <= s.bounds.x && s.bounds.right() <= f.right() && f.y <= s.bounds.y && s.bounds.bottom() <= f.bottom(),
            "the grown card contains the whole stroke"
        );
        assert_eq!(n.questions[1].frame, neighbour, "the neighbour does not move");
        assert_eq!(n.questions[2].frame, adjacent, "the same-row neighbour does not move");
        assert_eq!(
            n.questions.iter().skip(1).map(|q| q.frame).collect::<Vec<_>>(),
            before_growth[1..],
            "every other frame stays put"
        );
        let frames: Vec<_> = n.alive().map(|q| n.questions[q].frame).collect();
        assert!(
            (0..frames.len()).all(|a| (a + 1..frames.len()).all(|b| !frames[a].overlaps(&frames[b]))),
            "no cards overlap"
        );
        assert_eq!(n.pages.iter().map(|p| p.back).collect::<Vec<_>>(), backs, "the print is untouched");
        (item, f)
    };
    // Undo and redo of the growth restore the exact frames.
    d.app.undo();
    assert!(!d.app.note().unwrap().items()[grown_item].alive);
    assert_eq!(d.app.note().unwrap().questions[0].frame, tight);
    d.app.redo();
    assert!(d.app.note().unwrap().items()[grown_item].alive);
    assert_eq!(d.app.note().unwrap().questions[0].frame, grown);
    assert_eq!(d.app.note().unwrap().items()[grown_item].question, Some(0));
    // Starts in the same card but crosses into the close neighbour: no room, so
    // the ink stays on the page unassigned and nothing else moves.
    let before: Vec<_> = d.app.note().unwrap().questions.iter().map(|q| q.frame).collect();
    // Off the first stroke's line, so the pen starts a new stroke.
    let (a, b) = (screen(&d, 70.0, 190.0), screen(&d, 200.0, 340.0));
    d.drag(Kind::Pen, a, b);
    let stuck = {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the drawn stroke");
        assert_ne!(item, grown_item);
        assert_eq!(n.items()[item].question, None, "the stroke is left unassigned");
        assert!(n.items()[item].alive, "the stroke is still visible");
        assert_eq!(n.questions.iter().map(|q| q.frame).collect::<Vec<_>>(), before, "no frame grows or moves");
        assert_eq!(n.pages.iter().map(|p| p.back).collect::<Vec<_>>(), backs, "the print is untouched");
        item
    };
    // Re-adopting must not hand the unassigned stroke to a neighbour.
    d.app.notes[i].adopt();
    let n = d.app.note().unwrap();
    assert_eq!(n.items()[stuck].question, None);
    assert_eq!(n.items()[grown_item].question, Some(0));
    // Paste and shapes go through place, which must agree: a long stroke
    // whose middle lands in the lower card stays unassigned there too,
    // and placing it grows nothing.
    use smartnotes::model::{Item, Point};
    let frames_before: Vec<_> = d.app.notes[i].questions.iter().map(|q| q.frame).collect();
    let pasted = d.app.notes[i].place(Item::ink(
        vec![Point { x: 70.0, y: 190.0, r: 1.0 }, Point { x: 200.0, y: 460.0, r: 1.0 }],
        Nib::Ball,
        smartnotes::theme::INK,
    ));
    assert_eq!(d.app.notes[i].items()[pasted].question, None, "place leaves the long stroke unassigned");
    assert_eq!(
        d.app.notes[i].questions.iter().map(|q| q.frame).collect::<Vec<_>>(),
        frames_before,
        "place grows no frame"
    );
    d.app.notes[i].adopt();
    assert_eq!(d.app.notes[i].items()[pasted].question, None, "adopt agrees with place");
    assert_eq!(
        d.app.notes[i].questions.iter().map(|q| q.frame).collect::<Vec<_>>(),
        frames_before,
        "adopt moves no frame"
    );
}

#[test]
fn ink_past_the_bottom_of_a_worksheet_gets_a_blank_page() {
    use smartnotes::demo::BUILT_IN;
    use smartnotes::model::page_rect;
    let dir = folder("worksheet-overflow");
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| {
        a.new_note();
        // Room laid out on import would move this card's print; this test is
        // about ink past a page edge, so import the page as it was.
        a.tap(Hit::Set(smartnotes::settings::Set::Room));
        a.pages_ready(BUILT_IN, 1, "Overflow worksheet");
    });
    let i = match d.app.screen {
        Screen::Note(i) => i,
        _ => panic!("a worksheet note is open"),
    };
    let last = d.app.note().unwrap().alive().last().expect("a boxed question");
    let frame = smartnotes::draw::rect(65.0, 1300.0, 400.0, 170.0);
    d.app.notes[i].questions[last].frame = frame;
    assert_eq!(d.app.note().unwrap().pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![Some(BUILT_IN)]);
    // Scroll to the foot of the page and write past its bottom edge. The
    // stroke's middle stays on page one, but its end crosses into page two.
    d.app.scroll(600.0, 375.0, 0.0, -1800.0);
    d.wait(0.1);
    let (a, b) = (screen(&d, 150.0, 1390.0), screen(&d, 150.0, 1550.0));
    d.drag(Kind::Pen, a, b);
    let (bounds, frames) = {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the drawn stroke");
        let s = &n.items()[item];
        assert!(s.alive, "the ink stays on the page");
        assert_eq!(s.question, None, "ink that cannot fit its card is unassigned");
        assert!(s.middle()[1] < page_rect(1).y, "its middle never leaves page one");
        assert!(s.bounds.y < page_rect(1).y && s.bounds.bottom() > page_rect(1).y, "its end crosses onto page two");
        assert_eq!(n.questions[last].frame, frame, "the card does not grow past the print");
        assert_eq!(n.pages.len(), 2, "a blank page is added for the ink");
        assert_eq!(n.pages[0].back, Some(BUILT_IN), "the print is untouched");
        assert_eq!(n.pages[1].back, None, "the new page is blank");
        (s.bounds, n.questions.iter().map(|q| q.frame).collect::<Vec<_>>())
    };
    d.app.save();
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    let n = app.notes.iter().find(|n| n.name == "Overflow worksheet").expect("the saved worksheet");
    assert_eq!(n.pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![Some(BUILT_IN), None]);
    assert_eq!(n.questions.iter().map(|q| q.frame).collect::<Vec<_>>(), frames);
    let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the saved stroke");
    assert_eq!(n.items()[item].bounds, bounds);
    assert_eq!(n.items()[item].question, None);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn the_dense_worksheet_cards_import_grow_and_reopen() {
    let dir = folder("worksheet-dense");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 250., 24., "2. Solve x + 1 = 5"),
            smartnotes::print::print(65., 300., 24., "3. Solve x - 2 = 6"),
        ],
        &[],
    );
    smartnotes::store::save_picture(&dir, 1000, &sheet).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| {
        a.new_note();
        a.pages_ready(1000, 1, "Dense worksheet");
    });
    d.wait(0.5);
    assert!(matches!(d.app.screen, Screen::Note(_)), "a worksheet note is open");
    let first = d.app.note().unwrap().alive().next().expect("a boxed question");
    assert_eq!(d.app.note().unwrap().alive().count(), 3);
    assert!(
        d.app.note().unwrap().alive().all(|q| d.app.place(Hit::Question(q)).is_some()),
        "every compact card can be tapped"
    );
    let before: Vec<_> = d.app.note().unwrap().questions.iter().map(|q| q.frame).collect();
    let f0 = before[first];
    assert!(
        (0..before.len()).all(|a| (a + 1..before.len()).all(|b| !before[a].overlaps(&before[b]))),
        "the imported cards do not overlap"
    );
    // Write from inside the first card just past its bottom edge, into the
    // small gap before the next card: the card grows to hold the stroke.
    let (a, b) = (screen(&d, f0.x + 30.0, f0.y + 12.0), screen(&d, f0.x + 30.0, f0.bottom() + 3.0));
    d.drag(Kind::Pen, a, b);
    let (item, grown) = {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the drawn stroke");
        assert_eq!(n.items()[item].question, Some(first), "the stroke belongs to the card it starts in");
        let f = n.questions[first].frame;
        assert!(f.bottom() > f0.bottom(), "the card grows");
        assert_eq!(
            n.questions.iter().enumerate().filter(|(q, _)| *q != first).map(|(_, q)| q.frame).collect::<Vec<_>>(),
            before.iter().enumerate().filter(|(q, _)| *q != first).map(|(_, f)| *f).collect::<Vec<_>>(),
            "no other card moves"
        );
        assert!(
            n.alive().all(|q| q == first || !f.overlaps(&n.questions[q].frame)),
            "the grown card covers no neighbour"
        );
        (item, f)
    };
    d.app.undo();
    assert_eq!(d.app.note().unwrap().questions[first].frame, f0);
    d.app.redo();
    assert_eq!(d.app.note().unwrap().questions[first].frame, grown);
    assert_eq!(d.app.note().unwrap().items()[item].question, Some(first));
    let (id, bounds, frames, backs) = {
        let n = d.app.note().unwrap();
        (n.id, n.items()[item].bounds, n.questions.iter().map(|q| q.frame).collect::<Vec<_>>(), n.pages.iter().map(|p| p.back).collect::<Vec<_>>())
    };
    d.app.save();
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    let n = app.notes.iter().find(|n| n.id == id).expect("the saved worksheet");
    // The imported page came in laid out with room: band pictures in
    // source order, saved and reopened exactly.
    assert_eq!(n.pages.iter().map(|p| p.back).collect::<Vec<_>>(), backs);
    assert_eq!(backs.len(), 2, "the laid-out page count is exact: {backs:?}");
    assert!(backs.iter().all(|b| b.is_some() && *b != Some(1000)), "the sheet was laid out into bands: {backs:?}");
    assert_eq!(n.questions.iter().map(|q| q.frame).collect::<Vec<_>>(), frames);
    let saved = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the saved stroke");
    assert_eq!(n.items()[saved].question, Some(first), "the assignment survives reopening");
    assert_eq!(n.items()[saved].bounds, bounds);
    std::fs::remove_dir_all(dir).unwrap();
}

/// Imports a generated sheet picture with room set as asked.
fn import_generated(dir: &Path, id: u64, sheet: &smartnotes::store::Bitmap, room: bool) -> Desk {
    smartnotes::store::save_picture(dir, id, sheet).unwrap();
    Desk::of(App::load(1200.0, 750.0, 2.0, dir), |a| {
        a.new_note();
        if !room {
            a.tap(Hit::Set(smartnotes::settings::Set::Room));
        }
        a.pages_ready(id, 1, "Generated worksheet");
    })
}

#[test]
fn an_unnumbered_import_keeps_its_print_and_explains_manual_question_boxes() {
    let dir = folder("worksheet-unnumbered-import");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = smartnotes::print::page(
        &[smartnotes::print::print(65., 200., 24., "Solve x + 2 = 3")],
        &[],
    );
    let d = import_generated(&dir, 1000, &sheet, true);
    let note = d.app.note().unwrap();
    assert_eq!(note.pages[0].back, Some(1000));
    assert!(note.questions.is_empty());
    assert_eq!(d.app.shown_toast(), Some("No questions found. Draw a box with the Question tool."));
    std::fs::remove_dir_all(dir).unwrap();
}

/// Dark pixels in each row: the print's fingerprint, row by row.
fn dark_rows(b: &smartnotes::store::Bitmap) -> Vec<u32> {
    (0..b.h)
        .map(|y| {
            (0..b.w)
                .filter(|&x| {
                    let p = &b.rgba[((y * b.w + x) * 4) as usize..];
                    (p[0] as u32 + p[1] as u32 + p[2] as u32) < 600
                })
                .count() as u32
        })
        .collect()
}

/// The non-blank rows of a picture's print, in order.
fn print_rows(b: &smartnotes::store::Bitmap) -> Vec<u32> {
    dark_rows(b).into_iter().filter(|n| *n > 0).collect()
}

fn cramped_sheet() -> smartnotes::store::Bitmap {
    smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 250., 24., "2. Solve x + 1 = 5"),
            smartnotes::print::print(65., 300., 24., "3. Solve x - 2 = 6"),
            smartnotes::print::print(65., 350., 24., "4. Solve x + 9 = 4"),
        ],
        &[],
    )
}

#[test]
fn a_cramped_sheet_imports_with_room_under_each_question() {
    let dir = folder("worksheet-room-import");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = cramped_sheet();
    let mut d = import_generated(&dir, 1000, &sheet, true);
    let n = d.app.note().unwrap();
    assert_eq!(n.alive().count(), 4, "every question is boxed");
    let frames: Vec<_> = n.alive().map(|q| n.questions[q].frame).collect();
    assert!(
        (0..frames.len()).all(|a| (a + 1..frames.len()).all(|b| !frames[a].overlaps(&frames[b]))),
        "the boxed cards do not overlap"
    );
    // Each box covers its print plus the working room, exactly as planned.
    let bands = smartnotes::room::plan(&sheet, true, smartnotes::room::ROOM_UNDER).expect("a safe layout");
    let found = smartnotes::find::found(&sheet, true);
    assert_eq!(bands.len(), 4);
    for (f, band) in frames.iter().zip(&bands) {
        let rel = f.y - smartnotes::model::page_rect(smartnotes::model::page_at(f.y)).y;
        assert!((rel - band.frame.y).abs() < 1.0 && (f.h - band.frame.h).abs() < 1.0, "the box is where the plan put it");
    }
    for (band, q) in bands.iter().zip(&found) {
        let room_below = band.frame.bottom() - band.dst_top - (q.print.bottom() - band.src_top);
        assert!((room_below - smartnotes::room::ROOM_UNDER).abs() < 2.0, "room under the print: {room_below}");
    }
    // The print survives untouched: every band's pixels, in source order,
    // are the source page's pixels (blank rows of the new layout aside).
    let mut laid = Vec::new();
    for p in &n.pages {
        let b = smartnotes::store::picture(&dir, p.back.expect("a laid-out band")).unwrap();
        laid.extend(print_rows(&b));
    }
    assert_eq!(laid, print_rows(&sheet), "no print moved within its band, and none was lost");
    // One undo takes back the pages and the boxes together; redo restores.
    let backs: Vec<_> = n.pages.iter().map(|p| p.back).collect();
    d.app.undo();
    let n = d.app.note().unwrap();
    assert_eq!((n.pages.len(), n.alive().count()), (1, 0));
    assert_eq!(n.pages[0].back, None, "back to the blank note the sheet arrived in");
    d.app.redo();
    let n = d.app.note().unwrap();
    assert_eq!(n.pages.iter().map(|p| p.back).collect::<Vec<_>>(), backs);
    assert_eq!(n.alive().count(), 4);
    d.wait(3.0);
    assert_eq!(d.app.wake(), None, "the app goes idle");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_two_column_sheet_keeps_its_page_as_it_was() {
    let dir = folder("worksheet-room-columns");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(600., 200., 24., "2. Solve x + 1 = 5"),
            smartnotes::print::print(65., 500., 24., "3. Solve x - 2 = 6"),
            smartnotes::print::print(600., 500., 24., "4. Solve x + 9 = 4"),
        ],
        &[],
    );
    let d = import_generated(&dir, 1000, &sheet, true);
    let n = d.app.note().unwrap();
    assert_eq!(n.pages.len(), 1, "columns are not split");
    assert_eq!(n.pages[0].back, Some(1000));
    assert_eq!(
        n.alive().map(|q| n.questions[q].frame).collect::<Vec<_>>(),
        smartnotes::find::questions(&sheet, true),
        "the boxes are the plain boxes"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn room_turned_off_imports_the_page_as_it_was() {
    let dir = folder("worksheet-room-off");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = cramped_sheet();
    let d = import_generated(&dir, 1000, &sheet, false);
    let n = d.app.note().unwrap();
    assert_eq!(n.pages.len(), 1);
    assert_eq!(n.pages[0].back, Some(1000));
    assert_eq!(
        n.alive().map(|q| n.questions[q].frame).collect::<Vec<_>>(),
        smartnotes::find::questions(&sheet, true),
        "turning room off imports exactly as before"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn room_defaults_on_for_a_shelf_saved_before_it() {
    let dir = folder("worksheet-room-default");
    let mut app = App::load(1200.0, 750.0, 2.0, &dir);
    app.save();
    let shelf = dir.join("library.json");
    let text = std::fs::read_to_string(&shelf).unwrap().replace("\"room\":true,", "");
    std::fs::write(&shelf, text).unwrap();
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    assert!(app.shelf.prefs.room, "a shelf from before the setting defaults to room on");
    std::fs::remove_dir_all(dir).unwrap();
}

/// A shelf file can hold pen sizes that are not in the trays; loading keeps
/// them in range instead of panicking on the first stroke with each tool.
#[test]
fn saved_pen_sizes_outside_the_trays_are_tidied_at_load() {
    let dir = folder("bad-kit");
    std::fs::create_dir_all(&dir).unwrap();
    let mut shelf = smartnotes::store::Shelf::default();
    shelf.kit.sizes = [9, 1, 2, 2];
    shelf.kit.marker_size = 9;
    shelf.kit.rub_size = 9;
    shelf.kit.words = 9;
    shelf.prefs.pens = vec![smartnotes::settings::Saved { nib: Nib::Ball, color: smartnotes::theme::INK, size: 9 }];
    smartnotes::store::save_shelf(&dir, &shelf).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    let kit = d.app.shelf.kit;
    assert!(kit.sizes.iter().all(|&s| (s as usize) < smartnotes::app::SIZES.len()), "{:?}", kit.sizes);
    assert!((kit.marker_size as usize) < smartnotes::app::MARKER_SIZES.len());
    assert!((kit.rub_size as usize) < smartnotes::app::RUB_SIZES.len());
    assert!((kit.words as usize) < smartnotes::app::WORD_SIZES.len());
    assert!((d.app.shelf.prefs.pens[0].size as usize) < smartnotes::app::SIZES.len(), "a saved pen is tidied too");
    // Every tool that reads a saved size can draw.
    d.app.tap(Hit::UsePen(0));
    d.drag(Kind::Pen, [400.0, 420.0], [500.0, 420.0]);
    d.app.tap(Hit::Tool(Tool::Pen));
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.app.tap(Hit::Tool(Tool::Marker));
    d.drag(Kind::Pen, [400.0, 350.0], [500.0, 350.0]);
    d.app.tap(Hit::Tool(Tool::Eraser));
    d.drag(Kind::Pen, [400.0, 320.0], [500.0, 320.0]);
    d.app.tap(Hit::Tool(Tool::Words));
    d.tap(300.0, 300.0);
    d.write("ok");
    d.app.key('\u{1b}');
    d.wait(0.5);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn add_room_opens_space_below_one_question_and_one_undo_takes_it_back() {
    let dir = folder("worksheet-add-room");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = cramped_sheet();
    let mut d = import_generated(&dir, 1000, &sheet, false);
    d.wait(0.5);
    let (q1, q2) = (d.app.note().unwrap().alive().next().unwrap(), d.app.note().unwrap().alive().nth(1).unwrap());
    // Ink in the second question, assigned to it.
    let f2 = d.app.note().unwrap().questions[q2].frame;
    let (a, b) = (screen(&d, f2.x + 30.0, f2.y + 12.0), screen(&d, f2.x + 160.0, f2.y + 12.0));
    d.drag(Kind::Pen, a, b);
    let (frames, ink_bounds, pages) = {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the stroke");
        assert_eq!(n.items()[item].question, Some(q2));
        (n.questions.iter().map(|q| q.frame).collect::<Vec<_>>(), n.items()[item].bounds, n.pages.iter().map(|p| p.back).collect::<Vec<_>>())
    };
    let ink_item = d.app.note().unwrap().items().iter().rposition(|s| s.alive && s.is_writing()).unwrap();
    d.app.tap(Hit::Question(q1));
    d.wait(3.0);
    d.press(Hit::QuestionRoom(q1));
    {
        let n = d.app.note().unwrap();
        assert!((n.questions[q1].frame.h - frames[q1].h - smartnotes::room::ROOM_STEP).abs() < 1.0, "the box grows by the press");
        for q in [q2, 2, 3] {
            assert!((n.questions[q].frame.y - frames[q].y - smartnotes::room::ROOM_STEP).abs() < 1.0, "everything below moves down: q{q} {} -> {}", frames[q].y, n.questions[q].frame.y);
            assert_eq!(n.questions[q].frame.x, frames[q].x);
        }
        for q in [q2, 2] {
            assert_eq!(n.questions[q].frame.h, frames[q].h);
        }
        assert!(n.questions[3].frame.h <= frames[3].h, "the last box, which ran to the foot of the page, is clamped at the edge instead of leaving its print");
        assert!((n.items()[ink_item].bounds.y - ink_bounds.y - smartnotes::room::ROOM_STEP).abs() < 1.0, "the ink below moves with its print");
        // Nothing below the cut needs a new page: every print row stays
        // on this page (the last box is clamped, its print well above
        // the split line), so no blank page is appended.
        assert_eq!(n.pages.len(), 1, "no spurious page when nothing flows");
        assert_ne!(n.pages[0].back, Some(1000));
        // The print itself is untouched: both new pictures together hold
        // the source page's print rows, in order.
        let mut laid = Vec::new();
        for p in &n.pages {
            laid.extend(print_rows(&smartnotes::store::picture(&dir, p.back.unwrap()).unwrap()));
        }
        assert_eq!(laid, print_rows(&sheet));
    }
    let after: Vec<_> = d.app.note().unwrap().pages.iter().map(|p| p.back).collect();
    d.app.undo();
    {
        let n = d.app.note().unwrap();
        assert_eq!(n.questions.iter().map(|q| q.frame).collect::<Vec<_>>(), frames, "one undo restores the boxes exactly");
        assert_eq!(n.items()[ink_item].bounds, ink_bounds);
        assert_eq!(n.pages.iter().map(|p| p.back).collect::<Vec<_>>(), pages);
    }
    d.app.redo();
    assert_eq!(d.app.note().unwrap().pages.iter().map(|p| p.back).collect::<Vec<_>>(), after);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_grip_never_touches_another_box() {
    // Every grip, on every note the app starts with, stays clear of every
    // other question's box, so a stroke in that box is always its ink.
    let dir = folder("grip-clear");
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    let mut grips = 0;
    for n in &app.notes {
        for q in n.alive() {
            if let Some(grip) = smartnotes::room::grow_handle(n, q) {
                grips += 1;
                for o in n.alive().filter(|&o| o != q) {
                    assert!(!n.questions[o].frame.overlaps(&grip), "grip of {q} over box {o}");
                }
            }
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
    // A generously spaced sheet still shows its grips.
    let dir = folder("grip-clear-sheet");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 600., 24., "2. Solve x + 1 = 5"),
        ],
        &[],
    );
    let mut d = import_generated(&dir, 1000, &sheet, true);
    d.wait(0.5);
    let n = d.app.note().unwrap();
    let q1 = n.alive().next().unwrap();
    assert!(smartnotes::room::grow_handle(n, q1).is_some(), "{grips} sample grips");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_stroke_on_the_grip_that_does_not_drag_down_says_so() {
    let dir = folder("grip-sideways");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 600., 24., "2. Solve x + 1 = 5"),
        ],
        &[],
    );
    let mut d = import_generated(&dir, 1000, &sheet, true);
    d.wait(0.5);
    let q1 = d.app.note().unwrap().alive().next().unwrap();
    let f1 = d.app.note().unwrap().questions[q1].frame;
    let grip = smartnotes::room::grow_handle(d.app.note().unwrap(), q1).expect("a grip");
    let (cx, cy) = (grip.x + grip.w / 2.0, grip.y + grip.h / 2.0);
    // Sideways, then up into the box: neither grows it, and neither is
    // dropped without a word.
    for (dx, dy) in [(-30.0, 0.0), (0.0, -100.0)] {
        let (a, b) = (screen(&d, cx, cy), screen(&d, cx + dx, cy + dy));
        d.drag(Kind::Pen, a, b);
        let n = d.app.note().unwrap();
        assert_eq!(n.questions[q1].frame, f1, "the box keeps its size");
        assert_eq!(n.items().iter().filter(|s| s.alive && s.is_writing()).count(), 0);
        assert_eq!(d.app.shown_toast(), Some("Drag the grip down to make room."));
        d.wait(3.0);
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn dragging_the_grow_handle_opens_room() {
    let dir = folder("worksheet-drag-room");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 600., 24., "2. Solve x + 1 = 5"),
            smartnotes::print::print(65., 1000., 24., "3. Solve x - 2 = 6"),
        ],
        &[],
    );
    let mut d = import_generated(&dir, 1000, &sheet, true);
    d.wait(0.5);
    let (q1, q2) = (d.app.note().unwrap().alive().next().unwrap(), d.app.note().unwrap().alive().nth(1).unwrap());
    let f1 = d.app.note().unwrap().questions[q1].frame;
    let f2y = d.app.note().unwrap().questions[q2].frame.y;
    // The grip sits just below the box, at its right margin, outside the
    // writing area. Dragging it down 150 units opens room on release:
    // mid-drag only a preview shows, so nothing is laid out per move.
    let grip = smartnotes::room::grow_handle(d.app.note().unwrap(), q1).expect("a visible grip below the first box");
    assert!(grip.y >= f1.bottom(), "the grip is outside the box, below its edge: {grip:?} vs {f1:?}");
    let (a, b) = (
        screen(&d, grip.x + grip.w / 2.0, grip.y + grip.h / 2.0),
        screen(&d, grip.x + grip.w / 2.0, grip.y + grip.h / 2.0 + 150.0),
    );
    let before = d.app.note().unwrap().keep();
    d.send(1, Kind::Pen, Phase::Down, a[0], a[1]);
    d.send(1, Kind::Pen, Phase::Move, b[0], b[1]);
    assert_eq!(d.app.note().unwrap().questions[q1].frame, f1, "no layout while the grip travels");
    assert_eq!(format!("{:?}", d.app.note().unwrap().keep()), format!("{before:?}"), "nothing changed mid-drag");
    d.send(1, Kind::Pen, Phase::Up, b[0], b[1]);
    {
        let n = d.app.note().unwrap();
        let grown = n.questions[q1].frame;
        assert!((grown.h - f1.h - 150.0).abs() < 3.0, "the box grows by the drag: {} -> {}", f1.h, grown.h);
        assert!((n.questions[q2].frame.y - f2y - 150.0).abs() < 3.0, "what is below moves down with it");
        assert_eq!(n.items().iter().filter(|s| s.alive && s.is_writing()).count(), 0, "no ink was drawn");
    }
    d.app.undo();
    assert_eq!(d.app.note().unwrap().questions[q1].frame, f1, "one undo restores it exactly");
    d.app.redo();
    assert!((d.app.note().unwrap().questions[q1].frame.h - f1.h - 150.0).abs() < 3.0, "redo grows it again");
    d.app.undo();
    // A stroke on the bottom edge itself is ink, never a grow: dragging
    // up from the edge belongs to the box and pushes nothing down.
    let a = screen(&d, f1.x + 120.0, f1.bottom());
    let b = screen(&d, f1.x + 120.0, f1.bottom() - 30.0);
    d.drag(Kind::Pen, a, b);
    {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the upward stroke is ink");
        assert_eq!(n.items()[item].question, Some(q1), "ink drawn up from the edge belongs to the box");
        assert_eq!(n.questions[q2].frame.y, f2y, "no room opened below");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn spreading_fingers_astride_a_worksheet_edge_opens_room_under_it() {
    let dir = folder("pinch-open");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = roomy_sheet();
    let mut d = import_generated(&dir, 1000, &sheet, true);
    let notes = d.app.note().unwrap().clone();
    let alive: Vec<usize> = notes.alive().collect();
    let (f1, f2) = (notes.questions[alive[0]].frame, notes.questions[alive[1]].frame);
    // Pan the first box's bottom edge to mid-screen (it starts under the
    // top bar at fit zoom), slowly, so the fingers land clear of chrome.
    let edge = screen(&d, f1.x + 200.0, f1.bottom());
    let dy = 375.0 - edge[1];
    if dy.abs() > 1.0 {
        d.send(1, Kind::Finger, Phase::Down, 600.0, 375.0);
        for k in 1..=10 {
            let t = k as f32 / 10.0;
            d.send(1, Kind::Finger, Phase::Move, 600.0, 375.0 + dy * t);
            d.wait(0.03);
        }
        d.wait(0.2);
        d.send(1, Kind::Finger, Phase::Up, 600.0, 375.0 + dy);
        d.wait(0.5);
    }
    // Ink under the second question, to see it carried down untouched.
    let a0 = screen(&d, f2.x + 80.0, f2.y + 90.0);
    let a1 = screen(&d, f2.x + 260.0, f2.y + 110.0);
    d.send(9, Kind::Pen, Phase::Down, a0[0], a0[1]);
    d.send(9, Kind::Pen, Phase::Move, a0[0], a0[1]);
    d.send(9, Kind::Pen, Phase::Move, a1[0], a1[1]);
    d.send(9, Kind::Pen, Phase::Up, a1[0], a1[1]);
    d.app.frame(d.t);
    let frames = |d: &Desk| d.app.note().unwrap().questions.iter().map(|q| (q.frame.x, q.frame.y, q.frame.w, q.frame.h)).collect::<Vec<_>>();
    let before = frames(&d);
    let ink_before = d.app.note().unwrap().items()[0].bounds;
    assert!(ink_before.w > 0.0 && ink_before.h > 0.0, "the pen wrote");
    let kept = format!("{:?}", d.app.note().unwrap().keep());
    let pages_before: Vec<Option<u64>> = d.app.note().unwrap().pages.iter().map(|p| p.back).collect();
    let z = d.app.scene.camera.zoom;
    assert!(z > 0.0);
    // Fingers are palms while the pen is fresh: let that moment pass.
    d.wait(0.8);
    // One finger in the first question, one below its bottom edge.
    let a = screen(&d, f1.x + 200.0, f1.bottom() - 40.0);
    let b = screen(&d, f1.x + 200.0, f1.bottom() + 40.0);
    let (a2, b2) = ([a[0], a[1] - 30.0], [b[0], b[1] + 130.0]);
    d.send(1, Kind::Finger, Phase::Down, a[0], a[1]);
    d.send(2, Kind::Finger, Phase::Down, b[0], b[1]);
    for k in 1..=3 {
        let t = k as f32 / 3.0;
        d.send(1, Kind::Finger, Phase::Move, a[0], a[1] - 30.0 * t);
        d.send(2, Kind::Finger, Phase::Move, b[0], b[1] + 130.0 * t);
    }
    // Mid-spread the page itself is untouched: only a preview is shown.
    assert_eq!(format!("{:?}", d.app.note().unwrap().keep()), kept, "nothing opens while the fingers spread");
    assert_eq!(d.app.scene.camera.zoom, z, "a claimed spread does not zoom");
    d.send(1, Kind::Finger, Phase::Up, a2[0], a2[1]);
    d.send(2, Kind::Finger, Phase::Up, b2[0], b2[1]);
    d.app.frame(d.t);
    let extra = 160.0 / z;
    let grown = frames(&d);
    let g1 = d.app.note().unwrap().questions[alive[0]].frame;
    let g2 = d.app.note().unwrap().questions[alive[1]].frame;
    assert!((g1.y - f1.y).abs() < 0.01 && (g1.x - f1.x).abs() < 0.01 && (g1.w - f1.w).abs() < 0.01, "above the cut stays put");
    assert!((g1.h - f1.h - extra).abs() < 2.0, "the first box opened by the spread: {} vs {}", g1.h - f1.h, extra);
    assert!((g2.y - f2.y - extra).abs() < 2.0 && (g2.x - f2.x).abs() < 0.01 && (g2.h - f2.h).abs() < 0.01, "below the cut moves by the spread");
    let ink = d.app.note().unwrap().items()[0].bounds;
    assert!((ink.y - ink_before.y - extra).abs() < 2.0 && (ink.x - ink_before.x).abs() < 0.01, "ink below the cut rides down");
    let pages_after: Vec<Option<u64>> = d.app.note().unwrap().pages.iter().map(|p| p.back).collect();
    assert_ne!(pages_after[0], Some(1000), "the printed page was split at the cut");
    let joined: Vec<u32> = d.app.note().unwrap().pages.iter().filter_map(|p| p.back).flat_map(|id| print_rows(&smartnotes::store::picture(&dir, id).unwrap())).collect();
    assert_eq!(joined, print_rows(&sheet), "no print lost or doubled");
    d.wait(1.5);
    assert!(d.app.wake().is_none(), "settled idle after opening");
    // Persistence: the opened room is still there after a reopen.
    d.app.save();
    let again = App::load(1200.0, 750.0, 2.0, &dir);
    assert!(again.notes.iter().any(|n| n.questions.iter().map(|q| (q.frame.x, q.frame.y, q.frame.w, q.frame.h)).collect::<Vec<_>>() == grown), "opened room reopens");
    // One undo step takes the whole opening back; redo puts it again.
    d.app.undo();
    assert_eq!(frames(&d), before, "one undo closes the opening exactly");
    assert_eq!(d.app.note().unwrap().pages.iter().map(|p| p.back).collect::<Vec<_>>(), pages_before);
    d.app.redo();
    assert_eq!(frames(&d), grown, "redo reopens exactly");
    assert_eq!(d.app.note().unwrap().pages.iter().map(|p| p.back).collect::<Vec<_>>(), pages_after);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A roomy worksheet for the pinch tests: the desk, the first two boxes
/// as (x, y, w, h), the alive question indexes, and its directory.
type PinchSheet = (Desk, [(f32, f32, f32, f32); 2], Vec<usize>, std::path::PathBuf);

fn pinch_sheet(name: &str) -> PinchSheet {
    let dir = folder(name);
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = roomy_sheet();
    let mut d = import_generated(&dir, 1000, &sheet, true);
    let notes = d.app.note().unwrap().clone();
    let alive: Vec<usize> = notes.alive().collect();
    let frames = [alive[0], alive[1]].map(|q| {
        let f = notes.questions[q].frame;
        (f.x, f.y, f.w, f.h)
    });
    // Pan the first box's bottom edge to mid-screen (it starts under the
    // top bar at fit zoom), slowly, so the fingers land clear of chrome.
    let edge = screen(&d, frames[0].0 + 200.0, frames[0].1 + frames[0].3);
    let dy = 375.0 - edge[1];
    if dy.abs() > 1.0 {
        d.send(1, Kind::Finger, Phase::Down, 600.0, 375.0);
        for k in 1..=10 {
            let t = k as f32 / 10.0;
            d.send(1, Kind::Finger, Phase::Move, 600.0, 375.0 + dy * t);
            d.wait(0.03);
        }
        d.wait(0.2);
        d.send(1, Kind::Finger, Phase::Up, 600.0, 375.0 + dy);
        d.wait(0.5);
    }
    (d, frames, alive, dir)
}

fn frame_tuples(d: &Desk) -> Vec<(f32, f32, f32, f32)> {
    d.app.note().unwrap().questions.iter().map(|q| (q.frame.x, q.frame.y, q.frame.w, q.frame.h)).collect()
}

#[test]
fn pinch_in_and_sideways_spreads_still_zoom_over_a_worksheet_edge() {
    let (mut d, [f1, _], _, dir) = pinch_sheet("pinch-zoom");
    let before = frame_tuples(&d);
    let z0 = d.app.scene.camera.zoom;
    let a = screen(&d, f1.0 + 200.0, f1.1 + f1.3 - 40.0);
    let b = screen(&d, f1.0 + 200.0, f1.1 + f1.3 + 40.0);
    // Fingers closing, astride the edge: zoom out, and no room opened.
    pinch(&mut d, a, [a[0], a[1] + 15.0], b, [b[0], b[1] - 15.0], 4, 0.0);
    assert!(d.app.scene.camera.zoom < z0 * 0.75, "pinching shut zooms out");
    assert_eq!(frame_tuples(&d), before, "pinching shut opens nothing");
    // Fingers parting sideways across the edge: zoom in, no room opened.
    let zm = d.app.scene.camera.zoom;
    let a = screen(&d, f1.0 + 200.0, f1.1 + f1.3 - 40.0);
    let b = screen(&d, f1.0 + 200.0, f1.1 + f1.3 + 40.0);
    pinch(&mut d, a, [a[0] - 80.0, a[1]], b, [b[0] + 80.0, b[1]], 4, 0.0);
    assert!(d.app.scene.camera.zoom > zm * 1.5, "a sideways spread zooms");
    assert_eq!(frame_tuples(&d), before, "a sideways spread opens nothing");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_vertical_spread_inside_a_question_still_zooms() {
    let (mut d, [f1, _], _, dir) = pinch_sheet("pinch-inside");
    let before = frame_tuples(&d);
    let z0 = d.app.scene.camera.zoom;
    // Both fingers well inside the first box: ordinary zoom.
    let a = screen(&d, f1.0 + 200.0, f1.1 + f1.3 - 160.0);
    let b = screen(&d, f1.0 + 200.0, f1.1 + f1.3 - 40.0);
    pinch(&mut d, a, [a[0], a[1] - 60.0], b, [b[0], b[1] + 60.0], 6, 0.0);
    assert!(d.app.scene.camera.zoom > z0 * 1.3, "the spread zooms");
    assert_eq!(frame_tuples(&d), before, "and opens no room");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn pinching_in_reading_mode_still_zooms() {
    let (mut d, [f1, _], _, dir) = pinch_sheet("pinch-reading");
    d.app.tap(Hit::ReadMode);
    assert!(d.app.reading);
    let before = frame_tuples(&d);
    let z0 = d.app.scene.camera.zoom;
    let a = screen(&d, f1.0 + 200.0, f1.1 + f1.3 - 40.0);
    let b = screen(&d, f1.0 + 200.0, f1.1 + f1.3 + 40.0);
    pinch(&mut d, a, [a[0], a[1] - 40.0], b, [b[0], b[1] + 80.0], 6, 0.0);
    assert!(d.app.scene.camera.zoom > z0 * 1.2, "reading zooms as before");
    assert_eq!(frame_tuples(&d), before, "reading opens no room");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_slow_small_spread_snaps_back_without_a_step() {
    let (mut d, [f1, _], _, dir) = pinch_sheet("pinch-small");
    let before = frame_tuples(&d);
    let pages: Vec<Option<u64>> = d.app.note().unwrap().pages.iter().map(|p| p.back).collect();
    let steps = d.app.note().unwrap().done.len();
    let z0 = d.app.scene.camera.zoom;
    let a = screen(&d, f1.0 + 200.0, f1.1 + f1.3 - 40.0);
    let b = screen(&d, f1.0 + 200.0, f1.1 + f1.3 + 40.0);
    // A gentle spread, well short of half of one Add-room step.
    pinch(&mut d, a, [a[0], a[1] - 48.0], b, [b[0], b[1] + 32.0], 16, 0.08);
    assert_eq!(frame_tuples(&d), before, "the small spread folds shut");
    assert_eq!(d.app.note().unwrap().pages.iter().map(|p| p.back).collect::<Vec<_>>(), pages);
    assert_eq!(d.app.note().unwrap().done.len(), steps, "no undo step was spent");
    assert_eq!(d.app.scene.camera.zoom, z0, "a claimed spread does not zoom");
    d.wait(1.0);
    assert!(d.app.wake().is_none(), "settled idle after folding shut");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_fast_flick_opens_room_below_a_question() {
    let (mut d, [f1, _], alive, dir) = pinch_sheet("pinch-flick");
    let before = frame_tuples(&d);
    let z = d.app.scene.camera.zoom;
    let a = screen(&d, f1.0 + 200.0, f1.1 + f1.3 - 40.0);
    let b = screen(&d, f1.0 + 200.0, f1.1 + f1.3 + 40.0);
    // Less than half of one Add-room step, but thrown open fast.
    pinch(&mut d, a, [a[0], a[1] - 25.0], b, [b[0], b[1] + 50.0], 5, 0.0);
    let extra = 75.0 / z;
    let g1 = d.app.note().unwrap().questions[alive[0]].frame;
    assert!((g1.h - f1.3 - extra).abs() < 3.0, "the flick opened {} of space: {} vs {}", extra, g1.h - f1.3, extra);
    d.app.undo();
    assert_eq!(frame_tuples(&d), before, "one undo puts the flicked room back");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn cancelling_a_claimed_pinch_opens_nothing() {
    let (mut d, [f1, _], _, dir) = pinch_sheet("pinch-cancel");
    let before = frame_tuples(&d);
    let steps = d.app.note().unwrap().done.len();
    let z0 = d.app.scene.camera.zoom;
    let a = screen(&d, f1.0 + 200.0, f1.1 + f1.3 - 40.0);
    let b = screen(&d, f1.0 + 200.0, f1.1 + f1.3 + 40.0);
    d.send(1, Kind::Finger, Phase::Down, a[0], a[1]);
    d.send(2, Kind::Finger, Phase::Down, b[0], b[1]);
    for k in 1..=3 {
        let t = k as f32 / 3.0;
        d.send(1, Kind::Finger, Phase::Move, a[0], a[1] - 20.0 * t);
        d.send(2, Kind::Finger, Phase::Move, b[0], b[1] + 40.0 * t);
    }
    d.send(1, Kind::Finger, Phase::Cancel, a[0], a[1] - 20.0);
    d.send(2, Kind::Finger, Phase::Up, b[0], b[1] + 40.0);
    d.app.frame(d.t);
    assert_eq!(frame_tuples(&d), before, "a cancelled spread opens nothing");
    assert_eq!(d.app.note().unwrap().done.len(), steps);
    assert_eq!(d.app.scene.camera.zoom, z0);
    d.wait(1.0);
    assert!(d.app.wake().is_none(), "settled idle after cancelling");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_third_finger_lets_the_opening_go_and_keeps_the_zoom() {
    let (mut d, [f1, _], _, dir) = pinch_sheet("pinch-third");
    let before = frame_tuples(&d);
    let steps = d.app.note().unwrap().done.len();
    let z0 = d.app.scene.camera.zoom;
    let a = screen(&d, f1.0 + 200.0, f1.1 + f1.3 - 40.0);
    let b = screen(&d, f1.0 + 200.0, f1.1 + f1.3 + 40.0);
    d.send(1, Kind::Finger, Phase::Down, a[0], a[1]);
    d.send(2, Kind::Finger, Phase::Down, b[0], b[1]);
    for k in 1..=3 {
        let t = k as f32 / 3.0;
        d.send(1, Kind::Finger, Phase::Move, a[0], a[1] - 20.0 * t);
        d.send(2, Kind::Finger, Phase::Move, b[0], b[1] + 40.0 * t);
    }
    let c = screen(&d, f1.0 + 400.0, f1.1 + 10.0);
    d.send(3, Kind::Finger, Phase::Down, c[0], c[1]);
    d.send(1, Kind::Finger, Phase::Move, a[0], a[1] - 50.0);
    d.send(2, Kind::Finger, Phase::Move, b[0], b[1] + 80.0);
    d.send(3, Kind::Finger, Phase::Up, c[0], c[1]);
    d.send(1, Kind::Finger, Phase::Up, a[0], a[1] - 50.0);
    d.send(2, Kind::Finger, Phase::Up, b[0], b[1] + 80.0);
    d.app.frame(d.t);
    assert_eq!(frame_tuples(&d), before, "the third finger let the opening go");
    assert_eq!(d.app.scene.camera.zoom, z0, "and no zoom slipped in");
    assert_eq!(d.app.note().unwrap().done.len(), steps);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn an_undecided_pinch_that_lingers_is_handed_back_to_zoom() {
    let (mut d, [f1, _], _, dir) = pinch_sheet("pinch-linger");
    let before = frame_tuples(&d);
    let z0 = d.app.scene.camera.zoom;
    let a = screen(&d, f1.0 + 200.0, f1.1 + f1.3 - 40.0);
    let b = screen(&d, f1.0 + 200.0, f1.1 + f1.3 + 40.0);
    d.send(1, Kind::Finger, Phase::Down, a[0], a[1]);
    d.send(2, Kind::Finger, Phase::Down, b[0], b[1]);
    // A small diagonal wiggle: inside the slop, still undecided.
    for k in 1..=2 {
        let o = 1.5 * k as f32;
        d.send(1, Kind::Finger, Phase::Move, a[0] + o, a[1] + o);
        d.send(2, Kind::Finger, Phase::Move, b[0] - o, b[1] - o);
    }
    assert_eq!(d.app.scene.camera.zoom, z0, "zoom was held back while undecided");
    d.wait(0.25);
    // One more wiggle after the breath: the gesture becomes zoom.
    d.send(1, Kind::Finger, Phase::Move, a[0] + 2.0, a[1] + 2.0);
    d.send(2, Kind::Finger, Phase::Move, b[0] - 2.0, b[1] - 2.0);
    d.app.frame(d.t);
    assert!(d.app.scene.camera.zoom < z0 * 0.98, "the lingered gesture zoomed: {} vs {}", d.app.scene.camera.zoom, z0);
    // Zoom on a little, so the lift is no tap, and put the fingers down.
    d.send(1, Kind::Finger, Phase::Move, a[0] - 10.0, a[1] - 10.0);
    d.send(2, Kind::Finger, Phase::Move, b[0] + 10.0, b[1] + 10.0);
    d.send(1, Kind::Finger, Phase::Up, a[0] - 10.0, a[1] - 10.0);
    d.send(2, Kind::Finger, Phase::Up, b[0] + 10.0, b[1] + 10.0);
    assert_eq!(frame_tuples(&d), before, "and opened no room");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn the_pen_writes_before_and_through_a_pinch() {
    let (mut d, [f1, _], alive, dir) = pinch_sheet("pinch-pen");
    // Ink in the first question, above the edge the fingers will pull.
    let p0 = screen(&d, f1.0 + 80.0, f1.1 + 40.0);
    let p1 = screen(&d, f1.0 + 260.0, f1.1 + 60.0);
    d.send(9, Kind::Pen, Phase::Down, p0[0], p0[1]);
    d.send(9, Kind::Pen, Phase::Move, p1[0], p1[1]);
    d.send(9, Kind::Pen, Phase::Up, p1[0], p1[1]);
    d.app.frame(d.t);
    assert_eq!(d.app.note().unwrap().items().len(), 1);
    assert_eq!(d.app.note().unwrap().items()[0].question, Some(alive[0]), "the ink belongs to the first question");
    let ink = d.app.note().unwrap().items()[0].bounds;
    // Fingers are palms while the pen is fresh: let that moment pass.
    d.wait(0.8);
    // Opening room under that question carries the box, not the ink above the cut.
    let a = screen(&d, f1.0 + 200.0, f1.1 + f1.3 - 40.0);
    let b = screen(&d, f1.0 + 200.0, f1.1 + f1.3 + 40.0);
    pinch(&mut d, a, [a[0], a[1] - 30.0], b, [b[0], b[1] + 130.0], 10, 0.0);
    let after = frame_tuples(&d);
    assert!(after[0].3 > f1.3 + 100.0, "the spread opened room under the inked question");
    assert_eq!(d.app.note().unwrap().items()[0].bounds, ink, "ink above the cut did not move");
    assert_eq!(d.app.note().unwrap().items()[0].question, Some(alive[0]));
    // A pen stroke begun while fingers are spreading takes over: the ink
    // lands, nothing opens, and no zoom happens.
    let z0 = d.app.scene.camera.zoom;
    let (a, b) = (screen(&d, f1.0 + 200.0, f1.1 + after[0].3 - 40.0), screen(&d, f1.0 + 200.0, f1.1 + after[0].3 + 40.0));
    d.send(1, Kind::Finger, Phase::Down, a[0], a[1]);
    d.send(2, Kind::Finger, Phase::Down, b[0], b[1]);
    d.send(1, Kind::Finger, Phase::Move, a[0], a[1] - 30.0);
    d.send(2, Kind::Finger, Phase::Move, b[0], b[1] + 30.0);
    let q0 = screen(&d, f1.0 + 500.0, f1.1 + 30.0);
    let q1 = screen(&d, f1.0 + 650.0, f1.1 + 50.0);
    d.send(9, Kind::Pen, Phase::Down, q0[0], q0[1]);
    d.send(9, Kind::Pen, Phase::Move, q1[0], q1[1]);
    d.send(9, Kind::Pen, Phase::Up, q1[0], q1[1]);
    d.send(1, Kind::Finger, Phase::Up, a[0], a[1] - 30.0);
    d.send(2, Kind::Finger, Phase::Up, b[0], b[1] + 30.0);
    d.app.frame(d.t);
    assert_eq!(d.app.note().unwrap().items().len(), 2, "the pen wrote through the pinch");
    assert_eq!(frame_tuples(&d), after, "the interrupted spread opened nothing");
    assert_eq!(d.app.scene.camera.zoom, z0, "and did not zoom");
    d.wait(3.0);
    assert!(d.app.wake().is_none(), "settled idle");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_replacement_finger_cannot_complete_the_old_pinch() {
    let (mut d, [frame, _], _, dir) = pinch_sheet("pinch-replacement");
    let before = frame_tuples(&d);
    let upper = screen(&d, frame.0 + 200.0, frame.1 + frame.3 - 40.0);
    let lower = screen(&d, frame.0 + 200.0, frame.1 + frame.3 + 40.0);
    d.send(1, Kind::Finger, Phase::Down, upper[0], upper[1]);
    d.send(2, Kind::Finger, Phase::Down, lower[0], lower[1]);
    d.send(1, Kind::Finger, Phase::Up, upper[0], upper[1]);
    d.send(3, Kind::Finger, Phase::Down, upper[0], upper[1]);
    d.send(2, Kind::Finger, Phase::Move, lower[0], lower[1] + 80.0);
    d.send(2, Kind::Finger, Phase::Move, lower[0], lower[1] + 160.0);
    d.send(2, Kind::Finger, Phase::Up, lower[0], lower[1] + 160.0);
    d.send(3, Kind::Finger, Phase::Up, upper[0], upper[1]);
    assert_eq!(frame_tuples(&d), before);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_held_undecided_pinch_does_not_undo_ink_on_release() {
    let (mut d, [frame, _], _, dir) = pinch_sheet("pinch-hold-release");
    let start = screen(&d, frame.0 + 80.0, frame.1 + 40.0);
    let end = screen(&d, frame.0 + 260.0, frame.1 + 60.0);
    d.drag(Kind::Pen, start, end);
    d.wait(0.8);
    let upper = screen(&d, frame.0 + 360.0, frame.1 + frame.3 - 40.0);
    let lower = screen(&d, frame.0 + 360.0, frame.1 + frame.3 + 40.0);
    d.send(1, Kind::Finger, Phase::Down, upper[0], upper[1]);
    d.send(2, Kind::Finger, Phase::Down, lower[0], lower[1]);
    d.send(2, Kind::Finger, Phase::Move, lower[0], lower[1] + 2.0);
    d.wait(0.18);
    d.send(1, Kind::Finger, Phase::Up, upper[0], upper[1]);
    d.send(2, Kind::Finger, Phase::Up, lower[0], lower[1] + 2.0);
    assert_eq!(d.app.note().unwrap().live_items().count(), 1);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_spent_finger_cannot_zoom_with_a_new_pinch_partner() {
    let (mut d, [frame, _], _, dir) = pinch_sheet("pinch-spent-finger");
    let upper = screen(&d, frame.0 + 200.0, frame.1 + frame.3 - 40.0);
    let lower = screen(&d, frame.0 + 200.0, frame.1 + frame.3 + 40.0);
    let zoom = d.app.scene.camera.zoom;
    d.send(1, Kind::Finger, Phase::Down, upper[0], upper[1]);
    d.send(2, Kind::Finger, Phase::Down, lower[0], lower[1]);
    d.send(1, Kind::Finger, Phase::Move, upper[0], upper[1] - 30.0);
    d.send(2, Kind::Finger, Phase::Move, lower[0], lower[1] + 130.0);
    d.send(1, Kind::Finger, Phase::Up, upper[0], upper[1] - 30.0);
    assert!(frame_tuples(&d)[0].3 > frame.3, "the opening settled");
    d.send(3, Kind::Finger, Phase::Down, lower[0] + 80.0, lower[1] + 130.0);
    d.send(3, Kind::Finger, Phase::Move, lower[0] + 160.0, lower[1] + 130.0);
    d.send(2, Kind::Finger, Phase::Up, lower[0], lower[1] + 130.0);
    d.send(3, Kind::Finger, Phase::Up, lower[0] + 160.0, lower[1] + 130.0);
    d.app.frame(d.t);
    assert_eq!(d.app.scene.camera.zoom, zoom);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_pen_starting_on_unchecked_ink_interrupts_an_opening_pinch() {
    let (mut d, [frame, _], questions, dir) = pinch_sheet("pinch-pen-on-ink");
    let existing_start = screen(&d, frame.0 + 80.0, frame.1 + 80.0);
    let existing_end = screen(&d, frame.0 + 260.0, frame.1 + 90.0);
    d.drag(Kind::Pen, existing_start, existing_end);
    d.wait(0.8);
    let before = frame_tuples(&d);
    let [x, y] = d.app.place(Hit::LiveStep(questions[0], 0)).expect("unchecked line is visible");
    let upper = screen(&d, frame.0 + 360.0, frame.1 + frame.3 - 40.0);
    let lower = screen(&d, frame.0 + 360.0, frame.1 + frame.3 + 40.0);
    d.send(1, Kind::Finger, Phase::Down, upper[0], upper[1]);
    d.send(2, Kind::Finger, Phase::Down, lower[0], lower[1]);
    d.send(1, Kind::Finger, Phase::Move, upper[0], upper[1] - 50.0);
    d.send(2, Kind::Finger, Phase::Move, lower[0], lower[1] + 130.0);
    d.send(9, Kind::Pen, Phase::Down, x, y);
    d.send(9, Kind::Pen, Phase::Move, x + 80.0, y + 10.0);
    d.send(1, Kind::Finger, Phase::Up, upper[0], upper[1] - 50.0);
    d.send(2, Kind::Finger, Phase::Up, lower[0], lower[1] + 130.0);
    d.send(9, Kind::Pen, Phase::Up, x + 80.0, y + 10.0);

    assert_eq!(frame_tuples(&d), before, "the pen interrupted the room change");
    assert_eq!(d.app.note().unwrap().live_items().count(), 2, "both pen strokes remain");
    d.wait(3.0);
    assert_eq!(d.app.wake(), None);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn pinching_an_open_graph_still_moves_the_graph() {
    let mut d = Desk::new();
    d.type_at(300.0, 250.0, "y = x^2 - 4");
    d.wait(0.3);
    d.press(Hit::GraphIt(0));
    let (was, b) = d.plots()[0].clone();
    let mid = { let p = d.app.scene.camera.to_screen(b); [p.x + p.w / 2.0, p.y + p.h / 2.0] };
    let z0 = d.app.scene.camera.zoom;
    let (a, b2) = ([mid[0] - 40.0, mid[1]], [mid[0] + 40.0, mid[1]]);
    pinch(&mut d, a, [mid[0] - 95.0, mid[1]], b2, [mid[0] + 95.0, mid[1]], 5, 0.0);
    assert!(d.plots()[0].0.half < was.half, "the graph zoomed in under the fingers");
    assert_eq!(d.app.scene.camera.zoom, z0, "the page did not zoom");
    assert_eq!(d.app.note().unwrap().items().len(), 2, "words and graph, nothing opened");
}

#[test]
fn a_spread_on_a_blank_page_still_zooms() {
    let mut d = Desk::new();
    let z0 = d.app.scene.camera.zoom;
    pinch(&mut d, [400.0, 300.0], [400.0, 240.0], [400.0, 380.0], [400.0, 440.0], 6, 0.0);
    assert!(d.app.scene.camera.zoom > z0 * 1.3, "a blank-page spread zooms");
    assert_eq!(d.app.note().unwrap().items().len(), 0, "and wrote nothing");
    d.wait(1.0);
    assert!(d.app.wake().is_none(), "settled idle");
}

// ---- checked-step gestures ----

/// Counts explainer requests handed to the shell; a gesture that only
/// expands a tip must never queue one.
struct CountingExplainerSink(std::sync::Mutex<Vec<u64>>);

impl ExplainerSink for CountingExplainerSink {
    fn send(&self, request: ExplainerRequest) -> bool {
        self.0.lock().unwrap().push(request.id);
        true
    }
}

fn no_request(d: &mut Desk, sink: &CountingExplainerSink) {
    d.app.pump_explainer(sink);
    assert!(sink.0.lock().unwrap().is_empty(), "expansion queued no request");
    assert!(!d.app.explain_waiting());
}

/// A live note checked by a synthetic reader, explainer settings
/// pointed at a synthetic provider, and no tip open yet. With the
/// usual reads, line 1 is proven and line 2 is proven wrong.
fn checked_step_desk(reads: Vec<smartnotes::reader::Read>) -> Desk {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &reads);
    assert!(d.app.read_due(&mut reader));
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: "https://explainer.example.com".into(),
        model: "demo-model".into(),
        key_saved: true,
        key_from_environment: false,
    });
    // Fingers are palms while the pen is fresh, and the layout settles.
    d.wait(0.8);
    d
}

/// A sure read declaring token strength enough for red. A plain
/// `Read::sure` declares no probability, and unknown strength can
/// never show red, so a desk that must show a wrong step declares it.
fn strong_read(text: impl Into<String>) -> smartnotes::reader::Read {
    smartnotes::reader::Read::sure(text).with_min_prob(0.99)
}

/// A note with one question and three inked lines, for reader tests.
fn reader_note_with_three_lines(id: u64, name: &str) -> smartnotes::model::Note {
    use smartnotes::model::{Item, Note, Point, Question};
    use smartnotes::theme::INK;
    let mut n = Note::blank(id, name, INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 500.0, 400.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
    for i in 0..3 {
        let y = 40.0 + i as f32 * 90.0;
        let points = vec![
            Point { x: 40.0, y, r: 2.0 },
            Point { x: 140.0, y: y - 4.0, r: 2.0 },
            Point { x: 240.0, y: y + 3.0, r: 2.0 },
        ];
        let mut item = Item::ink(points, Nib::Ball, INK);
        item.question = Some(0);
        n.items_mut().push(item);
    }
    n
}

fn wrong_step_desk() -> Desk {
    checked_step_desk(vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")])
}

/// Screen point on a live line's bottom edge, mid-line.
fn step_screen(d: &Desk, l: usize) -> [f32; 2] {
    let line = d.app.note().unwrap().lines(0)[l];
    screen(d, line.left + 60.0, line.bottom)
}

/// Two fingers astride the line's bottom edge, spreading mostly
/// vertically away from it.
fn spread_on_step(d: &mut Desk, l: usize) {
    let c = step_screen(d, l);
    pinch(d, [c[0], c[1] - 35.0], [c[0], c[1] - 95.0], [c[0], c[1] + 35.0], [c[0], c[1] + 95.0], 6, 0.0);
}

/// Two fingers astride the line's bottom edge, closing mostly
/// vertically toward it.
fn pinch_on_step(d: &mut Desk, l: usize) {
    let c = step_screen(d, l);
    pinch(d, [c[0], c[1] - 35.0], [c[0], c[1] - 8.0], [c[0], c[1] + 35.0], [c[0], c[1] + 8.0], 6, 0.0);
}

fn dismiss_step_tip(d: &mut Desk, l: usize) {
    if d.app.shown_live_tip().is_some() {
        pinch_on_step(d, l);
        d.wait(0.6);
        assert_eq!(d.app.shown_live_tip(), None, "dismissed auto-opened tip");
    }
}

#[test]
fn spreading_on_a_wrong_step_opens_its_tip_and_sends_nothing() {
    let mut d = wrong_step_desk();
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    assert!(d.app.shown_live_tip().unwrap().contains("x = 5"), "local tip auto-opens on wrong step");
    dismiss_step_tip(&mut d, 2);
    assert!(d.app.place(Hit::LiveStep(0, 2)).is_some(), "the step is tappable");
    let (cam, ink) = (d.app.scene.camera, d.ink());
    spread_on_step(&mut d, 2);
    assert!(d.app.shown_live_tip().unwrap().contains("x = 5"), "the local tip opened");
    assert_eq!(d.app.scene.camera.zoom, cam.zoom, "a claimed spread does not zoom");
    assert_eq!((d.app.scene.camera.x, d.app.scene.camera.y), (cam.x, cam.y), "and does not pan");
    assert_eq!(d.ink(), ink, "and writes no ink");
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong), "proof is untouched");
    assert!(!d.app.note().unwrap().solved(0));
    assert!(d.app.explain_consent().is_none(), "the tip alone is shown");
    no_request(&mut d, &sink);
    d.wait(1.0);
    assert_eq!(d.app.wake(), None, "settled idle after opening");
}

#[test]
fn spreading_twice_reaches_consent_and_pinching_backs_out_one_level_at_a_time() {
    let mut d = wrong_step_desk();
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    dismiss_step_tip(&mut d, 2);
    spread_on_step(&mut d, 2);
    assert!(d.app.shown_live_tip().is_some(), "first spread opens the local tip");
    assert!(d.app.explain_consent().is_none());
    d.wait(0.6);
    let cam = d.app.scene.camera;
    spread_on_step(&mut d, 2);
    let (host, preview) = d.app.explain_consent().expect("second spread reveals consent");
    assert!(host.contains("explainer.example.com"), "consent names the destination: {host}");
    assert!(preview.contains("x=5"), "consent shows the exact step: {preview}");
    assert!(d.app.shown_live_tip().unwrap().contains("x = 5"), "local words stay above consent");
    assert_eq!(d.app.scene.camera.zoom, cam.zoom, "revealing consent does not zoom");
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    no_request(&mut d, &sink);
    // Spreading again past the top level is ordinary zoom, and the
    // consent card stays exactly as shown.
    let z = d.app.scene.camera.zoom;
    spread_on_step(&mut d, 2);
    assert!(d.app.scene.camera.zoom > z * 1.2, "spreading past consent zooms");
    assert!(d.app.explain_consent().is_some(), "consent survives the zoom");
    no_request(&mut d, &sink);
    // One pinch-in hides only the consent layer, back to the local tip.
    pinch_on_step(&mut d, 2);
    assert!(d.app.explain_consent().is_none(), "pinching in hid consent");
    assert!(d.app.shown_live_tip().unwrap().contains("x = 5"), "the local tip remains");
    no_request(&mut d, &sink);
    // A second pinch-in closes the tip itself.
    pinch_on_step(&mut d, 2);
    d.wait(0.6);
    assert_eq!(d.app.shown_live_tip(), None, "pinching in again closed the tip");
    // Pinching in on a closed tip is ordinary zoom, opening nothing.
    let z = d.app.scene.camera.zoom;
    pinch_on_step(&mut d, 2);
    assert!(d.app.scene.camera.zoom < z * 0.9, "a closing pinch on a closed tip zooms out");
    assert_eq!(d.app.shown_live_tip(), None);
    no_request(&mut d, &sink);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong), "proof never moved");
    d.wait(1.0);
    assert_eq!(d.app.wake(), None, "settled idle");
}

#[test]
fn a_low_consent_card_is_brought_clear_of_the_tools() {
    let mut d = wrong_step_desk();
    d.app.look_at(Some(0));
    d.wait(0.8);
    if d.app.shown_live_tip().is_none() {
        tap_live_line(&mut d, 0, 2);
    }
    assert!(d.app.shown_live_tip().is_some());
    let before = d.app.scene.camera;
    d.app.tap(Hit::ExplainOnline);
    d.wait(0.8);
    let send = d.app.place(Hit::ExplainSend);
    assert!(send.is_some(), "the Send button stays tappable, not hidden under the tools");
    assert!(d.app.scene.camera.y < before.y - 1.0, "the page glided up to show the card");
    d.wait(0.5);
    assert_eq!(d.app.wake(), None, "settled idle after gliding");
}

#[test]
fn a_low_wrong_step_tip_glides_clear_of_the_tools_when_expanded() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    // Place the wrong step low on the page so expanding its tip would extend
    // under the bottom dock unless the camera glides up.
    if let Screen::Note(i) = d.app.screen {
        d.app.notes[i].questions[0].frame.h = 620.0;
    }
    draw_line(&mut d, 590.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(
        &n,
        0,
        &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")],
    );
    assert!(d.app.read_due(&mut reader));
    d.wait(0.8);
    assert!(d.app.shown_live_tip().is_some(), "wrong tip auto-opened");
    let before = d.app.scene.camera;
    // A quiet tip draws nothing; the pull starts on the wrong line itself.
    let card = d.find(Hit::LiveStep(0, 2));
    d.send(1, Kind::Finger, Phase::Down, card[0], card[1]);
    d.send(1, Kind::Finger, Phase::Move, card[0], card[1] + 50.0);
    d.send(1, Kind::Finger, Phase::Up, card[0], card[1] + 50.0);
    d.wait(0.8);
    assert!(d.app.place(Hit::LiveTipGhost(0, 2)).is_some(), "corrected equation row revealed");
    assert!(d.app.scene.camera.y < before.y - 1.0, "the page glided up to keep the expanded tip clear of the tools");
    d.wait(0.5);
    assert_eq!(d.app.wake(), None, "settled idle after gliding");
}

#[test]
fn reversing_a_step_spread_past_its_start_leaves_a_closed_tip_closed() {
    let mut d = wrong_step_desk();
    let c = step_screen(&d, 2);
    let zoom = d.app.scene.camera.zoom;
    reverse_step_pinch(&mut d, c, 80.0, 10.0);
    assert_eq!(d.app.scene.camera.zoom, zoom, "the spread claimed the gesture");
    assert!(d.app.shown_live_tip().is_none(), "release ended pinched in");
}

#[test]
fn reversing_a_step_pinch_past_its_start_opens_the_next_level() {
    let mut d = wrong_step_desk();
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    spread_on_step(&mut d, 2);
    d.wait(0.6);
    assert!(d.app.shown_live_tip().is_some());
    let c = step_screen(&d, 2);
    let zoom = d.app.scene.camera.zoom;
    reverse_step_pinch(&mut d, c, 8.0, 65.0);
    assert_eq!(d.app.scene.camera.zoom, zoom, "the inward pinch claimed the gesture");
    assert!(d.app.explain_consent().is_some(), "release ended spread out");
    no_request(&mut d, &sink);
}

fn reverse_step_pinch(d: &mut Desk, [x, y]: [f32; 2], turn: f32, end: f32) {
    d.send(1, Kind::Finger, Phase::Down, x, y - 35.0);
    d.send(2, Kind::Finger, Phase::Down, x, y + 35.0);
    for (from, to) in [(35.0, turn), (turn, end)] {
        for step in 1..=20 {
            let span = from + (to - from) * step as f32 / 20.0;
            d.send(1, Kind::Finger, Phase::Move, x, y - span);
            d.send(2, Kind::Finger, Phase::Move, x, y + span);
            d.wait(0.025);
        }
    }
    d.send(1, Kind::Finger, Phase::Up, x, y - end);
    d.send(2, Kind::Finger, Phase::Up, x, y + end);
    d.wait(0.6);
}

#[test]
fn spreading_on_a_proven_step_opens_its_tip_but_no_consent_follows() {
    let mut d = wrong_step_desk();
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    assert_eq!(d.app.line_check(0, 1), Some(CheckState::Proven));
    spread_on_step(&mut d, 1);
    assert!(d.app.shown_live_tip().is_some(), "a proven step's tip opens");
    assert!(d.app.explain_consent().is_none());
    d.wait(0.6);
    // No online level exists for a proven step: spreading is zoom again.
    let z = d.app.scene.camera.zoom;
    spread_on_step(&mut d, 1);
    assert!(d.app.scene.camera.zoom > z * 1.2, "spreading past the only level zooms");
    assert!(d.app.explain_consent().is_none(), "no consent for a proven step");
    assert!(d.app.shown_live_tip().is_some(), "zooming leaves the tip open");
    no_request(&mut d, &sink);
    // Pinching in still backs the local tip out.
    pinch_on_step(&mut d, 1);
    d.wait(0.6);
    assert_eq!(d.app.shown_live_tip(), None, "pinching in closed the proven tip");
    no_request(&mut d, &sink);
}

#[test]
fn sideways_and_off_step_spreads_still_zoom() {
    let mut d = wrong_step_desk();
    dismiss_step_tip(&mut d, 2);
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    let z = d.app.scene.camera.zoom;
    let c = step_screen(&d, 2);
    pinch(&mut d, [c[0] - 35.0, c[1]], [c[0] - 95.0, c[1]], [c[0] + 35.0, c[1]], [c[0] + 95.0, c[1]], 6, 0.0);
    assert!(d.app.scene.camera.zoom > z * 1.3, "a sideways spread zooms");
    assert_eq!(d.app.shown_live_tip(), None, "and opens no tip");
    // Both fingers between two steps, astride neither line's bottom.
    let z = d.app.scene.camera.zoom;
    let c = step_screen(&d, 2);
    pinch(&mut d, [c[0], c[1] - 70.0], [c[0], c[1] - 130.0], [c[0], c[1] - 20.0], [c[0], c[1] + 40.0], 6, 0.0);
    assert!(d.app.scene.camera.zoom > z * 1.2, "a spread off every step zooms");
    assert_eq!(d.app.shown_live_tip(), None, "and opens no tip");
    no_request(&mut d, &sink);
}

#[test]
fn spreading_on_grey_ink_still_zooms() {
    use smartnotes::reader::Read;
    let mut d = checked_step_desk(vec![strong_read("2x+6=14"), strong_read("2x=8"), Read::unsure()]);
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Uncertain));
    let z = d.app.scene.camera.zoom;
    spread_on_step(&mut d, 2);
    assert!(d.app.scene.camera.zoom > z * 1.2, "unchecked ink zooms as before");
    assert_eq!(d.app.shown_live_tip(), None, "and shows no verdict");
    no_request(&mut d, &sink);
}

#[test]
fn a_slow_small_spread_on_a_step_changes_nothing() {
    let mut d = wrong_step_desk();
    dismiss_step_tip(&mut d, 2);
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    let cam = d.app.scene.camera;
    let c = step_screen(&d, 2);
    // Sixteen dp of travel, reached slowly: below the least that counts.
    pinch(&mut d, [c[0], c[1] - 10.0], [c[0], c[1] - 18.0], [c[0], c[1] + 10.0], [c[0], c[1] + 18.0], 8, 0.08);
    assert_eq!(d.app.shown_live_tip(), None, "the small spread folded shut");
    assert_eq!(d.app.scene.camera.zoom, cam.zoom, "without zooming");
    assert_eq!((d.app.scene.camera.x, d.app.scene.camera.y), (cam.x, cam.y));
    no_request(&mut d, &sink);
    d.wait(1.0);
    assert_eq!(d.app.wake(), None, "settled idle");
}

#[test]
fn cancelling_a_claimed_step_spread_opens_nothing() {
    let mut d = wrong_step_desk();
    dismiss_step_tip(&mut d, 2);
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    let (cam, ink) = (d.app.scene.camera, d.ink());
    let c = step_screen(&d, 2);
    let (a, b) = ([c[0], c[1] - 35.0], [c[0], c[1] + 35.0]);
    d.send(1, Kind::Finger, Phase::Down, a[0], a[1]);
    d.send(2, Kind::Finger, Phase::Down, b[0], b[1]);
    for k in 1..=3 {
        let t = k as f32 / 3.0;
        d.send(1, Kind::Finger, Phase::Move, a[0], a[1] - 20.0 * t);
        d.send(2, Kind::Finger, Phase::Move, b[0], b[1] + 20.0 * t);
    }
    d.send(1, Kind::Finger, Phase::Cancel, a[0], a[1] - 20.0);
    d.send(2, Kind::Finger, Phase::Up, b[0], b[1] + 20.0);
    d.app.frame(d.t);
    assert_eq!(d.app.shown_live_tip(), None, "a cancelled spread opens nothing");
    assert_eq!(d.app.scene.camera.zoom, cam.zoom, "and zooms nothing");
    assert_eq!(d.ink(), ink);
    no_request(&mut d, &sink);
}

#[test]
fn a_third_finger_lets_a_step_spread_go() {
    let mut d = wrong_step_desk();
    dismiss_step_tip(&mut d, 2);
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    let cam = d.app.scene.camera;
    let c = step_screen(&d, 2);
    let (a, b) = ([c[0], c[1] - 35.0], [c[0], c[1] + 35.0]);
    d.send(1, Kind::Finger, Phase::Down, a[0], a[1]);
    d.send(2, Kind::Finger, Phase::Down, b[0], b[1]);
    for k in 1..=3 {
        let t = k as f32 / 3.0;
        d.send(1, Kind::Finger, Phase::Move, a[0], a[1] - 20.0 * t);
        d.send(2, Kind::Finger, Phase::Move, b[0], b[1] + 20.0 * t);
    }
    d.send(3, Kind::Finger, Phase::Down, c[0] + 120.0, c[1] - 35.0);
    d.send(1, Kind::Finger, Phase::Move, a[0], a[1] - 50.0);
    d.send(2, Kind::Finger, Phase::Move, b[0], b[1] + 50.0);
    d.send(3, Kind::Finger, Phase::Up, c[0] + 120.0, c[1] - 35.0);
    d.send(1, Kind::Finger, Phase::Up, a[0], a[1] - 50.0);
    d.send(2, Kind::Finger, Phase::Up, b[0], b[1] + 50.0);
    d.app.frame(d.t);
    assert_eq!(d.app.shown_live_tip(), None, "the third finger let the spread go");
    assert_eq!(d.app.scene.camera.zoom, cam.zoom, "and no zoom slipped in");
    no_request(&mut d, &sink);
}

#[test]
fn a_spread_starting_on_send_never_sends_or_closes_consent() {
    let mut d = wrong_step_desk();
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    assert!(d.app.shown_live_tip().is_some());
    d.app.tap(Hit::ExplainOnline);
    d.wait(0.4);
    assert!(d.app.explain_consent().is_some(), "consent is showing");
    let send = d.find(Hit::ExplainSend);
    let c = step_screen(&d, 2);
    let z = d.app.scene.camera.zoom;
    // One finger begins on the modal Send control: the spread is zoom,
    // and neither sends nor dismisses the card.
    pinch(&mut d, send, [send[0], send[1] + 70.0], [c[0], c[1] - 35.0], [c[0], c[1] - 95.0], 6, 0.0);
    assert!(d.app.explain_consent().is_some(), "consent survived the spread");
    assert!(d.app.scene.camera.zoom > z, "the spread zoomed instead");
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    no_request(&mut d, &sink);
}

#[test]
fn a_stationary_finger_on_send_does_not_consent_during_zoom() {
    let mut d = wrong_step_desk();
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    assert!(d.app.shown_live_tip().is_some());
    d.app.tap(Hit::ExplainOnline);
    d.wait(0.4);
    let send = d.find(Hit::ExplainSend);
    let step = step_screen(&d, 2);
    let upper = [step[0], step[1] - 35.0];
    d.send(1, Kind::Finger, Phase::Down, upper[0], upper[1]);
    d.send(2, Kind::Finger, Phase::Down, send[0], send[1]);
    d.send(1, Kind::Finger, Phase::Move, upper[0], upper[1] - 70.0);
    d.send(2, Kind::Finger, Phase::Up, send[0], send[1]);
    d.send(1, Kind::Finger, Phase::Up, upper[0], upper[1] - 70.0);
    no_request(&mut d, &sink);
    assert!(d.app.explain_consent().is_some());
}

#[test]
fn the_pen_writes_through_a_step_spread() {
    let mut d = wrong_step_desk();
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    let (cam, ink) = (d.app.scene.camera, d.ink());
    let c = step_screen(&d, 2);
    let (a, b) = ([c[0], c[1] - 35.0], [c[0], c[1] + 35.0]);
    d.send(1, Kind::Finger, Phase::Down, a[0], a[1]);
    d.send(2, Kind::Finger, Phase::Down, b[0], b[1]);
    for k in 1..=2 {
        let t = k as f32 / 2.0;
        d.send(1, Kind::Finger, Phase::Move, a[0], a[1] - 20.0 * t);
        d.send(2, Kind::Finger, Phase::Move, b[0], b[1] + 20.0 * t);
    }
    // The pen takes over mid-spread: its stroke lands, nothing opens.
    let q0 = screen(&d, 350.0, 430.0);
    let q1 = screen(&d, 500.0, 450.0);
    d.send(9, Kind::Pen, Phase::Down, q0[0], q0[1]);
    d.send(9, Kind::Pen, Phase::Move, q1[0], q1[1]);
    d.send(9, Kind::Pen, Phase::Up, q1[0], q1[1]);
    d.send(1, Kind::Finger, Phase::Up, a[0], a[1] - 20.0);
    d.send(2, Kind::Finger, Phase::Up, b[0], b[1] + 20.0);
    d.app.frame(d.t);
    assert_eq!(d.ink(), ink + 1, "the pen wrote through the spread");
    assert_eq!(d.app.shown_live_tip(), None, "the interrupted spread opened nothing");
    assert_eq!(d.app.scene.camera.zoom, cam.zoom, "and did not zoom");
    no_request(&mut d, &sink);
}

#[test]
fn spreading_on_a_step_in_reading_mode_still_zooms() {
    let mut d = wrong_step_desk();
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    d.app.tap(Hit::ReadMode);
    assert!(d.app.reading);
    let z = d.app.scene.camera.zoom;
    spread_on_step(&mut d, 2);
    assert!(d.app.scene.camera.zoom > z * 1.3, "reading zooms as before");
    assert_eq!(d.app.shown_live_tip(), None, "and opens no tip");
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong), "the verdict stays put");
    no_request(&mut d, &sink);
}

#[test]
fn writing_below_a_box_grows_it_into_the_blank() {
    let dir = folder("worksheet-below-box");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 500., 24., "2. Solve x + 1 = 5"),
            smartnotes::print::print(65., 800., 24., "3. Solve x - 2 = 6"),
        ],
        &[],
    );
    let mut d = import_generated(&dir, 1000, &sheet, true);
    d.wait(0.5);
    let (q1, q2) = (d.app.note().unwrap().alive().next().unwrap(), d.app.note().unwrap().alive().nth(1).unwrap());
    let (f1, f2) = (d.app.note().unwrap().questions[q1].frame, d.app.note().unwrap().questions[q2].frame);
    assert_eq!(smartnotes::model::page_at(f1.y), smartnotes::model::page_at(f2.y), "the first two questions share a page");
    let start_y = f1.bottom() + 20.0;
    assert!(start_y + 40.0 < f2.y - 8.0, "the fixture leaves blank below the first box");
    // Write below the box, in its blank space: the box grows to take it in.
    let (a, b) = (screen(&d, f1.x + 30.0, start_y), screen(&d, f1.x + 170.0, start_y + 40.0));
    d.drag(Kind::Pen, a, b);
    {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the stroke");
        assert_eq!(n.items()[item].question, Some(q1), "ink below the box belongs to it");
        let grown = n.questions[q1].frame;
        assert!(grown.bottom() >= start_y + 40.0, "the box now covers the ink");
        assert!(grown.bottom() <= f2.y - 8.0, "and stays clear of the next question");
        assert_eq!(n.questions[q2].frame, f2, "the next question does not move");
    }
    // Writing below the box that would reach the next question's print
    // does not grow over it, and stays unassigned.
    let f1 = d.app.note().unwrap().questions[q1].frame;
    let (a, b) = (screen(&d, f1.x + 30.0, f1.bottom() + 44.0), screen(&d, f1.x + 170.0, f2.y + 30.0));
    d.drag(Kind::Pen, a, b);
    {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the stroke");
        assert_eq!(n.items()[item].question, None, "ink that reaches the next print fits no box");
        assert_eq!(n.questions[q1].frame, f1, "the box does not grow over print");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn an_imported_worksheet_idles_with_no_wake() {
    let dir = folder("worksheet-idle");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = cramped_sheet();
    let mut d = import_generated(&dir, 1000, &sheet, true);
    // Let it settle, as the shell loop does.
    d.wait(3.0);
    assert_eq!(d.app.wake(), None, "a worksheet note, settled, asks for no more frames");
    for _ in 0..5 {
        assert_eq!(d.app.wake(), None);
        d.wait(1.0 / 60.0);
    }
    assert_eq!(d.app.wake(), None, "still idle after drawing");
    assert!(d.app.note().unwrap().alive().count() >= 3, "the questions were boxed");
    std::fs::remove_dir_all(dir).unwrap();
}

/// A pen stroke anywhere in, on or just below the last line of a
/// laid-out box is always ink, with every point kept: tall glyphs
/// (a "1", an integral sign, a downward arrow) whose tops touch the
/// edge included, and a stroke that drops steeply then runs sideways.
/// There is no invisible edge zone any more; growing a box is the
/// visible handle's job (see dragging_the_grow_handle_opens_room).
/// (Round-2 finding 1.)
#[test]
fn pen_strokes_on_a_box_edge_are_always_ink() {
    let dir = folder("worksheet-edge-ink");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 600., 24., "2. Solve x + 1 = 5"),
            smartnotes::print::print(65., 1000., 24., "3. Solve x - 2 = 6"),
        ],
        &[],
    );
    let mut d = import_generated(&dir, 1000, &sheet, true);
    d.wait(0.5);
    let (q1, q2) = (d.app.note().unwrap().alive().next().unwrap(), d.app.note().unwrap().alive().nth(1).unwrap());
    let frame = |d: &Desk| d.app.note().unwrap().questions[q1].frame;
    let last_ink = |d: &Desk| {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the stroke is ink");
        (item, n.items()[item].question, n.items()[item].bounds, n.items()[item].points().len())
    };
    // (a) A horizontal stroke just inside the box's bottom edge: ink in
    // the question, with its points, and nothing below moves.
    let (f, q2y) = (frame(&d), d.app.note().unwrap().questions[q2].frame.y);
    let (a, b) = (screen(&d, f.x + 30.0, f.bottom() - 3.0), screen(&d, f.x + 170.0, f.bottom() - 3.0));
    d.drag(Kind::Pen, a, b);
    let (_, asked, _, points) = last_ink(&d);
    assert_eq!(asked, Some(q1), "a stroke inside the edge belongs to the box");
    assert!(points >= 5, "the stroke is kept in full, not eaten: {points} points");
    assert_eq!(d.app.note().unwrap().questions[q2].frame.y, q2y, "writing near the edge pushes nothing down");
    // (b) The same stroke just below the box: ink in the question and
    // the box grows to take it in.
    let f = frame(&d);
    let (a, b) = (screen(&d, f.x + 30.0, f.bottom() + 3.0), screen(&d, f.x + 170.0, f.bottom() + 3.0));
    d.drag(Kind::Pen, a, b);
    let (_, asked, bounds, _) = last_ink(&d);
    assert_eq!(asked, Some(q1), "a stroke just below the box belongs to it");
    assert!(frame(&d).bottom() >= bounds.bottom(), "the box grows over the stroke below it");
    assert_eq!(d.app.note().unwrap().questions[q2].frame.y, q2y, "and still nothing below moves");
    // (c) A wide descending stroke from inside the edge: mostly
    // sideways, so it is ink inside the box, never opened room.
    let f = frame(&d);
    let (a, b) = (screen(&d, f.x + 30.0, f.bottom() - 3.0), screen(&d, f.x + 170.0, f.bottom() + 47.0));
    d.drag(Kind::Pen, a, b);
    let (_, asked, bounds, _) = last_ink(&d);
    let grown = frame(&d);
    assert_eq!(asked, Some(q1), "a descending stroke from the edge is ink");
    assert!(
        grown.x <= bounds.x && bounds.right() <= grown.right() && grown.y <= bounds.y && bounds.bottom() <= grown.bottom(),
        "the box contains the descending stroke"
    );
    assert_eq!(d.app.note().unwrap().questions[q2].frame.y, q2y, "the descending stroke opened no room");
    assert_eq!(d.app.note().unwrap().questions[q2].frame.y, q2y, "the descending stroke opened no room");
    drop(d);
    std::fs::remove_dir_all(dir).unwrap();
    // Realistic vertical glyphs whose tops touch the edge, each on a
    // fresh sheet so earlier ink cannot crowd the next question in:
    // every one is ink in the first question, with its points, and
    // nothing below moves.
    let fresh = |name: &str| {
        let dir = folder(name);
        std::fs::create_dir_all(&dir).unwrap();
        (import_generated(&dir, 1000, &sheet, true), dir)
    };
    let glyph = |d: &mut Desk, pts: &[(f32, f32)]| {
        let on: Vec<[f32; 2]> = pts.iter().map(|&(x, y)| screen(d, x, y)).collect();
        d.path(Kind::Pen, &on);
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the glyph is ink");
        (n.items()[item].question, n.items()[item].bounds, n.items()[item].points().len())
    };
    // A tall "1" starting just inside the edge, 80 units down.
    let (mut d, dir) = fresh("worksheet-glyph-one");
    d.wait(0.5);
    let (q1, q2) = (d.app.note().unwrap().alive().next().unwrap(), d.app.note().unwrap().alive().nth(1).unwrap());
    let (f, below) = (d.app.note().unwrap().questions[q1].frame, d.app.note().unwrap().questions[q2].frame);
    let (asked, bounds, points) = glyph(&mut d, &[(f.x + 30.0, f.bottom() - 2.0), (f.x + 37.0, f.bottom() + 78.0)]);
    assert_eq!(asked, Some(q1), "a tall 1 starting on the edge is ink in the box");
    assert!(points >= 5 && bounds.h > 60.0, "the 1 keeps its points all the way down: {points} points, {bounds:?}");
    assert_eq!(d.app.note().unwrap().questions[q2].frame, below, "the 1 opened no room below");
    d.app.undo();
    assert_eq!(d.ink(), 0, "undo takes the 1 back");
    d.app.redo();
    assert_eq!(d.ink(), 1, "redo puts it back");
    drop(d);
    std::fs::remove_dir_all(dir).unwrap();
    // An integral-like S, 145 units down the edge line.
    let (mut d, dir) = fresh("worksheet-glyph-integral");
    d.wait(0.5);
    let (q1, q2) = (d.app.note().unwrap().alive().next().unwrap(), d.app.note().unwrap().alive().nth(1).unwrap());
    let f = d.app.note().unwrap().questions[q1].frame;
    let below = d.app.note().unwrap().questions[q2].frame;
    let (asked, _, points) = glyph(
        &mut d,
        &[(f.x + 200.0, f.bottom() - 2.0), (f.x + 224.0, f.bottom() + 38.0), (f.x + 208.0, f.bottom() + 82.0), (f.x + 188.0, f.bottom() + 140.0)],
    );
    assert_eq!(asked, Some(q1), "an integral sign starting on the edge is ink in the box");
    assert!(points >= 10, "the integral keeps its points: {points}");
    assert_eq!(d.app.note().unwrap().questions[q2].frame, below, "the integral opened no room below");
    drop(d);
    std::fs::remove_dir_all(dir).unwrap();
    // A downward arrow starting just below the edge.
    let (mut d, dir) = fresh("worksheet-glyph-arrow");
    d.wait(0.5);
    let (q1, q2) = (d.app.note().unwrap().alive().next().unwrap(), d.app.note().unwrap().alive().nth(1).unwrap());
    let f = d.app.note().unwrap().questions[q1].frame;
    let below = d.app.note().unwrap().questions[q2].frame;
    let (asked, _, points) = glyph(
        &mut d,
        &[
            (f.x + 260.0, f.bottom() + 3.0),
            (f.x + 260.0, f.bottom() + 127.0),
            (f.x + 244.0, f.bottom() + 110.0),
            (f.x + 260.0, f.bottom() + 127.0),
            (f.x + 276.0, f.bottom() + 110.0),
        ],
    );
    assert_eq!(asked, Some(q1), "a downward arrow starting below the edge is ink in the box");
    assert!(points >= 10, "the arrow keeps its points: {points}");
    assert_eq!(d.app.note().unwrap().questions[q2].frame, below, "the arrow opened no room below");
    drop(d);
    std::fs::remove_dir_all(dir).unwrap();
    // Down steeply, then sideways: the drop must not latch the rest of
    // the writing away.
    let (mut d, dir) = fresh("worksheet-glyph-lshape");
    d.wait(0.5);
    let (q1, q2) = (d.app.note().unwrap().alive().next().unwrap(), d.app.note().unwrap().alive().nth(1).unwrap());
    let f = d.app.note().unwrap().questions[q1].frame;
    let below = d.app.note().unwrap().questions[q2].frame;
    let (asked, bounds, points) = glyph(&mut d, &[(f.x + 30.0, f.bottom() - 2.0), (f.x + 30.0, f.bottom() + 68.0), (f.x + 280.0, f.bottom() + 68.0)]);
    assert_eq!(asked, Some(q1), "a down-then-sideways stroke from the edge is ink in the box");
    assert!(points >= 10 && bounds.w > 200.0, "the sideways run after the drop is kept: {points} points, {bounds:?}");
    assert_eq!(d.app.note().unwrap().questions[q2].frame, below, "the L opened no room below");
    drop(d);
    std::fs::remove_dir_all(dir).unwrap();
    // Even a long straight drag down from the edge, away from the
    // handle, is ink that belongs to the box (which grows only to
    // contain the writing), never opened room pushing things down.
    let (mut d, dir) = fresh("worksheet-glyph-straight");
    d.wait(0.5);
    let (q1, q2) = (d.app.note().unwrap().alive().next().unwrap(), d.app.note().unwrap().alive().nth(1).unwrap());
    let f = d.app.note().unwrap().questions[q1].frame;
    let below = d.app.note().unwrap().questions[q2].frame;
    let (asked, _, points) = glyph(&mut d, &[(f.x + 30.0, f.bottom() - 2.0), (f.x + 30.0, f.bottom() + 148.0)]);
    assert_eq!(asked, Some(q1), "a straight drag from the edge, off the handle, is ink");
    assert!(points >= 5, "the straight stroke keeps its points: {points}");
    assert_eq!(d.app.note().unwrap().questions[q2].frame, below, "and still nothing below moves");
    assert_eq!(d.ink(), 1, "exactly the one stroke was drawn");
    drop(d);
    std::fs::remove_dir_all(dir).unwrap();
}

/// Add room must never separate a lower question's box, print and ink:
/// when its print would cross the split line the press is refused and
/// everything is left exactly as it was. (Round-1 finding 2.)
#[test]
fn add_room_refuses_when_a_lower_questions_print_would_be_torn() {
    let dir = folder("worksheet-torn-print");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 1330., 24., "2. Solve x + 1 = 5"),
        ],
        &[],
    );
    let mut d = import_generated(&dir, 1000, &sheet, false);
    d.wait(0.5);
    let (q1, q2) = (d.app.note().unwrap().alive().next().unwrap(), d.app.note().unwrap().alive().nth(1).unwrap());
    let f2 = d.app.note().unwrap().questions[q2].frame;
    let (a, b) = (screen(&d, f2.x + 30.0, f2.y + 12.0), screen(&d, f2.x + 160.0, f2.y + 12.0));
    d.drag(Kind::Pen, a, b);
    let (frames, ink_bounds, backs) = {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the stroke");
        assert_eq!(n.items()[item].question, Some(q2));
        (
            n.questions.iter().map(|q| q.frame).collect::<Vec<_>>(),
            n.items()[item].bounds,
            n.pages.iter().map(|p| p.back).collect::<Vec<_>>(),
        )
    };
    d.app.tap(Hit::Question(q1));
    d.wait(3.0);
    d.press(Hit::QuestionRoom(q1));
    let n = d.app.note().unwrap();
    assert_eq!(n.questions.iter().map(|q| q.frame).collect::<Vec<_>>(), frames, "a refused press changes no box");
    assert_eq!(n.pages.iter().map(|p| p.back).collect::<Vec<_>>(), backs, "and no page picture");
    assert_eq!(n.pages.len(), 1);
    let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the stroke");
    assert_eq!(n.items()[item].bounds, ink_bounds, "and no ink moves");
    let f2 = n.questions[q2].frame;
    assert!(
        f2.x <= ink_bounds.x && ink_bounds.right() <= f2.right() && f2.y <= ink_bounds.y && ink_bounds.bottom() <= f2.bottom(),
        "the lower box still contains its ink, on its own page, with its print"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

/// A question wholly below the split line flows whole onto the next
/// page: its box, its print and its ink move together by the split's
/// own offset, so the print stays inside the box at the same offset.
/// (Round-2 finding 4.)
#[test]
fn add_room_flows_a_whole_question_below_the_split_onto_the_next_page() {
    let dir = folder("worksheet-whole-flow");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 1000., 24., "2. Solve x + 1 = 5"),
            smartnotes::print::print(65., 1300., 24., "3. Solve x - 2 = 6"),
        ],
        &[],
    );
    let mut d = import_generated(&dir, 1000, &sheet, true);
    d.wait(0.5);
    let (q1, q2) = (d.app.note().unwrap().alive().next().unwrap(), d.app.note().unwrap().alive().nth(1).unwrap());
    let f2 = d.app.note().unwrap().questions[q2].frame;
    let (a, b) = (screen(&d, f2.x + 30.0, f2.y + 12.0), screen(&d, f2.x + 160.0, f2.y + 12.0));
    d.drag(Kind::Pen, a, b);
    let (frames, ink_bounds) = {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the stroke");
        assert_eq!(n.items()[item].question, Some(q2));
        (n.questions.iter().map(|q| q.frame).collect::<Vec<_>>(), n.items()[item].bounds)
    };
    let (f1, ink_item) = (frames[q1], d.app.note().unwrap().items().iter().rposition(|s| s.alive && s.is_writing()).unwrap());
    let backs_before: Vec<_> = d.app.note().unwrap().pages.iter().map(|p| p.back).collect();
    // Drag the first box's grip down 600: the split line lands at 900,
    // wholly above the second question (box top near 990), so it flows.
    let grip = smartnotes::room::grow_handle(d.app.note().unwrap(), q1).expect("a grip under the first box");
    let (a, b) = (
        screen(&d, grip.x + grip.w / 2.0, grip.y + grip.h / 2.0),
        screen(&d, grip.x + grip.w / 2.0, grip.y + grip.h / 2.0 + 600.0),
    );
    d.drag(Kind::Pen, a, b);
    let after_backs: Vec<_>;
    {
        let n = d.app.note().unwrap();
        assert_eq!(n.pages.len(), 3, "the flowed question has a page of its own, pushing the rest down");
        after_backs = n.pages.iter().map(|p| p.back).collect();
        assert!(after_backs.iter().all(|b| b.is_some() && *b != Some(1000)), "both pages hold split canvases: {after_backs:?}");
        let grown = n.questions[q1].frame;
        assert_eq!(grown.y, f1.y);
        assert!((grown.h - f1.h - 600.0).abs() < 3.0, "the first box grew by the drag: {} -> {}", f1.h, grown.h);
        let flowed = n.questions[q2].frame;
        assert_eq!(smartnotes::model::page_at(flowed.y), 1, "the second box is on the next page");
        let rel_top = flowed.y - smartnotes::model::page_rect(1).y;
        assert!((rel_top - (f2.y - 900.0)).abs() < 3.0, "the box lands by the split offset: rel {rel_top} from {}", f2.y);
        assert_eq!(flowed.h, f2.h, "and keeps its height");
        assert_eq!(flowed.x, f2.x);
        let ink = n.items()[ink_item].bounds;
        assert_eq!(n.items()[ink_item].question, Some(q2), "the ink stays with its question");
        assert!((ink.y - flowed.y - (ink_bounds.y - f2.y)).abs() < 3.0, "the ink keeps its offset inside the box: {ink:?}");
        assert!(
            flowed.x <= ink.x && ink.right() <= flowed.right() && flowed.y <= ink.y && ink.bottom() <= flowed.bottom(),
            "the flowed box contains its ink, on its own page"
        );
        // Box, print and ink together: every print row of the flowed
        // question is on the next canvas, inside its box's rows there.
        let next = smartnotes::store::picture(&dir, after_backs[1].unwrap()).unwrap();
        let scale = next.h as f32 / smartnotes::model::PAGE_H;
        let dark: Vec<usize> = dark_rows(&next).iter().enumerate().filter(|(_, c)| **c > 0).map(|(r, _)| r).collect();
        assert!(!dark.is_empty(), "the next page holds the flowed print");
        assert!(
            dark.iter().all(|&r| r as f32 >= rel_top * scale - 2.0 && (r as f32) <= (flowed.bottom() - smartnotes::model::page_rect(1).y) * scale + scale),
            "the flowed print sits inside the flowed box"
        );
        let mut laid = Vec::new();
        for p in &n.pages {
            laid.extend(print_rows(&smartnotes::store::picture(&dir, p.back.unwrap()).unwrap()));
        }
        assert_eq!(laid, print_rows(&sheet), "no print row was lost or reordered by the flow");
    }
    d.app.undo();
    {
        let n = d.app.note().unwrap();
        assert_eq!(n.questions.iter().map(|q| q.frame).collect::<Vec<_>>(), frames, "one undo restores every box exactly");
        assert_eq!(n.pages.iter().map(|p| p.back).collect::<Vec<_>>(), backs_before, "and the pages as they were");
        assert_eq!(n.items()[ink_item].bounds, ink_bounds, "and the ink");
    }
    d.app.redo();
    assert_eq!(d.app.note().unwrap().pages.iter().map(|p| p.back).collect::<Vec<_>>(), after_backs, "redo flows it again");
    std::fs::remove_dir_all(dir).unwrap();
}

/// Band cuts pass only through near-paper blank: a light figure the
/// print finder cannot see still blocks every cut through it.
/// (Round-1 finding 3.)
#[test]
fn a_light_figure_is_never_cut_through() {
    let mut sheet = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 430., 24., "2. Solve x + 1 = 5"),
        ],
        &[],
    );
    // A solid figure at luminance 190, spanning y 300-380: well below
    // paper, well above the print finder's threshold.
    let (w, h) = smartnotes::print::PAGE_PX;
    let (x0, x1) = ((100.0 * w as f32 / smartnotes::model::PAGE_W) as u32, (700.0 * w as f32 / smartnotes::model::PAGE_W) as u32);
    let (y0, y1) = ((300.0 * h as f32 / smartnotes::model::PAGE_H) as u32, (380.0 * h as f32 / smartnotes::model::PAGE_H) as u32);
    for y in y0..y1 {
        for x in x0..x1 {
            let at = ((y * w + x) * 4) as usize;
            sheet.rgba[at..at + 4].copy_from_slice(&[190, 190, 190, 255]);
        }
    }
    assert_eq!(smartnotes::find::found(&sheet, true).len(), 2, "the figure is invisible to the finder, as fixtures go");
    let bands = smartnotes::room::plan(&sheet, true, smartnotes::room::ROOM_UNDER).expect("blank paper exists around the figure");
    for band in &bands[..bands.len().saturating_sub(1)] {
        assert!(
            band.src_bottom < 298.0 || band.src_bottom > 382.0,
            "no cut through the light figure, got {}",
            band.src_bottom
        );
    }
    // The strict blank test sees the figure, so the widest blank stretch
    // between the questions lies wholly above or below it.
    let occ = smartnotes::find::occupancy(&sheet);
    let cut = smartnotes::find::blank_cut(&occ, 240.0, 420.0).expect("a blank stretch exists");
    assert!(cut < 298.0 || cut > 382.0, "the strict blank test sees the figure: {cut}");
}

/// Uneven light must not stop every cut: on pages whose paper darkens
/// across the width (a photographed page, a shadow, a grey scan) or
/// carries noise, the local paper level still finds the blank band
/// between the questions, the plan still cuts there, and Add room's
/// blank test still passes on visually blank paper. (Round-2 finding 3.)
#[test]
fn gradient_grey_and_noisy_pages_still_find_blank_bands() {
    let base = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 430., 24., "2. Solve x + 1 = 5"),
        ],
        &[],
    );
    let scale = |b: &smartnotes::store::Bitmap, f: &dyn Fn(u32, u32, u32) -> u32| {
        let rgba = b
            .rgba
            .chunks(4)
            .enumerate()
            .flat_map(|(i, p)| {
                let lum = f(i as u32 % b.w, i as u32 / b.w, (p[0] as u32 * 3 + p[1] as u32 * 6 + p[2] as u32) / 10);
                [lum as u8, lum as u8, lum as u8, 255]
            })
            .collect();
        smartnotes::store::Bitmap { w: b.w, h: b.h, rgba }
    };
    // Pages darkening left to right by 20% and by 35%, a uniform grey
    // scan at 185, and white paper with ±25 luminance noise (seeded, so
    // the fixture is the same every run).
    let mut noisy = base.clone();
    let mut seed = 0x1234_5678u32;
    for px in noisy.rgba.chunks_mut(4) {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let d = ((seed >> 16) % 51) as i32 - 25;
        for c in px[..3].iter_mut() {
            *c = (*c as i32 + d).clamp(0, 255) as u8;
        }
    }
    let variants: Vec<(&str, smartnotes::store::Bitmap)> = vec![
        ("gradient 20%", scale(&base, &|x, _, lum| lum * (100 - 20 * x / base.w) / 100)),
        ("gradient 35%", scale(&base, &|x, _, lum| lum * (100 - 35 * x / base.w) / 100)),
        ("grey 185", scale(&base, &|_, _, lum| lum * 185 / 255)),
        ("noise", noisy),
    ];
    for (name, sheet) in &variants {
        assert_eq!(smartnotes::find::found(sheet, true).len(), 2, "{name}: both questions are still found");
        let occ = smartnotes::find::occupancy(sheet);
        let cut = smartnotes::find::blank_cut(&occ, 240.0, 420.0).unwrap_or_else(|| panic!("{name}: a blank band exists between the questions"));
        assert!(cut > 240.0 && cut < 420.0, "{name}: the cut sits between the questions: {cut}");
        assert!(smartnotes::find::blank_at(sheet, 327.0), "{name}: the blank band itself reads blank");
        match smartnotes::room::plan(sheet, true, smartnotes::room::ROOM_UNDER) {
            Some(bands) => {
                for band in &bands[..bands.len().saturating_sub(1)] {
                    assert!(band.src_bottom > 240.0 && band.src_bottom < 420.0, "{name}: the plan cuts between the questions: {}", band.src_bottom);
                }
            }
            None => panic!("{name}: the page still lays out with room"),
        }
    }
    // End to end, the 35% gradient imports laid out instead of being
    // left unlaid.
    let dir = folder("worksheet-gradient-import");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = &variants[1].1;
    let d = import_generated(&dir, 1000, sheet, true);
    let n = d.app.note().unwrap();
    assert_eq!(n.pages.len(), 2, "the gradient page laid out onto two pages");
    assert!(n.pages.iter().all(|p| p.back.is_some() && p.back != Some(1000)), "into band canvases, not the raw sheet");
    assert_ne!(d.app.shown_toast(), Some("This page couldn't be laid out with room"), "and no apology for it");
    drop(d);
    std::fs::remove_dir_all(dir).unwrap();
}

/// When no blank band separates the questions, the page is left as it
/// was but the writer is told, instead of the layout silently not
/// happening. (Round-2 finding 3.)
#[test]
fn a_page_with_no_blank_band_says_so_instead_of_staying_unlaid_in_silence() {
    let mut sheet = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 430., 24., "2. Solve x + 1 = 5"),
        ],
        &[],
    );
    // A light figure covering the whole gap but a sliver at each end:
    // no stretch of blank rows 18 units tall remains to cut in.
    let (w, h) = smartnotes::print::PAGE_PX;
    let (x0, x1) = ((100.0 * w as f32 / smartnotes::model::PAGE_W) as u32, (700.0 * w as f32 / smartnotes::model::PAGE_W) as u32);
    let (y0, y1) = ((216.0 * h as f32 / smartnotes::model::PAGE_H) as u32, (396.0 * h as f32 / smartnotes::model::PAGE_H) as u32);
    for y in y0..y1 {
        for x in x0..x1 {
            let at = ((y * w + x) * 4) as usize;
            sheet.rgba[at..at + 4].copy_from_slice(&[190, 190, 190, 255]);
        }
    }
    assert_eq!(smartnotes::find::found(&sheet, true).len(), 2, "both questions are found");
    assert!(smartnotes::room::plan(&sheet, true, smartnotes::room::ROOM_UNDER).is_none(), "but no safe layout opens");
    let dir = folder("worksheet-no-cut");
    std::fs::create_dir_all(&dir).unwrap();
    let d = import_generated(&dir, 1000, &sheet, true);
    let n = d.app.note().unwrap();
    assert_eq!(n.pages.len(), 1);
    assert_eq!(n.pages[0].back, Some(1000), "the page is left exactly as it was");
    assert_eq!(
        n.alive().map(|q| n.questions[q].frame).collect::<Vec<_>>(),
        smartnotes::find::questions(&sheet, true),
        "with its plain boxes"
    );
    assert_eq!(
        d.app.shown_toast(),
        Some("This page couldn't be laid out with room"),
        "and the writer is told instead of left guessing"
    );
    drop(d);
    std::fs::remove_dir_all(dir).unwrap();
}

/// Add room on the last question opens only the room that fits; it
/// appends no blank page when nothing flows onto one. (Finding 4.)
#[test]
fn add_room_on_the_last_question_adds_no_blank_page() {
    let dir = folder("worksheet-last-room");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = cramped_sheet();
    let mut d = import_generated(&dir, 1000, &sheet, false);
    d.wait(0.5);
    let last = d.app.note().unwrap().alive().last().unwrap();
    let before = d.app.note().unwrap().questions[last].frame;
    d.app.tap(Hit::Question(last));
    d.wait(3.0);
    d.press(Hit::QuestionRoom(last));
    let n = d.app.note().unwrap();
    assert_eq!(n.pages.len(), 1, "no spurious blank page, and none exported");
    assert_ne!(n.pages[0].back, Some(1000), "the page picture was split and kept");
    let grew = n.questions[last].frame.h - before.h;
    assert!(grew > 0.0 && grew < 40.0, "only the fitted room opens: {grew}");
    let b = smartnotes::store::picture(&dir, n.pages[0].back.unwrap()).unwrap();
    assert_eq!(print_rows(&b), print_rows(&sheet), "every print row is still on the one page");
    std::fs::remove_dir_all(dir).unwrap();
}

/// A replaced page picture is never deleted while this session's undo
/// or redo can still name it: undoing Add room must restore a working
/// printed page, and saving then reopening must keep it. Orphans are
/// collected only when the notes are next opened, when no history
/// survives to name them. A refused press still saves no canvas, and
/// failed operations may delete only canvases nothing ever referenced.
/// (Round-1 finding 5, corrected by round-2 finding 2.)
#[test]
fn replaced_pictures_stay_while_undo_can_name_them_and_are_collected_at_open() {
    let assets = |dir: &Path| {
        let mut ids: Vec<u64> = std::fs::read_dir(dir)
            .unwrap()
            .flatten()
            .filter_map(|e| {
                let name = e.file_name().to_string_lossy().into_owned();
                name.strip_prefix("asset-")
                    .and_then(|s| s.strip_suffix(".png"))
                    .and_then(|s| s.parse().ok())
            })
            .collect();
        ids.sort_unstable();
        ids
    };
    // A refused Add room (a lower print would be torn) saves no canvas.
    let dir = folder("worksheet-orphan-refused");
    std::fs::create_dir_all(&dir).unwrap();
    let torn = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"),
            smartnotes::print::print(65., 1330., 24., "2. Solve x + 1 = 5"),
        ],
        &[],
    );
    let mut d = import_generated(&dir, 1000, &torn, false);
    d.wait(0.5);
    assert_eq!(assets(&dir), vec![1000], "the imported sheet picture");
    let q1 = d.app.note().unwrap().alive().next().unwrap();
    d.app.tap(Hit::Question(q1));
    d.wait(3.0);
    d.press(Hit::QuestionRoom(q1));
    assert_eq!(assets(&dir), vec![1000], "the refused press orphaned no canvas");
    drop(d);
    std::fs::remove_dir_all(&dir).unwrap();
    // A successful Add room replaces the sheet picture but must keep
    // its file: the press's own undo entry names it. Undo restores the
    // old back, its file still loads, and save plus reopen is exact.
    let dir = folder("worksheet-orphan-replaced");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = cramped_sheet();
    let mut d = import_generated(&dir, 1000, &sheet, false);
    d.wait(0.5);
    let q1 = d.app.note().unwrap().alive().next().unwrap();
    d.app.tap(Hit::Question(q1));
    d.wait(3.0);
    d.press(Hit::QuestionRoom(q1));
    let pressed: Vec<u64> = d.app.note().unwrap().pages.iter().filter_map(|p| p.back).collect();
    assert!(!pressed.contains(&1000), "the press swapped in new canvases");
    assert!(assets(&dir).contains(&1000), "the replaced sheet picture is kept while undo can name it");
    d.app.undo();
    assert_eq!(d.app.note().unwrap().pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![Some(1000)], "undo restores the old back");
    let restored = smartnotes::store::picture(&dir, 1000).expect("the restored page's picture still loads from disk");
    assert_eq!(print_rows(&restored), print_rows(&sheet), "and shows the old print whole");
    d.app.save();
    let note_id = d.app.note().unwrap().id;
    drop(d);
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    let n = app.notes.iter().find(|n| n.id == note_id).expect("the saved worksheet");
    assert_eq!(n.pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![Some(1000)], "save and reopen keeps the restored page");
    let reopened = smartnotes::store::picture(&dir, 1000).expect("the reopened page's picture is still there");
    assert_eq!(print_rows(&reopened), print_rows(&sheet), "with its print intact");
    assert_eq!(assets(&dir), vec![1000], "opening collected the canvases only redo named");
    drop(app);
    std::fs::remove_dir_all(&dir).unwrap();
    // Redo after undo, then save and reopen: the new canvases are the
    // saved pages, the old sheet is collected at the next open, and
    // every print row survives.
    let dir = folder("worksheet-orphan-redo");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = import_generated(&dir, 1000, &sheet, false);
    d.wait(0.5);
    let q1 = d.app.note().unwrap().alive().next().unwrap();
    d.app.tap(Hit::Question(q1));
    d.wait(3.0);
    d.press(Hit::QuestionRoom(q1));
    d.app.undo();
    d.app.redo();
    let backs: Vec<u64> = d.app.note().unwrap().pages.iter().filter_map(|p| p.back).collect();
    assert!(!backs.contains(&1000), "redo swapped the new canvases back in");
    assert!(assets(&dir).contains(&1000), "the old sheet is still kept for undo in this session");
    let note_id = d.app.note().unwrap().id;
    d.app.save();
    drop(d);
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    let mut kept: Vec<u64> = backs.clone();
    kept.sort_unstable();
    assert_eq!(assets(&dir), kept, "the next open collects the orphaned sheet picture");
    let n = app.notes.iter().find(|n| n.id == note_id).expect("the saved worksheet");
    assert_eq!(n.pages.iter().map(|p| p.back).collect::<Vec<_>>(), backs.iter().map(|b| Some(*b)).collect::<Vec<_>>());
    let mut laid = Vec::new();
    for p in &n.pages {
        laid.extend(print_rows(&smartnotes::store::picture(&dir, p.back.unwrap()).expect("every saved page picture loads")));
    }
    assert_eq!(laid, print_rows(&sheet), "redo, save and reopen keep every print row");
    std::fs::remove_dir_all(dir).unwrap();
}

/// Add room survives a save and reopen exactly: backs, boxes and ink.
#[test]
fn add_room_survives_save_and_reopen() {
    let dir = folder("worksheet-room-reopen");
    std::fs::create_dir_all(&dir).unwrap();
    let sheet = cramped_sheet();
    let mut d = import_generated(&dir, 1000, &sheet, false);
    d.wait(0.5);
    let (q1, q2) = (d.app.note().unwrap().alive().next().unwrap(), d.app.note().unwrap().alive().nth(1).unwrap());
    let f2 = d.app.note().unwrap().questions[q2].frame;
    let (a, b) = (screen(&d, f2.x + 30.0, f2.y + 12.0), screen(&d, f2.x + 160.0, f2.y + 12.0));
    d.drag(Kind::Pen, a, b);
    d.app.tap(Hit::Question(q1));
    d.wait(3.0);
    d.press(Hit::QuestionRoom(q1));
    let (id, backs, frames, ink) = {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the stroke");
        assert_eq!(n.items()[item].question, Some(q2));
        (
            n.id,
            n.pages.iter().map(|p| p.back).collect::<Vec<_>>(),
            n.questions.iter().map(|q| q.frame).collect::<Vec<_>>(),
            (n.items()[item].bounds, n.items()[item].question),
        )
    };
    d.app.save();
    drop(d);
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    let n = app.notes.iter().find(|n| n.id == id).expect("the saved worksheet");
    assert_eq!(n.pages.iter().map(|p| p.back).collect::<Vec<_>>(), backs, "the page pictures reopen exactly");
    assert_eq!(n.questions.iter().map(|q| q.frame).collect::<Vec<_>>(), frames, "and so do the boxes");
    let saved = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the saved stroke");
    assert_eq!((n.items()[saved].bounds, n.items()[saved].question), ink, "ink and its question survive too");
    std::fs::remove_dir_all(dir).unwrap();
}

/// One question taller than a page is never split by the layout plan,
/// and a long wrapped question as the finder actually boxes it (line
/// by line) keeps every print row through import. (Finding 6.)
#[test]
fn a_single_tall_question_is_never_split() {
    use smartnotes::draw::rect;
    use smartnotes::find::Found;
    let tall = Found { frame: rect(52.0, 100.0, 1024.0, 1380.0), print: rect(65.0, 120.0, 900.0, 1300.0) };
    let occ = vec![false; 2000];
    assert!(
        smartnotes::room::plan_found(&[tall], &occ, smartnotes::room::ROOM_UNDER).is_none(),
        "a band taller than a page refuses the layout before any canvas is saved"
    );
    // End to end, in the shape the finder boxes a long question: one
    // box per print line down the page. Importing it keeps the page's
    // print whole, in order, whatever layout follows.
    let dir = folder("worksheet-tall-question");
    std::fs::create_dir_all(&dir).unwrap();
    let mut lines = vec![smartnotes::print::print(65., 170., 24., "1. Working through a long question")];
    let mut y = 280.0;
    while y <= 1280.0 {
        lines.push(smartnotes::print::print(65., y, 24., "working through the steps"));
        y += 110.0;
    }
    let sheet = smartnotes::print::page(&lines, &[]);
    let d = import_generated(&dir, 1000, &sheet, true);
    let n = d.app.note().unwrap();
    assert!(n.alive().count() >= 2, "the long question is boxed line by line: {}", n.alive().count());
    for q in n.alive() {
        let f = n.questions[q].frame;
        let pr = smartnotes::model::page_rect(smartnotes::model::page_at(f.y));
        assert!(f.y >= pr.y && f.bottom() <= pr.bottom(), "every box sits whole on its page: {f:?}");
    }
    let mut laid = Vec::new();
    for p in &n.pages {
        laid.extend(print_rows(&smartnotes::store::picture(&dir, p.back.expect("a page picture")).unwrap()));
    }
    assert_eq!(laid, print_rows(&sheet), "no print row of the tall question was lost or reordered");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn on_page_fits_every_aspect_without_stretching() {
    use smartnotes::store::Bitmap;
    let fitted = |w: u32, h: u32| {
        let mut rgba = vec![255u8; (w * h * 4) as usize];
        for y in 100..150 {
            for x in 100..150 {
                let at = ((y * w + x) * 4) as usize;
                rgba[at..at + 4].copy_from_slice(&[0, 0, 0, 255]);
            }
        }
        let out = smartnotes::store::on_page(&Bitmap { w, h, rgba });
        assert_eq!((out.w, out.h), smartnotes::print::PAGE_PX);
        let dark = |x: u32, y: u32| out.rgba[((y * out.w + x) * 4) as usize] < 128;
        let (mut x0, mut y0, mut x1, mut y1) = (u32::MAX, u32::MAX, 0u32, 0u32);
        for y in 0..out.h {
            for x in 0..out.w {
                if dark(x, y) {
                    (x0, y0, x1, y1) = (x0.min(x), y0.min(y), x1.max(x), y1.max(y));
                }
            }
        }
        (x1 - x0 + 1, y1 - y0 + 1, x0)
    };
    // Letter, A4, legal, landscape and a big photo: the square stays square
    // (one scale factor), pushed in from the edges by the centring.
    for (w, h) in [(850, 1100), (827, 1169), (850, 1400), (1100, 850), (3000, 2000), (2000, 3000)] {
        let (bw, bh, x0) = fitted(w, h);
        assert!((bw as i64 - bh as i64).abs() <= 3, "{w}x{h}: the square stays square ({bw}x{bh})");
        assert!(x0 > 20, "{w}x{h}: the fitted page is centred, not stretched to the edge");
    }
}

#[test]
fn the_sample_worksheet_is_not_marked() {
    let d = Desk::with(|a| a.open(6));
    let n = d.app.note().unwrap();
    assert!(n.alive().all(|q| n.state(q) == State::Unread));
    assert!(n.answered(n.alive().next().unwrap()));
    assert!(!n.answered(n.alive().nth(1).unwrap()));
    assert!(n.worksheet(), "a real worksheet can be marked done");
    assert!(!d.app.notes[0].worksheet(), "the scripted demo is not one");
}

#[test]
fn completion_is_explicit_reversible_and_never_inferred() {
    let mut d = Desk::with(|a| a.open(6));
    // The sample worksheet's first question has ink, but no reader can prove it.
    assert!(d.app.note().unwrap().answered(0));
    assert_eq!(d.app.question_check(1), CheckState::NotStarted);
    assert_eq!(d.app.question_check(0), CheckState::Unavailable);
    assert_eq!(d.app.question_check(0).words(), "Checking unavailable");
    assert_eq!(d.app.line_check(0, 0), Some(CheckState::Unavailable));
    assert_eq!(d.app.live_mark(0, 0), Some(LiveMark::Unavailable));
    assert_eq!(d.app.note().unwrap().completed_count(), 0);

    // Marking it done is the writer's act, not a verdict on the work.
    d.app.tap(Hit::Question(0));
    d.wait(0.4);
    d.press(Hit::QuestionDone(0));
    let n = d.app.note().unwrap();
    assert!(n.completed(0));
    assert_eq!(n.completed_count(), 1);
    assert_eq!(d.app.question_check(0), CheckState::Unavailable, "a mark is not proof");

    // It is an ordinary undo step too.
    d.app.undo();
    assert!(!d.app.note().unwrap().completed(0));
    d.app.redo();
    assert!(d.app.note().unwrap().completed(0));
    d.wait(0.1);

    // The same button takes it back.
    d.press(Hit::QuestionDone(0));
    assert!(!d.app.note().unwrap().completed(0));
    assert_eq!(d.app.note().unwrap().completed_count(), 0);
}

/// Marks the first box of a just-imported worksheet, then makes its checker
/// state observable without a reader. Returns the saved note id, box and total.
fn mark_imported_question_done(d: &mut Desk) -> (u64, usize, usize) {
    let (note_id, q, total) = {
        let n = d.app.note().unwrap();
        assert!(n.worksheet(), "an imported page boxes real questions");
        assert_eq!(n.completed_count(), 0);
        (n.id, n.alive().next().expect("a boxed question"), n.alive().count())
    };
    assert!(total >= 2, "the fixture has more than one box");
    d.app.tap(Hit::Question(q));
    d.wait(0.4);
    d.press(Hit::QuestionDone(q));
    let n = d.app.note().unwrap();
    assert!(n.completed(q));
    assert_eq!(n.completed_count(), 1, "the library's N of M comes from this count");
    assert_eq!(n.alive().count(), total);
    assert_eq!(d.app.question_check(q), CheckState::NotStarted);
    assert_eq!(d.app.question_check(q).words(), "Not started");

    // A written line has no reader in this build. The stepper says so, and
    // writing does not take the writer's mark back.
    let f = n.questions[q].frame;
    let (a, b) = (screen(d, f.x + 20.0, f.y + 35.0), screen(d, f.x + 140.0, f.y + 35.0));
    d.drag(Kind::Pen, a, b);
    assert_eq!(d.app.question_check(q), CheckState::Unavailable);
    assert_eq!(d.app.question_check(q).words(), "Checking unavailable");
    assert!(d.app.note().unwrap().completed(q));
    assert_eq!(d.app.note().unwrap().completed_count(), 1);
    (note_id, q, total)
}

#[test]
fn completion_works_through_a_real_pdf_picker() {
    let dir = folder("progress-real-pdf");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    d.app.import_pdf();
    let id = pdf_ask(&d.app);
    stage_page(&dir, id, "1. Solve x + 2 = 3");
    d.app.pdf_ready(id, 1, 1, "Picker worksheet");
    d.wait(0.2);
    assert_eq!(d.app.note().unwrap().name, "Picker worksheet");
    let picked = d.app.note().unwrap();
    assert_eq!(picked.pages.len(), 2, "the laid-out page count is exact");
    assert!(picked.pages.iter().all(|p| p.back.is_some() && p.back != Some(id)), "the picked sheet's pages came in");
    let (note_id, q, total) = mark_imported_question_done(&mut d);
    d.app.save();
    drop(d);

    let app = App::load(1200.0, 750.0, 2.0, &dir);
    let n = app.notes.iter().find(|n| n.id == note_id).expect("the imported worksheet");
    assert!(n.completed(q));
    assert_eq!((n.completed_count(), n.alive().count()), (1, total));
    assert!(n.worksheet());
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn completion_works_through_a_real_camera_scan() {
    let dir = folder("progress-real-camera");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |_| {});
    d.app.tap(Hit::Scan);
    let id = camera_ask(&d.app);
    stage_page(&dir, id, "1. Solve x + 2 = 3");
    d.app.picture_ready(id);
    d.wait(0.2);
    let scanned = d.app.note().unwrap();
    assert_eq!(scanned.pages.len(), 2, "the laid-out page count is exact");
    assert!(scanned.pages.iter().all(|p| p.back.is_some() && p.back != Some(id)), "the scanned sheet's pages came in");
    let (note_id, q, total) = mark_imported_question_done(&mut d);
    d.app.save();
    drop(d);

    let app = App::load(1200.0, 750.0, 2.0, &dir);
    let n = app.notes.iter().find(|n| n.id == note_id).expect("the scanned worksheet");
    assert!(n.completed(q));
    assert_eq!((n.completed_count(), n.alive().count()), (1, total));
    assert!(n.worksheet());
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_proven_question_is_not_completed_by_its_proof() {
    use smartnotes::reader::Fixture;

    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")]);
    assert!(d.app.read_due(&mut reader));
    let n = d.app.note().unwrap();
    assert!(matches!(n.line_states()[&0][2], LineState::Proven));
    assert_eq!(d.app.question_check(0), CheckState::Proven);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven));
    assert!(!n.completed(0));
    assert_eq!(n.completed_count(), 0, "proof is not the writer marking it done");

    // A further edit retires the old proof and waits honestly.
    draw_line(&mut d, 380.0);
    assert_eq!(d.app.question_check(0), CheckState::Pending);
    assert_eq!(d.app.line_check(0, 3), Some(CheckState::Pending));
    assert!(!d.app.note().unwrap().completed(0));
}

#[test]
fn explicit_progress_survives_editing_undo_reorder_and_reopen() {
    let dir = folder("worksheet-progress");
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.open(6));
    let id = d.app.note().unwrap().id;
    d.app.tap(Hit::QuestionDone(1));
    assert_eq!(d.app.note().unwrap().completed_count(), 1);

    // Working in another box does not silently change what was marked.
    let ink = d.ink();
    let (a, b) = (screen(&d, 200.0, 200.0), screen(&d, 300.0, 250.0));
    d.drag(Kind::Pen, a, b);
    assert!(d.ink() > ink, "the edit made a stroke");
    assert_eq!(d.app.note().unwrap().completed_count(), 1);
    d.app.undo();
    assert_eq!(d.app.note().unwrap().completed_count(), 1);

    // Reordering pages carries the mark with its question.
    d.app.tap(Hit::PageDown(0));
    assert_eq!(d.app.note().unwrap().completed_count(), 1);
    d.app.undo();
    assert!(d.app.note().unwrap().completed(1));

    // Leaving and coming back keeps it.
    d.app.go_home();
    d.app.open(6);
    assert_eq!(d.app.note().unwrap().completed_count(), 1);

    // So does closing and reopening the app.
    d.app.save();
    drop(d);
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    let n = app.notes.iter().find(|n| n.id == id).expect("the saved worksheet");
    assert_eq!(n.completed_count(), 1);
    assert!(n.completed(1));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn completion_survives_a_backup_round_trip() {
    use smartnotes::demo::BUILT_IN;

    let (from, to) = (folder("progress-backup-from"), folder("progress-backup-to"));
    let mut source = App::load(1200.0, 750.0, 2.0, &from);
    source.pages_ready(BUILT_IN, 1, "Progress sheet");
    let q = source.note().unwrap().alive().next().expect("a question");
    source.tap(Hit::QuestionDone(q));
    assert_eq!(source.note().unwrap().completed_count(), 1);
    source.save();

    let mut app = App::load(1200.0, 750.0, 2.0, &to);
    std::fs::create_dir_all(to.join("restore")).unwrap();
    for e in std::fs::read_dir(&from).unwrap().flatten() {
        std::fs::copy(e.path(), to.join("restore").join(e.file_name())).unwrap();
    }
    app.restored();
    let n = app.notes.iter().find(|n| n.name == "Progress sheet").expect("the restored worksheet");
    assert_eq!(n.completed_count(), 1, "completion came back with the note");
    std::fs::remove_dir_all(from).unwrap();
    std::fs::remove_dir_all(to).unwrap();
}

#[test]
fn typed_checks_record_progress_once_respect_the_switch_and_clear() {
    use smartnotes::concepts::Concept;
    use smartnotes::settings::Set;
    let dir = folder("history-app");
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("2x+6=14\n2x=8\nx=5");
    d.app.key('\u{1b}');
    d.wait(0.3);
    assert_eq!(d.app.progress.events.len(), 2, "closing the box with Escape still records its checked lines");
    assert!(d.app.progress.events.iter().all(|e| e.topic == Concept::LinearEquations));
    assert!(d.app.progress.events.iter().any(|e| e.right));
    assert!(d.app.progress.events.iter().any(|e| !e.right));
    // Turning the switch off keeps a new box out of the history.
    d.app.tap(Hit::Set(Set::Progress));
    assert!(!d.app.shelf.prefs.progress);
    d.app.tool = Tool::Words;
    d.tap(650.0, 450.0);
    d.write("x+1=5\nx=4");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(0.5);
    assert_eq!(d.app.progress.events.len(), 2, "nothing is counted while the switch is off");
    d.app.tap(Hit::Set(Set::Progress));
    assert!(d.app.shelf.prefs.progress);
    // The Progress screen settles, and clearing it writes at once.
    d.app.go_home();
    d.wait(1.0);
    d.app.tap(Hit::Progress);
    d.wait(1.0);
    assert_eq!(d.app.screen, Screen::Progress);
    assert_eq!(d.app.wake(), None, "an idle Progress screen draws nothing");
    d.app.tap(Hit::Sure(Sure::ClearProgress));
    d.app.tap(Hit::ClearProgress);
    d.wait(0.2);
    assert!(d.app.progress.events.is_empty());
    assert_eq!(smartnotes::progress::load(&dir).events.len(), 0, "clearing is saved at once");
    assert!(d.app.shown_toast().is_some_and(|t| t.contains("cleared")));
    drop(d);
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    assert!(app.progress.events.is_empty(), "cleared history stays cleared after reopening");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn restoring_a_backup_moves_progress_to_the_restored_note() {
    let (from, to) = (folder("history-backup-from"), folder("history-backup-to"));
    let mut source = Desk::of(App::load(1200.0, 750.0, 2.0, &from), |a| a.new_note());
    source.app.tool = Tool::Words;
    source.tap(300.0, 240.0);
    source.write("x+1=3\nx=2");
    source.app.tap(Hit::Tool(Tool::Pen));
    source.wait(0.3);
    assert_eq!(source.app.progress.events.len(), 1);
    let i = source.app.notes.len() - 1;
    let old_note = source.app.notes[i].id;
    assert_eq!(source.app.progress.events[0].note, smartnotes::progress::note_key(old_note));
    source.app.save();
    drop(source);

    let mut app = App::load(1200.0, 750.0, 2.0, &to);
    // Give the destination a new note so the restored note must get a fresh id.
    app.new_note();
    app.save();
    let before: Vec<u64> = app.notes.iter().map(|n| n.id).collect();
    stage_lock_backup(&from, &to);
    app.restored();
    let restored = app.notes.iter().find(|n| !before.contains(&n.id)).expect("restored note");
    assert_ne!(restored.id, old_note);
    let moved = smartnotes::progress::note_key(restored.id);
    assert_eq!(app.progress.events.len(), 1, "backup event moved, not copied");
    assert_eq!(app.progress.events[0].note, moved, "progress follows the restored note");
    // Saving and reopening keeps it; restoring the same backup again adds nothing.
    app.save();
    drop(app);
    let mut app = Desk::of(App::load(1200.0, 750.0, 2.0, &to), |_| {});
    let count = app.app.progress.events.len();
    assert_eq!(count, 1);
    stage_lock_backup(&from, &to);
    app.app.restored();
    assert_eq!(app.app.progress.events.len(), count, "restoring again adds nothing");
    assert_eq!(app.app.progress.events[0].note, moved);
    std::fs::remove_dir_all(from).unwrap();
    std::fs::remove_dir_all(to).unwrap();
}

#[test]
fn a_late_reply_cannot_take_back_a_marked_question() {
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let batch = d.app.take_reader_batch().expect("a settled question");
    d.app.tap(Hit::QuestionDone(0));
    assert!(d.app.note().unwrap().completed(0));
    assert!(d.app.back(), "leaves the note");
    assert!(!d.app.finish_reader_batch(batch.id, Vec::new()), "a reply after leaving is dropped");
    let i = d.app.notes.len() - 1;
    d.app.open(i);
    assert!(d.app.note().unwrap().completed(0));
}

#[test]
fn notes_from_version_two_still_open() {
    let dir = folder("old-v2");
    std::fs::create_dir_all(&dir).unwrap();
    for e in std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/old-v2")).unwrap().flatten() {
        std::fs::copy(e.path(), dir.join(e.file_name())).unwrap();
    }
    let mut app = App::load(1200.0, 750.0, 2.0, &dir);
    let n = app.notes.iter().find(|n| n.name == "Version two note").expect("the version two note");
    assert!(n.live_items().any(|i| matches!(&i.body, Body::Words { text, .. } if text == "hello again")));
    assert_eq!(n.completed_count(), 0);
    // Saved again in the new way, and read back the same.
    app.save();
    let again = App::load(1200.0, 750.0, 2.0, &dir);
    let n = again.notes.iter().find(|n| n.name == "Version two note").expect("the resaved note");
    assert!(n.live_items().any(|i| matches!(&i.body, Body::Words { text, .. } if text == "hello again")));
    std::fs::remove_dir_all(dir).unwrap();
}

// ---- graphs ----

/// A wobbly version of a line or curve from 0 to 1.
fn wobbly(f: impl Fn(f32) -> [f32; 2]) -> Vec<[f32; 2]> {
    (0..=40).map(|i| (i as f32, f(i as f32 / 40.0))).map(|(i, p)| [p[0] + (i * 1.7).sin() * 1.5, p[1] + (i * 1.3).cos() * 1.5]).collect()
}

impl Desk {
    /// Axes crossing at (500, 380) with ticks 40 apart, and a curve, by hand.
    fn sketch(&mut self, f: impl Fn(f32) -> f32) {
        self.path(Kind::Pen, &wobbly(|t| [290.0 + 420.0 * t, 384.0 - 8.0 * t]));
        self.path(Kind::Pen, &wobbly(|t| [504.0 - 8.0 * t, 570.0 - 400.0 * t]));
        for k in [-4, -3, -2, -1, 1, 2, 3, 4] {
            let at = 500.0 + 40.0 * k as f32;
            self.drag(Kind::Pen, [at, 372.0], [at + 1.0, 389.0]);
            self.drag(Kind::Pen, [492.0, at - 120.0], [508.0, at - 120.0]);
        }
        self.path(Kind::Pen, &wobbly(|t| {
            let x = -2.4 + 4.8 * t;
            [500.0 + 40.0 * x, 380.0 - 40.0 * f(x)]
        }));
    }
    fn type_at(&mut self, x: f32, y: f32, s: &str) {
        self.app.tap(Hit::Tool(Tool::Words));
        self.tap(x, y);
        self.write(s);
    }
    /// The graph of an equation, as it is now.
    fn plots(&self) -> Vec<(smartnotes::model::Graph, smartnotes::draw::Rect)> {
        self.app.note().unwrap().live_items().filter_map(|i| if let Body::Graph(g) = &i.body { Some((g.clone(), i.bounds)) } else { None }).collect()
    }
    fn strokes(&self) -> Vec<Vec<[f32; 2]>> {
        self.app.note().unwrap().live_items().filter(|i| !i.points().is_empty()).map(|i| i.points().iter().map(|p| [p.x, p.y]).collect()).collect()
    }
    fn links(&self) -> usize {
        self.app.note().unwrap().live_items().filter(|i| matches!(i.body, Body::Link { .. })).count()
    }
    /// Holds what's at `a`, and takes it to `b`.
    fn carry(&mut self, kind: Kind, a: [f32; 2], b: [f32; 2]) {
        self.send(1, kind, Phase::Down, a[0], a[1]);
        self.wait(1.0);
        for k in 1..=10 {
            let k = k as f32 / 10.0;
            self.send(1, kind, Phase::Move, a[0] + (b[0] - a[0]) * k, a[1] + (b[1] - a[1]) * k);
        }
        self.send(1, kind, Phase::Up, b[0], b[1]);
        self.wait(1.0);
    }
}

fn parabola(x: f32) -> f32 {
    x * x - 2.0
}

#[test]
fn a_sketched_graph_tidies_itself_and_one_undo_untidies_it() {
    let mut d = Desk::new();
    d.sketch(parabola);
    let rough = d.strokes();
    // Not while you're still drawing.
    d.wait(0.5);
    assert_eq!(d.strokes(), rough);
    d.wait(1.0);
    let tidy = d.strokes();
    assert_ne!(tidy, rough);
    // The level axis is level now, but for its arrow.
    let y = tidy[0][0][1];
    assert!(tidy[0].iter().filter(|p| p[1] == y).count() * 2 > tidy[0].len());
    d.press(Hit::UndoTidy);
    assert_eq!(d.strokes(), rough);
    // It stays the way you drew it.
    d.wait(6.0);
    assert_eq!(d.strokes(), rough);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn the_offer_to_untidy_goes_away() {
    let mut d = Desk::new();
    d.sketch(parabola);
    d.wait(2.0);
    d.find(Hit::UndoTidy);
    d.wait(5.0);
    assert!(d.app.place(Hit::UndoTidy).is_none());
    assert_eq!(d.app.wake(), None);
}

#[test]
fn only_graphs_are_tidied_and_only_if_you_like() {
    let mut d = Desk::new();
    let mut strokes = Vec::new();
    for (_, s) in smartnotes::hand::write("2x + 3 = 11 + t", 200.0, 200.0, 60.0, 3).into_iter().chain(smartnotes::hand::write("x^2 - 4 = fit", 200.0, 400.0, 60.0, 5)) {
        strokes.extend(s);
    }
    for s in strokes {
        d.path(Kind::Pen, &s.iter().map(|p| [p.x, p.y]).collect::<Vec<_>>());
    }
    let wrote = d.strokes();
    d.wait(2.0);
    assert_eq!(d.strokes(), wrote);

    let mut d = Desk::new();
    d.app.tap(Hit::Set(smartnotes::settings::Set::Graphs));
    d.sketch(parabola);
    let rough = d.strokes();
    d.wait(2.0);
    assert_eq!(d.strokes(), rough);
}

#[test]
fn an_equation_becomes_a_graph_clear_of_your_work() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [600.0, 250.0], [800.0, 260.0]);
    d.type_at(300.0, 250.0, "y = x^2 - 4");
    d.wait(0.5);
    let [x, y] = d.app.place(Hit::GraphIt(1)).expect("an offer to graph it");
    d.tap(x, y);
    let [(g, b)] = &d.plots()[..] else { panic!("no graph") };
    assert_eq!(g.text, "y = x^2 - 4");
    let n = d.app.note().unwrap();
    assert!(n.live_items().filter(|i| !matches!(i.body, Body::Graph(_))).all(|i| !matches!(i.body, Body::Ink { .. }) || !i.bounds.overlaps(b)));
    // Both roots and the bottom are in view.
    let v = g.view(*b);
    assert!([[-2.0, 0.0], [2.0, 0.0], [0.0, -4.0]].iter().all(|p| { let [x, y] = v.put(p[0], p[1]); b.has(x, y) }));
    d.app.undo();
    assert!(d.plots().is_empty());
    d.app.redo();
    assert_eq!(d.plots().len(), 1);
    // Ordinary words aren't offered one.
    d.type_at(300.0, 600.0, "hello");
    d.wait(0.5);
    let k = d.app.note().unwrap().items().len() - 1;
    assert!(d.app.place(Hit::GraphIt(k)).is_none());
}

#[test]
fn a_graph_moves_under_your_finger_and_comes_back() {
    let mut d = Desk::new();
    d.type_at(300.0, 250.0, "y = x^2 - 4");
    d.wait(0.3);
    d.press(Hit::GraphIt(0));
    let (was, b) = d.plots()[0].clone();
    let mid = { let p = d.app.scene.camera.to_screen(b); [p.x + p.w / 2.0, p.y + p.h / 2.0] };
    d.drag(Kind::Finger, mid, [mid[0] + 60.0, mid[1]]);
    d.wait(0.5);
    let moved = d.plots()[0].0.clone();
    assert!((moved.mid[0] - (was.mid[0] - 60.0 * 2.0 * was.half / d.app.scene.camera.to_screen(b).w)).abs() < 0.05);
    d.press(Hit::PlotIn);
    assert!(d.plots()[0].0.half < moved.half);
    d.app.undo();
    assert_eq!(d.plots()[0].0, moved);
    d.app.undo();
    assert_eq!(d.plots()[0].0, was);
    // The pen doesn't draw in it while it's open, and does once it isn't.
    let before = d.ink();
    d.app.tap(Hit::Tool(Tool::Pen));
    d.drag(Kind::Pen, mid, [mid[0] + 40.0, mid[1]]);
    assert_eq!(d.ink(), before);
    d.drag(Kind::Pen, [900.0, 640.0], [960.0, 640.0]);
    d.drag(Kind::Pen, mid, [mid[0] + 40.0, mid[1]]);
    assert_eq!(d.ink(), before + 2);
    d.wait(6.0);
    assert_eq!(d.app.wake(), None);
}

/// An equation is taken exactly as typed: the keyboard is asked for no
/// suggestions or corrections there, while words keep them.
#[test]
fn an_equation_asks_for_a_literal_keyboard() {
    let mut d = Desk::new();
    d.app.tap(Hit::Equation);
    let last = d.app.asks.iter().rev().find(|a| matches!(a, Ask::Keyboard(_)));
    assert_eq!(last, Some(&Ask::Keyboard(Keys::Literal)));
    d.write("x + 1\n");
    assert_eq!(d.app.asks.iter().rev().find(|a| matches!(a, Ask::Keyboard(_))), Some(&Ask::Keyboard(Keys::Off)));
    // So is what a misread line really says.
    let mut d = live_desk();
    d.app.asks.clear();
    d.app.tap(Hit::LiveFix(0, 1));
    assert_eq!(d.app.asks.iter().rev().find(|a| matches!(a, Ask::Keyboard(_))), Some(&Ask::Keyboard(Keys::Literal)));
    let mut d = Desk::new();
    d.type_at(800.0, 250.0, "notes");
    assert!(d.app.asks.contains(&Ask::Keyboard(Keys::Text)));
    assert!(!d.app.asks.contains(&Ask::Keyboard(Keys::Literal)));
}

/// The explainer's address, model and key are not words: a capital or a
/// correction would break them, and the masked key would not show it.
#[test]
fn explainer_settings_ask_for_a_keyboard_that_changes_nothing() {
    use smartnotes::settings::Topic;
    let mut d = Desk::new();
    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.3);
    for h in [Hit::ExplainerEndpoint, Hit::ExplainerModel, Hit::ExplainerModelFilter, Hit::ExplainerKey] {
        d.app.asks.clear();
        d.app.tap(h);
        assert_eq!(d.app.asks.iter().rev().find(|a| matches!(a, Ask::Keyboard(_))), Some(&Ask::Keyboard(Keys::Address)), "{h:?}");
    }
    d.app.asks.clear();
    d.app.tap(Hit::Search);
    assert!(d.app.asks.contains(&Ask::Keyboard(Keys::Text)), "words keep their help");
}

#[test]
fn changing_the_equation_changes_the_graph() {
    let mut d = Desk::new();
    d.app.tap(Hit::Equation);
    d.wait(0.3);
    d.write("x + 1\n");
    d.wait(0.3);
    assert!(!d.app.is_typing());
    assert_eq!(d.words(), ["y = x + 1"]);
    assert_eq!(d.plots()[0].0.text, "y = x + 1");
    let at = d.app.note().unwrap().items().iter().find(|i| matches!(i.body, Body::Words { .. })).unwrap().bounds;
    let p = d.app.scene.camera.to_screen(at);
    d.app.tap(Hit::Tool(Tool::Words));
    // The first tap puts the graph down, and opens the words.
    d.tap(p.x + 12.0, p.y + 16.0);
    if !d.app.is_typing() {
        d.tap(p.x + 12.0, p.y + 16.0);
    }
    d.write("0");
    d.app.tap(Hit::Tool(Tool::Pen));
    assert_eq!(d.plots()[0].0.text, "y = x + 10");
    d.app.undo();
    assert_eq!((d.words()[0].as_str(), d.plots()[0].0.text.as_str()), ("y = x + 1", "y = x + 1"));
    // Nothing typed, nothing left behind.
    let mut d = Desk::new();
    d.app.tap(Hit::Equation);
    d.app.key('\u{1b}');
    assert_eq!(d.ink(), 0);
}

#[test]
fn an_equation_dropped_on_a_sketch_checks_it() {
    for kind in [Kind::Pen, Kind::Finger] {
        let mut d = Desk::new();
        // It ought to bend back up on the right.
        d.sketch(|x| if x < 0.6 { parabola(x) } else { parabola(0.6) + (x - 0.6) * 0.2 });
        d.wait(7.0);
        d.type_at(800.0, 250.0, "y = x^2 - 2");
        d.app.tap(Hit::Tool(Tool::Pen));
        d.wait(2.0);
        let ink = d.strokes();
        d.carry(kind, [820.0, 250.0], [540.0, 380.0]);
        assert_eq!(d.strokes(), ink, "{kind:?}");
        assert_eq!(d.app.checks(), [(State::Wrong, "This part is off".into())], "{kind:?}");
        d.wait(6.0);
        assert_eq!(d.app.wake(), None);
        let k = d.app.note().unwrap().items().len() - 1;
        d.press(Hit::Unlink(k));
        assert_eq!((d.links(), d.app.checks().len()), (0, 0));
        d.app.undo();
        d.wait(0.2);
        assert_eq!((d.links(), d.app.checks().len()), (1, 1));
    }
}

#[test]
fn a_good_sketch_matches_and_a_bare_one_is_never_wrong() {
    let mut d = Desk::new();
    d.sketch(parabola);
    d.wait(1.5);
    d.type_at(800.0, 250.0, "y = x^2 - 2");
    d.wait(0.3);
    let k = d.app.note().unwrap().items().iter().position(|i| matches!(i.body, Body::Words { .. })).unwrap();
    d.press(Hit::CheckIt(k));
    assert_eq!(d.app.checks(), [(State::Right, "Matches".into())]);
    let link = d.app.note().unwrap().items().len() - 1;
    // Another scale is another question.
    d.press(Hit::Worth(link));
    assert_eq!(d.app.checks()[0].0, State::Unread);

    let mut d = Desk::new();
    d.path(Kind::Pen, &wobbly(|t| [290.0 + 420.0 * t, 384.0 - 8.0 * t]));
    d.path(Kind::Pen, &wobbly(|t| [504.0 - 8.0 * t, 570.0 - 400.0 * t]));
    d.path(Kind::Pen, &wobbly(|t| [320.0 + 350.0 * t, 250.0 + 200.0 * t]));
    d.wait(1.5);
    d.type_at(800.0, 250.0, "y = x^2 - 2");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(0.5);
    d.carry(Kind::Pen, [820.0, 250.0], [540.0, 380.0]);
    assert_eq!(d.app.checks(), [(State::Unread, "Add tick marks".into())]);
}

#[test]
fn graphs_are_kept_and_go_in_the_pdf() {
    let dir = folder("graphs");
    let start = || App::load(1200.0, 750.0, 2.0, &dir);
    let mut d = Desk::of(start(), |a| a.new_note());
    d.sketch(parabola);
    d.wait(1.5);
    d.type_at(800.0, 250.0, "y = sin(x)");
    d.wait(0.3);
    let k = d.app.note().unwrap().items().iter().position(|i| matches!(i.body, Body::Words { .. })).unwrap();
    d.press(Hit::CheckIt(k));
    d.app.tap(Hit::GraphIt(k));
    d.wait(2.0);
    d.app.tap(Hit::Export);
    let Some(Ask::Export(path, _)) = d.app.asks.iter().find(|a| matches!(a, Ask::Export(..))).cloned() else { panic!("nothing to save") };
    assert!(std::fs::read(path).unwrap().starts_with(b"%PDF-"));
    let (id, items) = (d.app.note().unwrap().id, d.app.note().unwrap().items().to_vec());
    assert!(items.iter().any(|i| matches!(i.body, Body::Graph(_))) && items.iter().any(|i| matches!(i.body, Body::Link { .. })));
    drop(d);
    assert_eq!(start().notes.iter().find(|n| n.id == id).unwrap().items(), items);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_reader_transcript_is_proven_but_never_marks_itself() {
    use smartnotes::line_input::Input;
    use smartnotes::reader::{read_question, LineReader, Read};

    struct Script(std::vec::IntoIter<Read>);
    impl LineReader for Script { fn read(&mut self, _: &Input) -> Read { self.0.next().expect("one read per line") }
    }

    let n = reader_note_with_three_lines(9, "reader");
    let mut reader = Script(vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")].into_iter());
    assert!(matches!(read_question(&n, 0, &mut reader)[2], LineState::Wrong { .. }));
    let mut reader = Script(vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")].into_iter());
    assert_eq!(read_question(&n, 0, &mut reader), [LineState::Premise, LineState::Proven, LineState::Proven]);
}

#[test]
fn a_reader_transcript_reads_other_unknown_names() {
    use smartnotes::line_input::Input;
    use smartnotes::reader::{read_question, LineReader, Read};

    struct Script(std::vec::IntoIter<Read>);
    impl LineReader for Script { fn read(&mut self, _: &Input) -> Read { self.0.next().expect("one read per line") }
    }

    let n = reader_note_with_three_lines(10, "reader-unknown");
    let mut reader = Script(
        vec![
            strong_read("a^2+3^2=5^2"),
            strong_read("a=4"),
            strong_read("a=4 or a=-4"),
        ]
        .into_iter(),
    );
    assert_eq!(
        read_question(&n, 0, &mut reader),
        [
            LineState::Premise,
            LineState::Unsupported(StepError::IncompleteSolutions),
            LineState::Proven,
        ]
    );
    let mut reader = Script(
        vec![
            strong_read("sin(theta)=1/2 for 0 <= theta <= 2pi"),
            strong_read("theta=pi/6"),
            strong_read("theta=pi/6 or theta=5pi/6"),
        ]
        .into_iter(),
    );
    assert_eq!(
        read_question(&n, 0, &mut reader),
        [
            LineState::Premise,
            LineState::Unsupported(StepError::IncompleteSolutions),
            LineState::Proven,
        ]
    );
}

#[test]
fn typed_unknown_under_another_letter_is_checked_as_the_unknown() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "Pythagoras:\n\
         a^2 + 3^2 = 5^2\n\
         a = 4\n\
         a = 4 or a = -4\n\
         a = 5 or a = -4\n\
         Negative root:\n\
         a^2 + 3^2 = 5^2\n\
         a = -4\n\
         Linear:\n\
         2n + 3 = 11\n\
         n = 4\n\
         n = 5\n\
         Trig:\n\
         sin(theta) = 1/2 for 0 <= theta <= 2pi\n\
         theta = pi/6 or theta = 5pi/6\n\
         Trig incomplete:\n\
         sin(theta) = 1/2 for 0 <= theta <= 2pi\n\
         theta = pi/6\n\
         Trig wrong:\n\
         sin(theta) = 1/2 for 0 <= theta <= 2pi\n\
         theta = pi/6 or theta = 7pi/6\n\
         Absolute:\n\
         |t - 2| = 5\n\
         t = 7 or t = -3\n\
         Geometry:\n\
         A = pi*r^2\n\
         r = 3\n\
         A = 9*pi",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    let at = |needle: &str| text.lines().position(|line| line == needle).unwrap();
    assert_eq!(
        states[at("a^2 + 3^2 = 5^2")],
        Some(LineState::Premise),
        "the written a starts its own chain: {states:?}"
    );
    assert_eq!(
        states[at("a = 4")],
        Some(LineState::Unsupported(StepError::IncompleteSolutions)),
        "the one positive root is still grey as incomplete: {states:?}"
    );
    assert_eq!(
        states[at("a = 4 or a = -4")],
        Some(LineState::Proven),
        "the complete a solution set is proven: {states:?}"
    );
    assert_eq!(
        states[at("a = -4")],
        Some(LineState::Unsupported(StepError::IncompleteSolutions)),
        "the negative root alone is still grey as incomplete: {states:?}"
    );
    match &states[at("a = 5 or a = -4")] {
        Some(LineState::Wrong { counterexample }) => assert_eq!(
            counterexample.values(),
            &[('a', Rational::from_int(5))],
            "the counterexample names the written a: {counterexample:?}"
        ),
        other => panic!("the wrong a solution set is red: {other:?}"),
    }
    assert_eq!(
        states[at("n = 4")],
        Some(LineState::Proven),
        "a linear equation in n is proven: {states:?}"
    );
    match &states[at("n = 5")] {
        Some(LineState::Wrong { counterexample }) => assert_eq!(
            counterexample.values(),
            &[('n', Rational::from_int(5))],
            "the counterexample names the written n: {counterexample:?}"
        ),
        other => panic!("a wrong n value is red: {other:?}"),
    }
    assert_eq!(
        states[at("sin(theta) = 1/2 for 0 <= theta <= 2pi")],
        Some(LineState::Premise),
        "the theta equation starts its own chain: {states:?}"
    );
    assert_eq!(
        states[at("theta = pi/6")],
        Some(LineState::Unsupported(StepError::IncompleteSolutions)),
        "one theta angle is still grey as incomplete: {states:?}"
    );
    assert_eq!(
        states[at("theta = pi/6 or theta = 5pi/6")],
        Some(LineState::Proven),
        "the complete theta solution set is proven: {states:?}"
    );
    assert!(
        matches!(
            states[at("theta = pi/6 or theta = 7pi/6")],
            Some(LineState::Wrong { .. })
        ),
        "a wrong theta solution set is red: {states:?}"
    );
    assert_eq!(
        states[at("t = 7 or t = -3")],
        Some(LineState::Proven),
        "an absolute equation in t is proven: {states:?}"
    );
    assert_eq!(
        states[at("A = 9*pi")],
        Some(LineState::Proven),
        "the exact formula and radius prove the area: {states:?}"
    );
}


#[test]
fn typed_wrong_named_roots_and_hints_name_the_written_letter() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "a^2 = 2\n\
         a = sqrt(2) or a = -sqrt(2)\n\
         a = sqrt(2) or a = 3/2\n\
         Next\n\
         sin(a) = 1/2 for 0 <= a <= 2pi\n\
         a = pi/6 or a = 7pi/4\n\
         Next\n\
         2n + 3 = 11\n\
         n = 4\n\
         n = 5",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let text = d.words().join("\n");
    let states = smartnotes::words::checks(&text);
    let at = |needle: &str| text.lines().position(|line| line == needle).unwrap();
    assert!(
        matches!(states[at("a = sqrt(2) or a = 3/2")], Some(LineState::Wrong { .. })),
        "the wrong named quadratic root is red: {states:?}"
    );
    assert!(
        matches!(states[at("a = pi/6 or a = 7pi/4")], Some(LineState::Wrong { .. })),
        "the wrong named trig solution is red: {states:?}"
    );
    assert!(
        matches!(states[at("n = 5")], Some(LineState::Wrong { .. })),
        "the wrong named linear value is red: {states:?}"
    );

    d.app.tap(Hit::Word(0, at("a = sqrt(2) or a = 3/2")));
    d.wait(0.5);
    let root = d.app.shown_hint().unwrap_or_default().to_string();
    assert!(
        root.contains("a = 3/2 does not solve the line above") && !root.contains("x ="),
        "the quadratic card names a: {root}"
    );

    d.app.tap(Hit::Word(0, at("a = pi/6 or a = 7pi/4")));
    d.wait(0.5);
    let trig = d.app.shown_hint().unwrap_or_default().to_string();
    assert!(
        trig.contains("a = 7π/4 is not a solution") && !trig.contains("x ="),
        "the trig card names a: {trig}"
    );

    d.app.tap(Hit::Word(0, at("n = 5")));
    d.wait(0.5);
    assert_eq!(d.app.shown_hint(), Some("Check this number."));
    d.app.shelf.prefs.answers = true;
    assert_eq!(
        d.app.shown_hint(),
        Some("n = 4"),
        "the repair uses the written name and value"
    );
    d.app.shelf.prefs.answers = false;
}

#[test]
fn a_reader_cache_reuses_siblings_and_undo_states() {
    use smartnotes::model::{Body, Item, Note, Point, Question};
    use smartnotes::reader::{Cache, Fixture};
    use smartnotes::theme::INK;

    let mut n = Note::blank(9, "cache", INK);
    for x in [20.0, 520.0] {
        n.questions.push(Question { frame: smartnotes::draw::rect(x, 20.0, 300.0, 200.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
    }
    for (q, y) in [(0usize, 50.0), (0, 120.0), (1, 50.0)] {
        let x = if q == 0 { 40.0 } else { 540.0 };
        let points = vec![
            Point { x, y, r: 2.0 },
            Point { x: x + 100.0, y: y - 4.0, r: 2.0 },
            Point { x: x + 200.0, y: y + 3.0, r: 2.0 },
        ];
        let mut item = Item::ink(points, Nib::Ball, INK);
        item.question = Some(q);
        n.items_mut().push(item);
    }
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8")]);
    assert!(reader.set_line(&n, 1, 0, strong_read("3x=9")));
    let mut cache = Cache::new();
    assert_eq!(cache.read_question(&n, 0, &mut reader), [LineState::Premise, LineState::Proven]);
    assert_eq!(cache.read_question(&n, 1, &mut reader), [LineState::Premise]);
    let reads = cache.stats().reads;

    let items = n.items_mut();
    let Body::Ink { points, .. } = &mut items[1].body else { panic!("ink") };
    for p in points {
        p.x += 20.0;
    }
    items[1].bounds.x += 20.0;
    assert!(reader.set_line(&n, 0, 1, strong_read("x=5")));
    assert!(matches!(cache.read_question(&n, 0, &mut reader)[1], LineState::Wrong { .. }));
    assert_eq!(cache.read_question(&n, 1, &mut reader), [LineState::Premise]);
    assert_eq!(cache.stats().reads, reads + 1);

    let items = n.items_mut();
    let Body::Ink { points, .. } = &mut items[1].body else { panic!("ink") };
    for p in points {
        p.x -= 20.0;
    }
    items[1].bounds.x -= 20.0;
    assert_eq!(cache.read_question(&n, 0, &mut reader), [LineState::Premise, LineState::Proven]);
    assert_eq!(cache.stats().reads, reads + 1, "undo reread unchanged ink");
}

fn live_note() -> smartnotes::model::Note {
    use smartnotes::model::{Item, Note, Point, Question};
    use smartnotes::theme::INK;
    let mut n = Note::blank(901, "live", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 700.0, 500.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
    for y in [80.0, 180.0] {
        let points = vec![
            Point { x: 40.0, y, r: 2.0 },
            Point { x: 140.0, y: y - 4.0, r: 2.0 },
            Point { x: 240.0, y: y + 3.0, r: 2.0 },
        ];
        let mut item = Item::ink(points, Nib::Ball, INK);
        item.question = Some(0);
        n.items_mut().push(item);
    }
    let mut typed = Item::new(
        Body::Words { text: "x=4".into(), size: 20.0, color: INK, look: Default::default(), ticks: 0 },
        smartnotes::draw::rect(320.0, 60.0, 220.0, 40.0),
    );
    typed.question = Some(0);
    n.items_mut().push(typed);
    n
}

fn live_desk() -> Desk {
    Desk::with(|a| {
        a.notes.push(live_note());
        a.open(a.notes.len() - 1);
    })
}

fn draw_line(d: &mut Desk, page_y: f32) {
    d.app.set_read_pause(0.1);
    let c = d.app.scene.camera;
    let (x, y) = (c.x + c.zoom * 40.0, c.y + c.zoom * page_y);
    let jitter = c.zoom * 4.0;
    d.path(Kind::Pen, &[[x, y], [x + 100.0, y - jitter], [x + 200.0, y + jitter]]);
    d.wait(0.3);
}

/// Taps a wrong line until its tip closes: each tap shows one more level,
/// and the tap after the last one closes it.
fn close_live_tip(d: &mut Desk, q: usize, l: usize) {
    for _ in 0..3 {
        if d.app.shown_live_tip().is_none() {
            return;
        }
        tap_live_line(d, q, l);
    }
    assert_eq!(d.app.shown_live_tip(), None, "the tip closes after its last level");
}

fn tap_live_line(d: &mut Desk, q: usize, l: usize) {
    let line = d.app.note().unwrap().lines(q)[l];
    let c = d.app.scene.camera;
    d.tap(
        c.x + c.zoom * (line.left + line.right) / 2.0,
        c.y + c.zoom * (line.top + line.bottom) / 2.0,
    );
}

/// A note with handwritten `lines` on paper `tint`; `safe` selects the
/// orange error colour instead of red and `auto` selects the freeform region.
fn tinted_lines_desk(tint: u8, safe: bool, auto: bool, lines: &[&str]) -> Desk {
    use smartnotes::model::{Item, Nib, Note, Question};
    use smartnotes::theme::INK;
    Desk::with(|a| {
        let mut n = Note::blank(910, "tinted", INK);
        n.tint = tint;
        n.questions.push(Question {
            frame: smartnotes::draw::rect(20.0, 20.0, 900.0, 700.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
            auto,
        });
        for (row, text) in lines.iter().enumerate() {
            let y = 120.0 + row as f32 * 100.0;
            for (_, strokes) in smartnotes::hand::write(text, 40.0, y, 48.0, 11 + row as u32) {
                for points in strokes.iter().filter(|p| !p.is_empty()) {
                    let mut item = Item::ink(points.clone(), Nib::Ball, INK);
                    item.question = Some(0);
                    n.items_mut().push(item);
                }
            }
        }
        n.line_texts.insert(0, lines.iter().map(|s| s.to_string()).collect());
        let states = smartnotes::check::check(lines).lines;
        assert!(n.set_line_states(0, states));
        a.shelf.prefs.safe = safe;
        a.notes.push(n);
        a.open(a.notes.len() - 1);
    })
}

/// The partial-alpha fills in the overlay that use the error colour `expected`.
fn tint_shapes(d: &Desk, expected: smartnotes::theme::Rgba) -> Vec<[u8; 4]> {
    let mut tinted: Vec<_> = d
        .app
        .scene
        .over
        .shapes
        .iter()
        .filter(|s| s.fill[..3] == expected[..3] && s.fill[3] > 0 && s.fill[3] < 255)
        .map(|s| s.fill)
        .collect();
    tinted.sort_by_key(|c| c[3]);
    tinted
}

#[test]
fn the_wrong_term_tint_reads_on_every_paper() {
    use smartnotes::theme::{contrast, dark, mix, rgb, stand_out, BAD, READABLE, TINTS};
    let over = |fg: smartnotes::theme::Rgba, paper: smartnotes::theme::Rgba| {
        mix(paper, [fg[0], fg[1], fg[2], 255], fg[3] as f32 / 255.0)
    };
    let lines = ["2x+6=14", "2x=8", "x=5"];
    for auto in [false, true] {
        for (tint, paper) in TINTS.into_iter().enumerate() {
            for (safe, mark) in [(false, BAD), (true, rgb(0xd86a00))] {
                let d = tinted_lines_desk(tint as u8, safe, auto, &lines);
                assert!(
                    matches!(d.app.note().unwrap().line_states()[&0].get(2), Some(LineState::Wrong { .. })),
                    "the third line is proved wrong on auto {auto}"
                );
                let expected = stand_out(mark, &[paper], READABLE);
                assert!(
                    contrast(expected, paper) >= READABLE,
                    "the tint colour {expected:?} reads on paper {tint}: {}",
                    contrast(expected, paper)
                );
                let tinted = tint_shapes(&d, expected);
                assert_eq!(
                    tinted.len(),
                    2,
                    "one wash and one underline on paper {tint}, safe {safe}, auto {auto}: {:?}",
                    d.app.scene.over.shapes
                );
                let wash = contrast(over(tinted[0], paper), paper);
                let underline = contrast(over(tinted[1], paper), paper);
                let min_wash = if dark(paper) { 1.3 } else { 1.2 };
                assert!(
                    wash >= min_wash,
                    "the wash stays visible on paper {tint}, safe {safe}, auto {auto}: {wash:.2}:1"
                );
                assert!(
                    underline >= 3.0,
                    "the underline reads on paper {tint}, safe {safe}, auto {auto}: {underline:.2}:1"
                );
            }
        }
    }
}

#[test]
fn a_tie_and_a_correct_line_get_no_tint() {
    use smartnotes::theme::{rgb, stand_out, BAD, PAPER, READABLE};
    let tie = ["2x=3+4", "2x=5+4"];
    let correct = ["2x+6=14", "2x=8"];
    let marks = [stand_out(BAD, &[PAPER], READABLE), stand_out(rgb(0xd86a00), &[PAPER], READABLE)];
    for auto in [false, true] {
        let d = tinted_lines_desk(0, false, auto, &tie);
        assert!(
            matches!(d.app.note().unwrap().line_states()[&0].get(1), Some(LineState::Wrong { .. })),
            "the tie is proved wrong on auto {auto}"
        );
        for mark in marks {
            assert!(
                tint_shapes(&d, mark).is_empty(),
                "a tie gets no wrong-term tint on auto {auto}: {:?}",
                d.app.scene.over.shapes
            );
        }
        let d = tinted_lines_desk(0, false, auto, &correct);
        assert!(
            matches!(d.app.note().unwrap().line_states()[&0].get(1), Some(LineState::Proven)),
            "the correct step is proved on auto {auto}"
        );
        for mark in marks {
            assert!(
                tint_shapes(&d, mark).is_empty(),
                "a correct line gets no wrong-term tint on auto {auto}: {:?}",
                d.app.scene.over.shapes
            );
        }
    }
}

/// A live note with four grouped lines checked by a synthetic reader,
/// for derivations that run past a wrong line into a fourth.
fn checked_four_line_desk(reads: &[smartnotes::reader::Read]) -> Desk {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    draw_line(&mut d, 380.0);
    assert_eq!(d.app.note().unwrap().lines(0).len(), 4);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, reads);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.8);
    d
}

/// Turning the pen over (or holding its button, which erases by default)
/// and rubbing a checked line erases it, even when the rub starts on the
/// ink where a tap would open the line's feedback.
#[test]
fn the_pens_eraser_rubs_out_a_checked_line_starting_on_its_ink() {
    for kind in [Kind::Eraser, Kind::Button] {
        let mut d = checked_four_line_desk(&[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4"), strong_read("x=4")]);
        let n = d.app.note().unwrap().clone();
        assert!(n.line_states()[&0].get(1).is_some(), "line 2 has a verdict");
        let line = n.lines(0)[1];
        let (top, bottom) = (line.top + 4.0, line.bottom - 4.0);
        let steps = 10;
        let rub: Vec<[f32; 2]> = (0..=steps)
            .map(|i| {
                let x = line.left + 4.0 + (line.right - line.left - 8.0) * i as f32 / steps as f32;
                screen(&d, x, if i % 2 == 0 { top } else { bottom })
            })
            .collect();
        let before = d.ink();
        d.path(kind, &rub);
        assert!(d.ink() < before, "{kind:?} rubbed out nothing on a checked line");
        let n = d.app.note().unwrap().clone();
        assert!(n.line_states().is_empty(), "marks wait for the recheck: {:?}", n.line_states());
    }
}

#[test]
fn a_high_fraction_is_one_line_and_the_line_below_stays_separate() {
    use smartnotes::model::{Item, Note, Point, Question};
    use smartnotes::theme::INK;
    fn ink(x: f32, y: f32, w: f32, h: f32) -> Item {
        let mut item = Item::ink(
            vec![Point { x, y, r: 2.0 }, Point { x: x + w, y: y + h, r: 2.0 }],
            smartnotes::model::Nib::Ball,
            INK,
        );
        item.question = Some(0);
        item
    }
    let mut n = Note::blank(902, "fraction", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 700.0, 500.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
    // A fraction whose numerator sits high over its bar, on a base row.
    n.items_mut().push(ink(40.0, 114.0, 20.0, 30.0));
    n.items_mut().push(ink(70.0, 68.0, 36.0, 26.0));
    n.items_mut().push(ink(66.0, 108.0, 44.0, 4.0));
    n.items_mut().push(ink(70.0, 120.0, 36.0, 26.0));
    n.items_mut().push(ink(118.0, 114.0, 20.0, 30.0));
    // The next written line, at normal spacing under the fraction.
    n.items_mut().push(ink(60.0, 180.0, 40.0, 26.0));
    n.items_mut().push(ink(110.0, 182.0, 34.0, 24.0));
    let lines = n.lines(0);
    assert_eq!(lines.len(), 2, "{lines:?}");
    assert_eq!(lines[0].top, 68.0, "the numerator belongs to the first line");
    assert_eq!(lines[0].bottom, 146.0, "the denominator belongs to the first line");
    assert_eq!(lines[1].top, 180.0);
}

#[test]
fn a_pen_pause_checks_a_wrong_live_step() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    draw_line(&mut d, 380.0);
    assert_eq!(d.app.note().unwrap().lines(0).len(), 4);
    assert!(d.app.note().unwrap().lines(0).iter().all(|l| l.state == State::Unread), "no reader, no marks");
    let n = d.app.note().unwrap().clone();
    // The last line carries the error (a recovered line would grey the
    // wrong line above it as an isolated wrong).
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5"), strong_read("x=6")]);
    assert!(d.app.read_due(&mut reader));
    let n = d.app.note().unwrap().clone();
    let lines = n.lines(0);
    assert_eq!(lines[0].state, State::Unread);
    assert_eq!(lines[1].state, State::Right);
    assert_eq!(lines[2].state, State::Wrong);
    assert_eq!(lines[3].state, State::Wrong, "carried work keeps the wrong mark");
    assert_eq!(d.app.live_mark(0, 3), Some(LiveMark::Link));
    assert!(matches!(n.line_states()[&0][2], LineState::Wrong { .. }), "the exact witness stays with the line");
    assert!(matches!(n.line_states()[&0][3], LineState::Carried { .. }));
    assert_eq!(n.state(0), State::Wrong);
    assert!(!n.solved(0), "a live transcript does not solve the question");
    assert!(!serde_json::to_string(&n).unwrap().contains("line_states"), "live verdicts are not saved");
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);

    // An edit removes marks until the new ink has been read.
    d.app.undo();
    assert!(d.app.note().unwrap().lines(0).iter().all(|l| l.state == State::Unread));
    assert!(d.app.note().unwrap().line_states().is_empty());
    d.app.redo();
    assert!(d.app.note().unwrap().lines(0).iter().all(|l| l.state == State::Unread));
    assert!(d.app.note().unwrap().line_states().is_empty());
}

#[test]
fn a_weak_wrong_read_is_grey_and_its_tip_says_why() {
    use smartnotes::reader::Read;
    // Sure enough to read and prove wrong, but below the bar red
    // demands: the line stays grey, with the reason in its tip.
    let mut d = checked_step_desk(vec![
        strong_read("2x+6=14"),
        strong_read("2x=8"),
        Read::sure("x=5").with_min_prob(0.92),
    ]);
    let n = d.app.note().unwrap().clone();
    assert_eq!(n.line_states()[&0][2], LineState::Unsupported(smartnotes::math::StepError::WeakReading));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Uncertain));
    assert_eq!(n.lines(0)[2].state, State::Unread);
    tap_live_line(&mut d, 0, 2);
    let tip = d.app.shown_live_tip().expect("the grey tip opens");
    assert!(tip.contains("not certain enough to mark it"), "{tip}");
    d.wait(1.0);
    assert_eq!(d.app.wake(), None, "settled idle");
}

#[test]
fn a_strong_wrong_read_is_red_and_its_tip_shows_what_was_read() {
    let mut d = wrong_step_desk();
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    spread_on_step(&mut d, 2);
    let tip = d.app.shown_live_tip().expect("the red tip opens");
    assert!(tip.contains("x = 5"), "the exact witness is shown: {tip}");
    assert!(tip.contains("Read as x=5"), "the reading behind the red is shown: {tip}");
    d.wait(1.0);
    assert_eq!(d.app.wake(), None, "settled idle");
}

#[test]
fn a_weak_previous_line_greys_a_strong_wrong_read() {
    use smartnotes::reader::Read;
    // The wrong line is read strongly, but it was judged against the
    // proven line above it, whose read is weak.
    let d = checked_step_desk(vec![
        strong_read("2x+6=14"),
        Read::sure("2x=8").with_min_prob(0.92),
        strong_read("x=5"),
    ]);
    let n = d.app.note().unwrap().clone();
    assert_eq!(n.line_states()[&0][1], LineState::Proven, "the weak line itself is still green");
    assert_eq!(n.line_states()[&0][2], LineState::Unsupported(smartnotes::math::StepError::WeakReading));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Uncertain));
}

#[test]
fn green_lines_are_unaffected_by_read_strength() {
    use smartnotes::reader::Read;
    let d = checked_step_desk(vec![
        Read::sure("2x+6=14").with_min_prob(0.91),
        Read::sure("2x=8").with_min_prob(0.91),
        Read::sure("x=4").with_min_prob(0.91),
    ]);
    let n = d.app.note().unwrap().clone();
    assert_eq!(n.line_states()[&0][1], LineState::Proven);
    assert_eq!(n.line_states()[&0][2], LineState::Proven);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven));
    assert_eq!(n.lines(0)[2].state, State::Right);
}

#[test]
fn an_isolated_wrong_line_is_grey_and_the_recovery_stays_green() {
    // The fourth line recovers from the last proven line before the
    // wrong one, so the wrong may be a misread or already corrected.
    let mut d = checked_four_line_desk(&[
        strong_read("2x+6=14"),
        strong_read("2x=8"),
        strong_read("x=5"),
        strong_read("x=4"),
    ]);
    let n = d.app.note().unwrap().clone();
    assert_eq!(n.line_states()[&0][2], LineState::Unsupported(smartnotes::math::StepError::IsolatedWrong));
    assert_eq!(n.line_states()[&0][3], LineState::Recovered);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Uncertain));
    assert_eq!(n.lines(0)[2].state, State::Unread);
    assert_eq!(n.lines(0)[3].state, State::Right);
    tap_live_line(&mut d, 0, 2);
    let tip = d.app.shown_live_tip().expect("the grey tip opens");
    assert!(tip.contains("already corrected"), "{tip}");
    d.wait(1.0);
    assert_eq!(d.app.wake(), None, "settled idle");
}

#[test]
fn deleting_the_recovery_restores_red_only_after_rechecking() {
    // Line 2 is an isolated wrong: line 3 recovers from the line before
    // it, so line 2 stays grey while line 3 stands.
    let mut d = checked_four_line_desk(&[
        strong_read("2x+6=14"),
        strong_read("2x=8"),
        strong_read("x=5"),
        strong_read("x=4"),
    ]);
    let n = d.app.note().unwrap().clone();
    assert_eq!(n.line_states()[&0][2], LineState::Unsupported(smartnotes::math::StepError::IsolatedWrong));
    assert_eq!(n.line_states()[&0][3], LineState::Recovered);
    // Delete the recovery line's ink. The edit clears every mark at once:
    // the red is not restored from the stale verdict, only by rechecking
    // the edited question.
    let line = n.lines(0)[3];
    let mid_x = (line.left + line.right) / 2.0;
    let a = screen(&d, mid_x, line.top - 10.0);
    let b = screen(&d, mid_x, line.bottom + 10.0);
    d.drag(Kind::Eraser, a, b);
    let n = d.app.note().unwrap().clone();
    assert_eq!(n.lines(0).len(), 3, "the recovery line is gone: {:?}", n.lines(0));
    assert!(n.line_states().is_empty(), "marks wait for the recheck: {:?}", n.line_states());
    assert!(n.lines(0).iter().all(|l| l.state == State::Unread), "no stale mark shows");
    d.wait(0.5);
    let batch = d.app.take_reader_batch().expect("the edited question is read again");
    assert_eq!(batch.lines.len(), 3);
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")],
    ));
    let n = d.app.note().unwrap().clone();
    assert!(matches!(n.line_states()[&0][2], LineState::Wrong { .. }), "{:?}", n.line_states()[&0]);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    assert_eq!(n.lines(0)[2].state, State::Wrong);
}

#[test]
fn a_wrong_line_followed_by_carried_work_stays_red() {
    let d = checked_four_line_desk(&[
        strong_read("2x+6=14"),
        strong_read("2x=8"),
        strong_read("x=5"),
        strong_read("x=6"),
    ]);
    let n = d.app.note().unwrap().clone();
    assert!(matches!(n.line_states()[&0][2], LineState::Wrong { .. }), "{:?}", n.line_states()[&0]);
    assert!(matches!(n.line_states()[&0][3], LineState::Carried { .. }), "{:?}", n.line_states()[&0]);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    assert_eq!(n.lines(0)[2].state, State::Wrong);
}

#[test]
fn redoing_a_checked_stroke_checks_it_again() {

    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let batch = d.app.take_reader_batch().expect("the settled line is read");
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")],
    ));
    assert!(matches!(d.app.note().unwrap().line_states()[&0][2], LineState::Wrong { .. }));

    d.app.undo();
    assert!(d.app.note().unwrap().line_states().is_empty());
    d.app.redo();
    assert!(d.app.note().unwrap().line_states().is_empty(), "marks wait for the recheck");

    // The redone stroke is the same ink it was, but its marks were cleared
    // with the undo, so the pause must schedule it again.
    d.wait(0.5);
    let batch = d.app.take_reader_batch().expect("the redone stroke is read again");
    assert_eq!(batch.lines.len(), 3);
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")],
    ));
    assert!(matches!(d.app.note().unwrap().line_states()[&0][2], LineState::Wrong { .. }));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn leaving_a_live_note_clears_its_marks() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]);
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.note().unwrap().state(0), State::Wrong);
    let index = d.app.notes.len() - 1;
    d.app.go_home();
    d.app.open(index);
    assert!(d.app.note().unwrap().line_states().is_empty());
    assert!(d.app.note().unwrap().lines(0).iter().all(|l| l.state == State::Unread));
}

#[test]
fn a_live_uncertain_step_breaks_the_chain_in_grey() {
    use smartnotes::reader::{Fixture, Read};
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), Read::unsure(), strong_read("x=5")]);
    assert!(d.app.read_due(&mut reader));
    let n = d.app.note().unwrap().clone();
    assert!(n.line_states()[&0].iter().all(|s| matches!(s, LineState::Premise | LineState::Unsupported(_))));
    assert!(n.lines(0).iter().all(|l| l.state == State::Unread), "uncertain ink is grey, never red or green");
}

#[test]
fn a_live_fix_is_written_in_the_letter_on_the_page() {
    use smartnotes::reader::Fixture;
    for (above, wrong, fix) in [("-n=5", "n=5", "-n=5"), ("6(x+1)=48", "x+1=48", "x+1=8")] {
        let mut d = live_desk();
        draw_line(&mut d, 280.0);
        let n = d.app.note().unwrap().clone();
        let mut reader = Fixture::for_lines(&n, 0, &[strong_read(above), strong_read(wrong)]);
        assert!(d.app.read_due(&mut reader));
        assert!(d.app.place(Hit::LiveStep(0, 1)).is_some(), "the live row is tappable");
        assert_eq!(d.app.live_tip_answer(), Some(fix));
    }
}

#[test]
fn a_wrong_live_step_explains_its_exact_witness() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]);
    assert!(d.app.read_due(&mut reader));
    let ink = d.ink();
    assert_eq!(d.app.live_mark(0, 0), None);
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Check));
    assert_eq!(d.app.live_mark(0, 2), Some(LiveMark::Cross));
    assert!(d.app.place(Hit::LiveStep(0, 2)).is_some(), "the live row is tappable");
    assert!(d.app.shown_live_tip().unwrap().contains("x = 5"), "the exact witness is shown");
    assert!(d.app.shown_live_tip().unwrap().contains("Check this number."), "the proven repair is offered");
    assert_eq!(d.app.live_tip_answer(), Some("x=4"));
    assert_eq!(d.ink(), ink, "feedback never changes ink");
    assert_eq!(d.app.note().unwrap().state(0), State::Wrong);
    assert!(!d.app.note().unwrap().solved(0), "feedback never closes the box");
}

#[test]
fn an_agreeing_alternative_keeps_a_correct_step_green() {
    use smartnotes::reader::{Fixture, Read};
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    // The second line could also read 6+2x=14; under either reading the
    // step (and the one after it) is correct, so the marks stay green.
    let mut reader = Fixture::for_lines(
        &n,
        0,
        &[
            strong_read("2x+6=14"),
            Read::sure_with_alternatives("2x=8", vec!["6+2x=14".into()]),
            strong_read("x=4"),
        ],
    );
    assert!(d.app.read_due(&mut reader));
    let n = d.app.note().unwrap().clone();
    assert_eq!(n.line_states()[&0], [LineState::Premise, LineState::Proven, LineState::Proven]);
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Check));
    assert_eq!(d.app.live_mark(0, 2), Some(LiveMark::Check));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_misread_correct_step_with_the_true_alternative_stays_grey() {
    use smartnotes::math::StepError;
    use smartnotes::reader::{Fixture, Read};
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    // The last line is misread as x=5 (which would be red), but the true
    // reading x=4 is among its alternatives, so it must stay grey.
    let mut reader = Fixture::for_lines(
        &n,
        0,
        &[
            strong_read("2x+6=14"),
            strong_read("2x=8"),
            Read::sure_with_alternatives("x=5", vec!["x=4".into()]),
        ],
    );
    assert!(d.app.read_due(&mut reader));
    let n = d.app.note().unwrap().clone();
    assert_eq!(n.line_states()[&0][0], LineState::Premise);
    assert_eq!(n.line_states()[&0][1], LineState::Proven);
    assert_eq!(n.line_states()[&0][2], LineState::Unsupported(StepError::AmbiguousReading));
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Check));
    assert_eq!(d.app.live_mark(0, 2), None, "a contested reading is grey, never red");
    assert_eq!(n.lines(0)[2].state, State::Unread);
    assert_ne!(n.state(0), State::Wrong);
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_wrong_step_with_only_wrong_alternatives_stays_red() {
    use smartnotes::reader::{Fixture, Read};
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    // Every plausible reading of the last line is a wrong step, so the
    // red mark stands with its exact witness.
    let mut reader = Fixture::for_lines(
        &n,
        0,
        &[
            strong_read("2x+6=14"),
            strong_read("2x=8"),
            Read::sure_with_alternatives("x=5", vec!["x=6".into()]).with_min_prob(0.99),
        ],
    );
    assert!(d.app.read_due(&mut reader));
    let n = d.app.note().unwrap().clone();
    assert!(matches!(n.line_states()[&0][2], LineState::Wrong { .. }), "the exact witness stays: {:?}", n.line_states()[&0]);
    assert_eq!(d.app.live_mark(0, 2), Some(LiveMark::Cross));
    assert_eq!(n.lines(0)[2].state, State::Wrong);
    assert_eq!(n.state(0), State::Wrong);
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn an_alternative_premise_greys_the_steps_judged_against_it() {
    use smartnotes::math::StepError;
    use smartnotes::reader::{Fixture, Read};
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    // The premise could equally read 2x+6=15. The steps after it are
    // sure reads judged against the premise, so under the alternative
    // premise they no longer follow and stay grey, never green or red.
    let mut reader = Fixture::for_lines(
        &n,
        0,
        &[
            Read::sure_with_alternatives("2x+6=14", vec!["2x+6=15".into()]),
            strong_read("2x=8"),
            strong_read("x=4"),
        ],
    );
    assert!(d.app.read_due(&mut reader));
    let n = d.app.note().unwrap().clone();
    assert_eq!(n.line_states()[&0][0], LineState::Premise);
    assert_eq!(n.line_states()[&0][1], LineState::Unsupported(StepError::AmbiguousReading));
    assert_eq!(n.line_states()[&0][2], LineState::Unsupported(StepError::AmbiguousReading));
    assert_eq!(d.app.live_mark(0, 1), None);
    assert_eq!(d.app.live_mark(0, 2), None);
    assert!(n.lines(0).iter().all(|l| l.state == State::Unread));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_second_stroke_begins_inside_a_fresh_line() {
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let before = d.ink();
    // No frame has run between the strokes beyond the draw itself, and the
    // fresh line has no verdict: a pen stroke starting inside its bounds
    // is writing, not a tap on feedback that is not there yet.
    let c = d.app.scene.camera;
    let (x, y) = (c.x + c.zoom * 80.0, c.y + c.zoom * 285.0);
    d.path(Kind::Pen, &[[x, y], [x + c.zoom * 30.0, y + c.zoom * 25.0]]);
    assert_eq!(d.ink(), before + 1, "the second stroke lands inside the fresh line");
}

/// The spark menu's list of questions says what each box's mark says, so a
/// handwritten question the checker proved is not "started" in the list
/// while its box is green, and a grey one is not called checked.
#[test]
fn the_spark_menu_says_what_each_checked_box_says() {
    use smartnotes::reader::Read;
    for (reads, box_says, list_says) in [
        (vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")], CheckState::Proven, "Question 1: work proven"),
        (vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")], CheckState::Wrong, "Question 1: a line is wrong"),
        (vec![strong_read("2x+6=14"), strong_read("2x=8"), Read::unsure()], CheckState::Uncertain, "Question 1: some lines stay grey"),
    ] {
        let mut d = checked_step_desk(reads);
        assert_eq!(d.app.question_check(0), box_says);
        d.app.tap(Hit::Menu(Menu::Ai));
        d.app.scene.text.record_text(true);
        d.wait(0.1);
        let drawn = d.app.scene.text.drawn_text();
        assert!(drawn.iter().any(|s| s == list_says), "the list says {list_says:?} like the box: {drawn:?}");
    }
}

/// The reader marks a line as soon as the hand pauses, so the rest of
/// that line, or a correction to it, starts on a line that already has a
/// verdict, red or grey. Those strokes land where the pen came down; a
/// tap that stays put still opens the line's feedback.
#[test]
fn a_stroke_begins_inside_a_checked_line_and_a_tap_still_opens_it() {
    use smartnotes::reader::Read;
    let tapped = {
        let mut d = wrong_step_desk();
        assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
        // Close the auto-opened tip first, then verify tapping reopens it.
        dismiss_step_tip(&mut d, 2);
        tap_live_line(&mut d, 0, 2);
        d.app.shown_live_tip().map(str::to_owned)
    };
    assert!(tapped.is_some_and(|t| t.contains("x = 5")), "a tap on a checked line opens its tip");

    for (reads, l, what) in [
        (vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")], 2, "a wrong line"),
        (vec![strong_read("2x+6=14"), strong_read("2x=8"), Read::unsure()], 2, "an unsure grey line"),
        (vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")], 0, "a premise"),
    ] {
        let line = {
            let d = checked_step_desk(reads.clone());
            assert!(d.app.note().unwrap().line_states()[&0].get(l).is_some(), "{what} has a verdict");
            d.app.note().unwrap().lines(0)[l]
        };
        let mid = (line.top + line.bottom) / 2.0;
        // On the line's own ink, and just past its last stroke, where the
        // next symbol of the line goes.
        for x in [(line.left + line.right) / 2.0, line.right + 10.0] {
            let mut d = checked_step_desk(reads.clone());
            dismiss_step_tip(&mut d, l);
            assert!(d.app.place(Hit::LiveStep(0, l)).is_some(), "{what} is tappable");
            let before = d.ink();
            let (a, b) = (screen(&d, x, mid), screen(&d, x + 30.0, mid + 20.0));
            d.path(Kind::Pen, &[a, b]);
            assert_eq!(d.ink(), before + 1, "a stroke starting at {x} on {what} was dropped");
            assert_eq!(d.app.shown_live_tip(), None, "a stroke on {what} opens no tip");
            let n = d.app.note().unwrap();
            let Body::Ink { points, .. } = &n.live_items().last().unwrap().body else { panic!("not ink") };
            let first = points[0];
            assert!((first.x - x).hypot(first.y - mid) < 2.0, "the stroke on {what} begins where the pen came down, not at {first:?}");
        }
    }
}

#[test]
fn dots_and_short_strokes_beside_a_line_are_ink() {
    let put = |kind: Kind, finger: bool, by: [f32; 2]| {
        let mut d = checked_step_desk(vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]);
        dismiss_step_tip(&mut d, 2);
        d.app.shelf.kit.finger = finger;
        let before = d.ink();
        let line = d.app.note().unwrap().lines(0)[2];
        let a = screen(&d, line.left - 12.0, line.bottom);
        d.path(kind, &[a, [a[0] + by[0], a[1] + by[1]]]);
        let after = d.ink() - before;
        assert_eq!(after == 0, d.app.shown_live_tip().is_some(), "ink or a tip, never both or neither");
        if after == 1 {
            let n = d.app.note().unwrap();
            let first = n.live_items().last().unwrap().points()[0];
            let [x, y] = screen(&d, first.x, first.y);
            assert!((x - a[0]).hypot(y - a[1]) < 1.0, "the ink starts where the pointer came down");
            d.app.undo();
            assert_eq!(d.ink(), before, "one undo takes it back");
        }
        after
    };
    // A dot, a trembling one, a short minus and a small exponent.
    for by in [[0.0, 0.0], [1.0, 1.0], [6.0, 0.0], [5.0, -12.0], [17.0, 0.0]] {
        assert_eq!(put(Kind::Pen, false, by), 1, "a pen mark of {by:?}");
        assert_eq!(put(Kind::Finger, true, by), 1, "drawn with a finger, {by:?}");
        assert_eq!(put(Kind::Finger, false, by), 0, "a finger that doesn't draw still taps, {by:?}");
    }
}

#[test]
fn a_pen_tap_on_the_verdict_or_the_ink_still_opens_the_tip() {
    for (l, on_mark) in [(1, true), (2, true), (2, false)] {
        let mut d = checked_step_desk(vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]);
        dismiss_step_tip(&mut d, 2);
        let before = d.ink();
        let line = d.app.note().unwrap().lines(0)[l];
        let x = if on_mark { line.right + 18.0 } else { (line.left + line.right) / 2.0 };
        // Not dead still, as a hand never is.
        let at = screen(&d, x, (line.top + line.bottom) / 2.0);
        d.path(Kind::Pen, &[at, [at[0] + 2.0, at[1] + 1.0]]);
        assert_eq!(d.ink(), before, "line {l}");
        assert!(d.app.shown_live_tip().is_some(), "line {l}");
    }
}

#[test]
fn a_decimal_point_lands_while_the_line_still_waits_to_be_read() {
    let mut d = Desk::new();
    d.app.reader_available();
    d.app.shelf.prefs.steady = 0;
    let three = [[200.0, 300.0], [222.0, 310.0], [204.0, 324.0], [222.0, 336.0], [200.0, 348.0]].map(|[x, y]| screen(&d, x, y));
    d.path(Kind::Pen, &three);
    d.wait(0.15);
    // A point at the foot of the digit, then a multiplication dot where the
    // line's waiting mark is drawn.
    for [x, y] in [[232.0, 344.0], [250.0, 324.0]] {
        let before = d.ink();
        let at = screen(&d, x, y);
        d.drag(Kind::Pen, at, [at[0] + 1.0, at[1]]);
        d.wait(0.15);
        assert_eq!(d.ink(), before + 1, "the dot at {x}, {y}");
        assert_eq!(d.app.shown_live_tip(), None);
    }
}

#[test]
fn a_dot_on_a_printed_row_is_ink_only_beside_handwriting() {
    use smartnotes::model::{PageText, SpanText};
    let mut d = Desk::with(|a| {
        let mut n = live_note();
        n.pages[0].back = Some(7);
        let region = smartnotes::draw::rect(40.0, 270.0, 560.0, 30.0);
        n.pages[0].text = Some(PageText { spans: vec![SpanText { text: "x = ____".into(), region }], fingerprint: 1 });
        a.notes.push(n);
        a.open(a.notes.len() - 1);
    });
    let three = [[200.0, 270.0], [216.0, 280.0], [202.0, 286.0], [216.0, 300.0]].map(|[x, y]| screen(&d, x, y));
    d.path(Kind::Pen, &three);
    let before = d.ink();
    let [x, y] = screen(&d, 228.0, 298.0);
    d.tap(x, y);
    assert_eq!(d.ink(), before + 1, "the decimal point of an answer written on the row's blank");
    let [x, y] = screen(&d, 80.0, 285.0);
    d.tap(x, y);
    assert_eq!(d.ink(), before + 1);
    assert!(d.app.place(Hit::UsePremise(0)).is_some(), "the print itself still offers its row");
}

#[test]
fn a_palm_on_a_checked_row_never_costs_the_pens_stroke() {
    // Resting there before the pen lands, or set down while the pen is held
    // still; on a row or on blank paper; lifting where it was or drifting.
    for (first, on_row, drift) in [(true, true, 0.0), (true, true, 10.0), (true, false, 0.0), (false, true, 0.0), (false, true, 10.0), (false, false, 0.0)] {
        for (finger, start) in [(true, [600.0, 640.0]), (false, [600.0, 640.0]), (true, [0.0; 2])] {
            let mut d = checked_step_desk(vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]);
            dismiss_step_tip(&mut d, 2);
            d.app.shelf.kit.finger = finger;
            let before = d.ink();
            let line = d.app.note().unwrap().lines(0)[2];
            // The pen's stroke starts on blank paper or in a row of its own.
            let [x, y] = if start[0] > 0.0 { start } else { screen(&d, line.left + 30.0, line.bottom + 3.0) };
            let palm = if on_row { step_screen(&d, 1) } else { [900.0, 600.0] };
            if first {
                d.send(5, Kind::Finger, Phase::Down, palm[0], palm[1]);
                d.app.frame(d.t);
            }
            d.send(1, Kind::Pen, Phase::Down, x, y);
            if !first {
                d.wait(0.45);
                d.send(5, Kind::Finger, Phase::Down, palm[0], palm[1]);
            }
            for i in 1..=20 {
                d.send(1, Kind::Pen, Phase::Move, x + i as f32 * 10.0, y);
                d.send(5, Kind::Finger, Phase::Move, palm[0], palm[1] + drift * (i as f32 / 10.0).min(1.0));
                if i == 10 {
                    d.send(5, Kind::Finger, Phase::Up, palm[0], palm[1] + drift);
                }
            }
            d.send(1, Kind::Pen, Phase::Up, x + 200.0, y);
            d.app.frame(d.t);
            let case = format!("palm first {first}, on a row {on_row}, drift {drift}, fingers draw {finger}, pen from {start:?}");
            assert_eq!(d.ink(), before + 1, "{case}");
            assert_eq!(d.app.shown_live_tip(), None, "{case}");
            let b = d.app.note().unwrap().live_items().last().unwrap().bounds;
            let wide = b.w * d.app.scene.camera.zoom;
            assert!(wide > 190.0 && b.h < 8.0, "the whole stroke, not {b:?}: {case}");
        }
    }
}

#[test]
fn a_tap_on_a_typeset_line_opens_its_tip_and_writes_nothing() {
    for kind in [Kind::Pen, Kind::Eraser] {
        let mut d = checked_step_desk(vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]);
        dismiss_step_tip(&mut d, 2);
        d.app.tap(Hit::Format(0));
        d.wait(2.5);
        let before = d.ink();
        let line = d.app.note().unwrap().lines(0)[2];
        // Where a dot would be ink beside the handwriting, now hidden.
        let at = screen(&d, line.left - 12.0, line.bottom);
        d.path(kind, &[at]);
        assert_eq!(d.ink(), before);
        assert!(d.app.shown_live_tip().is_some());
    }
}

#[test]
fn a_short_stroke_on_a_typeset_line_writes_nothing() {
    for kind in [Kind::Pen, Kind::Eraser] {
        let mut d = checked_step_desk(vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]);
        dismiss_step_tip(&mut d, 2);
        d.app.tap(Hit::Format(0));
        d.wait(2.5);
        let before = d.ink();
        let line = d.app.note().unwrap().lines(0)[2];
        let at = screen(&d, line.left - 12.0, line.bottom);
        d.path(kind, &[at, [at[0] + 10.0, at[1]]]);
        assert_eq!(d.ink(), before, "a moved {kind:?} press adds no ink on a typeset line");
        assert!(d.app.shown_live_tip().is_some(), "the moved {kind:?} press still opens the tip");
    }
}

#[test]
fn an_eraser_tap_on_a_checked_line_rubs_it_out() {
    let mut d = checked_step_desk(vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]);
    dismiss_step_tip(&mut d, 2);
    let before = d.ink();
    let at = step_screen(&d, 2);
    d.path(Kind::Eraser, &[at]);
    assert_eq!(d.app.shown_live_tip(), None);
    assert!(d.ink() < before);
}

#[test]
fn a_wrong_live_system_explains_its_exact_point() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    draw_line(&mut d, 380.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(
        &n,
        0,
        &[
            strong_read("x+y=3 and x-y=1"),
            strong_read("x=2 and y=1"),
            strong_read("x=2 and y=2"),
            // Still wrong against the system, so the first wrong line is
            // carried rather than recovered-from greying (CHK-51 judged
            // following lines against the whole system).
            strong_read("x=2 and y=3"),
        ],
    );
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Check));
    assert_eq!(d.app.live_mark(0, 2), Some(LiveMark::Cross));
    let tip = d.app.shown_live_tip().unwrap();
    assert!(tip.contains("x = 2, y = 1"), "the exact point witness is shown: {tip}");
    assert!(!d.app.note().unwrap().solved(0), "feedback never closes the box");
}

#[test]
fn a_consecutive_line_system_checks_against_the_whole_system() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    draw_line(&mut d, 380.0);
    draw_line(&mut d, 480.0);
    draw_line(&mut d, 580.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(
        &n,
        0,
        &[
            strong_read("x+y=5"),
            strong_read("x-y=1"),
            strong_read("x=3"),
            strong_read("x=4"),
        ],
    );
    assert!(d.app.read_due(&mut reader));
    // The second equation is a premise of the system, not a wrong step,
    // and the partial solution follows from the system as a whole.
    assert_eq!(d.app.live_mark(0, 1), None);
    assert_eq!(d.app.live_mark(0, 2), Some(LiveMark::Check));
    // A wrong value is red at the system's exact point.
    assert_eq!(d.app.live_mark(0, 3), Some(LiveMark::Cross));
    let tip = d.app.shown_live_tip().unwrap();
    assert!(tip.contains("x = 3, y = 2"), "the exact point witness is shown: {tip}");
    assert!(!d.app.note().unwrap().solved(0), "feedback never closes the box");
}

#[test]
fn a_wrong_live_identity_explains_the_differing_point() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(
        &n,
        0,
        &[strong_read("(x+1)(x-1)"), strong_read("x^2-1"), strong_read("(x+1)^2")],
    );
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Check));
    assert_eq!(d.app.live_mark(0, 2), Some(LiveMark::Cross));
    let tip = d.app.shown_live_tip().unwrap();
    assert!(tip.contains("Not identical"), "identity wording: {tip}");
    assert!(tip.contains("x = 0"), "the exact differing point: {tip}");
    assert!(!d.app.note().unwrap().solved(0), "a rewrite never closes the box");
}

#[test]
fn a_constant_only_logic_witness_reads_without_an_assignment() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("⊤ ↔ ⊥")]);
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.live_mark(0, 0), Some(LiveMark::Cross));
    let tip = d.app.shown_live_tip().unwrap();
    assert!(tip.contains("the sides are true and false"), "constant witness wording: {tip}");
    assert!(!tip.contains("at ,"), "no empty assignment is rendered: {tip}");
    assert!(!d.app.note().unwrap().solved(0), "feedback never closes the box");
}

#[test]
fn live_limit_claims_explain_their_exact_value_and_continuity() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(
        &n,
        0,
        &[
            strong_read("lim_{x->1} (x^2-1)/(x-1) = 2"),
            strong_read("lim_{x->1} (x^2-1)/(x-1) = 3"),
            strong_read("lim_{x->0} sin(2x)/x = 2"),
        ],
    );
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.live_mark(0, 0), Some(LiveMark::Check));
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Cross));
    // `sin(2x)/x` is proven by the bounded L'Hopital lane, so it is a
    // green mark now rather than a grey question.
    assert_eq!(d.app.live_mark(0, 2), Some(LiveMark::Check));

    tap_live_line(&mut d, 0, 0);
    let tip = d.app.shown_live_tip().unwrap();
    assert!(tip.contains("The limit is 2"), "the exact value is shown: {tip}");
    assert!(tip.contains("undefined at x = 1"), "the hole is named: {tip}");
    assert!(tip.contains("not continuous"), "continuity is distinguished: {tip}");

    tap_live_line(&mut d, 0, 1);
    let tip = d.app.shown_live_tip().unwrap();
    assert!(tip.contains("the limit is 2, not 3"), "the false claim is corrected: {tip}");
    assert!(!d.app.note().unwrap().solved(0), "a limit claim never closes the box");
}

#[test]
fn live_derivative_claims_explain_their_exact_domain_and_evidence() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    draw_line(&mut d, 380.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(
        &n,
        0,
        &[
            strong_read("d/dx (x^2) = 2x"),
            strong_read("d/dx (x^2) = 3x"),
            strong_read("d/dx (1/x) = -1/x^2"),
            strong_read("d/dx (sin(x)) = cos(x)"),
        ],
    );
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.live_mark(0, 0), Some(LiveMark::Check));
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Cross));
    assert_eq!(d.app.live_mark(0, 2), Some(LiveMark::Check));
    assert_eq!(d.app.live_mark(0, 3), Some(LiveMark::Check));

    tap_live_line(&mut d, 0, 0);
    let tip = d.app.shown_live_tip().unwrap();
    assert!(tip.contains("The derivative is correct"), "the verdict is named: {tip}");
    assert!(tip.contains("all real x"), "the domain is named: {tip}");

    tap_live_line(&mut d, 0, 1);
    let tip = d.app.shown_live_tip().unwrap();
    assert!(tip.contains("Not the derivative"), "the false claim is named: {tip}");
    assert!(tip.contains("at x = 1"), "the exact point is shown: {tip}");
    assert!(tip.contains("2, not 3"), "the exact values are shown: {tip}");

    // The open card covers line 2's centre, so open it by its hit.
    d.app.tap(Hit::LiveStep(0, 2));
    let tip = d.app.shown_live_tip().unwrap();
    assert!(tip.contains("x ≠ 0"), "the original domain is preserved: {tip}");
    assert!(!d.app.note().unwrap().solved(0), "a derivative claim never closes the box");
}

#[test]
fn live_trig_derivative_claims_show_exact_angle_evidence() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    draw_line(&mut d, 380.0);
    draw_line(&mut d, 480.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(
        &n,
        0,
        &[
            strong_read("d/dx (sin(x)) = cos(x)"),
            strong_read("d/dx (sin(x)) = -cos(x)"),
            strong_read("d/dx (sin(x)) = cos(x) + 0/sin(x)"),
        ],
    );
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.live_mark(0, 0), Some(LiveMark::Check));
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Cross));
    assert_eq!(d.app.live_mark(0, 2), Some(LiveMark::Diamond));

    // The only red line's tip may already be open on its own.
    if d.app.shown_live_tip().is_none() {
        tap_live_line(&mut d, 0, 1);
    }
    let tip = d.app.shown_live_tip().unwrap();
    assert!(tip.contains("at x = 0"), "the exact angle is shown: {tip}");
    assert!(tip.contains("1, not -1"), "the exact values are shown: {tip}");

    // The open card covers line 2's centre, so open it by its hit.
    d.app.tap(Hit::LiveStep(0, 2));
    let tip = d.app.shown_live_tip().unwrap();
    assert!(tip.contains("undefined at x = 0"), "the missing domain is named: {tip}");
}

#[test]
fn a_carried_live_step_points_back_to_its_root() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    draw_line(&mut d, 380.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5"), strong_read("2x=10")]);
    assert!(d.app.read_due(&mut reader));
    let n = d.app.note().unwrap().clone();
    assert!(matches!(n.line_states()[&0][3], LineState::Carried { root: 2, .. }));
    assert_eq!(d.app.live_mark(0, 3), Some(LiveMark::Link));
    tap_live_line(&mut d, 0, 3);
    assert!(d.app.shown_live_tip().unwrap().contains("step 3"), "the root mistake is named");
    assert_eq!(d.app.note().unwrap().state(0), State::Wrong);
    assert!(!d.app.note().unwrap().solved(0));
}

#[test]
fn a_live_unsupported_line_explains_why_it_is_grey() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("sin(x)=0")]);
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.live_mark(0, 2), None);
    tap_live_line(&mut d, 0, 2);
    assert!(
        d.app.shown_live_tip()
            .unwrap()
            .contains("needs an explicit finite interval"),
        "a trig equation explains its grey lane"
    );
    assert_eq!(d.app.note().unwrap().lines(0)[2].state, State::Unread);
}

#[test]
fn a_live_unsure_line_explains_why_it_is_grey() {
    use smartnotes::reader::{Fixture, Read};
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), Read::unsure(), strong_read("x=5")]);
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.live_mark(0, 1), None);
    assert_eq!(d.app.line_check(0, 1), Some(CheckState::Uncertain));
    assert_eq!(d.app.question_check(0), CheckState::Uncertain);
    tap_live_line(&mut d, 0, 1);
    assert!(d.app.shown_live_tip().unwrap().contains("could not be read"));
    assert!(d.app.note().unwrap().lines(0).iter().all(|l| l.state == State::Unread));
}

#[test]
fn a_live_line_without_a_reader_stays_grey_and_says_so() {
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    assert_eq!(d.app.live_mark(0, 2), Some(LiveMark::Unavailable));
    tap_live_line(&mut d, 0, 2);
    assert!(d.app.shown_live_tip().unwrap().contains("unavailable"));
    assert_eq!(d.app.note().unwrap().lines(0)[2].state, State::Unread);
    assert_eq!(d.app.note().unwrap().line_states().get(&0), None);
}

#[test]
fn read_mode_closes_live_feedback_without_erasing_the_verdict() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]);
    assert!(d.app.read_due(&mut reader));
    assert!(d.app.shown_live_tip().is_some());
    d.press(Hit::ReadMode);
    d.wait(0.6);
    assert_eq!(d.app.shown_live_tip(), None);
    assert_eq!(d.app.live_mark(0, 2), Some(LiveMark::Cross));
    assert_eq!(d.app.note().unwrap().state(0), State::Wrong);
    d.press(Hit::ReadMode);
    d.wait(0.6);
    assert_eq!(d.app.shown_live_tip(), None);
    tap_live_line(&mut d, 0, 2);
    assert!(d.app.shown_live_tip().is_some(), "a fresh tap still asks for feedback");
}

#[test]
fn a_late_live_read_cannot_mark_revised_ink() {
    use smartnotes::reader::{read_question, Fixture};
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let jobs = d.app.take_reads();
    assert_eq!(jobs.len(), 1);
    let job = jobs[0].clone();
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]);
    let states = read_question(&n, 0, &mut reader);
    let mut elsewhere = job.clone();
    elsewhere.note += 1;
    assert!(!d.app.apply_read(&elsewhere, states.clone()), "a reply for another note is dropped");

    let index = d.app.notes.len() - 1;
    let item = d.app.notes[index].items_mut().iter_mut().filter(|i| i.is_writing()).nth(2).expect("third line");
    let Body::Ink { points, .. } = &mut item.body else { panic!("ink") };
    for p in points {
        p.x += 5.0;
    }
    item.bounds.x += 5.0;
    assert!(!d.app.apply_read(&job, states), "a reply for the old ink is ignored");
    assert!(d.app.note().unwrap().line_states().is_empty());
    assert!(d.app.note().unwrap().lines(0).iter().all(|l| l.state == State::Unread));
}

#[test]
fn a_saved_question_is_checked_after_opening_with_a_reader() {

    let dir = folder("reader-reopen");
    std::fs::create_dir_all(&dir).unwrap();
    let mut note = live_note();
    note.questions[0].formatted = true;
    smartnotes::store::save_note(&dir, &note).unwrap();

    let mut app = App::load(1200.0, 750.0, 2.0, &dir);
    let index = app.notes.iter().position(|n| n.id == note.id).expect("the saved worksheet");
    app.reader_available();
    app.open(index);
    app.frame(0.4);
    assert!(app.take_reader_batch().is_none(), "opening waits for the reader pause");
    app.frame(1.0);
    let first = app.take_reader_batch().expect("saved ink is queued without an edit");
    assert_eq!(first.lines.len(), 2);
    let reads = vec![strong_read("x=5"), strong_read("x=6")];
    assert!(app.finish_reader_batch(first.id, reads.clone()));
    assert_eq!(app.live_mark(0, 1), Some(LiveMark::Cross));
    assert!(app.note().unwrap().questions[0].formatted);

    app.go_home();
    app.open(index);
    assert!(!app.finish_reader_batch(first.id, reads.clone()), "a previous open cannot supply a new verdict");
    app.frame(2.0);
    let reopened = app.take_reader_batch().expect("reopened ink is checked again");
    assert!(app.finish_reader_batch(reopened.id, reads));
    app.frame(4.0);
    assert_eq!(app.live_mark(0, 1), Some(LiveMark::Cross));
    assert_eq!(app.wake(), None);
    assert!(app.take_reader_batch().is_none());
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn live_reader_batch_waits_for_pause_and_drops_stale_replies() {
    use smartnotes::reader::Read;
    let mut d = live_desk();
    d.app.set_read_pause(0.1);
    let c = d.app.scene.camera;
    let (x, y) = (c.x + c.zoom * 40.0, c.y + c.zoom * 280.0);
    let jitter = c.zoom * 4.0;
    d.path(Kind::Pen, &[[x, y], [x + 100.0, y - jitter], [x + 200.0, y + jitter]]);
    assert!(d.app.take_reader_batch().is_none(), "no batch before the pen pause");
    d.wait(0.3);
    let batch = d.app.take_reader_batch().expect("one settled question");
    assert_eq!(batch.lines.len(), 3);
    assert!(batch.lines.iter().all(|l| l.is_some()));
    assert!(d.app.take_reader_batch().is_none(), "one batch at a time");
    let good = vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")];
    assert!(!d.app.finish_reader_batch(batch.id + 1, good.clone()), "a reply with the wrong id does not discharge the batch");
    assert!(d.app.take_reader_batch().is_none(), "the batch is still in flight");

    d.app.undo();
    assert!(!d.app.finish_reader_batch(batch.id, good.clone()), "a reply for undone ink is dropped");
    assert!(d.app.note().unwrap().line_states().is_empty());
    assert!(d.app.note().unwrap().lines(0).iter().all(|l| l.state == State::Unread));

    d.wait(0.3);
    let batch = d.app.take_reader_batch().expect("the unchanged lines are read again");
    assert_eq!(batch.lines.len(), 2);
    assert!(d.app.finish_reader_batch(batch.id, good[..2].to_vec()));

    draw_line(&mut d, 380.0);
    let batch = d.app.take_reader_batch().expect("the edited question is read again");
    assert_eq!(batch.lines.len(), 3);
    assert!(d.app.finish_reader_batch(batch.id, vec![strong_read("2x+6=14"), strong_read("2x=8"), Read::unsure()]));
    let n = d.app.note().unwrap().clone();
    assert_eq!(n.lines(0)[1].state, State::Right);
    assert_eq!(n.lines(0)[2].state, State::Unread, "unsure ink stays grey");
    assert!(matches!(n.line_states()[&0][2], LineState::Unsupported(_)));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_shell_transport_gets_one_batch_and_a_refusal_is_retired() {
    use smartnotes::reader::{Batch, BatchSink, Fixture, LineReader, Read};
    use std::cell::RefCell;

    struct Sink {
        batch: RefCell<Option<Batch>>,
        accept: bool,
    }
    impl BatchSink for Sink {
        fn send(&self, batch: Batch) -> bool {
            *self.batch.borrow_mut() = Some(batch);
            self.accept
        }
    }

    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let sink = Sink { batch: RefCell::new(None), accept: true };
    d.app.pump_reader(&sink);
    assert!(d.app.take_reader_batch().is_none(), "one batch in flight");
    let batch = sink.batch.borrow_mut().take().expect("one batch");
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(
        &n,
        0,
        &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")],
    );
    let reads: Vec<_> = batch
        .lines
        .iter()
        .map(|line| line.as_ref().map_or(Read::unsure(), |input| reader.read(input)))
        .collect();
    assert!(d.app.finish_reader_batch(batch.id, reads));
    assert_eq!(d.app.note().unwrap().lines(0)[1].state, State::Right);

    // Editing while a batch is out retires that reply and leaves the retry
    // ready for the shell's next pump, so a late answer cannot wedge reads.
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let sink = Sink { batch: RefCell::new(None), accept: true };
    d.app.pump_reader(&sink);
    let stale = sink.batch.borrow_mut().take().expect("one batch");
    draw_line(&mut d, 380.0);
    d.app.pump_reader(&sink);
    assert!(sink.batch.borrow().is_none(), "the old batch is still in flight");
    assert!(!d.app.finish_reader_batch(stale.id, Vec::new()), "a reply for old ink is dropped");
    d.app.pump_reader(&sink);
    let retry = sink.batch.borrow_mut().take().expect("the retry is ready");
    assert_ne!(retry.id, stale.id);

    // A reply that arrives after leaving the note cannot mark it, and the
    // reopened note has no stale live state from the batch it never saw.
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let sink = Sink { batch: RefCell::new(None), accept: true };
    d.app.pump_reader(&sink);
    let batch = sink.batch.borrow_mut().take().expect("one batch");
    let index = d.app.notes.len() - 1;
    assert!(d.app.back(), "leaves the note");
    assert!(!d.app.finish_reader_batch(batch.id, Vec::new()), "a reply after leaving is dropped");
    d.app.open(index);
    let states: Vec<_> = d.app.note().unwrap().lines(0).iter().map(|l| l.state).collect();
    assert!(states.iter().all(|s| *s == State::Unread), "{states:?}");
    assert!(d.app.note().unwrap().line_states().is_empty());

    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let sink = Sink { batch: RefCell::new(None), accept: false };
    d.app.pump_reader(&sink);
    assert!(sink.batch.borrow().is_some());
    assert!(d.app.take_reader_batch().is_none(), "the refused batch is retired");
    assert!(d.app.note().unwrap().lines(0).iter().all(|l| l.state == State::Unread));
}

#[test]
fn reader_batches_carry_the_native_full_resolution_format() {
    use smartnotes::line_input::{FORMAT, HEIGHT, WIDTH};
    use smartnotes::reader::{Batch, BatchSink, Read};
    use std::cell::RefCell;

    struct Sink(RefCell<Option<Batch>>);
    impl BatchSink for Sink {
        fn send(&self, batch: Batch) -> bool {
            *self.0.borrow_mut() = Some(batch);
            true
        }
    }

    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let sink = Sink(RefCell::new(None));
    d.app.pump_reader(&sink);
    let batch = sink.0.borrow_mut().take().expect("one batch");
    assert!(!batch.lines.is_empty());
    for line in batch.lines.iter().flatten() {
        assert_eq!(line.format, FORMAT);
        assert_eq!((line.width, line.height), (WIDTH, HEIGHT));
        assert_eq!(line.pixels.len(), WIDTH * HEIGHT);
        assert!(!line.strokes.is_empty(), "the grouped strokes ride along at native scale");
    }
    let unsure = vec![Read::unsure(); batch.lines.len()];
    assert!(d.app.finish_reader_batch(batch.id, unsure));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "a settled reader batch keeps the idle app still");
}

/// A note whose ink is the generated hand's, settled with a reader, so its
/// question is ready to take as one batch.
fn hand_desk() -> Desk {
    use smartnotes::model::{Item, Nib, Note, Question};
    use smartnotes::theme::INK;
    Desk::with(|a| {
        a.set_read_pause(0.1);
        a.reader_available();
        let mut n = Note::blank(902, "checked", INK);
        n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 900.0, 700.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
        for (row, text) in ["2x+6=14", "2x=8", "x=4"].iter().enumerate() {
            let y = 120.0 + row as f32 * 100.0;
            for (_, strokes) in smartnotes::hand::write(text, 40.0, y, 48.0, 7 + row as u32) {
                for points in strokes.into_iter().filter(|p| !p.is_empty()) {
                    let mut item = Item::ink(points, Nib::Ball, INK);
                    item.question = Some(0);
                    n.items_mut().push(item);
                }
            }
        }
        a.notes.push(n);
        let last = a.notes.len() - 1;
        a.open(last);
    })
}

#[test]
fn a_checked_batch_applied_off_thread_matches_sync_checking() {
    use smartnotes::reader::{outcome_from_reads_cached, Read, TextFormat};
    // Alternatives that agree with each main line, so the agreement check
    // runs and still leaves the main verdicts standing.
    let reads = vec![
        Read::sure_with_alternatives("2x+6=14", vec!["x+3=7".to_string()]),
        Read::sure_with_alternatives("2x=8", vec!["x=4".to_string()]),
        Read::sure_with_alternatives("x=4", vec!["2x=8".to_string()]),
    ];

    let mut sync = hand_desk();
    let batch = sync.app.take_reader_batch().expect("one settled question");
    assert_eq!(batch.lines.len(), 3);
    assert!(sync.app.finish_reader_batch(batch.id, reads.clone()));
    let sync_note = sync.app.note().unwrap().clone();
    assert_eq!(sync_note.line_states()[&0], [LineState::Premise, LineState::Proven, LineState::Proven]);

    let mut d = hand_desk();
    let batch = d.app.take_reader_batch().expect("one settled question");
    assert!(d.app.take_reader_batch().is_none(), "one batch in flight while it is checked");
    d.wait(1.0);
    assert_eq!(d.app.wake(), None, "waiting on the worker schedules no wake");
    // The worker's thread: core checks the reads (with a cache warmed on
    // unrelated work) and hands back only the outcome.
    let outcome = std::thread::spawn(move || {
        let mut cache = smartnotes::check::CheckCache::new();
        let _ = outcome_from_reads_cached(&[Read::sure("1/2=0.5")], TextFormat::Exact, &mut cache);
        outcome_from_reads_cached(&reads, TextFormat::Exact, &mut cache)
    })
    .join()
    .expect("checked on the worker");
    assert!(d.app.apply_checked_batch(batch.id, outcome));
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states(), sync_note.line_states(), "off-thread states equal sync states");
    assert_eq!(n.line_texts, sync_note.line_texts);
    let states: Vec<_> = n.lines(0).iter().map(|l| l.state).collect();
    let sync_states: Vec<_> = sync_note.lines(0).iter().map(|l| l.state).collect();
    assert_eq!(states, sync_states);
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "a settled checked batch keeps the idle app still");
}

#[test]
fn an_edit_while_checking_drops_the_stale_checked_batch_and_rechecks() {
    use smartnotes::reader::{outcome_from_reads_cached, Read, TextFormat};
    let mut d = hand_desk();
    let batch = d.app.take_reader_batch().expect("one settled question");
    assert_eq!(batch.lines.len(), 3);
    let reads = vec![Read::sure("2x+6=14"), Read::sure("2x=8"), Read::sure("x=4")];
    let checking = std::thread::spawn(move || {
        let mut cache = smartnotes::check::CheckCache::new();
        outcome_from_reads_cached(&reads, TextFormat::Exact, &mut cache)
    });
    // A new line joins the question while the check is in flight.
    draw_line(&mut d, 380.0);
    let outcome = checking.join().expect("checked on the worker");
    assert!(!d.app.apply_checked_batch(batch.id, outcome), "a reply for edited ink is dropped");
    assert!(d.app.note().unwrap().line_states().is_empty(), "old ink is never coloured with the stale answer");
    assert!(d.app.note().unwrap().lines(0).iter().all(|l| l.state == State::Unread));

    // The question is read again, and the fresh checked reply lands.
    let batch = d.app.take_reader_batch().expect("the edited question is read again");
    assert_eq!(batch.lines.len(), 4);
    assert!(d.app.take_reader_batch().is_none(), "one batch in flight");
    let reads = vec![Read::sure("2x+6=14"), Read::sure("2x=8"), Read::sure("x=4"), Read::unsure()];
    let outcome = std::thread::spawn(move || {
        let mut cache = smartnotes::check::CheckCache::new();
        outcome_from_reads_cached(&reads, TextFormat::Exact, &mut cache)
    })
    .join()
    .expect("checked on the worker");
    assert!(d.app.apply_checked_batch(batch.id, outcome), "the reply lands on its ink");
    let n = d.app.note().unwrap();
    assert_eq!(n.lines(0)[1].state, State::Right);
    assert_eq!(n.lines(0)[2].state, State::Right);
    assert_eq!(n.lines(0)[3].state, State::Unread, "unsure ink stays grey");
    assert!(matches!(n.line_states()[&0][3], LineState::Unsupported(_)));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "settled checking keeps the idle app still");
}

/// A reader that states one notation once and returns the scripted lines in
/// order. The format is a declaration; core alone translates it.
fn format_reader(format: smartnotes::reader::TextFormat, texts: &[&str]) -> impl smartnotes::reader::LineReader {
    use smartnotes::line_input::Input;
    use smartnotes::reader::{LineReader, Read};
    struct Script { format: smartnotes::reader::TextFormat, texts: std::vec::IntoIter<String> }
    impl LineReader for Script { fn format(&self) -> smartnotes::reader::TextFormat { self.format }
        fn read(&mut self, _: &Input) -> Read {
            strong_read(self.texts.next().expect("one read per line"))
        }
    }
    Script { format, texts: texts.iter().map(|s| s.to_string()).collect::<Vec<_>>().into_iter() }
}

fn three_line_note() -> smartnotes::model::Note {
    use smartnotes::model::{Item, Note, Point, Question};
    use smartnotes::theme::INK;
    let mut n = Note::blank(11, "formats", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 500.0, 400.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
    for i in 0..3 {
        let y = 40.0 + i as f32 * 90.0;
        let points = vec![
            Point { x: 40.0, y, r: 2.0 },
            Point { x: 140.0, y: y - 4.0, r: 2.0 },
            Point { x: 240.0, y: y + 3.0, r: 2.0 },
        ];
        let mut item = Item::ink(points, Nib::Ball, INK);
        item.question = Some(0);
        n.items_mut().push(item);
    }
    n
}

#[test]
fn a_declared_latex_exponent_is_checked_as_written_meaning() {
    use smartnotes::reader::{Cache, TextFormat};

    let n = three_line_note();
    let mut reader = format_reader(TextFormat::Latex, &["2^{x+1}=8", "x=2", "x=3"]);
    let outcome = Cache::new().read_question_with_text(&n, 0, &mut reader);
    assert_eq!(outcome.texts, ["2^(x+1)=8", "x=2", "x=3"], "braces become an explicit exponent group");
    assert_eq!(outcome.states[0], LineState::Premise);
    assert_eq!(outcome.states[1], LineState::Proven);
    assert!(matches!(
        &outcome.states[2],
        LineState::Wrong { counterexample } if counterexample.values() == [('x', Rational::from_int(3))]
    ));

    // The same words under the exact format are not translated, so the
    // exponent line is refused by the checker grammar and stays grey rather
    // than being guessed.
    let mut reader = format_reader(TextFormat::Exact, &["2^{x+1}=8", "x=2", "x=3"]);
    let outcome = Cache::new().read_question_with_text(&n, 0, &mut reader);
    assert!(matches!(outcome.states[0], LineState::Unsupported(_)), "{:?}", outcome.states[0]);
    assert_eq!(outcome.states[1], LineState::Unsupported(smartnotes::math::StepError::NoContext));
    assert_eq!(outcome.states[2], LineState::Unsupported(smartnotes::math::StepError::NoContext));
}

#[test]
fn a_declared_latex_fraction_reaches_the_same_exact_checker() {
    use smartnotes::reader::{Cache, TextFormat};

    let n = three_line_note();
    let mut reader = format_reader(
        TextFormat::Latex,
        &["\\frac{1}{2}+\\frac{1}{4}=\\frac{3}{4}", "\\frac{3}{4}=0.75", "0.75=75%"],
    );
    let outcome = Cache::new().read_question_with_text(&n, 0, &mut reader);
    assert_eq!(
        outcome.texts,
        ["(1)/(2)+(1)/(4)=(3)/(4)", "(3)/(4)=0.75", "0.75=75%"]
    );
    assert_eq!(outcome.states, [LineState::Premise, LineState::Proven, LineState::Proven]);
}

#[test]
fn an_ambiguous_latex_fraction_stays_grey() {
    use smartnotes::reader::{Cache, TextFormat};

    let n = three_line_note();
    for line in ["\\frac12 x=3", "\\frac{1}{2", "\\sin x^2=1"] {
        let mut reader = format_reader(TextFormat::Latex, &[line, "x=6", "x=7"]);
        let outcome = Cache::new().read_question_with_text(&n, 0, &mut reader);
        assert_eq!(outcome.states[0], LineState::Unsupported(smartnotes::math::StepError::Unreadable), "{line}");
        assert_eq!(outcome.states[1], LineState::Unsupported(smartnotes::math::StepError::NoContext), "{line}");
        assert!(!outcome.states.iter().any(|s| matches!(s, LineState::Wrong { .. } | LineState::Proven)), "{line}");
    }
}

#[test]
fn a_translated_line_marks_the_live_note_through_read_due() {
    use smartnotes::reader::TextFormat;

    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let mut reader = format_reader(TextFormat::Latex, &["2\\times x+6=14", "2\\times x=8", "x=4"]);
    assert!(d.app.read_due(&mut reader));
    let n = d.app.note().unwrap();
    assert_eq!(n.line_texts[&0], ["2*x+6=14", "2*x=8", "x=4"]);
    assert!(matches!(n.line_states()[&0][2], LineState::Proven));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven));
}

#[test]
fn ambiguous_unbraced_exponents_mark_nothing_on_the_live_note() {
    use smartnotes::reader::TextFormat;

    for lines in [
        ["2^12=4096", "2^12=4", "x=0"],
        ["2^1 2=4096", "2^1 2=4", "x=0"],
    ] {
        let mut d = live_desk();
        draw_line(&mut d, 280.0);
        let mut reader = format_reader(TextFormat::Latex, &lines);
        assert!(d.app.read_due(&mut reader));
        let n = d.app.note().unwrap();
        assert_eq!(
            n.line_states()[&0][0],
            LineState::Unsupported(smartnotes::math::StepError::Unreadable),
            "{lines:?}"
        );
        assert_eq!(
            n.line_states()[&0][1],
            LineState::Unsupported(smartnotes::math::StepError::NoContext),
            "{lines:?}"
        );
        assert!(
            n.line_states()[&0].iter().all(|s| !matches!(s, LineState::Wrong { .. } | LineState::Proven)),
            "{lines:?}"
        );
        assert!(n.line_texts[&0].is_empty(), "{lines:?}");
    }
}

#[test]
fn a_read_joining_word_and_raised_prime_reach_the_checker_as_meant() {
    use smartnotes::reader::{Cache, TextFormat};

    // A reader has no space token: `\text{or}` between two answers is the
    // joining word, so the second answer is judged instead of refused.
    let n = three_line_note();
    let mut reader = format_reader(TextFormat::Latex, &["x^{2}=4", "x=2\\text{or}x=-2", "x=3"]);
    let outcome = Cache::new().read_question_with_text(&n, 0, &mut reader);
    assert_eq!(outcome.texts, ["x^(2)=4", "x=2 or x=-2", "x=3"]);
    assert_eq!(outcome.states[0], LineState::Premise);
    assert_eq!(outcome.states[1], LineState::Proven);

    let mut reader = format_reader(TextFormat::Latex, &["x^{2}=4", "x=2\\text{or}x=-3", "x=3"]);
    let outcome = Cache::new().read_question_with_text(&n, 0, &mut reader);
    assert!(matches!(outcome.states[1], LineState::Wrong { .. }), "{:?}", outcome.states[1]);

    // A raised prime is the derivative mark. No lane checks these lines,
    // so they stay grey.
    let mut reader = format_reader(TextFormat::Latex, &["f(x)=x^{2}", "f^{\\prime}(x)=2x", "f^{\\prime\\prime}(x)=2"]);
    let outcome = Cache::new().read_question_with_text(&n, 0, &mut reader);
    assert_eq!(outcome.texts, ["f(x)=x^(2)", "f'(x)=2x", "f''(x)=2"]);
    assert!(
        outcome.states.iter().all(|s| !matches!(s, LineState::Wrong { .. } | LineState::Proven)),
        "{:?}",
        outcome.states
    );
}

#[test]
fn a_single_token_unbraced_exponent_still_reaches_the_checker() {
    use smartnotes::reader::{Cache, TextFormat};

    let n = three_line_note();
    let mut reader = format_reader(TextFormat::Latex, &["2^x=8", "x=3", "x=4"]);
    let outcome = Cache::new().read_question_with_text(&n, 0, &mut reader);
    assert_eq!(outcome.texts, ["2^x=8", "x=3", "x=4"]);
    assert_eq!(outcome.states[0], LineState::Premise);
    assert_eq!(outcome.states[1], LineState::Proven);
    assert!(matches!(outcome.states[2], LineState::Wrong { .. }));
}

#[test]
fn a_transport_declares_one_format_for_its_whole_batch() {
    use smartnotes::reader::{Batch, BatchSink, TextFormat};
    use std::cell::RefCell;

    struct Sink {
        batch: RefCell<Option<Batch>>,
        format: TextFormat,
    }
    impl BatchSink for Sink {
        fn format(&self) -> TextFormat {
            self.format
        }
        fn send(&self, batch: Batch) -> bool {
            *self.batch.borrow_mut() = Some(batch);
            true
        }
    }

    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let sink = Sink { batch: RefCell::new(None), format: TextFormat::Latex };
    d.app.pump_reader(&sink);
    let batch = sink.batch.borrow_mut().take().expect("one batch");
    // A shell returns raw text; core translates every row with the format
    // its transport declared. A row cannot carry a competing declaration.
    let reads = vec![
        strong_read("\\frac{1}{2}+\\frac{1}{4}=\\frac{3}{4}"),
        strong_read("\\frac{3}{4}=0.75"),
        strong_read("0.75=75%"),
    ];
    assert!(d.app.finish_reader_batch(batch.id, reads));
    let n = d.app.note().unwrap();
    assert_eq!(n.line_texts[&0][0], "(1)/(2)+(1)/(4)=(3)/(4)");
    assert_eq!(n.line_states()[&0][0], LineState::Premise);
    assert_eq!(n.line_states()[&0][1], LineState::Proven);
    assert_eq!(n.line_states()[&0][2], LineState::Proven);
}

#[test]
fn a_transport_without_a_declaration_stays_exact() {
    use smartnotes::reader::{Batch, BatchSink};
    use std::cell::RefCell;

    struct Sink(RefCell<Option<Batch>>);
    impl BatchSink for Sink {
        fn send(&self, batch: Batch) -> bool {
            *self.0.borrow_mut() = Some(batch);
            true
        }
    }

    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let sink = Sink(RefCell::new(None));
    d.app.pump_reader(&sink);
    let batch = sink.0.borrow_mut().take().expect("one batch");
    let reads = vec![strong_read("\\frac{1}{2}=0.5")];
    assert!(d.app.finish_reader_batch(batch.id, reads));
    let n = d.app.note().unwrap();
    assert_eq!(
        n.line_states()[&0][0],
        LineState::Unsupported(smartnotes::math::StepError::Unreadable)
    );
    assert!(n.line_texts[&0].is_empty());
}

/// Two writable questions, two seeded lines each. A line drawn later is the
/// third line of its question and the only one that schedules a read.
fn two_question_live_note() -> smartnotes::model::Note {
    use smartnotes::model::{Item, Note, Point, Question};
    use smartnotes::theme::INK;
    let mut n = Note::blank(902, "live two", INK);
    for top in [20.0, 300.0] {
        n.questions.push(Question { frame: smartnotes::draw::rect(20.0, top, 700.0, 250.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
    }
    for (q, y) in [(0, 60.0), (0, 130.0), (1, 340.0), (1, 410.0)] {
        let points = vec![
            Point { x: 40.0, y, r: 2.0 },
            Point { x: 140.0, y: y - 4.0, r: 2.0 },
            Point { x: 240.0, y: y + 3.0, r: 2.0 },
        ];
        let mut item = Item::ink(points, Nib::Ball, INK);
        item.question = Some(q);
        n.items_mut().push(item);
    }
    n
}

fn two_question_live_desk() -> Desk {
    Desk::with(|a| {
        a.notes.push(two_question_live_note());
        a.open(a.notes.len() - 1);
    })
}

#[test]
fn worksheet_questions_keep_their_own_scopes_through_batches() {

    let mut d = two_question_live_desk();
    draw_line(&mut d, 200.0);
    draw_line(&mut d, 480.0);
    let n = d.app.note().unwrap();
    assert_eq!((n.lines(0).len(), n.lines(1).len()), (3, 3));
    assert_eq!(d.app.question_check(0), CheckState::Unavailable);
    assert_eq!(d.app.question_check(1), CheckState::Unavailable);

    // The first settled question is read first, one batch at a time.
    let first = d.app.take_reader_batch().expect("the first settled question");
    assert_eq!(first.lines.len(), 3);
    assert!(d.app.take_reader_batch().is_none(), "one batch at a time");
    assert!(d.app.finish_reader_batch(
        first.id,
        vec![
            strong_read("data = [2, 3, 3, 7, 10]"),
            strong_read("mean = 5"),
            strong_read("mode = 3"),
        ],
    ));
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states()[&0][1], LineState::Stats);
    assert_eq!(n.line_states()[&0][2], LineState::Stats);
    assert_eq!(d.app.question_check(0), CheckState::Proven);
    assert_eq!(d.app.line_check(0, 1), Some(CheckState::Proven));
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Check));
    assert!(!n.completed(0), "proof is not the writer marking it done");
    assert_eq!(d.app.question_check(1), CheckState::Pending, "the second question waits its turn");

    // The same claim in the other question has no data list there, so it
    // stays grey instead of borrowing the first question's scope.
    let second = d.app.take_reader_batch().expect("the second settled question");
    assert!(d.app.finish_reader_batch(
        second.id,
        vec![strong_read("mean = 5"), strong_read("mean = 5"), strong_read("mean = 5")],
    ));
    let n = d.app.note().unwrap();
    assert_eq!(
        n.line_states()[&1][0],
        LineState::Unsupported(smartnotes::math::StepError::StatsContext)
    );
    assert!(!n.line_states()[&1].iter().any(|s| matches!(s, LineState::Stats | LineState::Wrong { .. } | LineState::Proven)));
    assert_eq!(d.app.question_check(1), CheckState::Uncertain);
    assert_eq!(d.app.live_mark(1, 0), None);
    assert_eq!(d.app.question_check(0), CheckState::Proven, "the first question is untouched");
    assert_eq!(n.line_states()[&0][1], LineState::Stats);
    assert!(!n.completed(1));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn editing_one_question_keeps_an_unchanged_siblings_marks() {

    let mut d = two_question_live_desk();
    draw_line(&mut d, 200.0);
    draw_line(&mut d, 480.0);
    for _ in 0..2 {
        let batch = d.app.take_reader_batch().expect("each settled question is read");
        assert!(d.app.finish_reader_batch(
            batch.id,
            vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")],
        ));
    }
    let sibling = d.app.note().unwrap().line_states()[&1].clone();
    assert_eq!(sibling[2], LineState::Proven);

    // A new line in the first question clears only its own marks.
    draw_line(&mut d, 232.0);
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states().get(&1), Some(&sibling), "the unchanged sibling keeps its verdicts");
    assert_eq!(d.app.question_check(1), CheckState::Proven);
    assert_eq!(n.line_states().get(&0), None, "the edited question waits to be read again");

    let batch = d.app.take_reader_batch().expect("the edited question is read again");
    assert_eq!(batch.lines.len(), 4);
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5"), strong_read("x=6")],
    ));
    let n = d.app.note().unwrap();
    assert!(matches!(n.line_states()[&0][2], LineState::Wrong { .. }));
    assert!(matches!(n.line_states()[&0][3], LineState::Carried { .. }));
    assert_eq!(n.line_states().get(&1), Some(&sibling), "the sibling was never disturbed");
    assert!(d.app.take_reader_batch().is_none(), "the settled sibling is not reread");
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_partly_unreadable_batch_row_stays_grey_and_breaks_the_chain() {
    use smartnotes::reader::Span;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    assert_eq!(d.app.question_check(0), CheckState::Unavailable);
    assert_eq!(d.app.line_check(0, 1), Some(CheckState::Unavailable));
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Unavailable));

    let batch = d.app.take_reader_batch().expect("one settled question");
    assert_eq!(d.app.question_check(0), CheckState::Pending);
    assert_eq!(d.app.line_check(0, 1), Some(CheckState::Pending));
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Pending));

    let mut partly = strong_read("2x=8");
    partly.unreadable = Some(Span { from: 0, to: 3 });
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![strong_read("2x+6=14"), partly, strong_read("x=4")],
    ));
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states()[&0][0], LineState::Premise);
    assert_eq!(
        n.line_states()[&0][1],
        LineState::Unsupported(smartnotes::math::StepError::Unreadable)
    );
    assert_eq!(
        n.line_states()[&0][2],
        LineState::Unsupported(smartnotes::math::StepError::NoContext)
    );
    assert_eq!(n.line_texts[&0], ["2x+6=14"], "only the confident prefix is kept");
    assert_eq!(d.app.question_check(0), CheckState::Uncertain);
    assert_eq!(d.app.line_check(0, 1), Some(CheckState::Uncertain));
    assert_eq!(d.app.live_mark(0, 0), None);
    assert_eq!(d.app.live_mark(0, 1), None);
    assert_eq!(d.app.live_mark(0, 2), None);
    assert!(n.lines(0).iter().all(|l| l.state == State::Unread), "grey, never red or green");
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn wrong_length_and_malformed_batch_rows_stay_grey() {

    // A reply that is not one row per line retires to an all-grey batch
    // rather than shifting rows onto the wrong lines.
    for reads in [
        vec![strong_read("2x+6=14"), strong_read("2x=8")],
        vec![
            strong_read("2x+6=14"),
            strong_read("2x=8"),
            strong_read("x=5"),
            strong_read("x=4"),
        ],
    ] {
        let mut d = live_desk();
        draw_line(&mut d, 280.0);
        let batch = d.app.take_reader_batch().expect("one settled question");
        assert_eq!(batch.lines.len(), 3);
        assert!(d.app.finish_reader_batch(batch.id, reads));
        let n = d.app.note().unwrap();
        assert_eq!(
            n.line_states()[&0][0],
            LineState::Unsupported(smartnotes::math::StepError::Unreadable)
        );
        assert_eq!(
            n.line_states()[&0][1],
            LineState::Unsupported(smartnotes::math::StepError::NoContext)
        );
        assert!(!n.line_states()[&0].iter().any(|s| matches!(s, LineState::Wrong { .. } | LineState::Proven)));
        assert!(n.line_texts[&0].is_empty());
        assert_eq!(d.app.question_check(0), CheckState::Uncertain);
    }

    // A confident row whose text holds two lines is malformed for one line:
    // grey from that row on, with the confident prefix kept.
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let batch = d.app.take_reader_batch().expect("one settled question");
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![strong_read("2x+6=14"), strong_read("2x=8\nx=4"), strong_read("x=4")],
    ));
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states()[&0][0], LineState::Premise);
    assert_eq!(
        n.line_states()[&0][1],
        LineState::Unsupported(smartnotes::math::StepError::Unreadable)
    );
    assert_eq!(
        n.line_states()[&0][2],
        LineState::Unsupported(smartnotes::math::StepError::NoContext)
    );
    assert_eq!(n.line_texts[&0], ["2x+6=14"]);
    assert_eq!(d.app.question_check(0), CheckState::Uncertain);
}

#[test]
fn a_batch_out_over_a_worksheet_move_is_dropped_and_the_new_ink_is_read() {

    let mut d = two_question_live_desk();
    draw_line(&mut d, 480.0);
    let batch = d.app.take_reader_batch().expect("the settled second question");
    assert_eq!(batch.lines.len(), 3);
    let (frame_y, ink_item, ink_y) = {
        let n = d.app.note().unwrap();
        let item = n.items().iter().position(|s| s.question == Some(1)).expect("second question ink");
        (n.questions[1].frame.y, item, n.items()[item].bounds.y)
    };

    // Opening room under the first question moves the second box and its
    // ink down with it, so the batch out is for ink that is no longer there.
    d.app.tap(Hit::Question(0));
    d.wait(1.0);
    d.press(Hit::QuestionRoom(0));
    {
        let n = d.app.note().unwrap();
        assert!(
            (n.questions[1].frame.y - frame_y - smartnotes::room::ROOM_STEP).abs() < 1.0,
            "the second box moved with the room"
        );
        assert!(
            (n.items()[ink_item].bounds.y - ink_y - smartnotes::room::ROOM_STEP).abs() < 1.0,
            "its ink moved with its box"
        );
        assert_eq!(n.items()[ink_item].question, Some(1), "the ink stays with its question");
    }
    assert!(!d.app.finish_reader_batch(
        batch.id,
        vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")],
    ), "a reply for the ink before the move is dropped");
    let n = d.app.note().unwrap();
    assert!(n.line_states().is_empty());
    assert!(n.lines(1).iter().all(|l| l.state == State::Unread));
    assert_eq!(d.app.question_check(0), CheckState::Pending, "its seeded ink simply waits");

    d.wait(0.3);
    let again = d.app.take_reader_batch().expect("the moved question is read again");
    assert_eq!(again.lines.len(), 3);
    assert!(d.app.finish_reader_batch(
        again.id,
        vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")],
    ));
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states()[&1][0], LineState::Premise);
    assert_eq!(n.line_states()[&1][1], LineState::Proven);
    assert_eq!(n.line_states()[&1][2], LineState::Proven);
    assert_eq!(d.app.question_check(1), CheckState::Proven);
    assert_eq!(d.app.question_check(0), CheckState::Pending);
    assert_eq!(n.line_states().get(&0), None);
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_stroke_growing_its_worksheet_card_is_read_as_that_questions_ink() {

    let mut d = two_question_live_desk();
    d.app.set_read_pause(0.1);
    let (frame1, bottom) = {
        let n = d.app.note().unwrap();
        (n.questions[1].frame, n.questions[0].frame.bottom())
    };
    // Starts inside the first card and crosses only its bottom edge, into
    // the gap before the second card.
    let (a, b, c) = (screen(&d, 60.0, 240.0), screen(&d, 220.0, 262.0), screen(&d, 220.0, 285.0));
    d.path(Kind::Pen, &[a, b, c]);
    d.wait(0.3);
    let grown_item = {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the drawn stroke");
        assert_eq!(n.items()[item].question, Some(0), "the stroke keeps the question it starts in");
        let f = n.questions[0].frame;
        assert!(f.bottom() > bottom, "the card grows for its stroke");
        assert!(
            f.x <= n.items()[item].bounds.x && f.y <= n.items()[item].bounds.y
                && n.items()[item].bounds.bottom() <= f.bottom(),
            "the grown card contains the whole stroke"
        );
        // On a blank page the box below is pushed down, ink and all, and
        // the cards still do not overlap.
        let pushed = n.questions[1].frame;
        assert!(pushed.y > frame1.y, "the neighbour is pushed down");
        assert!(!f.overlaps(&pushed), "the grown card covers no neighbour");
        assert!(n.items().iter().filter(|s| s.question == Some(1)).all(|s| {
            pushed.x <= s.bounds.x && pushed.y <= s.bounds.y && s.bounds.bottom() <= pushed.bottom()
        }), "the pushed ink stays inside its box");
        assert_eq!((n.lines(0).len(), n.lines(1).len()), (3, 2));
        item
    };
    assert_eq!(d.app.note().unwrap().items()[grown_item].question, Some(0));

    let batch = d.app.take_reader_batch().expect("the grown card's question");
    assert_eq!(batch.lines.len(), 3);
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")],
    ));
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states()[&0][2], LineState::Proven, "the growing stroke is the third line");
    assert_eq!(d.app.question_check(0), CheckState::Proven);
    assert_eq!(n.line_states().get(&1), None, "the neighbour was never read");
    assert_eq!(d.app.live_mark(1, 0), Some(LiveMark::Pending));
    assert_eq!(d.app.question_check(1), CheckState::Pending);
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn read_due_checks_each_settled_question_on_its_own() {
    use smartnotes::reader::Fixture;
    let mut d = two_question_live_desk();
    draw_line(&mut d, 200.0);
    draw_line(&mut d, 480.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")]);
    for (line, text) in [(0, "2x+6=14"), (1, "2x=8"), (2, "x=5")] {
        assert!(reader.set_line(&n, 1, line, strong_read(text)));
    }
    assert!(d.app.read_due(&mut reader), "both settled questions were due");
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states()[&0][2], LineState::Proven);
    assert!(matches!(n.line_states()[&1][2], LineState::Wrong { .. }));
    assert_eq!(d.app.question_check(0), CheckState::Proven);
    assert_eq!(d.app.question_check(1), CheckState::Wrong);
    assert_eq!(d.app.live_mark(0, 2), Some(LiveMark::Check));
    assert_eq!(d.app.live_mark(1, 2), Some(LiveMark::Cross));
    assert!(!n.completed(0) && !n.completed(1));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_refused_batch_retires_grey_and_the_next_question_still_pumps() {
    use smartnotes::reader::{Batch, BatchSink};
    use std::cell::{Cell, RefCell};

    struct Sink {
        batch: RefCell<Option<Batch>>,
        sends: Cell<usize>,
    }
    impl BatchSink for Sink {
        fn send(&self, batch: Batch) -> bool {
            self.sends.set(self.sends.get() + 1);
            *self.batch.borrow_mut() = Some(batch);
            self.sends.get() > 1
        }
    }

    let mut d = two_question_live_desk();
    draw_line(&mut d, 200.0);
    draw_line(&mut d, 480.0);
    let sink = Sink { batch: RefCell::new(None), sends: Cell::new(0) };
    d.app.pump_reader(&sink);
    assert_eq!(sink.sends.get(), 2, "the refusal moved straight to the next question");
    // The refused first question is retired grey, never left pending or red.
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states()[&0].len(), 3);
    assert!(n.line_states()[&0].iter().all(|s| matches!(s, LineState::Unsupported(_))));
    assert_eq!(d.app.question_check(0), CheckState::Uncertain);
    assert_eq!(d.app.live_mark(0, 1), None);

    let batch = sink.batch.borrow_mut().take().expect("the accepted batch");
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")],
    ));
    let n = d.app.note().unwrap();
    assert_eq!(n.line_states()[&1][2], LineState::Proven);
    assert_eq!(d.app.question_check(1), CheckState::Proven);
    assert_eq!(d.app.question_check(0), CheckState::Uncertain, "the refusal did not move");
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_wedged_reader_flight_expires_disable_clears_it_and_edits_cancel_sink() {
    use smartnotes::reader::{Batch, BatchSink};
    use std::cell::{Cell, RefCell};

    struct CancelSink {
        batches: RefCell<Vec<Batch>>,
        cancels: Cell<usize>,
    }
    impl BatchSink for CancelSink {
        fn send(&self, batch: Batch) -> bool {
            self.batches.borrow_mut().push(batch);
            true
        }
        fn cancel(&self) {
            self.cancels.set(self.cancels.get() + 1);
        }
    }

    // 1. A wedged batch that never replies times out after 90s, retiring the
    // wedged question unsure (grey) and unblocking the next queued question
    // without scheduling an idle wake.
    let mut d = two_question_live_desk();
    draw_line(&mut d, 200.0);
    draw_line(&mut d, 480.0);
    let first = d.app.take_reader_batch().expect("first settled question");
    assert!(d.app.take_reader_batch().is_none(), "one batch in flight");
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "in-flight deadline schedules no idle wake");
    d.wait(95.0);
    assert_eq!(d.app.question_check(0), CheckState::Uncertain, "timed-out batch retires grey");
    let second = d.app.take_reader_batch().expect("second question unblocks after timeout");
    assert_ne!(second.id, first.id);
    assert!(d.app.finish_reader_batch(
        second.id,
        vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")],
    ));
    assert_eq!(d.app.question_check(1), CheckState::Proven);
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);

    // 2. Editing ink while a batch is in flight notifies BatchSink::cancel() on
    // the next pump_reader, and disabling + re-enabling clears a stuck flight
    // immediately so the next batch can proceed.
    let mut d = live_desk();
    d.app.set_reader_installed(true);
    draw_line(&mut d, 280.0);
    let sink = CancelSink { batches: RefCell::new(Vec::new()), cancels: Cell::new(0) };
    d.app.pump_reader(&sink);
    assert_eq!(sink.batches.borrow().len(), 1);
    assert_eq!(sink.cancels.get(), 0);
    draw_line(&mut d, 350.0);
    d.app.pump_reader(&sink);
    assert!(sink.cancels.get() >= 1, "editing in-flight ink cancels the active sink");

    let before_cancels = sink.cancels.get();
    d.app.disable_reader();
    d.app.enable_reader();
    draw_line(&mut d, 410.0);
    d.app.pump_reader(&sink);
    assert!(sink.cancels.get() > before_cancels, "disable_reader cancels stuck in-flight batch");
    let fresh = sink.batches.borrow_mut().pop().expect("fresh batch pumped after re-enable");
    assert_eq!(fresh.lines.len(), 5);
    assert!(d.app.finish_reader_batch(
        fresh.id,
        vec![
            strong_read("2x+6=14"),
            strong_read("2x=8"),
            strong_read("x=4"),
            strong_read("x=4"),
            strong_read("x=4"),
        ],
    ));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typed_stats_claims_use_the_box_data_list() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "data = [2, 3, 3, 7, 10]\n\
         mean = 5\n\
         mean = 4\n\
         mode = 3",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.app.tool = Tool::Words;
    d.tap(300.0, 700.0);
    d.write("mean = 5");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let boxes = d.words();
    assert_eq!(boxes.len(), 2);
    let first = smartnotes::words::checks(&boxes[0]);
    assert_eq!(first[0], None);
    assert_eq!(first[1], Some(LineState::Stats));
    let Some(LineState::Wrong { counterexample }) = &first[2] else {
        panic!("a wrong mean must be red: {first:?}");
    };
    assert_eq!(
        counterexample.stats_evidence(),
        Some(&smartnotes::math::StatsEvidence::Value {
            statistic: smartnotes::math::StatKind::Mean,
            actual: Rational::from_int(5),
            claimed: Rational::from_int(4),
        })
    );
    assert_eq!(first[3], Some(LineState::Stats));
    // The second box has no data list, so its claim must stay grey.
    assert_eq!(
        smartnotes::words::checks(&boxes[1]),
        [Some(LineState::Unsupported(
            smartnotes::math::StepError::StatsContext
        ))]
    );
}

#[test]
fn typed_stats_edits_and_conventions_recompute_exactly() {
    // Editing the data list invalidates the dependent verdict.
    let before = smartnotes::words::checks("data = [1, 2, 3]\nmean = 2");
    assert_eq!(before[1], Some(LineState::Stats));
    let after = smartnotes::words::checks("data = [1, 2, 4]\nmean = 2");
    let Some(LineState::Wrong { counterexample }) = &after[1] else {
        panic!("an edited list must make the old claim red: {after:?}");
    };
    assert_eq!(
        counterexample.stats_evidence(),
        Some(&smartnotes::math::StatsEvidence::Value {
            statistic: smartnotes::math::StatKind::Mean,
            actual: Rational::new(7, 3).unwrap(),
            claimed: Rational::from_int(2),
        })
    );
    // A lone inline claim is checked on its own, and a declaration may
    // follow its claim inside the same box.
    assert_eq!(
        smartnotes::words::checks("mean of [1, 2, 3] = 2"),
        [Some(LineState::Stats)]
    );
    let later = smartnotes::words::checks("range = 8\ndata = [2, 3, 3, 7, 10]");
    assert_eq!(later[0], Some(LineState::Stats));
    assert_eq!(later[1], None);
    // A quartile value another convention could explain stays grey.
    let convention =
        smartnotes::words::checks("data = [1, 2, 3, 4, 5, 6, 7, 8]\nQ1 = 11/4");
    assert_eq!(
        convention[1],
        Some(LineState::Unsupported(
            smartnotes::math::StepError::UnsupportedStats
        ))
    );
    // Conflicting lists leave every dependent claim grey.
    let conflict = smartnotes::words::checks(
        "data = [1, 2]\ndata = [1, 3]\nmean = 3/2",
    );
    assert_eq!(
        conflict[0],
        Some(LineState::Unsupported(
            smartnotes::math::StepError::StatsContext
        ))
    );
    assert_eq!(
        conflict[2],
        Some(LineState::Unsupported(
            smartnotes::math::StepError::StatsContext
        ))
    );
    // A stats line inside typed algebra work neither supplies nor breaks
    // the derivation around it.
    let mixed = smartnotes::words::checks(
        "2x+6=14\ndata = [1, 2, 3]\nmean = 2\n2x=8",
    );
    assert_eq!(mixed[0], Some(LineState::Premise));
    assert_eq!(mixed[2], Some(LineState::Stats));
    assert_eq!(mixed[3], Some(LineState::Proven));
}

#[test]
fn typed_stats_variance_and_weighted_means_are_checked_exactly() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "data = [1, 2, 3, 4]\n\
         population variance = 5/4\n\
         sample variance = 5/4\n\
         variance = 5/4\n\
         population standard deviation = 0.82",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.app.tool = Tool::Words;
    d.tap(300.0, 700.0);
    d.write(
        "data = [2, 4]\n\
         weights = [3, 1]\n\
         weighted mean = 7/2",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(2.0);
    let boxes = d.words();
    assert_eq!(boxes.len(), 2);
    let first = smartnotes::words::checks(&boxes[0]);
    assert_eq!(first[0], None, "the data list is context: {first:?}");
    assert_eq!(first[1], Some(LineState::Stats));
    // The `n` versus `n - 1` swap is red with both exact values.
    let Some(LineState::Wrong { counterexample }) = &first[2] else {
        panic!("a sample-variance swap must be red: {first:?}");
    };
    assert_eq!(
        counterexample.stats_evidence(),
        Some(&smartnotes::math::StatsEvidence::Value {
            statistic: smartnotes::math::StatKind::SampleVariance,
            actual: Rational::new(5, 3).unwrap(),
            claimed: Rational::new(5, 4).unwrap(),
        })
    );
    // A bare `variance` states no divisor, and this spread is not a
    // rational square, so both lines stay grey.
    assert_eq!(
        first[3],
        Some(LineState::Unsupported(smartnotes::math::StepError::StatsForm))
    );
    assert_eq!(
        first[4],
        Some(LineState::Unsupported(
            smartnotes::math::StepError::UnsupportedStats
        ))
    );
    // Weights applied to the wrong positions are red with the exact value
    // those weights give.
    let second = smartnotes::words::checks(&boxes[1]);
    assert_eq!(second[0], None, "the data list is context: {second:?}");
    assert_eq!(second[1], None, "the weights list is context: {second:?}");
    let Some(LineState::Wrong { counterexample }) = &second[2] else {
        panic!("a misapplied weight must be red: {second:?}");
    };
    assert_eq!(
        counterexample.stats_evidence(),
        Some(&smartnotes::math::StatsEvidence::Value {
            statistic: smartnotes::math::StatKind::WeightedMean,
            actual: Rational::new(5, 2).unwrap(),
            claimed: Rational::new(7, 2).unwrap(),
        })
    );
    // The correct weighted mean of the same lists is green, and the settled
    // app goes idle.
    assert_eq!(
        smartnotes::words::checks("data = [2, 4]\nweights = [1, 3]\nweighted mean = 7/2"),
        [None, None, Some(LineState::Stats)]
    );
    assert_eq!(d.app.wake(), None);
}

fn read_four_lines(d: &mut Desk) {
    use smartnotes::reader::{Fixture, Read};
    draw_line(d, 280.0);
    draw_line(d, 380.0);
    let n = d.app.note().unwrap().clone();
    // Confident transcripts lead; the shaky read ends the run, and the
    // checker keeps a line's transcript only up to that point.
    let mut reader = Fixture::for_lines(&n, 0, &[
        strong_read("1/2+x^2=3"),
        strong_read("sqrt(x)=y"),
        strong_read("x=2"),
        Read::unsure(),
    ]);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.5);
}

fn ink_kinds(d: &Desk) -> (usize, usize) {
    let shapes = &d.app.scene.ink.shapes;
    (
        shapes.iter().filter(|s| s.kind == 1).count(),
        shapes.iter().filter(|s| s.kind == 2).count(),
    )
}

#[test]
fn format_typesets_read_lines_and_keeps_the_ink() {
    let mut d = live_desk();
    read_four_lines(&mut d);
    let n = d.app.note().unwrap();
    assert_eq!(n.line_texts[&0][0], "1/2+x^2=3");
    assert_eq!(n.line_texts[&0].len(), 3, "the shaky read ends the confident run");
    let bodies: Vec<String> = n.items().iter().map(|i| format!("{:?}", i.body)).collect();
    let states = n.line_states()[&0].clone();
    let (paths_before, glyphs_before) = ink_kinds(&d);
    assert_eq!(glyphs_before, 0, "handwriting has no typeset glyphs");

    d.app.tap(Hit::Format(0));
    d.wait(0.3);
    let n = d.app.note().unwrap();
    assert!(n.formatted(0));
    assert_eq!(n.line_states()[&0], states, "formatting never changes a verdict");
    assert_eq!(n.items().iter().map(|i| format!("{:?}", i.body)).collect::<Vec<_>>(), bodies, "the ink is kept");
    let (paths_after, glyphs_after) = ink_kinds(&d);
    assert!(glyphs_after > 0, "read lines show as typeset glyphs");
    assert!(paths_after < paths_before, "typeset lines leave their ink capsules behind");

    d.app.tap(Hit::Format(0));
    d.wait(0.3);
    let n = d.app.note().unwrap();
    assert!(!n.formatted(0));
    assert_eq!(ink_kinds(&d), (paths_before, glyphs_before), "toggling back restores the ink layer exactly");
}

#[test]
fn format_undones_redones_and_refuses_unread_work() {
    let mut d = live_desk();
    read_four_lines(&mut d);
    d.app.tap(Hit::Format(0));
    assert!(d.app.note().unwrap().formatted(0));
    d.app.undo();
    assert!(!d.app.note().unwrap().formatted(0), "undo restores the handwriting");
    d.app.redo();
    assert!(d.app.note().unwrap().formatted(0), "redo typesets again");

    let mut fresh = live_desk();
    draw_line(&mut fresh, 280.0);
    fresh.app.tap(Hit::Format(0));
    assert!(!fresh.app.note().unwrap().formatted(0), "nothing read, nothing formatted");
}

#[test]
fn the_format_choice_saves_with_the_note() {
    let dir = folder("format-save");
    std::fs::create_dir_all(&dir).unwrap();
    let mut n = live_note();
    assert!(n.set_formatted(0, true));
    smartnotes::store::save_note(&dir, &n).unwrap();
    let (_, notes, _) = smartnotes::store::load(&dir).unwrap().expect("the saved note loads");
    let reopened = notes.iter().find(|x| x.id == 901).expect("the note is there");
    assert!(reopened.questions[0].formatted, "the choice is kept on disk");
    assert_eq!(reopened.items().len(), n.items().len(), "the ink travels with it");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn clean_copy_writes_a_typeset_pdf_and_refuses_unread_work() {
    let dir = folder("clean-copy-app");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(smartnotes::app::App::load(1200.0, 750.0, 2.0, &dir), |a| {
        a.notes.push(live_note());
        a.open(a.notes.len() - 1);
    });
    d.app.tap(Hit::CleanCopy(0));
    d.wait(0.5);
    let exported = |dir: &Path| -> Vec<PathBuf> {
        let mut v: Vec<PathBuf> = std::fs::read_dir(dir)
            .unwrap()
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|x| x == "pdf"))
            .collect();
        v.sort();
        v
    };
    assert!(exported(&dir).is_empty(), "unread work exports nothing");

    read_four_lines(&mut d);
    d.app.tap(Hit::CleanCopy(0));
    // The copy is made on a side thread; frames pick it up when ready. The
    // worker needs real time to run, which frames alone do not give it, so
    // wait on the clock too or a loaded machine fails this.
    let deadline = std::time::Instant::now() + Duration::from_secs(10);
    while exported(&dir).is_empty() && std::time::Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(5));
        d.wait(0.05);
    }
    let pdfs = exported(&dir);
    assert_eq!(pdfs.len(), 1, "one clean copy is written");
    let bytes = std::fs::read(&pdfs[0]).expect("the clean copy is written");
    assert!(bytes.starts_with(b"%PDF"), "it is a PDF");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_typeset_page_idles_without_waking() {
    let mut d = live_desk();
    read_four_lines(&mut d);
    d.app.tap(Hit::Format(0));
    for _ in 0..40 {
        if d.app.wake().is_none() {
            break;
        }
        d.wait(0.25);
    }
    assert_eq!(d.app.wake(), None, "a settled typeset page draws nothing at t={}", d.t);
    d.wait(1.0);
    assert_eq!(d.app.wake(), None, "and stays idle");
}

/// An undo entry for a question a later whole-note swap has shrunk away
/// must not panic: the toggle is simply skipped.
#[test]
fn undo_of_a_missing_question_is_a_noop() {
    use smartnotes::model::Undo;
    use smartnotes::theme::INK;
    let mut n = smartnotes::model::Note::blank(7, "undo test", INK);
    n.done.push(Undo::Formatted(3));
    n.done.push(Undo::Completed(3));
    assert!(n.undo(), "the formatted undo is consumed");
    assert!(n.undo(), "the completed undo is consumed");
    assert!(n.redo(), "redo of a missing question is consumed too");
    assert!(n.redo());
}

/// Undo can take the item a text box is editing away; the box must not keep
/// a dangling index and panic on the next key or when it closes.
#[test]
fn undo_while_typing_leaves_no_dangling_text_box() {
    let mut d = Desk::new();
    d.app.tap(Hit::AddPage);
    d.app.tap(Hit::Tool(Tool::Words));
    d.tap(300.0, 300.0);
    assert!(d.app.is_typing(), "the tap opened a text box");
    d.app.undo();
    d.write("x");
    d.app.key('\u{1b}');
    d.wait(1.0);
}

/// Undo closes a box whose item it took away, and leaves no equation flag
/// behind for the next box.
#[test]
fn undo_while_typing_closes_the_box_it_emptied() {
    let mut d = Desk::new();
    d.app.tap(Hit::Tool(Tool::Words));
    d.tap(300.0, 300.0);
    d.write("abc");
    d.app.key('\u{1b}');
    d.tap(300.0, 300.0);
    assert!(d.app.is_typing(), "the box is open again");
    d.app.undo();
    assert!(!d.app.is_typing(), "the box closed with its item");
    d.write("x");

    let mut d = Desk::new();
    d.app.tap(Hit::AddPage);
    d.app.tap(Hit::Equation);
    assert!(d.app.is_typing(), "Graph opens an equation box");
    d.app.undo();
    assert!(!d.app.is_typing());
    d.app.tap(Hit::Tool(Tool::Words));
    d.tap(300.0, 500.0);
    d.write("plain");
    d.app.key('\n');
    assert!(d.app.is_typing(), "a plain box keeps its newline instead of graphing");
}

// ---- online explanations of a proven-wrong step ----

use smartnotes::explainer::{
    ExplainerReply, ExplainerRequest, ExplainerSettings, ExplainerSink, Transport,
};
use std::io::{Read as IoRead, Write as IoWrite};
use std::net::{TcpListener, TcpStream};
use std::sync::{Arc, Mutex};
use std::time::Duration;

struct MockAnswer {
    status: u16,
    retry_after: Option<&'static str>,
    body: Vec<u8>,
    delay_ms: u64,
}

/// One local HTTP server answering from a script and recording each request.
/// Loopback plaintext only, standing in for the provider.
fn mock_explainer(answers: Vec<MockAnswer>) -> (u16, Arc<Mutex<Vec<String>>>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let seen = Arc::new(Mutex::new(Vec::new()));
    let record = seen.clone();
    std::thread::spawn(move || {
        for answer in &answers {
            let Ok((mut stream, _)) = listener.accept() else { return };
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            let mut buf = Vec::new();
            let mut chunk = [0u8; 4096];
            while !buf.windows(4).any(|w| w == b"\r\n\r\n") {
                match stream.read(&mut chunk) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => buf.extend_from_slice(&chunk[..n]),
                }
            }
            let head_end = buf.windows(4).position(|w| w == b"\r\n\r\n").unwrap_or(buf.len());
            let head = String::from_utf8_lossy(&buf[..head_end]).into_owned();
            let len: usize = head
                .lines()
                .filter_map(|l| {
                    l.to_ascii_lowercase()
                        .strip_prefix("content-length:")
                        .and_then(|v| v.trim().parse().ok())
                })
                .next()
                .unwrap_or(0);
            while buf.len() < head_end + 4 + len {
                match stream.read(&mut chunk) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => buf.extend_from_slice(&chunk[..n]),
                }
            }
            record.lock().unwrap().push(format!(
                "{head}\n---\n{}",
                String::from_utf8_lossy(&buf[head_end + 4..])
            ));
            if answer.delay_ms > 0 {
                std::thread::sleep(Duration::from_millis(answer.delay_ms));
            }
            let retry = answer.retry_after.map(|v| format!("Retry-After: {v}\r\n")).unwrap_or_default();
            let _ = write!(
                stream,
                "HTTP/1.1 {} X\r\nContent-Type: application/json\r\nContent-Length: {}\r\n{retry}Connection: close\r\n\r\n",
                answer.status,
                answer.body.len()
            );
            let _ = stream.write_all(&answer.body);
            let _ = stream.flush();
        }
    });
    (port, seen)
}

enum PostError {
    Timeout,
    Offline,
}

/// One plain-HTTP POST to the loopback mock, with a socket timeout. This is
/// the test stand-in for a shell's HTTPS worker: same request, real socket.
fn post_once(request: &ExplainerRequest, key: Option<&str>, timeout: Duration) -> Result<ExplainerReply, PostError> {
    let rest = request.url.strip_prefix("http://").ok_or(PostError::Offline)?;
    let (authority, path) = match rest.find('/') {
        Some(i) => (&rest[..i], &rest[i..]),
        None => (rest, "/"),
    };
    let addr: std::net::SocketAddr = authority.parse().map_err(|_| PostError::Offline)?;
    let mut stream = TcpStream::connect_timeout(&addr, timeout).map_err(|_| PostError::Offline)?;
    let _ = stream.set_read_timeout(Some(timeout));
    let _ = stream.set_write_timeout(Some(timeout));
    let auth = key.map(|k| format!("Authorization: Bearer {k}\r\n")).unwrap_or_default();
    let head = format!(
        "POST {path} HTTP/1.1\r\nHost: {authority}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n{auth}Connection: close\r\n\r\n",
        request.body.len()
    );
    stream.write_all(head.as_bytes()).map_err(|_| PostError::Offline)?;
    stream.write_all(request.body.as_bytes()).map_err(|_| PostError::Offline)?;
    let mut raw = Vec::new();
    let mut chunk = [0u8; 8192];
    loop {
        match stream.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => raw.extend_from_slice(&chunk[..n]),
            Err(e) if matches!(e.kind(), std::io::ErrorKind::TimedOut | std::io::ErrorKind::WouldBlock) => {
                return Err(PostError::Timeout);
            }
            Err(_) => return Err(PostError::Offline),
        }
    }
    let head_end = raw.windows(4).position(|w| w == b"\r\n\r\n").unwrap_or(raw.len());
    let head = String::from_utf8_lossy(&raw[..head_end]).into_owned();
    let status: u16 = head
        .split_whitespace()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(0);
    let retry_after = head.lines().find_map(|l| {
        let lower = l.to_ascii_lowercase();
        lower
            .strip_prefix("retry-after:")
            .and_then(|v| v.trim().parse::<u64>().ok())
            .map(|s| s.min(2))
    });
    let body_start = (head_end + 4).min(raw.len());
    Ok(ExplainerReply {
        status,
        retry_after,
        body: raw[body_start..].to_vec(),
        transport: Transport::None,
    })
}

/// A sink that really calls the mock (with one retry, like the shells) and
/// keeps each reply for the test to hand back through finish_explainer.
struct HttpSink {
    key: Option<String>,
    timeout: Duration,
    replies: Mutex<Vec<(u64, ExplainerReply)>>,
    bodies: Mutex<Vec<String>>,
}

impl HttpSink {
    fn new(key: Option<&str>, timeout: Duration) -> Self {
        HttpSink {
            key: key.map(str::to_string),
            timeout,
            replies: Mutex::new(Vec::new()),
            bodies: Mutex::new(Vec::new()),
        }
    }

    fn take(&self) -> (u64, ExplainerReply) {
        self.replies.lock().unwrap().remove(0)
    }
}

impl ExplainerSink for HttpSink {
    fn send(&self, request: ExplainerRequest) -> bool {
        self.bodies.lock().unwrap().push(request.body.clone());
        let mut attempt = 0;
        let reply = loop {
            attempt += 1;
            match post_once(&request, self.key.as_deref(), self.timeout) {
                Ok(reply) => {
                    let retryable = matches!(reply.status, 408 | 429 | 500..=599);
                    if attempt < 2 && retryable {
                        let delay = reply
                            .retry_after
                            .map(Duration::from_secs)
                            .unwrap_or(Duration::from_millis(50));
                        std::thread::sleep(delay);
                        continue;
                    }
                    break reply;
                }
                Err(PostError::Timeout) => break ExplainerReply::failed(Transport::Timeout),
                Err(PostError::Offline) => {
                    if attempt < 2 {
                        std::thread::sleep(Duration::from_millis(50));
                        continue;
                    }
                    break ExplainerReply::failed(Transport::Offline);
                }
            }
        };
        self.replies.lock().unwrap().push((request.id, reply));
        true
    }
}

/// A live wrong step (2x+6=14, 2x=8, x=5) with the tip open and explainer
/// settings pointed at the mock.
fn explainer_desk(port: u16, key_saved: bool) -> Desk {

    explainer_desk_reads(
        port,
        key_saved,
        &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")],
    )
}

/// The same desk, but the reader's transcripts are the caller's: proven,
/// grey and replaced steps are made by choosing different reads.
fn explainer_desk_reads(port: u16, key_saved: bool, reads: &[smartnotes::reader::Read]) -> Desk {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, reads);
    assert!(d.app.read_due(&mut reader));
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: format!("http://127.0.0.1:{port}"),
        model: "demo-model".into(),
        key_saved,
        key_from_environment: false,
    });
    if d.app.shown_live_tip().is_none() {
        tap_live_line(&mut d, 0, 2);
    }
    assert!(d.app.shown_live_tip().is_some());
    d
}

/// Tap Explain, require the consent card, tap Send, pump to the mock sink
/// and hand the reply back. Returns whether the reply was used.
fn ask_online(d: &mut Desk, sink: &HttpSink) -> bool {
    d.app.tap(Hit::ExplainOnline);
    assert!(d.app.explain_consent().is_some(), "consent must show first");
    d.app.tap(Hit::ExplainSend);
    assert!(d.app.explain_waiting(), "the call waits after consent");
    d.app.pump_explainer(sink);
    let (id, reply) = sink.take();
    d.app.finish_explainer(id, reply)
}

fn ok_answer(text: &str) -> MockAnswer {
    MockAnswer {
        status: 200,
        retry_after: None,
        body: format!(r#"{{"choices":[{{"message":{{"content":{text:?}}}}}]}}"#).into_bytes(),
        delay_ms: 0,
    }
}

#[test]
fn an_online_explanation_needs_consent_and_never_moves_the_verdict() {
    let (port, seen) = mock_explainer(vec![ok_answer("You divided wrongly: 2x=8 gives x=4, not 5.")]);
    let mut d = explainer_desk(port, true);
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    let note_name = d.app.note().unwrap().name.clone();
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    assert_eq!(d.app.question_check(0), CheckState::Wrong);
    assert!(d.app.shown_live_tip().unwrap().contains("x = 5"));

    // Consent shows the destination and the exact payload; nothing is sent.
    d.app.tap(Hit::ExplainOnline);
    let (host, preview) = d.app.explain_consent().expect("consent card");
    assert_eq!(host, format!("http://127.0.0.1:{port}/v1/chat/completions"), "card names the full destination");
    assert!(preview.contains("Previous: 2x=8"), "{preview}");
    assert!(preview.contains("Step: x=5"), "{preview}");
    assert!(preview.contains("Issue:"), "{preview}");
    assert!(preview.contains("Topic: equation"), "{preview}");
    d.app.pump_explainer(&sink);
    assert!(seen.lock().unwrap().is_empty(), "nothing sent before consent");
    assert!(sink.bodies.lock().unwrap().is_empty());

    // Cancelling also sends nothing.
    d.app.tap(Hit::ExplainCancel);
    assert!(d.app.explain_consent().is_none());
    assert!(seen.lock().unwrap().is_empty());

    assert!(ask_online(&mut d, &sink));
    assert_eq!(
        d.app.shown_explanation(),
        Some("You divided wrongly: 2x=8 gives x=4, not 5.")
    );
    // The verdict, the exact witness and the unsolved state are untouched.
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    assert_eq!(d.app.question_check(0), CheckState::Wrong);
    assert!(!d.app.note().unwrap().completed(0));
    assert!(d.app.shown_live_tip().unwrap().contains("x = 5"));

    // What reached the mock: the key as bearer, only the checked step.
    let sent = seen.lock().unwrap();
    assert_eq!(sent.len(), 1);
    assert!(sent[0].to_ascii_lowercase().contains("authorization: bearer test-key-123"), "{}", sent[0]);
    let body = sink.bodies.lock().unwrap()[0].clone();
    let payload: serde_json::Value = serde_json::from_str(&body).unwrap();
    assert_eq!(payload["model"], "demo-model");
    let user = payload["messages"][1]["content"].as_str().unwrap();
    assert!(user.contains("2x=8") && user.contains("x=5") && user.contains("x = 5"), "{user}");
    assert!(!body.contains(&note_name), "note name must never be sent");
    assert!(body.len() < 8192, "request stays bounded");
    drop(sent);

    // Asking again about the same step uses the cache: no second call.
    d.app.tap(Hit::ExplainOnline);
    assert_eq!(d.app.shown_explanation(), Some("You divided wrongly: 2x=8 gives x=4, not 5."));
    d.app.pump_explainer(&sink);
    assert_eq!(seen.lock().unwrap().len(), 1);

    // And the app goes idle afterwards.
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn an_online_explanation_without_a_saved_key_sends_nothing() {
    let (port, seen) = mock_explainer(vec![ok_answer("unused")]);
    let mut d = explainer_desk(port, false);
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    d.app.tap(Hit::ExplainOnline);
    assert!(d.app.explain_consent().is_some());
    d.app.tap(Hit::ExplainSend);
    d.app.pump_explainer(&sink);
    assert!(seen.lock().unwrap().is_empty(), "no call without a key");
    assert!(sink.bodies.lock().unwrap().is_empty());
    assert_eq!(d.app.shown_explanation(), None);
    assert!(
        d.app.shown_explanation_error().unwrap().contains("No API key"),
        "{:?}",
        d.app.shown_explanation_error()
    );
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn nothing_is_sent_while_an_explainer_save_is_pending() {
    let (port, seen) = mock_explainer(vec![ok_answer("Check the division.")]);
    let mut d = explainer_desk(port, true);
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    d.app.tap(Hit::ExplainOnline);
    assert!(d.app.explain_consent().is_some());

    // A save the shell has not answered yet: the shell's key may still
    // belong to the old address, so Send refuses.
    let _ = std::mem::take(&mut d.app.asks);
    d.app.tap(Hit::ExplainerSaveSettings);
    d.app.tap(Hit::ExplainSend);
    d.app.pump_explainer(&sink);
    assert!(!d.app.explain_waiting());
    assert!(seen.lock().unwrap().is_empty(), "no call while the save is pending");
    assert!(sink.bodies.lock().unwrap().is_empty());
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));

    // Once the shell confirms, the same request goes through.
    d.app.explainer_saved(true);
    assert!(ask_online(&mut d, &sink));
    assert_eq!(d.app.shown_explanation(), Some("Check the division."));
    assert_eq!(seen.lock().unwrap().len(), 1);
    // The saved notice fades, then nothing is left to draw.
    d.wait(8.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn explainer_failures_are_short_and_leave_local_feedback_alone() {
    let cases: Vec<(MockAnswer, &str, Duration)> = vec![
        (
            MockAnswer { status: 401, retry_after: None, body: b"{}".to_vec(), delay_ms: 0 },
            "refused the API key",
            Duration::from_secs(5),
        ),
        (
            MockAnswer { status: 200, retry_after: None, body: b"not json".to_vec(), delay_ms: 0 },
            "could not be read",
            Duration::from_secs(5),
        ),
        (
            MockAnswer { status: 200, retry_after: None, body: vec![b'x'; 300_000], delay_ms: 0 },
            "too large",
            Duration::from_secs(5),
        ),
        (
            MockAnswer { status: 200, retry_after: None, body: ok_answer("late").body, delay_ms: 1500 },
            "timed out",
            Duration::from_millis(250),
        ),
    ];
    for (answer, message, timeout) in cases {
        let (port, _seen) = mock_explainer(vec![answer]);
        let mut d = explainer_desk(port, true);
        let sink = HttpSink::new(Some("test-key-123"), timeout);
        assert!(ask_online(&mut d, &sink), "a failure reply is still consumed");
        assert_eq!(d.app.shown_explanation(), None);
        let shown = d.app.shown_explanation_error().expect("short failure");
        assert!(shown.contains(message), "{shown}");
        assert!(d.app.shown_live_tip().unwrap().contains("x = 5"), "local hint untouched");
        assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
        assert_eq!(d.app.question_check(0), CheckState::Wrong);
        d.wait(2.0);
        assert_eq!(d.app.wake(), None, "idle after {message}");
    }
}

#[test]
fn a_rate_limited_explainer_is_retried_once_then_told_plainly() {
    // 429 with Retry-After, then success.
    let (port, seen) = mock_explainer(vec![
        MockAnswer { status: 429, retry_after: Some("0"), body: b"slow down".to_vec(), delay_ms: 0 },
        ok_answer("Because 2x=8 gives x=4."),
    ]);
    let mut d = explainer_desk(port, true);
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    assert!(ask_online(&mut d, &sink));
    assert_eq!(d.app.shown_explanation(), Some("Because 2x=8 gives x=4."));
    assert_eq!(seen.lock().unwrap().len(), 2, "one retry inside the budget");

    // Still limited on the retry: a short message, verdict untouched.
    let (port, seen) = mock_explainer(vec![
        MockAnswer { status: 429, retry_after: Some("0"), body: b"slow down".to_vec(), delay_ms: 0 },
        MockAnswer { status: 429, retry_after: Some("9"), body: b"slow down".to_vec(), delay_ms: 0 },
    ]);
    let mut d = explainer_desk(port, true);
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    assert!(ask_online(&mut d, &sink));
    assert_eq!(seen.lock().unwrap().len(), 2);
    assert!(d.app.shown_explanation_error().unwrap().contains("rate limiting"));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
}

#[test]
fn a_late_explainer_reply_is_dropped_after_settings_or_ink_change() {
    // Settings changed while the call was out.
    let (port, _seen) = mock_explainer(vec![ok_answer("stale words")]);
    let mut d = explainer_desk(port, true);
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    d.app.tap(Hit::ExplainOnline);
    d.app.tap(Hit::ExplainSend);
    d.app.pump_explainer(&sink);
    let (id, reply) = sink.take();
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: "https://other.example.com".into(),
        model: "demo-model".into(),
        key_saved: true,
        key_from_environment: false,
    });
    assert!(!d.app.finish_explainer(id, reply), "reply for the old provider is stale");
    assert_eq!(d.app.shown_explanation(), None);
    assert!(!d.app.explain_waiting());

    // Ink changed: the tip is gone, so the reply has nowhere true to land.
    let (port, _seen) = mock_explainer(vec![ok_answer("stale words")]);
    let mut d = explainer_desk(port, true);
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    d.app.tap(Hit::ExplainOnline);
    d.app.tap(Hit::ExplainSend);
    d.app.pump_explainer(&sink);
    let (id, reply) = sink.take();
    d.app.tap(Hit::Undo);
    assert!(d.app.shown_live_tip().is_none(), "ink change closes the tip");
    assert!(!d.app.finish_explainer(id, reply), "reply for changed ink is stale");
    assert_eq!(d.app.shown_explanation(), None);
}

#[test]
fn a_free_preset_fills_the_explainer_draft_and_saves_only_on_save() {
    use smartnotes::app::Ask;
    use smartnotes::explainer::FREE_PRESETS;
    use smartnotes::settings::Topic;
    let dirpath = folder("explainer-preset");
    let app = App::load(1200.0, 750.0, 2.0, &dirpath);
    let mut d = Desk::of(app, |_| {});
    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.3);
    let _ = std::mem::take(&mut d.app.asks);

    // Kilo is the first preset. Picking it fills the draft but saves nothing.
    assert_eq!(FREE_PRESETS[0].name, "Kilo");
    d.app.tap(Hit::ExplainerPreset(0));
    assert!(
        !d.app.asks.iter().any(|a| matches!(a, Ask::ExplainerSave(_))),
        "picking a preset is only a draft"
    );
    assert_eq!(d.app.explainer_settings().base_url, "", "nothing applied before Save");

    // Typing a free key and saving sends the preset's address and model.
    d.app.tap(Hit::ExplainerKey);
    d.write("free-key-1");
    d.app.key('\n');
    d.app.tap(Hit::ExplainerSaveSettings);
    let save = std::mem::take(&mut d.app.asks)
        .into_iter()
        .find_map(|a| match a {
            Ask::ExplainerSave(s) => Some(s),
            _ => None,
        })
        .expect("Save goes to the shell");
    assert_eq!(save.base_url, FREE_PRESETS[0].base_url);
    assert_eq!(save.model, FREE_PRESETS[0].model);
    assert_eq!(save.key.as_deref(), Some("free-key-1"));
    d.app.explainer_saved(true);

    // A different provider is a new origin, so its save drops the old key
    // instead of sending it to the new host.
    d.app.tap(Hit::ExplainerPreset(1));
    d.app.tap(Hit::ExplainerSaveSettings);
    let save = std::mem::take(&mut d.app.asks)
        .into_iter()
        .find_map(|a| match a {
            Ask::ExplainerSave(s) => Some(s),
            _ => None,
        })
        .expect("Save goes to the shell");
    assert_eq!(save.base_url, FREE_PRESETS[1].base_url);
    assert!(save.remove_key, "the Kilo key never follows to another provider");
    assert_eq!(save.key, None);
    d.app.explainer_saved(true);

    // Every additional preset (including non-/v1 gateways and local FreeLLM)
    // fills cleanly and drops any saved key from a previous provider.
    assert!(FREE_PRESETS.len() >= 10, "expected broad free-provider coverage");
    for (k, preset) in FREE_PRESETS.iter().enumerate() {
        d.app.tap(Hit::ExplainerPreset(k as u8));
        d.app.tap(Hit::ExplainerSaveSettings);
        let save = std::mem::take(&mut d.app.asks)
            .into_iter()
            .find_map(|a| match a {
                Ask::ExplainerSave(s) => Some(s),
                _ => None,
            })
            .expect("Save goes to the shell");
        assert_eq!(save.base_url, preset.base_url, "{}", preset.name);
        assert_eq!(save.model, preset.model, "{}", preset.name);
        d.app.explainer_saved(true);
    }

    // FreeLLM matches MathNotes' local gateway port and default model.
    let freellm = FREE_PRESETS
        .iter()
        .find(|p| p.name == "FreeLLM")
        .expect("FreeLLM preset");
    assert_eq!(freellm.base_url, "http://127.0.0.1:31415/v1");
    assert_eq!(freellm.model, "gpt-oss-120b");
}

#[test]
fn keyless_kilo_sends_without_key_and_catalog_loading_picks_models() {
    use smartnotes::explainer::{
        ExplainerError, ExplainerReply, ExplainerRequest, ExplainerSettings, ExplainerSink,
        HttpMethod, Transport, FREE_PRESETS, MAX_CATALOG_BYTES, MAX_COMPLETION_TOKENS,
    };
    use smartnotes::settings::Topic;

    struct CaptureSink {
        requests: std::sync::Mutex<Vec<ExplainerRequest>>,
    }
    impl ExplainerSink for CaptureSink {
        fn send(&self, request: ExplainerRequest) -> bool {
            self.requests.lock().unwrap().push(request);
            true
        }
    }

    // 1. Keyless Kilo sends completions with key_optional=true and max_tokens=1024.
    let mut d = explainer_desk(1, false);
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: "https://api.kilo.ai/api/gateway".into(),
        model: "kilo-auto/free".into(),
        key_saved: false,
        key_from_environment: false,
    });
    assert!(d.app.explainer_settings().can_send());
    let sink = CaptureSink { requests: std::sync::Mutex::new(Vec::new()) };
    d.app.tap(Hit::ExplainOnline);
    assert!(d.app.explain_consent().is_some(), "keyless Kilo opens consent");
    d.app.tap(Hit::ExplainSend);
    d.app.pump_explainer(&sink);
    let req = sink.requests.lock().unwrap().pop().expect("queued completion");
    assert_eq!(req.method, HttpMethod::Post);
    assert!(req.key_optional, "Kilo completion must allow keyless");
    assert_eq!(req.url, "https://api.kilo.ai/api/gateway/chat/completions");
    assert!(
        req.body.contains(&format!("\"max_tokens\":{MAX_COMPLETION_TOKENS}")),
        "body should raise token budget for reasoning models: {}",
        req.body
    );
    let used = d.app.finish_explainer(
        req.id,
        ExplainerReply {
            status: 200,
            retry_after: None,
            body: br#"{"choices":[{"message":{"content":"Because 2x=8 implies x=4."}}]}"#.to_vec(),
            transport: Transport::None,
        },
    );
    assert!(used);
    assert_eq!(d.app.shown_explanation(), Some("Because 2x=8 implies x=4."));

    // 2. OpenRouter without a key refuses completions, yet loads its public catalog keyless.
    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.3);
    let openrouter_idx = FREE_PRESETS
        .iter()
        .position(|p| p.name == "OpenRouter")
        .expect("OpenRouter preset");
    d.app.tap(Hit::ExplainerPreset(openrouter_idx as u8));
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: "https://openrouter.ai/api/v1".into(),
        model: "openrouter/free".into(),
        key_saved: false,
        key_from_environment: false,
    });
    assert!(!d.app.explainer_settings().can_send());
    d.app.tap(Hit::ExplainerLoadModels);
    d.app.pump_explainer(&sink);
    let cat_req = sink.requests.lock().unwrap().pop().expect("queued catalog GET");
    assert_eq!(cat_req.method, HttpMethod::Get);
    assert!(cat_req.key_optional, "catalog GET must be keyless-capable");
    assert_eq!(cat_req.max_bytes, MAX_CATALOG_BYTES);
    assert_eq!(cat_req.url, "https://openrouter.ai/api/v1/models");

    let cat_body = br#"{"data":[{"id":"paid/model"},{"id":"acme/reasoner:free"},{"id":"openrouter/free"}]}"#;
    assert!(d.app.finish_explainer(
        cat_req.id,
        ExplainerReply {
            status: 200,
            retry_after: None,
            body: cat_body.to_vec(),
            transport: Transport::None,
        },
    ));
    // T3-style tabs and filter preserve exact wire slugs and stay idle.
    d.app.tap(Hit::ExplainerModelTab(1)); // All tab
    d.app.tap(Hit::ExplainerModelFilter);
    d.write("reasoner");
    d.app.key('\n');
    d.app.tap(Hit::ExplainerModelClearFilter);
    d.app.tap(Hit::ExplainerModelTab(0)); // Auto & Free tab
    // Free/router models come first; tapping chip 0 selects it into the draft.
    d.app.tap(Hit::ExplainerPickModel(0));
    d.app.tap(Hit::ExplainerSaveSettings);
    let save = std::mem::take(&mut d.app.asks)
        .into_iter()
        .find_map(|a| match a {
            smartnotes::app::Ask::ExplainerSave(s) => Some(s),
            _ => None,
        })
        .expect("save emitted");
    assert_eq!(save.model, "openrouter/free");
    d.app.explainer_saved(true);

    // 3. A 404 catalog reply surfaces NoCatalog gracefully and stays idle.
    d.app.tap(Hit::ExplainerLoadModels);
    d.app.pump_explainer(&sink);
    let missing_req = sink.requests.lock().unwrap().pop().expect("queued 404 GET");
    assert!(d.app.finish_explainer(
        missing_req.id,
        ExplainerReply {
            status: 404,
            retry_after: None,
            body: Vec::new(),
            transport: Transport::None,
        },
    ));
    assert_eq!(
        smartnotes::explainer::parse_models_reply(&ExplainerReply {
            status: 404,
            retry_after: None,
            body: Vec::new(),
            transport: Transport::None,
        }),
        Err(ExplainerError::NoCatalog)
    );
    d.wait(6.0);
    assert_eq!(d.app.wake(), None, "app goes idle after catalog failure");
}

#[test]
fn explainer_settings_save_through_the_shell_and_stay_out_of_notes() {
    use smartnotes::app::Ask;
    use smartnotes::settings::Topic;
    let dirpath = folder("explainer-settings");
    let app = App::load(1200.0, 750.0, 2.0, &dirpath);
    let mut d = Desk::of(app, |_| {});
    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.3);

    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    let typed = |d: &mut Desk, hit: Hit, text: &str| {
        d.app.tap(hit);
        d.write(text);
        d.app.key('\n');
    };
    typed(&mut d, Hit::ExplainerEndpoint, "https://api.example.com");
    typed(&mut d, Hit::ExplainerModel, "demo-model");
    typed(&mut d, Hit::ExplainerKey, "test-key-123");
    let _ = std::mem::take(&mut d.app.asks);
    d.app.tap(Hit::ExplainerSaveSettings);

    let asks = std::mem::take(&mut d.app.asks);
    let save = asks.iter().find_map(|a| match a {
        Ask::ExplainerSave(s) => Some(s.clone()),
        _ => None,
    });
    let save = save.expect("settings go to the shell");
    assert_eq!(save.base_url, "https://api.example.com");
    assert_eq!(save.model, "demo-model");
    assert_eq!(save.key.as_deref(), Some("test-key-123"));
    assert!(!save.remove_key);
    assert!(!format!("{save:?}").contains("test-key-123"), "debug hides the key");
    // Saving never calls the model.
    d.app.pump_explainer(&sink);
    assert!(sink.bodies.lock().unwrap().is_empty());

    d.app.explainer_saved(true);
    assert!(d.app.explainer_settings().key_saved);
    // Neither the key nor the provider address lands in the notes shelf.
    d.app.save();
    let shelf = std::fs::read_to_string(dirpath.join("library.json")).unwrap();
    assert!(!shelf.contains("test-key-123"), "key stays out of notes");
    assert!(!shelf.contains("api.example.com"), "provider stays out of notes");

    // A new origin removes the old key instead of sending it onwards.
    d.app.tap(Hit::ExplainerEndpoint);
    for _ in 0..30 {
        d.app.key('\u{8}');
    }
    d.write("https://other.example.com");
    d.app.key('\n');
    let _ = std::mem::take(&mut d.app.asks);
    d.app.tap(Hit::ExplainerSaveSettings);
    let asks = std::mem::take(&mut d.app.asks);
    let save = asks.iter().find_map(|a| match a {
        Ask::ExplainerSave(s) => Some(s.clone()),
        _ => None,
    });
    let save = save.expect("origin change still saves settings");
    assert!(save.remove_key, "origin change drops the old key");
    assert_eq!(save.key, None);
    d.app.explainer_saved(true);
    assert!(!d.app.explainer_settings().key_saved);
    assert_eq!(d.app.explainer_settings().base_url, "https://other.example.com");

    // Plain HTTP away from loopback is refused on the page, nothing saved.
    d.app.tap(Hit::ExplainerEndpoint);
    for _ in 0..30 {
        d.app.key('\u{8}');
    }
    d.write("http://api.example.com");
    d.app.key('\n');
    let _ = std::mem::take(&mut d.app.asks);
    d.app.tap(Hit::ExplainerSaveSettings);
    assert!(!d.app.explainer_settings_error().is_empty());
    assert!(d.app.explainer_settings_error().contains("https"));
    let asks = std::mem::take(&mut d.app.asks);
    assert!(
        !asks.iter().any(|a| matches!(a, Ask::ExplainerSave(_))),
        "an invalid address saves nothing"
    );
    assert_eq!(d.app.explainer_settings().base_url, "https://other.example.com");

    // The explicit remove turns the saved key off.
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: "https://other.example.com".into(),
        model: "demo-model".into(),
        key_saved: true,
        key_from_environment: false,
    });
    d.app.tap(Hit::ExplainerRemoveKey);
    d.app.explainer_saved(true);
    assert!(!d.app.explainer_settings().key_saved);

    let _ = std::fs::remove_dir_all(&dirpath);
}

#[test]
fn an_unparseable_old_address_still_removes_the_saved_key_on_change() {
    use smartnotes::app::Ask;
    use smartnotes::settings::Topic;
    let dirpath = folder("explainer-unparseable-origin");
    let app = App::load(1200.0, 750.0, 2.0, &dirpath);
    let mut d = Desk::of(app, |_| {});
    // Whatever was saved before no longer parses; the key must still come
    // out when the address changes, never kept for an unknown destination.
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: "garbage-address".into(),
        model: "demo-model".into(),
        key_saved: true,
        key_from_environment: false,
    });
    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.3);
    d.app.tap(Hit::ExplainerEndpoint);
    for _ in 0..40 {
        d.app.key('\u{8}');
    }
    d.write("https://api.example.com");
    d.app.key('\n');
    let _ = std::mem::take(&mut d.app.asks);
    d.app.tap(Hit::ExplainerSaveSettings);
    let asks = std::mem::take(&mut d.app.asks);
    let save = asks.iter().find_map(|a| match a {
        Ask::ExplainerSave(s) => Some(s.clone()),
        _ => None,
    });
    let save = save.expect("settings go to the shell");
    assert!(save.remove_key, "unparseable old origin still drops the saved key");
    assert_eq!(save.key, None);
    let _ = std::fs::remove_dir_all(&dirpath);
}

#[test]
fn an_environment_key_sends_and_a_save_never_removes_it() {
    use smartnotes::app::Ask;
    use smartnotes::reader::Fixture;
    use smartnotes::settings::Topic;
    let (port, _seen) = mock_explainer(vec![ok_answer("Because 2x=8 gives x=4.")]);
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(
        &n,
        0,
        &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")],
    );
    assert!(d.app.read_due(&mut reader));
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: format!("http://127.0.0.1:{port}"),
        model: "demo-model".into(),
        key_saved: false,
        key_from_environment: true,
    });
    assert!(d.app.shown_live_tip().is_some());
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    assert!(ask_online(&mut d, &sink), "an environment key may send");
    assert_eq!(d.app.shown_explanation(), Some("Because 2x=8 gives x=4."));

    // Changing the address asks the shell to remove nothing: there is no
    // saved key, and the environment key is never persisted or removed.
    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.3);
    d.app.tap(Hit::ExplainerEndpoint);
    for _ in 0..40 {
        d.app.key('\u{8}');
    }
    d.write("https://other.example.com");
    d.app.key('\n');
    let _ = std::mem::take(&mut d.app.asks);
    d.app.tap(Hit::ExplainerSaveSettings);
    let asks = std::mem::take(&mut d.app.asks);
    let save = asks.iter().find_map(|a| match a {
        Ask::ExplainerSave(s) => Some(s.clone()),
        _ => None,
    });
    let save = save.expect("settings go to the shell");
    assert!(!save.remove_key, "an environment key is never removed by a save");
    assert_eq!(save.key, None);
    assert!(d.app.explainer_settings().key_from_environment);
    assert!(d.app.explainer_settings().has_key());
}

/// A sink that accepts the request and never brings a reply back, like a
/// shell thread that died mid-call.
struct NeverSink {
    ids: Mutex<Vec<u64>>,
}

impl ExplainerSink for NeverSink {
    fn send(&self, request: ExplainerRequest) -> bool {
        self.ids.lock().unwrap().push(request.id);
        true
    }
}

#[test]
fn a_cached_explanation_is_gone_when_the_key_is_removed() {
    let (port, _seen) = mock_explainer(vec![ok_answer("cached words")]);
    let mut d = explainer_desk(port, true);
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    assert!(ask_online(&mut d, &sink));
    assert_eq!(d.app.shown_explanation(), Some("cached words"));
    // Asking again serves the cache with no second call.
    d.app.tap(Hit::ExplainOnline);
    assert_eq!(d.app.shown_explanation(), Some("cached words"));

    // Remove the key and have the shell confirm it.
    d.app.tap(Hit::ExplainerRemoveKey);
    d.app.explainer_saved(true);
    assert!(!d.app.explainer_settings().key_saved);
    assert_eq!(d.app.shown_explanation(), None, "cached words go with the key");

    // Explaining again shows the consent card, never the cached words.
    d.app.tap(Hit::ExplainOnline);
    assert_eq!(d.app.shown_explanation(), None);
    assert!(d.app.explain_consent().is_some(), "consent, not cached words, after removal");

    // Giving the same destination a key again does not resurrect them.
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: format!("http://127.0.0.1:{port}"),
        model: "demo-model".into(),
        key_saved: true,
        key_from_environment: false,
    });
    d.app.tap(Hit::ExplainOnline);
    assert_eq!(d.app.shown_explanation(), None);
    assert!(d.app.explain_consent().is_some(), "a re-added key starts from consent again");
}

#[test]
fn a_reply_in_flight_when_the_key_is_removed_is_dropped_and_not_cached() {
    let (port, _seen) = mock_explainer(vec![ok_answer("late words")]);
    let mut d = explainer_desk(port, true);
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    d.app.tap(Hit::ExplainOnline);
    d.app.tap(Hit::ExplainSend);
    assert!(d.app.explain_waiting());
    d.app.pump_explainer(&sink);
    let (id, reply) = sink.take();

    d.app.tap(Hit::ExplainerRemoveKey);
    d.app.explainer_saved(true);
    assert!(!d.app.finish_explainer(id, reply), "a reply landing after removal is stale");
    assert_eq!(d.app.shown_explanation(), None);

    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: format!("http://127.0.0.1:{port}"),
        model: "demo-model".into(),
        key_saved: true,
        key_from_environment: false,
    });
    d.app.tap(Hit::ExplainOnline);
    assert_eq!(d.app.shown_explanation(), None, "the dropped reply was not cached");
    assert!(d.app.explain_consent().is_some());
}

#[test]
fn a_flight_the_shell_never_answers_expires_grey_and_idle() {
    let (port, _seen) = mock_explainer(vec![]);
    let mut d = explainer_desk(port, true);
    let sink = NeverSink { ids: Mutex::new(Vec::new()) };
    d.app.tap(Hit::ExplainOnline);
    d.app.tap(Hit::ExplainSend);
    d.app.pump_explainer(&sink);
    assert!(d.app.explain_waiting(), "the call waits after consent");
    assert!(d.app.wake().is_some(), "the flight deadline is a wake time");

    // Before the deadline plus slack, still waiting.
    d.wait(5.0);
    assert!(d.app.explain_waiting());

    // Past it, the flight has dropped with the grey timeout state.
    d.wait(8.0);
    assert!(!d.app.explain_waiting());
    assert_eq!(d.app.shown_explanation(), None);
    assert!(
        d.app.shown_explanation_error().unwrap().contains("timed out"),
        "{:?}",
        d.app.shown_explanation_error()
    );
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong), "the verdict never moved");

    // A reply arriving after expiry has nowhere to land.
    let id = sink.ids.lock().unwrap()[0];
    let late = ExplainerReply {
        status: 200,
        retry_after: None,
        body: ok_answer("too late").body,
        transport: Transport::None,
    };
    assert!(!d.app.finish_explainer(id, late));

    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "idle once the expired flight settles");
}

#[test]
fn a_failed_explainer_save_keeps_the_old_settings() {
    use smartnotes::settings::Topic;
    let dirpath = folder("explainer-failed-save");
    let app = App::load(1200.0, 750.0, 2.0, &dirpath);
    let mut d = Desk::of(app, |_| {});
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: "https://api.example.com".into(),
        model: "demo-model".into(),
        key_saved: true,
        key_from_environment: false,
    });
    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.3);
    d.app.tap(Hit::ExplainerEndpoint);
    for _ in 0..40 {
        d.app.key('\u{8}');
    }
    d.write("https://other.example.com");
    d.app.key('\n');
    d.app.tap(Hit::ExplainerKey);
    d.write("new-test-key-456");
    d.app.key('\n');
    let _ = std::mem::take(&mut d.app.asks);
    d.app.tap(Hit::ExplainerSaveSettings);
    assert_eq!(d.app.explainer_settings().base_url, "https://other.example.com", "the save is optimistic until the shell answers");

    // The shell could not persist it: the old settings stand.
    d.app.explainer_saved(false);
    assert_eq!(d.app.explainer_settings().base_url, "https://api.example.com");
    assert_eq!(d.app.explainer_settings().model, "demo-model");
    assert!(d.app.explainer_settings().key_saved, "the old saved key still stands");

    let _ = std::fs::remove_dir_all(&dirpath);
}

#[test]
fn explainer_handoff_sweep_only_takes_exact_handoff_names() {
    let dirpath = folder("explainer-sweep");
    std::fs::create_dir_all(&dirpath).unwrap();
    for name in [
        "explain-1.json",
        "explain-12-result.json",
        "explain-save.json",
        "note-3.bin",
        "library.json",
        "explain-abc.json",
        "explain-.json",
        "explain-1.txt",
        "explain-1-result.txt",
        "my-explain-1.json",
    ] {
        std::fs::write(dirpath.join(name), b"kept or swept").unwrap();
    }
    smartnotes::store::sweep_explainer_handoffs(&dirpath);
    for name in ["explain-1.json", "explain-12-result.json", "explain-save.json"] {
        assert!(!dirpath.join(name).exists(), "{name} is swept");
    }
    for name in ["note-3.bin", "library.json", "explain-abc.json", "explain-.json", "explain-1.txt", "explain-1-result.txt", "my-explain-1.json"] {
        assert!(dirpath.join(name).exists(), "{name} is not a handoff file and stays");
    }
    let _ = std::fs::remove_dir_all(&dirpath);
}

// ---- PERF-1 round-1 review regressions ----

fn ink_near(app: &App, y0: f32, y1: f32) -> bool {
    app.scene.ink.shapes.iter().any(|s| s.a[1] >= y0 && s.a[1] <= y1)
}

fn desk_with_note(n: smartnotes::model::Note) -> Desk {
    let n = std::cell::RefCell::new(Some(n));
    Desk::with(|a| {
        a.notes.push(n.borrow_mut().take().expect("one note"));
        a.open(a.notes.len() - 1);
    })
}

/// The quiet cue is drawn on the focused question only, one neutral dot per
/// proved step left, and none once the answer is written or no plan exists.
#[test]
fn the_focused_question_shows_one_dot_per_step_left() {
    use smartnotes::model::{Note, Question};
    let question = |frame| Question {
        frame,
        alive: true,
        script: None,
        completed: false,
        formatted: false,
        premise: None,
        division: None,
        auto: false,
    };
    let mut n = Note::blank(990, "dots", smartnotes::theme::INK);
    n.questions.push(question(smartnotes::draw::rect(40.0, 120.0, 600.0, 300.0)));
    n.questions.push(question(smartnotes::draw::rect(40.0, 520.0, 600.0, 300.0)));
    n.line_texts.insert(0, vec!["2x + 6 = 14".into()]);
    n.line_texts.insert(1, vec!["2x = 8".into()]);
    n.set_line_states(0, vec![LineState::Premise]);
    n.set_line_states(1, vec![LineState::Premise]);
    let mut d = desk_with_note(n);
    d.wait(1.0);
    // The cue's dots are 5x5 rounds with a 2.5 radius; nothing else is.
    let cue = |app: &App| -> Vec<([u8; 4], [u8; 4])> {
        app.scene
            .mid
            .shapes
            .iter()
            .filter(|s| s.kind == 0 && s.a[2] == 5.0 && s.a[3] == 5.0 && s.b[0] == 2.5)
            .map(|s| (s.fill, s.edge))
            .collect()
    };
    assert!(cue(&d.app).is_empty(), "nothing on an unfocused question");

    d.app.look_at(Some(1));
    d.wait(1.0);
    assert_eq!(cue(&d.app).len(), 1, "one step left on the second question");
    d.app.look_at(Some(0));
    d.wait(1.0);
    let dots = cue(&d.app);
    assert_eq!(dots.len(), 2, "isolate and divide are two steps");
    assert!(
        dots.iter().all(|(fill, edge)| fill == edge
            && *fill != smartnotes::theme::OK
            && *fill != smartnotes::theme::BAD),
        "neutral, never a verdict colour: {dots:?}"
    );
    assert_eq!(d.app.wake(), None, "the cue settles");

    let Screen::Note(open) = d.app.screen else { panic!("a note is open") };
    d.app.notes[open].line_texts.insert(0, vec!["2x + 6 = 14".into(), "x = 4".into()]);
    assert!(d.app.notes[open].set_line_states(0, vec![LineState::Premise, LineState::Proven]));
    d.wait(0.5);
    assert_eq!(cue(&d.app).len(), 0, "the answer is written, so no cue");

    // Focused and proved, but no plan the checker proves: still nothing.
    d.app.notes[open].line_texts.insert(0, vec!["x^2 - 2 = 0".into()]);
    assert!(d.app.notes[open].set_line_states(0, vec![LineState::Premise]));
    d.wait(0.5);
    assert_eq!(cue(&d.app).len(), 0, "no proved plan, no cue");
}

/// A printed question's tab sits at the right margin; the cue must stay on
/// the paper instead of running off its edge.
#[test]
fn the_steps_cue_stays_on_the_paper() {
    use smartnotes::model::{Note, Question, PAGE_W};
    let mut n = Note::blank(991, "printed dots", smartnotes::theme::INK);
    n.pages[0].back = Some(1);
    n.questions.push(Question {
        frame: smartnotes::draw::rect(40.0, 120.0, PAGE_W - 64.0, 400.0),
        alive: true,
        script: None,
        completed: false,
        formatted: false,
        premise: None,
        division: None,
        auto: false,
    });
    n.line_texts.insert(0, vec!["x^2 = 4".into()]);
    n.set_line_states(0, vec![LineState::Premise]);
    let mut d = desk_with_note(n);
    d.app.look_at(Some(0));
    d.wait(1.0);
    let dots: Vec<_> = d
        .app
        .scene
        .mid
        .shapes
        .iter()
        .filter(|s| s.kind == 0 && s.a[2] == 5.0 && s.a[3] == 5.0 && s.b[0] == 2.5)
        .collect();
    assert_eq!(dots.len(), 3, "standard form, factors, roots");
    for dot in dots {
        assert!(dot.a[0] + dot.a[2] <= PAGE_W, "a dot ran off the paper: {:?}", dot.a);
    }
}

#[test]
fn typed_proportions_and_percent_claims_get_verdicts() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write(
        "2:3 = x:6\nx = 4\nNext\n3:x = 4:8\nx = 6\nNext\na:3 = 4:6\na = 2\n25% of 80 = 20\n25% of 80 = 25\npercent change from 80 to 100 = 25%\npercent change from 80 to 100 = 20%",
    );
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    for (para, want) in [
        (0, LineState::Premise),
        (1, LineState::Proven),
        (3, LineState::Premise),
        (4, LineState::Proven),
        (6, LineState::Premise),
        (7, LineState::Proven),
        (8, LineState::Proven),
    ] {
        assert_eq!(
            d.app.paragraph_state(0, para),
            Some(want),
            "paragraph {para} is checked"
        );
    }
    for para in [9, 11] {
        assert!(
            matches!(
                d.app.paragraph_state(0, para),
                Some(LineState::Wrong { .. })
            ),
            "paragraph {para} is wrong"
        );
    }
    assert_eq!(
        d.app.paragraph_state(0, 10),
        Some(LineState::Proven),
        "the true percent change is green"
    );
}


#[test]
fn typed_percent_claim_gets_a_verdict() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("25% of 80 = 20");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    assert_eq!(d.app.paragraph_state(0, 0), Some(LineState::Proven));
}

#[test]
fn typed_mixed_colon_fraction_proportion_gets_a_verdict() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("2:3 = x/6\nx = 4");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    assert_eq!(d.app.paragraph_state(0, 0), Some(LineState::Premise));
    assert_eq!(d.app.paragraph_state(0, 1), Some(LineState::Proven));
}

#[test]
fn typed_two_name_proportions_stay_grey() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("2:x = x:8\nNext\na:3 = b:6");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    // A two-name proportion gets no mark at all, never green or red.
    assert_eq!(d.app.paragraph_state(0, 0), None);
    assert_eq!(d.app.paragraph_state(0, 2), None);
}

#[test]
fn ink_revealed_by_scrolling_shows_without_an_edit() {
    use smartnotes::model::{Item, Note, Point};
    use smartnotes::theme::INK;
    let stroke = |y: f32| Item::ink(vec![Point { x: 100.0, y, r: 2.0 }, Point { x: 300.0, y: y + 20.0, r: 2.0 }], Nib::Ball, INK);
    let mut n = Note::blank(971, "scroll ink", INK);
    n.items_mut().push(stroke(120.0));
    n.items_mut().push(stroke(1400.0));
    let mut d = desk_with_note(n);
    assert!(ink_near(&d.app, 110.0, 160.0), "near stroke is built at fit");
    assert!(!ink_near(&d.app, 1390.0, 1450.0), "far stroke starts culled");
    d.app.scroll(600.0, 375.0, 0.0, -800.0);
    d.wait(1.0);
    assert!(ink_near(&d.app, 1390.0, 1450.0), "far stroke appears after scrolling, with no ink edit");
    assert_eq!(d.app.wake(), None, "settled again after the scroll");
}

#[test]
fn ink_revealed_by_zooming_out_shows_without_an_edit() {
    use smartnotes::model::{Item, Note, Point};
    use smartnotes::theme::INK;
    let stroke = |y: f32| Item::ink(vec![Point { x: 100.0, y, r: 2.0 }, Point { x: 300.0, y: y + 20.0, r: 2.0 }], Nib::Ball, INK);
    let mut n = Note::blank(972, "zoom ink", INK);
    n.items_mut().push(stroke(120.0));
    n.items_mut().push(stroke(1150.0));
    let mut d = desk_with_note(n);
    assert!(ink_near(&d.app, 110.0, 160.0), "near stroke is built at fit");
    assert!(!ink_near(&d.app, 1140.0, 1200.0), "far stroke starts culled");
    d.app.zoom(600.0, 375.0, 0.5);
    d.wait(1.0);
    assert!(ink_near(&d.app, 1140.0, 1200.0), "far stroke appears after zooming out, with no ink edit");
    assert_eq!(d.app.wake(), None, "settled again after the zoom");
}

#[test]
fn ink_revealed_by_travel_shows_without_an_edit() {
    use smartnotes::model::{Item, Note, Point, Question};
    use smartnotes::theme::INK;
    let mut n = Note::blank(973, "travel ink", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 1300.0, 600.0, 190.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
    let mut item = Item::ink(
        vec![
            Point {
                x: 100.0,
                y: 1400.0,
                r: 2.0,
            },
            Point {
                x: 300.0,
                y: 1420.0,
                r: 2.0,
            },
        ],
        Nib::Ball,
        INK,
    );
    item.question = Some(0);
    n.items_mut().push(item);
    let mut d = desk_with_note(n);
    assert!(!ink_near(&d.app, 1390.0, 1450.0), "far stroke starts culled at fit");
    d.app.look_at(Some(0));
    d.wait(2.0);
    assert!(ink_near(&d.app, 1390.0, 1450.0), "far stroke appears after travelling to it, with no ink edit");
    assert_eq!(d.app.wake(), None, "settled again after travel");
}

#[test]
fn a_dangling_question_index_neither_panics_nor_loses_ink() {
    use smartnotes::model::{Item, Note, Point, Question};
    use smartnotes::theme::INK;
    let mut n = Note::blank(974, "dangling", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 500.0, 400.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
    let mut lost = Item::ink(
        vec![
            Point {
                x: 100.0,
                y: 80.0,
                r: 2.0,
            },
            Point {
                x: 300.0,
                y: 95.0,
                r: 2.0,
            },
        ],
        Nib::Ball,
        INK,
    );
    lost.question = Some(99);
    n.items_mut().push(lost);
    let mut kept = Item::ink(vec![Point { x: 100.0, y: 180.0, r: 2.0 }, Point { x: 300.0, y: 195.0, r: 2.0 }], Nib::Ball, INK);
    kept.question = Some(0);
    n.items_mut().push(kept);
    // Opening frames the header, whose answered scan used to panic here.
    let mut d = desk_with_note(n);
    d.wait(0.5);
    let note = d.app.note().unwrap();
    assert_eq!(note.live_items().count(), 2, "both strokes survive");
    assert!(ink_near(&d.app, 70.0, 110.0), "the dangling stroke's ink still shows");
}

#[test]
fn loading_unassigns_a_dangling_question_but_keeps_the_ink() {
    use smartnotes::model::{Item, Note, Point, Question};
    use smartnotes::theme::INK;
    let dir = folder("dangling-question");
    std::fs::create_dir_all(&dir).unwrap();
    let mut n = Note::blank(975, "dangling load", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 500.0, 400.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
    let mut item = Item::ink(
        vec![
            Point {
                x: 100.0,
                y: 80.0,
                r: 2.0,
            },
            Point {
                x: 300.0,
                y: 95.0,
                r: 2.0,
            },
        ],
        Nib::Ball,
        INK,
    );
    item.question = Some(99);
    n.items_mut().push(item);
    smartnotes::store::save_note(&dir, &n).unwrap();
    let (_, notes, _) = smartnotes::store::load(&dir).unwrap().unwrap();
    assert_eq!(notes.len(), 1);
    let item = &notes[0].items()[0];
    assert_eq!(item.question, None, "a question that is not there becomes unassigned");
    assert_eq!(item.points().len(), 2, "the ink itself is kept");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_words_box_shows_lines_that_overflow_its_bounds() {
    use smartnotes::model::{Item, Note};
    use smartnotes::theme::INK;
    let text = (0..40).map(|i| format!("line {i}")).collect::<Vec<_>>().join("\n");
    let item = Item::new(
        Body::Words { text, size: 24.0, color: INK, look: Default::default(), ticks: 0 },
        smartnotes::draw::rect(100.0, -700.0, 400.0, 32.0),
    );
    let mut n = Note::blank(976, "overflow words", INK);
    n.items_mut().push(item);
    let d = desk_with_note(n);
    let shown = d.app.scene.mid.shapes.iter().filter(|s| s.a[0] >= 90.0 && s.a[0] <= 510.0 && s.a[1] >= 0.0 && s.a[1] <= 650.0).count();
    assert!(shown > 10, "in-view overflowed lines are drawn ({shown} shapes)");
}

#[test]
fn a_live_marker_shows_for_a_line_tail_outside_its_frame() {
    use smartnotes::model::{Item, Note, Point, Question};
    use smartnotes::theme::INK;
    let mut n = Note::blank(977, "tail marker", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 520.0, 400.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
    let mut item = Item::ink(
        vec![
            Point {
                x: 40.0,
                y: 100.0,
                r: 2.0,
            },
            Point {
                x: 850.0,
                y: 110.0,
                r: 2.0,
            },
        ],
        Nib::Ball,
        INK,
    );
    item.question = Some(0);
    n.items_mut().push(item);
    let mut d = desk_with_note(n);
    // Look at the right side of the page: the frame (right edge 540) is
    // off-screen, but the stroke runs to 850 and its marker sits at 868.
    d.app.zoom(1100.0, 375.0, 3.5);
    d.wait(1.0);
    assert!(
        d.app.scene.over.shapes.iter().any(|s| s.a[0] > 840.0),
        "the live marker past the line end is drawn"
    );
}

#[test]
fn a_box_tail_uses_its_own_ink_and_not_the_next_box() {
    use smartnotes::model::{Item, Note, Point, Question};
    use smartnotes::theme::INK;
    let mut n = Note::blank(978, "two tails", INK);
    // Box 0 runs its ink far to the right; box 1 stays near the left and
    // far below, so its own extent cannot stand in for box 0's.
    for y in [20.0, 1100.0] {
        n.questions.push(Question { frame: smartnotes::draw::rect(20.0, y, 520.0, 400.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
    }
    let mut far = Item::ink(vec![Point { x: 40.0, y: 100.0, r: 2.0 }, Point { x: 850.0, y: 110.0, r: 2.0 }], Nib::Ball, INK);
    far.question = Some(0);
    n.items_mut().push(far);
    let mut near = Item::ink(vec![Point { x: 40.0, y: 1150.0, r: 2.0 }, Point { x: 120.0, y: 1160.0, r: 2.0 }], Nib::Ball, INK);
    near.question = Some(1);
    n.items_mut().push(near);
    let mut d = desk_with_note(n);
    // The right side of the page: box 0's frame is off-screen, its ink is
    // not, and box 1's ink is nowhere near.
    d.app.zoom(1100.0, 375.0, 3.5);
    d.wait(1.0);
    assert!(
        d.app.scene.over.shapes.iter().any(|s| s.a[0] > 840.0),
        "box 0's tail decides whether box 0 is drawn"
    );
}

#[test]
fn equal_names_keep_the_order_they_came_in() {
    // Every name lowers to "same", so only a stable sort can give the
    // library order back. There are enough notes for an unstable sort to
    // shuffle them.
    let d = Desk::with(|a| {
        a.notes.clear();
        for k in 0..200u64 {
            // Two names, four spellings: every "a" ties with every other
            // "a", so only a stable sort keeps the order they came in.
            let name = ["b", "a", "B", "A"][(k % 4) as usize];
            a.notes.push(smartnotes::model::Note::blank(100 + k, name, smartnotes::theme::INK));
        }
        a.shelf.sort = smartnotes::store::Sort::Name;
        a.go_home();
    });
    let mut want: Vec<usize> = (0..200usize).collect();
    want.sort_by_key(|&i| (i % 2 == 0) as u8);
    assert_eq!(d.app.shown(), want, "equal names keep the order they came in");
}

// ---- PERF-1 round-2 review regressions ----

#[test]
fn ink_between_two_jumps_reappears() {
    use smartnotes::model::{Item, Note, Page, Point};
    use smartnotes::theme::INK;
    let stroke = |y: f32| Item::ink(vec![Point { x: 100.0, y, r: 2.0 }, Point { x: 300.0, y: y + 20.0, r: 2.0 }], Nib::Ball, INK);
    let mut n = Note::blank(980, "jump ink", INK);
    n.pages.push(Page::default());
    n.pages.push(Page::default());
    n.items_mut().push(stroke(120.0));
    n.items_mut().push(stroke(1600.0));
    n.items_mut().push(stroke(3200.0));
    let mut d = desk_with_note(n);
    assert!(ink_near(&d.app, 110.0, 160.0), "top stroke is built at fit");
    assert!(!ink_near(&d.app, 1590.0, 1640.0), "middle stroke starts culled");
    d.app.scroll(600.0, 375.0, 0.0, -2600.0);
    d.wait(1.0);
    assert!(ink_near(&d.app, 3190.0, 3240.0), "bottom stroke appears after the jump");
    assert!(!ink_near(&d.app, 1590.0, 1640.0), "middle stroke is not in view after the jump");
    d.app.scroll(600.0, 375.0, 0.0, 1400.0);
    d.wait(1.0);
    assert!(ink_near(&d.app, 1590.0, 1640.0), "middle stroke reappears when scrolled back to, with no edit");
    assert_eq!(d.app.wake(), None, "settled again after the jumps");
}

#[test]
fn visible_ink_matches_the_view_after_random_camera_moves() {
    use smartnotes::model::{Item, Note, Page, Point};
    use smartnotes::theme::INK;
    let mut n = Note::blank(981, "camera ink", INK);
    n.pages.push(Page::default());
    n.pages.push(Page::default());
    let bands: Vec<f32> = (0..45).map(|i| 80.0 + i as f32 * 95.0).collect();
    for (i, &y) in bands.iter().enumerate() {
        let nib = if i % 5 == 4 { Nib::Marker } else { Nib::Ball };
        n.items_mut().push(Item::ink(
            vec![
                Point { x: 100.0, y, r: 2.0 },
                Point { x: 220.0, y: y + 10.0, r: 2.0 },
                Point { x: 340.0, y: y + 4.0, r: 2.0 },
            ],
            nib,
            INK,
        ));
    }
    let mut d = desk_with_note(n);
    let mut seed: u64 = 0x5eed_1234;
    let mut next = move || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as u32
    };
    for step in 0..240 {
        match next() % 3 {
            0 => {
                let dx = (next() % 2401) as f32 - 1200.0;
                let dy = (next() % 3201) as f32 - 1600.0;
                d.app.scroll(600.0, 375.0, dx, dy);
            }
            1 => {
                let by = 0.55 + (next() % 140) as f32 / 100.0;
                d.app.zoom(600.0, 375.0, by);
            }
            _ => {
                let dy = (next() % 801) as f32 - 400.0;
                d.app.scroll(600.0, 375.0, 0.0, dy);
            }
        }
        d.wait(0.05);
        let cam = d.app.scene.camera;
        let screen = smartnotes::draw::rect(-cam.x / cam.zoom, -cam.y / cam.zoom, d.app.w / cam.zoom, d.app.h / cam.zoom);
        let max_overscan = screen.grow(320.0);
        let note = d.app.note().unwrap();
        let in_box = |marker: bool, r: smartnotes::draw::Rect| -> Vec<usize> {
            note.items()
                .iter()
                .enumerate()
                .filter(|(_, s)| s.alive && matches!(&s.body, Body::Ink { nib, .. } if (*nib == Nib::Marker) == marker) && s.bounds.overlaps(&r))
                .map(|(i, _)| i)
                .collect()
        };
        let drawn = |shapes: &[smartnotes::draw::Shape]| -> Vec<usize> {
            let mut seq: Vec<usize> = Vec::new();
            for s in shapes {
                let mid = (s.a[1] + s.a[3]) / 2.0;
                let mut best = usize::MAX;
                let mut bd = f32::MAX;
                for (i, &y) in bands.iter().enumerate() {
                    let dd = (mid - (y + 5.0)).abs();
                    if dd < bd {
                        bd = dd;
                        best = i;
                    }
                }
                assert!(bd < 30.0, "step {step}: shape at y {mid} belongs to no stroke band");
                if seq.last() != Some(&best) {
                    seq.push(best);
                }
            }
            seq
        };
        for (label, shapes, marker) in [
            ("pen", &d.app.scene.ink.shapes, false),
            ("marker", &d.app.scene.marker.shapes, true),
        ] {
            let got = drawn(shapes);
            assert!(
                got.windows(2).all(|w| w[0] < w[1]),
                "step {step}: {label} ink must stay in strictly ascending item order: {got:?}"
            );
            let visible = in_box(marker, screen);
            let allowed = in_box(marker, max_overscan);
            for id in &visible {
                assert!(got.contains(id), "step {step}: {label} ink missing visible stroke {id} (got {got:?})");
            }
            for id in &got {
                assert!(allowed.contains(id), "step {step}: {label} ink has out-of-overscan stroke {id} (allowed {allowed:?})");
            }
        }
    }
    assert_eq!(d.app.wake(), None, "settled after the camera moves");
}

#[test]
fn revealed_ink_draws_under_later_strokes_it_crosses() {
    use smartnotes::model::{Item, Note, Point};
    use smartnotes::theme::{rgb, INK};
    let red = rgb(0xff0000);
    let blue = rgb(0x0000ff);
    let mut n = Note::blank(982, "ink order", INK);
    n.items_mut().push(Item::ink(vec![Point { x: 100.0, y: 1400.0, r: 3.0 }, Point { x: 300.0, y: 1420.0, r: 3.0 }], Nib::Ball, red));
    n.items_mut().push(Item::ink(vec![Point { x: 240.0, y: 100.0, r: 3.0 }, Point { x: 260.0, y: 1410.0, r: 3.0 }], Nib::Ball, blue));
    let mut d = desk_with_note(n);
    let first = |app: &App, c: smartnotes::theme::Rgba| app.scene.ink.shapes.iter().position(|s| s.fill == c);
    assert!(first(&d.app, blue).is_some(), "the long stroke is built at fit");
    assert!(first(&d.app, red).is_none(), "the short stroke starts culled");
    d.app.scroll(600.0, 375.0, 0.0, -800.0);
    d.wait(1.0);
    let r = first(&d.app, red).expect("the red stroke is revealed");
    let b = first(&d.app, blue).expect("the blue stroke is still built");
    assert!(r < b, "the earlier item draws first: red at shape {r}, blue at shape {b}");
}

#[test]
fn out_of_range_question_lookups_do_not_panic() {
    use smartnotes::model::{Item, Note, Point};
    use smartnotes::theme::INK;
    let mut n = Note::blank(983, "bounds", INK);
    n.items_mut().push(Item::ink(vec![Point { x: 100.0, y: 120.0, r: 2.0 }, Point { x: 300.0, y: 140.0, r: 2.0 }], Nib::Ball, INK));
    let mut d = desk_with_note(n);
    d.app.look_at(Some(99));
    d.wait(1.0);
    assert!(ink_near(&d.app, 110.0, 160.0), "ink still shows after an out-of-range look_at");
    let mut m = Note::blank(984, "unframe bounds", INK);
    m.unframe(99);
}

// ---- PERF-1 round-3 probes: edits, morphs, playback and rest ----

type InkShape = ([f32; 4], [f32; 4], smartnotes::theme::Rgba, smartnotes::theme::Rgba, u32, u32);

fn settled_ink(app: &App) -> Vec<InkShape> {
    app.scene.ink.shapes.iter().map(|s| (s.a, s.b, s.fill, s.edge, s.kind, s.pad)).collect()
}

/// Settled means no wake is due and a further frame neither rebuilds the
/// finished ink nor schedules another.
fn assert_resting(d: &mut Desk) {
    assert_eq!(d.app.wake(), None, "nothing is due once settled");
    let rev = d.app.scene.ink_rev;
    d.t += 1.0;
    d.app.frame(d.t);
    assert_eq!(d.app.scene.ink_rev, rev, "settled ink is not rebuilt");
    assert_eq!(d.app.wake(), None, "still nothing due after the extra frame");
}

#[test]
fn erasing_and_undoing_redraws_settled_ink_at_the_same_view() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.drag(Kind::Pen, [400.0, 500.0], [500.0, 500.0]);
    d.wait(3.0);
    let both = settled_ink(&d.app);
    assert!(!both.is_empty(), "both strokes were drawn");
    assert_resting(&mut d);
    d.drag(Kind::Eraser, [450.0, 280.0], [450.0, 320.0]);
    d.wait(3.0);
    let one = settled_ink(&d.app);
    assert!(one.len() < both.len(), "the erased stroke leaves the ink layer");
    assert_resting(&mut d);
    d.app.undo();
    d.wait(3.0);
    assert_eq!(settled_ink(&d.app), both, "undo redraws the erased stroke exactly");
    assert_resting(&mut d);
    d.app.redo();
    d.wait(3.0);
    assert_eq!(settled_ink(&d.app), one, "redo erases it again exactly");
    // Cutting the remaining stroke in two retessellates its item in place;
    // undoing the cut restores the one-stroke ink exactly.
    d.app.tap(Hit::Rub(true));
    d.drag(Kind::Eraser, [450.0, 480.0], [450.0, 520.0]);
    d.wait(3.0);
    assert_eq!(d.ink(), 2, "the cut stroke is two items");
    let cut = settled_ink(&d.app);
    assert_ne!(cut, one, "the cut changes the drawn ink");
    assert_resting(&mut d);
    d.app.undo();
    d.wait(3.0);
    assert_eq!(settled_ink(&d.app), one, "undoing the cut restores the stroke");
    d.app.redo();
    d.wait(3.0);
    assert_eq!(settled_ink(&d.app), cut, "redoing the cut redraws the two pieces");
    assert_resting(&mut d);
}

#[test]
fn a_tidied_stroke_settles_on_the_ink_it_was_tidied_to() {
    let mut d = Desk::new();
    d.send(1, Kind::Pen, Phase::Down, 300.0, 300.0);
    for i in 1..=30 {
        let wobble = (i as f32 * 0.5).sin() * 5.0;
        d.send(1, Kind::Pen, Phase::Move, 300.0 + i as f32 * 8.0, 300.0 + i as f32 * 3.0 + wobble);
    }
    d.send(1, Kind::Pen, Phase::Move, 540.0, 390.0);
    d.wait(0.8);
    d.send(1, Kind::Pen, Phase::Up, 540.0, 390.0);
    // Pause, tidy morph and offer all finish inside this wait.
    d.wait(2.5);
    let settled = settled_ink(&d.app);
    assert!(!settled.is_empty(), "the tidied stroke is drawn");
    assert_resting(&mut d);
    // A same-size resize forces a full ink rebuild at the same view. What
    // the morph left behind must already be that ink, not a near-final
    // frame of the animation.
    d.app.resize(1200.0, 750.0, 2.0);
    d.wait(1.0);
    assert_eq!(settled_ink(&d.app), settled, "the settled ink is the final tidied ink");
    assert_resting(&mut d);
}

#[test]
fn playback_fades_later_ink_then_restores_it_at_the_end() {
    use smartnotes::model::{Clip, Item, Note, Point};
    use smartnotes::theme::INK;
    let clip = 9901;
    let mut n = Note::blank(990, "playback ink", INK);
    n.clips.push(Clip { id: clip, seconds: 5 });
    let mut first = Item::ink(vec![Point { x: 100.0, y: 120.0, r: 2.0 }, Point { x: 300.0, y: 140.0, r: 2.0 }], Nib::Ball, INK);
    first.heard = Some((clip, 0.0));
    let mut second = Item::ink(vec![Point { x: 100.0, y: 200.0, r: 2.0 }, Point { x: 300.0, y: 220.0, r: 2.0 }], Nib::Ball, INK);
    second.heard = Some((clip, 3.0));
    n.items_mut().push(first);
    n.items_mut().push(second);
    let mut d = desk_with_note(n);
    let full = settled_ink(&d.app);
    assert!(!full.is_empty() && full.iter().all(|s| s.2 == INK), "both strokes start at full strength");
    assert_resting(&mut d);
    d.app.tap(Hit::Clip(0));
    d.wait(0.5);
    assert!(settled_ink(&d.app).iter().any(|s| s.2 != INK), "ink not yet heard is faint while playing");
    d.app.played();
    d.wait(1.0);
    assert_eq!(settled_ink(&d.app), full, "the end of playback restores every stroke");
    assert_resting(&mut d);
}

#[test]
fn moving_and_recolouring_a_stroke_redraws_it_and_undo_restores_it() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.drag(Kind::Pen, [900.0, 300.0], [1000.0, 300.0]);
    d.wait(3.0);
    let original = settled_ink(&d.app);
    assert!(!original.is_empty(), "both strokes were drawn");
    d.app.tool = Tool::Lasso;
    d.path(Kind::Pen, &[[360.0, 250.0], [560.0, 250.0], [560.0, 350.0], [360.0, 350.0], [360.0, 260.0]]);
    d.wait(3.0);
    d.drag(Kind::Pen, [450.0, 300.0], [450.0, 500.0]);
    d.wait(3.0);
    let moved = settled_ink(&d.app);
    assert_ne!(moved, original, "the moved stroke is redrawn where it went");
    assert_resting(&mut d);
    d.app.tap(Hit::Menu(Menu::Recolor));
    d.app.tap(Hit::Color(6));
    d.wait(3.0);
    let recoloured = settled_ink(&d.app);
    let colour = smartnotes::theme::PALETTE[6];
    assert!(recoloured.iter().any(|s| s.2 == colour), "the stroke takes the new colour");
    assert_ne!(recoloured, moved, "the recolour changes the drawn ink");
    assert_resting(&mut d);
    d.app.undo();
    d.app.undo();
    d.wait(3.0);
    assert_eq!(settled_ink(&d.app), original, "two undos redraw the stroke as it was");
    d.app.redo();
    d.app.redo();
    d.wait(3.0);
    assert_eq!(settled_ink(&d.app), recoloured, "two redos redraw the moved recoloured stroke");
    assert_resting(&mut d);
}

#[test]
fn pasted_ink_draws_in_the_note_it_lands_in() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [500.0, 300.0]);
    d.wait(3.0);
    let copied = settled_ink(&d.app);
    assert!(!copied.is_empty(), "the stroke was drawn");
    d.app.tool = Tool::Lasso;
    d.tap(450.0, 300.0);
    d.app.tap(Hit::Copy);
    d.app.new_note();
    d.wait(1.0);
    assert_eq!(d.ink(), 0);
    assert!(settled_ink(&d.app).is_empty(), "the new note starts blank");
    d.app.tap(Hit::Paste);
    d.wait(3.0);
    assert_eq!(d.ink(), 1);
    let pasted = settled_ink(&d.app);
    assert!(!pasted.is_empty(), "the pasted stroke is drawn in its new note");
    assert_eq!(pasted.iter().map(|s| s.2).collect::<Vec<_>>(), copied.iter().map(|s| s.2).collect::<Vec<_>>(), "in the same colour");
    assert_resting(&mut d);
}

#[test]
fn a_correct_or_grey_step_cannot_ask_for_an_online_explanation() {
    use smartnotes::reader::Read;
    // A step the checker proved (x=4 follows), and a step left grey by an
    // unsure read above it. Neither may offer Explain at all: no button is
    // drawn, and even a direct tap of the hit sends and shows nothing.
    let cases: Vec<(Vec<Read>, CheckState)> = vec![
        (
            vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")],
            CheckState::Proven,
        ),
        (
            vec![strong_read("2x+6=14"), Read::unsure(), strong_read("x=5")],
            CheckState::Uncertain,
        ),
    ];
    for (reads, verdict) in cases {
        let (port, seen) = mock_explainer(vec![ok_answer("must never be asked for")]);
        let mut d = explainer_desk_reads(port, true, &reads);
        let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
        assert_eq!(d.app.line_check(0, 2), Some(verdict));
        assert!(d.app.shown_live_tip().is_some(), "the local tip still opens");
        assert_eq!(d.app.place(Hit::ExplainOnline), None, "no Explain button is drawn");
        assert_eq!(d.app.shown_explanation(), None);

        d.app.tap(Hit::ExplainOnline);
        assert_eq!(d.app.explain_consent(), None, "no consent card for a step not proved wrong");
        d.app.tap(Hit::ExplainSend);
        d.app.pump_explainer(&sink);
        assert!(!d.app.explain_waiting());
        assert_eq!(d.app.shown_explanation(), None);
        assert_eq!(d.app.shown_explanation_error(), None);
        assert!(seen.lock().unwrap().is_empty(), "nothing sent for a correct or grey step");
        assert!(sink.bodies.lock().unwrap().is_empty());
        assert_eq!(d.app.line_check(0, 2), Some(verdict), "the verdict never moved");
        d.wait(2.0);
        assert_eq!(d.app.wake(), None, "idle afterwards");
    }
}

#[test]
fn a_replaced_transcript_takes_its_explanation_with_it() {
    use smartnotes::reader::Fixture;
    let (port, seen) = mock_explainer(vec![ok_answer("words for the wrong step")]);
    let mut d = explainer_desk(port, true);
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    assert!(ask_online(&mut d, &sink));
    assert_eq!(d.app.shown_explanation(), Some("words for the wrong step"));
    assert_eq!(seen.lock().unwrap().len(), 1);

    // Close the tip, undo the third line and write it again, then read
    // the box afresh: the third line now reads x=4, the step the checker
    // proves. The old words belong to a step that is no longer on the
    // page, cached or not.
    // Taps on a wrong line show the fix, then the answer, then close.
    close_live_tip(&mut d, 0, 2);
    assert_eq!(d.app.shown_explanation(), None, "closing the tip takes the words with it");
    d.app.tap(Hit::Undo);
    d.wait(0.3);
    let pts = [
        screen(&d, 80.0, 280.0),
        screen(&d, 160.0, 276.0),
        screen(&d, 240.0, 284.0),
    ];
    d.path(Kind::Pen, &pts);
    assert_eq!(d.app.shown_explanation(), None, "the edit closes the old tip");
    d.wait(0.3);
    let n = d.app.note().unwrap().clone();
    assert_eq!(n.lines(0).len(), 3);
    let mut reader = Fixture::for_lines(
        &n,
        0,
        &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")],
    );
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven));

    tap_live_line(&mut d, 0, 2);
    assert!(d.app.shown_live_tip().is_some());
    assert_eq!(d.app.shown_explanation(), None, "replaced transcripts show no stale explanation");
    assert_eq!(d.app.place(Hit::ExplainOnline), None);
    d.app.tap(Hit::ExplainOnline);
    assert_eq!(d.app.explain_consent(), None);
    assert_eq!(d.app.shown_explanation(), None);
    d.app.pump_explainer(&sink);
    assert_eq!(seen.lock().unwrap().len(), 1, "no second call for the replaced step");
    assert_eq!(sink.bodies.lock().unwrap().len(), 1);
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn applying_explainer_settings_takes_the_shown_explanation_with_it() {
    let (port, _seen) = mock_explainer(vec![ok_answer("words for the first provider")]);
    let mut d = explainer_desk(port, true);
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    assert!(ask_online(&mut d, &sink));
    assert_eq!(d.app.shown_explanation(), Some("words for the first provider"));

    // The shell applies different provider settings: the words the old
    // provider wrote must not stay on screen as if they were current.
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: "https://other.example.com".into(),
        model: "demo-model".into(),
        key_saved: true,
        key_from_environment: false,
    });
    assert_eq!(d.app.shown_explanation(), None, "the old provider's words go with its settings");
    assert_eq!(d.app.explain_consent(), None, "no old consent card either");
    assert!(!d.app.explain_waiting());

    // Asking again starts from a fresh consent card for the new address,
    // never from the cached words.
    d.app.tap(Hit::ExplainOnline);
    assert_eq!(d.app.shown_explanation(), None);
    let (host, _preview) = d.app.explain_consent().expect("fresh consent for the new provider");
    assert_eq!(host, "https://other.example.com/v1/chat/completions");
    d.app.tap(Hit::ExplainCancel);
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_queued_request_is_not_sent_after_the_key_is_removed() {
    let (port, seen) = mock_explainer(vec![ok_answer("never sent")]);
    let mut d = explainer_desk(port, true);
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    d.app.tap(Hit::ExplainOnline);
    assert!(d.app.explain_consent().is_some(), "consent shows first");
    d.app.tap(Hit::ExplainSend);
    assert!(d.app.explain_waiting(), "consented and queued, not yet handed over");

    // Removing the key revokes online explaining before the shell pumps:
    // the queued request must not reach the network at all.
    d.app.tap(Hit::ExplainerRemoveKey);
    d.app.pump_explainer(&sink);
    assert!(seen.lock().unwrap().is_empty(), "a revoked queued request is never sent");
    assert!(sink.bodies.lock().unwrap().is_empty());
    assert!(!d.app.explain_waiting());
    assert_eq!(d.app.shown_explanation(), None);

    d.app.explainer_saved(true);
    assert!(!d.app.explainer_settings().key_saved);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong), "the verdict never moved");
    d.wait(3.0);
    assert_eq!(d.app.wake(), None, "no flight deadline is left to wake for");
}

#[test]
fn a_late_reply_does_not_wipe_a_newer_consent_card() {
    let (port, _seen) = mock_explainer(vec![ok_answer("stale words")]);
    let mut d = explainer_desk(port, true);
    d.app.tap(Hit::ExplainOnline);
    d.app.tap(Hit::ExplainSend);
    assert!(d.app.explain_waiting(), "the first ask is in flight");

    // Re-saving the same destination bumps the generation without
    // revoking anything, so the flight survives. The user closes the
    // tip, reopens it and asks again: a fresh consent card is up.
    // A tap spends the layout it came from, so the line is tapped again
    // only after a frame has laid it out.
    d.wait(0.05);
    close_live_tip(&mut d, 0, 2);
    tap_live_line(&mut d, 0, 2);
    d.app.tap(Hit::ExplainOnline);
    assert!(d.app.explain_consent().is_some(), "a fresh consent card");
    d.app.tap(Hit::ExplainerSaveSettings);
    d.app.explainer_saved(true);

    let stale = ExplainerReply {
        status: 200,
        retry_after: None,
        body: ok_answer("stale words").body,
        transport: Transport::None,
    };
    assert!(!d.app.finish_explainer(1, stale));
    assert!(d.app.explain_consent().is_some(), "the stale reply leaves the new card standing");
    assert_eq!(d.app.shown_explanation(), None);
}

#[test]
fn a_wrong_step_on_an_imported_worksheet_can_ask_online() {
    use smartnotes::reader::Fixture;
    let dirpath = folder("explainer-worksheet");
    std::fs::create_dir_all(&dirpath).unwrap();
    let sheet = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 200., 24., "1. Solve 2x + 6 = 14"),
            smartnotes::print::print(65., 430., 24., "2. Solve x + 1 = 5"),
        ],
        &[],
    );
    let mut d = import_generated(&dirpath, 1000, &sheet, true);
    d.wait(0.5);
    d.app.set_read_pause(0.1);
    let q = d.app.note().unwrap().alive().next().expect("a boxed question");
    assert!(d.app.note().unwrap().worksheet(), "a real imported worksheet");
    let f = d.app.note().unwrap().questions[q].frame;
    for k in [0.3f32, 0.5, 0.7] {
        let y = f.y + f.h * k;
        let pts = [
            screen(&d, f.x + 30.0, y),
            screen(&d, f.x + 95.0, y - 4.0),
            screen(&d, f.x + 160.0, y + 4.0),
        ];
        d.path(Kind::Pen, &pts);
    }
    d.wait(0.3);
    let n = d.app.note().unwrap().clone();
    assert_eq!(n.lines(q).len(), 3, "three written lines in the box");
    let mut reader = Fixture::for_lines(
        &n,
        q,
        &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")],
    );
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.line_check(q, 2), Some(CheckState::Wrong));

    let (port, seen) = mock_explainer(vec![ok_answer("Because 2x=8 gives x=4, not 5.")]);
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: format!("http://127.0.0.1:{port}"),
        model: "demo-model".into(),
        key_saved: true,
        key_from_environment: false,
    });
    assert!(d.app.shown_live_tip().is_some());
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    assert!(ask_online(&mut d, &sink));
    assert_eq!(
        d.app.shown_explanation(),
        Some("Because 2x=8 gives x=4, not 5.")
    );
    assert_eq!(d.app.line_check(q, 2), Some(CheckState::Wrong));
    assert_eq!(seen.lock().unwrap().len(), 1);
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "idle after the worksheet explanation");
    let _ = std::fs::remove_dir_all(&dirpath);
}

#[test]
fn a_question_grabbed_away_and_back_while_queued_is_still_checked() {


    let mut d = Desk::new();
    d.app.reader_available();
    d.app.tool = Tool::Question;
    let (a, b) = (screen(&d, 200.0, 100.0), screen(&d, 900.0, 300.0));
    d.drag(Kind::Pen, a, b);
    let (a, b) = (screen(&d, 200.0, 400.0), screen(&d, 900.0, 600.0));
    d.drag(Kind::Pen, a, b);
    d.app.tool = Tool::Pen;
    let (s1, s2) = (screen(&d, 300.0, 200.0), screen(&d, 420.0, 212.0));
    d.path(Kind::Pen, &[s1, s2]);
    let (s3, s4) = (screen(&d, 300.0, 500.0), screen(&d, 420.0, 512.0));
    d.path(Kind::Pen, &[s3, s4]);
    d.wait(2.0);
    let first = d.app.take_reader_batch().expect("the first question is read");
    assert_eq!(first.lines.len(), 1);

    // Grab the second question's line while its job waits behind the
    // first batch, move it away, let the queue look at it, then put it
    // back exactly where it was.
    d.app.tool = Tool::Lasso;
    let loop_pts: Vec<[f32; 2]> =
        [[260.0, 460.0], [480.0, 460.0], [480.0, 560.0], [260.0, 560.0], [260.0, 470.0]].iter().map(|p| screen(&d, p[0], p[1])).collect();
    d.path(Kind::Pen, &loop_pts);
    d.wait(0.6);
    let before = d.app.note().unwrap().clone();
    let q = before.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the drawn stroke");
    let grab = screen(&d, 360.0, 490.0);
    let away = screen(&d, 360.0, 560.0);
    d.send(1, Kind::Pen, Phase::Down, grab[0], grab[1]);
    for i in 1..=10 {
        let k = i as f32 / 10.0;
        d.send(1, Kind::Pen, Phase::Move, grab[0], grab[1] + (away[1] - grab[1]) * k);
    }
    d.app.frame(d.t);
    assert_ne!(d.app.note().unwrap().items()[q].bounds, before.items()[q].bounds, "the grab moves the line");
    assert!(d.app.finish_reader_batch(first.id, vec![strong_read("x=4")]));
    assert!(d.app.take_reader_batch().is_none(), "moved ink is not read mid-grab");
    for i in 1..=10 {
        let k = i as f32 / 10.0;
        d.send(1, Kind::Pen, Phase::Move, grab[0], away[1] + (grab[1] - away[1]) * k);
    }
    d.send(1, Kind::Pen, Phase::Up, grab[0], grab[1]);
    d.app.frame(d.t);
    assert_eq!(d.app.note().unwrap().items()[q].bounds, before.items()[q].bounds, "the line is back where it was");

    d.wait(2.0);
    let again = d.app.take_reader_batch().expect("the question is read once it rests");
    assert!(d.app.finish_reader_batch(again.id, vec![strong_read("x=4"); again.lines.len()]));
    let n = d.app.note().unwrap();
    let question = n.items()[q].question.expect("the line stays boxed");
    assert!(n.line_states().contains_key(&question), "the grabbed question is checked");
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_reply_that_lands_mid_grab_is_dropped_and_the_question_is_read_again() {


    let mut d = Desk::new();
    d.app.reader_available();
    d.app.tool = Tool::Question;
    let (a, b) = (screen(&d, 200.0, 400.0), screen(&d, 900.0, 600.0));
    d.drag(Kind::Pen, a, b);
    d.app.tool = Tool::Pen;
    let (s1, s2) = (screen(&d, 300.0, 500.0), screen(&d, 420.0, 512.0));
    d.path(Kind::Pen, &[s1, s2]);
    d.wait(2.0);
    let out = d.app.take_reader_batch().expect("the question is read");

    d.app.tool = Tool::Lasso;
    let loop_pts: Vec<[f32; 2]> =
        [[260.0, 460.0], [480.0, 460.0], [480.0, 560.0], [260.0, 560.0], [260.0, 470.0]].iter().map(|p| screen(&d, p[0], p[1])).collect();
    d.path(Kind::Pen, &loop_pts);
    d.wait(0.6);
    let before = d.app.note().unwrap().clone();
    let q = before.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the drawn stroke");
    let (grab, away) = (screen(&d, 360.0, 490.0), screen(&d, 360.0, 560.0));
    d.send(1, Kind::Pen, Phase::Down, grab[0], grab[1]);
    d.send(1, Kind::Pen, Phase::Move, away[0], away[1]);
    d.app.frame(d.t);
    assert!(!d.app.finish_reader_batch(out.id, vec![strong_read("x=4")]), "a reply for moved ink is dropped");
    d.send(1, Kind::Pen, Phase::Move, grab[0], grab[1]);
    d.send(1, Kind::Pen, Phase::Up, grab[0], grab[1]);
    d.app.frame(d.t);
    assert_eq!(d.app.note().unwrap().items()[q].bounds, before.items()[q].bounds);
    assert!(d.app.note().unwrap().line_states().is_empty(), "nothing is marked from the dropped reply");

    d.wait(2.0);
    let again = d.app.take_reader_batch().expect("the question is read again once it rests");
    assert!(d.app.finish_reader_batch(again.id, vec![strong_read("x=4"); again.lines.len()]));
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

// ---- long division scaffolds (CHK-10) ----
//
// Roles come from the scaffold rectangle the user placed, never from
// the ink's appearance: every test below writes its digits with the
// synthetic hand inside named cells and reads each cell separately.

fn division_note(
    kind: smartnotes::math::DivKind,
    cells: &[(smartnotes::scaffold::DivCell, &str)],
) -> smartnotes::model::Note {
    use smartnotes::model::{Item, Nib, Note, Question};
    use smartnotes::scaffold::DivScaffold;
    use smartnotes::theme::INK;
    let bands = DivScaffold { kind, rel: smartnotes::draw::rect(0.0, 0.0, 1.0, 1.0) }.bands();
    let frame = smartnotes::draw::rect(20.0, 20.0, 700.0, 104.0 + 44.0 * bands as f32);
    let scaffold = DivScaffold { kind, rel: smartnotes::draw::rect(40.0, 40.0, 560.0, 44.0 * bands as f32) };
    let mut n = Note::blank(983, "division", INK);
    n.questions.push(Question {
        frame,
        alive: true,
        script: None,
        completed: false,
        formatted: false,
        premise: None,
        division: Some(scaffold),
        auto: false,
    });
    for &(cell, text) in cells {
        let all_cells = scaffold.cells(frame);
        let (_, r) = all_cells.iter().find(|(c, _)| *c == cell).expect("named cell");
        for (_, strokes) in smartnotes::hand::write(text, r.x + 10.0, r.bottom() - 8.0, 24.0, 7) {
            for points in strokes.into_iter().filter(|p| !p.is_empty()) {
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(0);
                n.items_mut().push(item);
            }
        }
    }
    n
}

fn division_fixture(
    note: &smartnotes::model::Note,
    cells: &[(smartnotes::scaffold::DivCell, &str)],
) -> smartnotes::reader::Fixture {
    use smartnotes::reader::Fixture;
    let (inputs, _) = smartnotes::reader::scaffold_batch(note, 0).expect("scaffold inputs");
    let scaffold = note.questions[0].division.expect("scaffold");
    let mut reader = Fixture::new();
    for &(cell, text) in cells {
        let idx = scaffold
            .cells(note.questions[0].frame)
            .iter()
            .position(|(c, _)| *c == cell)
            .expect("named cell");
        if let Some(input) = &inputs[idx] {
            reader.set(input.fingerprint, strong_read(text));
        }
    }
    reader
}

fn division_desk(
    kind: smartnotes::math::DivKind,
    cells: &[(smartnotes::scaffold::DivCell, &str)],
) -> Desk {
    let n = division_note(kind, cells);
    let mut reader = division_fixture(&n, cells);
    let mut d = Desk::with(|a| {
        a.notes.push(n.clone());
        a.open(a.notes.len() - 1);
    });
    let idx = d.app.notes.len() - 1;
    d.app.reader_available();
    d.app.open(idx);
    d.wait(1.0);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.8);
    d
}

/// The grouped line holding the ink of one scaffold cell, found by
/// geometry (grouped lines sort by glyph top, so divisor and dividend
/// order depends on the hand's wobble).
fn cell_line(note: &smartnotes::model::Note, cell: smartnotes::scaffold::DivCell) -> usize {
    let q = &note.questions[0];
    let scaffold = q.division.expect("scaffold");
    let cells = scaffold.cells(q.frame);
    let (_, r) = cells.iter().find(|(c, _)| *c == cell).expect("named cell");
    note.lines(0)
        .iter()
        .position(|l| l.left < r.x + r.w && l.right > r.x && l.top < r.y + r.h && l.bottom > r.y)
        .expect("the cell's ink grouped into a line")
}

fn bracket_cells() -> Vec<(smartnotes::scaffold::DivCell, &'static str)> {
    use smartnotes::scaffold::DivCell::*;
    vec![
        (Divisor, "7"),
        (Dividend, "735"),
        (Quotient, "105"),
        (Product(0), "7"),
        (Remainder(0), "3"),
        (Product(1), "0"),
        (Remainder(1), "35"),
        (Product(2), "35"),
        (Remainder(2), "0"),
    ]
}

#[test]
fn a_bracket_scaffold_proves_correct_long_division() {
    use smartnotes::math::DivKind;
    let mut d = division_desk(DivKind::Bracket, &bracket_cells());
    let n = d.app.note().unwrap();
    assert_eq!(n.lines(0).len(), 9, "header, quotient and three work steps: {:?}", n.lines(0));
    assert!(
        n.line_states()[&0].iter().all(|s| *s == LineState::LongDivision),
        "{:?}",
        n.line_states()[&0]
    );
    assert!(n.lines(0).iter().all(|l| l.state == State::Right));
    // The solved box closes with an animation; idle comes after it.
    d.wait(1.5);
    assert_eq!(d.app.wake(), None, "settled idle");
}

#[test]
fn a_bracket_scaffold_marks_a_wrong_product_red_at_its_row() {
    use smartnotes::math::{DivKind, LongDivisionEvidence};
    let mut cells = bracket_cells();
    cells[7] = (smartnotes::scaffold::DivCell::Product(2), "34");
    let mut d = division_desk(DivKind::Bracket, &cells);
    let n = d.app.note().unwrap().clone();
    assert_eq!(n.lines(0).len(), 9);
    assert_eq!(
        n.line_states()[&0][7],
        LineState::Wrong {
            counterexample: smartnotes::math::Counterexample::long_division(
                LongDivisionEvidence::Product { step: 2, expected: 35, claimed: 34 }
            )
        },
        "the exact witness stays with the product row"
    );
    assert!(n.line_states()[&0].iter().enumerate().all(|(i, s)| i == 7 || *s == LineState::LongDivision));
    assert_eq!(n.lines(0)[7].state, State::Wrong);
    let tip = d.app.shown_live_tip().expect("the red tip opens");
    assert!(tip.contains("the product is 35, not 34"), "{tip}");
    d.wait(1.0);
    assert_eq!(d.app.wake(), None, "settled idle");
}

#[test]
fn a_bracket_scaffold_with_skipped_work_stays_grey() {
    use smartnotes::math::DivKind;
    // Step 1 (product and remainder rows) was never written.
    let cells: Vec<_> = bracket_cells()
        .into_iter()
        .filter(|(c, _)| !matches!(c, smartnotes::scaffold::DivCell::Product(1) | smartnotes::scaffold::DivCell::Remainder(1)))
        .collect();
    let d = division_desk(DivKind::Bracket, &cells);
    let n = d.app.note().unwrap();
    assert_eq!(n.lines(0).len(), 7, "{:?}", n.lines(0));
    assert!(
        n.line_states()[&0].iter().all(|s| matches!(s, LineState::Unsupported(_))),
        "skipped work is incomplete, so grey and never red: {:?}",
        n.line_states()[&0]
    );
    assert!(n.lines(0).iter().all(|l| l.state == State::Unread));
}

#[test]
fn a_bracket_scaffold_division_by_zero_is_red() {
    use smartnotes::math::{DivKind, LongDivisionEvidence};
    use smartnotes::scaffold::DivCell::*;
    let cells = vec![(Divisor, "0"), (Dividend, "735"), (Quotient, "0")];
    let d = division_desk(DivKind::Bracket, &cells);
    let n = d.app.note().unwrap();
    assert_eq!(n.lines(0).len(), 3, "{:?}", n.lines(0));
    assert_eq!(
        n.line_states()[&0][cell_line(n, Divisor)],
        LineState::Wrong {
            counterexample: smartnotes::math::Counterexample::long_division(
                LongDivisionEvidence::DivisorZero { dividend: 735 }
            )
        }
    );
    assert!(matches!(n.line_states()[&0][cell_line(n, Dividend)], LineState::Unsupported(_)));
}

#[test]
fn a_partial_scaffold_proves_partial_quotients() {
    use smartnotes::math::DivKind;
    use smartnotes::scaffold::DivCell::*;
    let cells = vec![
        (Divisor, "7"),
        (Dividend, "735"),
        (Quotient, "105"),
        (Chunk(0), "700"),
        (After(0), "35"),
        (Chunk(1), "35"),
        (After(1), "0"),
        (FinalRemainder, "0"),
    ];
    let d = division_desk(DivKind::Partial, &cells);
    let n = d.app.note().unwrap();
    assert_eq!(n.lines(0).len(), 8, "{:?}", n.lines(0));
    assert!(
        n.line_states()[&0].iter().all(|s| *s == LineState::LongDivision),
        "{:?}",
        n.line_states()[&0]
    );
}

#[test]
fn a_partial_scaffold_marks_wrong_chunks_sums_and_final_remainders() {
    use smartnotes::math::{DivKind, LongDivisionEvidence};
    use smartnotes::scaffold::DivCell::*;

    // A chunk that is not a multiple of the divisor: red at its row.
    let cells = vec![
        (Divisor, "7"),
        (Dividend, "735"),
        (Quotient, "105"),
        (Chunk(0), "705"),
        (After(0), "30"),
        (Chunk(1), "35"),
        (After(1), "0"),
        (FinalRemainder, "0"),
    ];
    let d = division_desk(DivKind::Partial, &cells);
    let note = d.app.note().unwrap().clone();
    let states = note.line_states()[&0].clone();
    assert_eq!(states.len(), 8, "{states:?}");
    assert_eq!(
        states[cell_line(&note, Chunk(0))],
        LineState::Wrong {
            counterexample: smartnotes::math::Counterexample::long_division(
                LongDivisionEvidence::ChunkNotMultiple { step: 0, chunk: 705, divisor: 7, remainder: 5 }
            )
        }
    );
    assert!(
        matches!(states[cell_line(&note, FinalRemainder)], LineState::Wrong { .. }),
        "the final remainder disagrees too: {states:?}"
    );

    // Chunks correct but the claimed quotient is their sum plus one.
    let mut cells = vec![
        (Divisor, "7"),
        (Dividend, "735"),
        (Quotient, "106"),
        (Chunk(0), "700"),
        (After(0), "35"),
        (Chunk(1), "35"),
        (After(1), "0"),
        (FinalRemainder, "0"),
    ];
    let d = division_desk(DivKind::Partial, &cells);
    let note = d.app.note().unwrap().clone();
    let states = note.line_states()[&0].clone();
    assert_eq!(
        states[cell_line(&note, Quotient)],
        LineState::Wrong {
            counterexample: smartnotes::math::Counterexample::long_division(
                LongDivisionEvidence::ChunkSum { expected: 105, claimed: 106 }
            )
        }
    );
    assert!(
        states.iter().enumerate().all(|(i, s)| i == cell_line(&note, Quotient) || *s == LineState::LongDivision),
        "{states:?}"
    );

    // Stopped after one chunk, claiming 35 is the final remainder.
    cells = vec![
        (Divisor, "7"),
        (Dividend, "735"),
        (Quotient, "100"),
        (Chunk(0), "700"),
        (After(0), "35"),
        (FinalRemainder, "35"),
    ];
    let d = division_desk(DivKind::Partial, &cells);
    let n = d.app.note().unwrap();
    assert_eq!(n.lines(0).len(), 6, "{:?}", n.lines(0));
    assert_eq!(
        n.line_states()[&0][cell_line(n, FinalRemainder)],
        LineState::Wrong {
            counterexample: smartnotes::math::Counterexample::long_division(
                LongDivisionEvidence::RemainderTooLarge { claimed: 35, divisor: 7 }
            )
        }
    );
    assert!(
        n.line_states()[&0]
            .iter()
            .enumerate()
            .all(|(i, s)| i == cell_line(n, FinalRemainder) || matches!(s, LineState::Unsupported(_)))
    );
}

#[test]
fn a_scaffold_cell_read_two_ways_stays_grey() {
    use smartnotes::math::{DivKind, StepError};
    let cells = bracket_cells();
    let n = division_note(DivKind::Bracket, &cells);
    let mut reader = division_fixture(&n, &cells);
    // The quotient cell certainly reads 105, but 106 is also plausible,
    // and exactly one of them is the quotient this division needs.
    let (inputs, _) = smartnotes::reader::scaffold_batch(&n, 0).unwrap();
    let scaffold = n.questions[0].division.unwrap();
    let qi = scaffold
        .cells(n.questions[0].frame)
        .iter()
        .position(|(c, _)| *c == smartnotes::scaffold::DivCell::Quotient)
        .unwrap();
    let mut quotient = strong_read("105");
    quotient.alternatives = vec!["106".to_string()];
    reader.set(inputs[qi].as_ref().unwrap().fingerprint, quotient);
    let mut d = Desk::with(|a| {
        a.notes.push(n.clone());
        a.open(a.notes.len() - 1);
    });
    let idx = d.app.notes.len() - 1;
    d.app.reader_available();
    d.app.open(idx);
    d.wait(1.0);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.8);
    let n = d.app.note().unwrap();
    assert_eq!(
        n.line_states()[&0][cell_line(n, smartnotes::scaffold::DivCell::Quotient)],
        LineState::Unsupported(StepError::AmbiguousReading),
        "{:?}",
        n.line_states()[&0]
    );
    assert_eq!(
        n.line_states()[&0][cell_line(n, smartnotes::scaffold::DivCell::Product(2))],
        LineState::LongDivision,
        "unaffected cells keep their verdict"
    );
}

#[test]
fn a_scaffold_batch_answers_through_the_shell_seam() {
    use smartnotes::math::DivKind;
    use smartnotes::reader::Read;
    let cells = bracket_cells();
    let n = division_note(DivKind::Bracket, &cells);
    let mut d = Desk::with(|a| {
        a.notes.push(n.clone());
        a.open(a.notes.len() - 1);
    });
    let idx = d.app.notes.len() - 1;
    d.app.reader_available();
    d.app.open(idx);
    d.app.set_read_pause(0.1);
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("one settled scaffold question");
    assert!(batch.scaffold.is_some(), "the batch carries its assembly descriptor");
    assert_eq!(batch.lines.len(), 19, "one input per scaffold cell");
    let mut reads: Vec<Read> = batch.lines.iter().map(|_| Read::unsure()).collect();
    for (cell, text) in cells.iter() {
        let scaffold = d.app.note().unwrap().questions[0].division.unwrap();
        let frame = d.app.note().unwrap().questions[0].frame;
        let idx = scaffold.cells(frame).iter().position(|(c, _)| c == cell).unwrap();
        reads[idx] = strong_read(*text);
    }
    assert!(d.app.finish_reader_batch(batch.id, reads));
    d.wait(0.8);
    let n = d.app.note().unwrap();
    assert!(
        n.line_states()[&0].iter().all(|s| *s == LineState::LongDivision),
        "{:?}",
        n.line_states()[&0]
    );
}

#[test]
fn editing_scaffold_ink_clears_marks_and_undo_redo_rejudge() {
    use smartnotes::math::DivKind;
    let cells = bracket_cells();
    let mut d = division_desk(DivKind::Bracket, &cells);
    assert!(d.app.note().unwrap().line_states()[&0].iter().all(|s| *s == LineState::LongDivision));
    let mut reader = division_fixture(&d.app.note().unwrap().clone(), &cells);

    // Rub out the last product row's digits: the record is incomplete
    // until they are restored, so every row goes grey, never red.
    let (_, rect) = d
        .app
        .note()
        .unwrap()
        .questions[0]
        .division
        .unwrap()
        .cells(d.app.note().unwrap().questions[0].frame)
        .iter()
        .find(|(c, _)| *c == smartnotes::scaffold::DivCell::Product(2))
        .cloned()
        .unwrap();
    d.press(Hit::Tool(Tool::Eraser));
    let a = screen(&d, rect.x + 18.0, rect.y + 6.0);
    let b = screen(&d, rect.x + 18.0, rect.y + 38.0);
    d.drag(Kind::Eraser, a, b);
    d.wait(1.0);
    assert!(d.app.note().unwrap().line_states().is_empty(), "marks wait for the recheck");
    assert!(d.app.read_due(&mut reader));
    d.wait(0.5);
    let states = d.app.note().unwrap().line_states()[&0].clone();
    assert!(
        states.iter().all(|s| matches!(s, LineState::Unsupported(_))),
        "incomplete after the edit: {states:?}"
    );

    d.app.undo();
    assert!(d.app.note().unwrap().line_states().is_empty());
    d.wait(1.0);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.5);
    assert!(
        d.app.note().unwrap().line_states()[&0].iter().all(|s| *s == LineState::LongDivision),
        "undo restores the ink and the green"
    );

    d.app.redo();
    assert!(d.app.note().unwrap().line_states().is_empty());
    d.wait(1.0);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.5);
    assert!(
        d.app.note().unwrap().line_states()[&0].iter().all(|s| matches!(s, LineState::Unsupported(_))),
        "redo reapplies the erasure"
    );
}

#[test]
fn a_scaffold_survives_saving_and_reopening() {
    use smartnotes::math::DivKind;
    use smartnotes::model::Note;
    let cells = bracket_cells();
    let d = division_desk(DivKind::Bracket, &cells);
    let note = d.app.note().unwrap().clone();
    let json = serde_json::to_string(&note).unwrap();
    assert!(!json.contains("line_states"), "live verdicts are not saved");
    let back: Note = serde_json::from_str(&json).unwrap();
    assert_eq!(back.questions[0].division, note.questions[0].division, "the scaffold is saved with the note");
    let mut reader = division_fixture(&back, &cells);
    let mut d = Desk::with(|a| {
        a.notes.push(back.clone());
        a.open(a.notes.len() - 1);
    });
    let idx = d.app.notes.len() - 1;
    d.app.reader_available();
    d.app.open(idx);
    d.wait(1.0);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.8);
    assert!(
        d.app.note().unwrap().line_states()[&0].iter().all(|s| *s == LineState::LongDivision),
        "reopened ink is judged again"
    );
}

#[test]
fn the_question_tool_places_a_scaffold_inside_a_box() {
    use smartnotes::math::DivKind;
    let mut d = Desk::new();
    d.press(Hit::Tool(Tool::Question));
    let a = screen(&d, 60.0, 60.0);
    let b = screen(&d, 660.0, 900.0);
    d.path(Kind::Pen, &[a, b]);
    d.wait(0.8);
    let n = d.app.note().unwrap();
    assert_eq!(n.alive().count(), 1, "the outer drag boxed a question");
    assert!(n.questions[0].division.is_none());

    // A small drag inside is refused as too small, not boxed over.
    let a = screen(&d, 160.0, 160.0);
    let b = screen(&d, 260.0, 260.0);
    d.path(Kind::Pen, &[a, b]);
    d.wait(0.5);
    assert!(d.app.note().unwrap().questions[0].division.is_none(), "too small for cells");

    // A tall drag inside places the bracket scaffold, undoably.
    let a = screen(&d, 160.0, 160.0);
    let b = screen(&d, 620.0, 720.0);
    d.path(Kind::Pen, &[a, b]);
    d.wait(0.8);
    let placed = d.app.note().unwrap().questions[0].division;
    assert_eq!(placed.map(|s| s.kind), Some(DivKind::Bracket), "scaffold placed: {placed:?}");
    d.app.undo();
    assert!(d.app.note().unwrap().questions[0].division.is_none(), "placing is one undo step");
    d.app.redo();
    assert_eq!(
        d.app.note().unwrap().questions[0].division.map(|s| s.kind),
        Some(DivKind::Bracket),
        "redo replaces it"
    );

    // The dock choice switches the layout the next drag places.
    let mut d = Desk::new();
    d.press(Hit::Tool(Tool::Question));
    d.press(Hit::DivKind(DivKind::Partial));
    let a = screen(&d, 60.0, 60.0);
    let b = screen(&d, 660.0, 940.0);
    d.path(Kind::Pen, &[a, b]);
    d.wait(0.8);
    let a = screen(&d, 160.0, 160.0);
    let b = screen(&d, 620.0, 760.0);
    d.path(Kind::Pen, &[a, b]);
    d.wait(0.8);
    assert_eq!(
        d.app.note().unwrap().questions[0].division.map(|s| s.kind),
        Some(DivKind::Partial),
        "the partial layout was placed"
    );
}




// ---- printed premises (WRK-1) ----

/// A generated born-digital PDF: one page showing `content` in a WinAnsi
/// font with known widths. Rows are 25.8 page units apart from y=760.
fn premise_pdf(content: &str) -> Vec<u8> {
    let widths = vec!["600"; 95].join(" ");
    let objects = ["<< /Type /Catalog /Pages 2 0 R >>".to_string(),
        "<< /Type /Pages /Kids [4 0 R] /Count 1 >>".to_string(),
        format!("<< /Type /Font /Subtype /TrueType /BaseFont /Synthetic /Encoding /WinAnsiEncoding /FirstChar 32 /LastChar 126 /Widths [{widths}] >>"),
        "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Contents 5 0 R /Resources << /Font << /F1 3 0 R >> >> >>".to_string(),
        format!("<< /Length {} >>\nstream\n{content}\nendstream", content.len())];
    let mut pdf = b"%PDF-1.4\n".to_vec();
    let mut offsets = Vec::new();
    for (i, body) in objects.iter().enumerate() {
        offsets.push(pdf.len());
        pdf.extend(format!("{} 0 obj\n{body}\nendobj\n", i + 1).bytes());
    }
    let start = pdf.len();
    pdf.extend(format!("xref\n0 {}\n0000000000 65535 f \n", objects.len() + 1).bytes());
    for offset in &offsets {
        pdf.extend(format!("{offset:010} 00000 n \n").bytes());
    }
    pdf.extend(
        format!(
            "trailer\n<< /Size {} /Root 1 0 R >>\nstartxref\n{start}\n%%EOF\n",
            objects.len() + 1
        )
        .bytes(),
    );
    pdf
}

fn premise_rows_pdf(rows: &[&str]) -> Vec<u8> {
    let mut content = String::from("BT /F1 12 Tf 14 TL 72 580 Td ");
    for (i, row) in rows.iter().enumerate() {
        if i > 0 {
            content.push_str("T* ");
        }
        let escaped = row
            .replace('\\', "\\\\")
            .replace('(', "\\(")
            .replace(')', "\\)");
        content.push_str(&format!("({escaped}) Tj "));
    }
    content.push_str("ET");
    premise_pdf(&content)
}

fn import_premise_sheet(d: &mut Desk, dir: &Path, pdf: &[u8]) {
    d.app.import_pdf();
    let id = pdf_ask(&d.app);
    // Two prints far apart, so the first question's band holds the
    // synthetic PDF rows (drawn at the top of the page) with room.
    let sheet = smartnotes::print::page(
        &[
            smartnotes::print::print(65., 400., 24., "1. Solve the equation"),
            smartnotes::print::print(65., 1200., 24., "2. Next question"),
        ],
        &[],
    );
    smartnotes::store::save_picture(dir, id, &sheet).unwrap();
    let layers = smartnotes::pdftext::extract(pdf);
    d.app.pdf_ready_with_text(id, 1, 1, "Sheet", &layers);
    d.wait(1.0);
}

fn premise_desk(pdf: &[u8]) -> (Desk, PathBuf) {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = folder(&format!(
        "premise-sheet-{}",
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| a.new_note());
    import_premise_sheet(&mut d, &dir, pdf);
    (d, dir)
}

/// (question, page, span) of the printed row with this exact text whose
/// region sits inside that question's frame.
fn premise_span(d: &Desk, text: &str) -> (usize, usize, usize) {
    let n = d.app.note().unwrap();
    for (q, question) in n.questions.iter().enumerate() {
        if !question.alive {
            continue;
        }
        let page = page_at(question.frame.y);
        let pr = smartnotes::model::page_rect(page);
        let Some(layer) = n.pages.get(page).and_then(|p| p.text.as_ref()) else {
            continue;
        };
        for (si, span) in layer.spans.iter().enumerate() {
            let abs = smartnotes::draw::rect(
                pr.x + span.region.x,
                pr.y + span.region.y,
                span.region.w,
                span.region.h,
            );
            let f = question.frame;
            if span.text == text
                && abs.x >= f.x
                && abs.y >= f.y
                && abs.right() <= f.right()
                && abs.bottom() <= f.bottom()
            {
                return (q, page, si);
            }
        }
    }
    panic!(
        "no printed row {text:?} inside any question frame; frames: {:?} spans: {:?}",
        n.questions
            .iter()
            .map(|q| (q.frame, q.alive))
            .collect::<Vec<_>>(),
        n.pages
            .iter()
            .map(|p| p.text.as_ref().map(|t| t
                .spans
                .iter()
                .map(|s| (s.text.clone(), s.region))
                .collect::<Vec<_>>()))
            .collect::<Vec<_>>()
    )
}

fn premise_draw(d: &mut Desk, q: usize, dy: f32) {
    d.app.set_read_pause(0.1);
    let f = d.app.note().unwrap().questions[q].frame;
    let c = d.app.scene.camera;
    let (x, y) = (c.x + c.zoom * (f.x + 30.0), c.y + c.zoom * (f.y + dy));
    d.path(
        Kind::Pen,
        &[[x, y], [x + 100.0, y - 4.0], [x + 200.0, y + 4.0]],
    );
    d.wait(0.3);
}

fn premise_accept(d: &mut Desk, text: &str) -> usize {
    let (q, _, span) = premise_span(d, text);
    d.press(Hit::PrintLine(q, span));
    d.press(Hit::UsePremise(q));
    q
}

fn premise_read(d: &mut Desk, q: usize, texts: &[&str]) {
    use smartnotes::reader::{Fixture, Read};
    let n = d.app.note().unwrap().clone();
    let reads: Vec<Read> = texts.iter().map(|t| strong_read(*t)).collect();
    let mut reader = Fixture::for_lines(&n, q, &reads);
    assert!(d.app.read_due(&mut reader), "the ink is read");
    d.wait(0.5);
}

#[test]
fn a_proven_printed_premise_makes_the_next_line_green() {
    let (mut d, dir) = premise_desk(&premise_rows_pdf(&["2x = 4"]));
    let q = premise_accept(&mut d, "2x = 4");
    assert_eq!(
        d.app.note().unwrap().valid_premise(q).unwrap().text,
        "2x = 4"
    );
    premise_draw(&mut d, q, 110.0);
    premise_read(&mut d, q, &["x = 2"]);
    let n = d.app.note().unwrap();
    assert_eq!(
        n.line_texts[&q],
        ["x = 2"],
        "the premise is print, not a student line"
    );
    assert_eq!(n.line_states()[&q], [LineState::Proven]);
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "settled, premises included");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_wrong_line_after_a_printed_premise_is_red_with_a_witness() {
    let (mut d, dir) = premise_desk(&premise_rows_pdf(&["2x = 4"]));
    let q = premise_accept(&mut d, "2x = 4");
    premise_draw(&mut d, q, 110.0);
    premise_read(&mut d, q, &["x = 3"]);
    let states = d.app.note().unwrap().line_states()[&q].clone();
    // The witness is the false value as written, x=3, which does not
    // solve the premise 2x=4.
    assert_eq!(
        states,
        [LineState::Wrong {
            counterexample: Counterexample::x(Rational::from_int(3))
        }]
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn without_the_tap_the_same_ink_is_only_context() {
    let (mut d, dir) = premise_desk(&premise_rows_pdf(&["2x = 4"]));
    let (q, _, _) = premise_span(&d, "2x = 4");
    premise_draw(&mut d, q, 110.0);
    premise_read(&mut d, q, &["x = 2"]);
    assert_eq!(
        d.app.note().unwrap().line_states()[&q],
        [LineState::Premise],
        "no explicit act, no premise: the line only sets context"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_premise_travels_with_the_reader_batch() {
    let (mut d, dir) = premise_desk(&premise_rows_pdf(&["2x = 4"]));
    let q = premise_accept(&mut d, "2x = 4");
    d.app.reader_available();
    premise_draw(&mut d, q, 110.0);
    d.wait(1.0);
    let batch = d
        .app
        .take_reader_batch()
        .expect("the settled line is batched");
    assert_eq!(batch.premise.as_deref(), Some("2x = 4"));
    assert!(d
        .app
        .finish_reader_batch(batch.id, vec![strong_read("x = 2")]));
    assert_eq!(d.app.note().unwrap().line_states()[&q], [LineState::Proven]);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn an_answer_key_row_is_refused_even_when_tapped() {
    let (mut d, dir) = premise_desk(&premise_rows_pdf(&[
        "2x = 4",
        "Answer: x = 2",
        "Solution: x = 2",
        "Key: x = 2",
    ]));
    for (text, want) in [
        (
            "Answer: x = 2",
            smartnotes::model::PremiseError::LabelledAnswer,
        ),
        (
            "Solution: x = 2",
            smartnotes::model::PremiseError::LabelledAnswer,
        ),
        (
            "Key: x = 2",
            smartnotes::model::PremiseError::LabelledAnswer,
        ),
    ] {
        let (q, page, span) = premise_span(&d, text);
        let i = d
            .app
            .notes
            .iter()
            .position(|n| n.id == d.app.note().unwrap().id)
            .unwrap();
        assert_eq!(d.app.notes[i].set_premise(q, span), Err(want), "{text}");
        let _ = page;
    }
    // Through the UI as well: tapping it and choosing "use as premise"
    // leaves no premise bound.
    let (q, _, span) = premise_span(&d, "Answer: x = 2");
    d.press(Hit::PrintLine(q, span));
    d.press(Hit::UsePremise(q));
    assert!(d.app.note().unwrap().questions[q].premise.is_none());
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_worked_example_block_is_refused() {
    let (mut d, dir) = premise_desk(&premise_rows_pdf(&["Example: 2x = 4", "2x = 4"]));
    let i = d
        .app
        .notes
        .iter()
        .position(|n| n.id == d.app.note().unwrap().id)
        .unwrap();
    for text in ["Example: 2x = 4", "2x = 4"] {
        let (q, _, span) = premise_span(&d, text);
        assert_eq!(
            d.app.notes[i].set_premise(q, span),
            Err(smartnotes::model::PremiseError::WorkedExample),
            "{text}"
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn prose_print_can_be_accepted_but_never_proves_anything() {
    let (mut d, dir) = premise_desk(&premise_rows_pdf(&["Solve for x:"]));
    let q = premise_accept(&mut d, "Solve for x:");
    premise_draw(&mut d, q, 110.0);
    premise_read(&mut d, q, &["x = 2"]);
    let state = &d.app.note().unwrap().line_states()[&q][0];
    assert!(
        !matches!(state, LineState::Proven | LineState::Wrong { .. }),
        "unsupported print greys, never judges: {state:?}"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_scanned_page_and_an_invisible_layer_offer_no_premise() {
    // Image-only page: no text shows at all.
    let (d, dir) = premise_desk(&premise_pdf("q 612 0 0 792 0 0 cm /Im1 Do Q"));
    assert!(d
        .app
        .note()
        .unwrap()
        .pages
        .iter()
        .all(|p| p.text.as_ref().is_none_or(|t| t.spans.is_empty())));
    assert!(d.app.place(Hit::PrintLine(0, 0)).is_none());
    std::fs::remove_dir_all(&dir).unwrap();
    // An invisible (render-mode 3) OCR-style layer beside visible print:
    // the row it carries is never offered.
    let (d, dir) = premise_desk(&premise_pdf(
        "BT /F1 12 Tf 14 TL 72 580 Td (2x = 4) Tj T* 3 Tr (9x = 1) Tj ET",
    ));
    let texts: Vec<String> = d
        .app
        .note()
        .unwrap()
        .pages
        .iter()
        .flat_map(|p| {
            p.text
                .as_ref()
                .map(|t| t.spans.iter().map(|s| s.text.clone()).collect::<Vec<_>>())
                .unwrap_or_default()
        })
        .collect();
    assert_eq!(texts, ["2x = 4"]);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn an_ambiguous_printed_row_offers_no_premise() {
    // Two shows overprinting one spot: the exact row cannot be proven.
    let (d, dir) = premise_desk(&premise_pdf(
        "BT /F1 12 Tf 1 0 0 1 72 580 Tm (2x = 4) Tj 1 0 0 1 72 580 Tm (x = 2) Tj ET",
    ));
    assert!(d
        .app
        .note()
        .unwrap()
        .pages
        .iter()
        .all(|p| p.text.as_ref().is_none_or(|t| t.spans.is_empty())));
    assert!(d.app.place(Hit::PrintLine(0, 0)).is_none());
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn changing_the_source_or_the_role_drops_the_premise() {
    let (mut d, dir) = premise_desk(&premise_rows_pdf(&["2x = 4"]));
    let q = premise_accept(&mut d, "2x = 4");
    premise_draw(&mut d, q, 110.0);
    premise_read(&mut d, q, &["x = 2"]);
    assert_eq!(d.app.note().unwrap().line_states()[&q], [LineState::Proven]);
    let i = d
        .app
        .notes
        .iter()
        .position(|n| n.id == d.app.note().unwrap().id)
        .unwrap();
    let stamp_before = smartnotes::read::stamp(d.app.note().unwrap(), q);
    // The page picture is replaced (a re-import): the binding dies, the
    // read stamp changes, and fresh ink is judged without the premise.
    let (page, _) = {
        let n = d.app.note().unwrap();
        (
            page_at(n.questions[q].frame.y),
            n.pages[page_at(n.questions[q].frame.y)].back,
        )
    };
    d.app.notes[i].pages[page].back = Some(777_777);
    assert!(
        d.app.note().unwrap().valid_premise(q).is_none(),
        "a replaced page voids the premise"
    );
    assert_ne!(smartnotes::read::stamp(&d.app.notes[i], q), stamp_before);
    premise_draw(&mut d, q, 190.0);
    premise_read(&mut d, q, &["x = 2", "x = 2"]);
    assert_eq!(
        d.app.note().unwrap().line_states()[&q][0],
        LineState::Premise,
        "grey again: the first line is context only"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn moving_the_frame_or_the_layer_off_the_row_drops_the_premise() {
    let (mut d, dir) = premise_desk(&premise_rows_pdf(&["2x = 4"]));
    let q = premise_accept(&mut d, "2x = 4");
    let i = d
        .app
        .notes
        .iter()
        .position(|n| n.id == d.app.note().unwrap().id)
        .unwrap();
    let page = page_at(d.app.notes[i].questions[q].frame.y);
    // The layer fingerprint changes (the PDF was re-imported under the
    // same picture number): void.
    d.app.notes[i].pages[page]
        .text
        .as_mut()
        .unwrap()
        .fingerprint += 1;
    assert!(d.app.notes[i].valid_premise(q).is_none());
    d.app.notes[i].pages[page]
        .text
        .as_mut()
        .unwrap()
        .fingerprint -= 1;
    assert!(d.app.notes[i].valid_premise(q).is_some());
    // The frame moves off the row: void.
    d.app.notes[i].questions[q].frame.y += 600.0;
    assert!(d.app.notes[i].valid_premise(q).is_none());
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn removing_a_premise_undones_cleanly() {
    let (mut d, dir) = premise_desk(&premise_rows_pdf(&["2x = 4"]));
    let q = premise_accept(&mut d, "2x = 4");
    let (pq, _, span) = premise_span(&d, "2x = 4");
    assert_eq!(pq, q);
    d.press(Hit::PrintLine(q, span));
    d.press(Hit::DropPremise(q));
    assert!(d.app.note().unwrap().questions[q].premise.is_none());
    d.app.undo();
    assert_eq!(
        d.app.note().unwrap().valid_premise(q).unwrap().text,
        "2x = 4",
        "undo brings the binding back"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_backup_with_pictures_comes_back_only_once() {
    let (from, to) = (folder("pic-backup-from"), folder("pic-backup-to"));
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &from), |a| a.new_note());
    stage_page(&from, 500, "1. Solve x + 2 = 3");
    d.app.pages_ready(500, 1, "Sheet");
    d.app.save();
    drop(d);
    let mut app = App::load(1200.0, 750.0, 2.0, &to);
    let had = app.notes.len();
    for again in [false, true] {
        std::fs::create_dir_all(to.join("restore")).unwrap();
        for e in std::fs::read_dir(&from).unwrap().flatten() {
            std::fs::copy(e.path(), to.join("restore").join(e.file_name())).unwrap();
        }
        app.restored();
        assert_eq!(app.notes.len(), had + 1, "restored again: {again}");
    }
    std::fs::remove_dir_all(from).unwrap();
    std::fs::remove_dir_all(to).unwrap();
}

/// Copies the backup folder `from` to where a shell unpacks one.
fn unpack_backup(from: &Path, to: &Path) {
    std::fs::create_dir_all(to.join("restore")).unwrap();
    for e in std::fs::read_dir(from).unwrap().flatten() {
        std::fs::copy(e.path(), to.join("restore").join(e.file_name())).unwrap();
    }
}

#[test]
fn a_restore_says_which_notes_did_not_come_back() {
    let (from, to) = (folder("told-from"), folder("told-to"));
    let mut app = App::load(1200.0, 750.0, 2.0, &to);
    app.save();
    let had = app.notes.len();
    unpack_backup(&to, &from);
    let backup = from.join("restore");
    let restore = |app: &mut App| {
        unpack_backup(&backup, &to);
        app.restored();
        app.shown_toast().unwrap_or_default().to_string()
    };
    assert_eq!(restore(&mut app), "You already have everything in that backup");

    // One is only in the trash here.
    app.notes[0].trashed = Some(smartnotes::store::now());
    assert_eq!(restore(&mut app), "1 note in that backup is in Trash");
    app.notes[0].trashed = None;

    // A note cut short, and one from a newer version of the app.
    std::fs::write(backup.join("note-900.bin"), b"\x01nonsense").unwrap();
    assert_eq!(restore(&mut app), "1 note in that backup won't open");
    std::fs::write(backup.join("note-901.bin"), b"\xffnewer").unwrap();
    assert_eq!(restore(&mut app), "2 notes in that backup won't open");
    assert_eq!(app.notes.len(), had);
    app.notes.pop();
    assert_eq!(restore(&mut app), "Brought back 1 note. 2 more won't open.");
    std::fs::remove_dir_all(from).unwrap();
    std::fs::remove_dir_all(to).unwrap();
}

#[test]
fn a_note_that_will_not_open_is_not_missing_in_silence() {
    let dir = folder("shut");
    App::load(1200.0, 750.0, 2.0, &dir);
    assert_eq!(App::load(1200.0, 750.0, 2.0, &dir).shown_toast(), None);
    std::fs::write(dir.join("note-900.bin"), b"\x01nonsense").unwrap();
    assert_eq!(App::load(1200.0, 750.0, 2.0, &dir).shown_toast(), Some("1 note wouldn't open. Its file is kept."));
    assert!(dir.join("note-900.unreadable").exists());
    assert_eq!(App::load(1200.0, 750.0, 2.0, &dir).shown_toast(), None, "said once");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_box_scrolled_off_the_page_keeps_its_state_after_an_edit() {
    let mut d = Desk::with(|a| {
        a.new_note();
        let i = a.notes.len() - 1;
        // One box at the top, one far down the page and out of view.
        for y in [40.0, 1400.0] {
            a.notes[i].questions.push(smartnotes::model::Question {
                frame: smartnotes::draw::rect(20.0, y, 900.0, 200.0),
                alive: true,
                script: None,
                completed: false,
                formatted: false,
                premise: None,
                division: None,
                auto: false,
            });
        }
        // The far box already holds a stroke.
        let mut it = smartnotes::model::Item::ink(
            vec![
                smartnotes::model::Point { x: 100.0, y: 1450.0, r: 2.0 },
                smartnotes::model::Point { x: 300.0, y: 1450.0, r: 2.0 },
            ],
            Nib::Ball,
            smartnotes::theme::INK,
        );
        it.question = Some(1);
        a.notes[i].items_mut().push(it);
    });
    d.wait(1.0);
    // The far box has ink but no reader, so it is not "nothing yet".
    assert_eq!(d.app.question_check(1), CheckState::Unavailable);
    // An edit bumps the revision and clears the grouping cache. The far box
    // is not drawn, so its rows are never grouped again on this frame.
    d.drag(Kind::Pen, [400.0, 120.0], [500.0, 120.0]);
    d.wait(1.0);
    assert_eq!(d.app.question_check(1), CheckState::Unavailable, "the far box keeps its state");
}

// ---- the opt-in reader download (READ-4) ----

/// A checked desk whose shell offers the reader download and reports a
/// verified bundle installed: reading ready, lines green.
fn reader_ready_desk() -> Desk {
    let mut d = checked_step_desk(vec![
        strong_read("2x+6=14"),
        strong_read("2x=8"),
        strong_read("x=4"),
    ]);
    d.app.can.reader_download = true;
    d.app.set_reader_installed(true);
    assert_eq!(d.app.reader_download, ReaderDownload::Ready);
    d
}

#[test]
fn reader_download_starts_off_asks_once_and_reports_progress() {
    use smartnotes::settings::Topic;
    let mut d = Desk::new();
    d.app.can.reader_download = true;
    assert_eq!(d.app.reader_download, ReaderDownload::Off);
    assert!(!d.app.reader_active());

    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.5);
    // The download row is on the AI page, and the experimental warning
    // travels with the state row above it.
    let _ = d.find(Hit::ReaderDownload);
    let _ = std::mem::take(&mut d.app.asks);
    d.app.tap(Hit::ReaderDownload);
    assert_eq!(d.app.reader_download, ReaderDownload::Downloading(0));
    assert_eq!(d.app.asks, [Ask::ReaderDownload]);

    // A second tap while one is running asks nothing more.
    d.app.tap(Hit::ReaderDownload);
    assert_eq!(d.app.asks, [Ask::ReaderDownload]);

    d.app.reader_download_progress(42);
    assert_eq!(d.app.reader_download, ReaderDownload::Downloading(42));
    d.app.reader_download_progress(140);
    assert_eq!(d.app.reader_download, ReaderDownload::Downloading(100));

    // While the shell is quiet the app sleeps: downloading schedules no wake.
    d.wait(1.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_failed_first_download_stays_grey_and_retry_can_succeed() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    d.app.can.reader_download = true;
    assert_eq!(d.app.question_check(0), CheckState::Unavailable);
    assert_eq!(d.app.live_mark(0, 0), Some(LiveMark::Unavailable));

    d.app.start_reader_download();
    d.app.reader_download_progress(37);
    d.app.reader_download_ended(1, "The downloaded reader did not match its pinned checks. Nothing was changed.");
    assert!(matches!(d.app.reader_download, ReaderDownload::Failed(_)), "{:?}", d.app.reader_download);
    assert!(!d.app.reader_active());
    assert_eq!(d.app.question_check(0), CheckState::Unavailable, "a refused download checks nothing");
    assert_eq!(d.app.live_mark(0, 0), Some(LiveMark::Unavailable));

    // Retry, and this time the verified bundle lands.
    let _ = std::mem::take(&mut d.app.asks);
    d.app.start_reader_download();
    assert_eq!(d.app.asks, [Ask::ReaderDownload]);
    d.app.reader_download_ended(0, "");
    assert_eq!(d.app.reader_download, ReaderDownload::Ready);
    assert!(d.app.reader_active());
    assert_eq!(d.app.question_check(0), CheckState::Pending);

    let n = d.app.note().unwrap().clone();
    let reads = vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")];
    let mut reader = Fixture::for_lines(&n, 0, &reads);
    d.wait(1.0);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.5);
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Check));
}

#[test]
fn a_failed_or_cancelled_update_keeps_the_working_reader() {
    let mut d = reader_ready_desk();
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Check));
    let ink = d.ink();

    // Interrupted mid-download: the installed bundle and its marks stay.
    d.app.start_reader_download();
    d.app.reader_download_progress(55);
    d.app.reader_download_ended(1, "The downloaded reader did not match its pinned checks. Nothing was changed.");
    assert_eq!(d.app.reader_download, ReaderDownload::Ready);
    assert!(d.app.reader_active());
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Check), "the old reader still checks");
    assert_eq!(d.app.question_check(0), CheckState::Proven);

    // Cancelled by the writer: back to ready at once, and the shell's
    // late cancellation changes nothing.
    let _ = std::mem::take(&mut d.app.asks);
    d.app.start_reader_download();
    d.app.cancel_reader_download();
    assert_eq!(d.app.reader_download, ReaderDownload::Ready);
    assert!(d.app.asks.contains(&Ask::ReaderDownloadCancel));
    d.app.reader_download_ended(2, "");
    assert_eq!(d.app.reader_download, ReaderDownload::Ready);

    // A cancellation reported without a tap does the same.
    d.app.start_reader_download();
    d.app.reader_download_ended(2, "");
    assert_eq!(d.app.reader_download, ReaderDownload::Ready);
    assert_eq!(d.ink(), ink, "notes are untouched throughout");
}

#[test]
fn turning_reading_off_greys_lines_and_on_rechecks_them() {
    let mut d = reader_ready_desk();
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Check));
    let ink = d.ink();

    let _ = std::mem::take(&mut d.app.asks);
    d.app.disable_reader();
    assert_eq!(d.app.reader_download, ReaderDownload::Disabled);
    assert!(!d.app.reader_active());
    assert!(!d.app.shelf.prefs.reader_on);
    assert_eq!(d.app.asks, [Ask::ReaderEnabled(false)]);
    assert_eq!(d.app.question_check(0), CheckState::Unavailable);
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Unavailable), "grey, with no mark");
    assert_eq!(d.ink(), ink, "the ink itself is kept");

    let _ = std::mem::take(&mut d.app.asks);
    d.app.enable_reader();
    assert_eq!(d.app.reader_download, ReaderDownload::Ready);
    assert!(d.app.reader_active());
    assert!(d.app.shelf.prefs.reader_on);
    assert_eq!(d.app.asks, [Ask::ReaderEnabled(true)]);
    assert_eq!(d.app.question_check(0), CheckState::Pending, "waiting for the fresh read");

    // The settled ink is read again through the shell seam.
    d.app.set_read_pause(0.1);
    d.wait(1.5);
    let batch = d.app.take_reader_batch().expect("the question is read again");
    assert!(d.app.finish_reader_batch(batch.id, vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")]));
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Check));
}

#[test]
fn deleting_the_reader_greys_lines_and_keeps_every_note() {
    use smartnotes::settings::Topic;
    let mut d = reader_ready_desk();
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Check));
    let ink: usize = d.app.notes.iter().map(|n| n.live_items().count()).sum();

    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.5);
    d.app.set_reader_note(Some("v2.1 line reader ready".into()));
    let _ = std::mem::take(&mut d.app.asks);
    // Delete asks first, like every destructive setting.
    d.app.tap(Hit::Sure(Sure::DeleteReader));
    d.wait(0.3);
    assert_eq!(d.app.reader_download, ReaderDownload::Ready, "nothing deleted yet");
    d.press(Hit::ReaderDelete);
    assert_eq!(d.app.reader_download, ReaderDownload::Off);
    assert!(!d.app.reader_active());
    assert!(d.app.shelf.prefs.reader_on, "a fresh download would turn reading on");
    assert_eq!(d.app.asks, [Ask::ReaderDelete]);
    assert_eq!(d.app.reader_note(), None, "no stale bundle note");
    let kept: usize = d.app.notes.iter().map(|n| n.live_items().count()).sum();
    assert_eq!(kept, ink, "deleting the reader never touches notes");

    // Back on the note its lines are grey, and the download is offered
    // again from Off.
    d.press(Hit::Home);
    d.wait(0.5);
    assert_eq!(d.app.question_check(0), CheckState::Unavailable);
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Unavailable));
    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.3);
    let _ = d.find(Hit::ReaderDownload);
}

#[test]
fn the_installed_report_on_launch_honours_the_switch() {
    // No bundle on a clean install: off, grey.
    let mut d = Desk::new();
    d.app.can.reader_download = true;
    d.app.set_reader_installed(false);
    assert_eq!(d.app.reader_download, ReaderDownload::Off);
    assert!(!d.app.reader_active());

    // A bundle left by an earlier download, reading left on: ready.
    d.app.set_reader_installed(true);
    assert_eq!(d.app.reader_download, ReaderDownload::Ready);
    assert!(d.app.reader_active());

    // The same bundle with reading turned off last time: kept, but off.
    let mut d = Desk::new();
    d.app.can.reader_download = true;
    d.app.shelf.prefs.reader_on = false;
    d.app.set_reader_installed(true);
    assert_eq!(d.app.reader_download, ReaderDownload::Disabled);
    assert!(!d.app.reader_active());

    // A report arriving mid-download never overrides the download.
    d.app.enable_reader();
    d.app.start_reader_download();
    d.app.set_reader_installed(false);
    assert_eq!(d.app.reader_download, ReaderDownload::Downloading(0));
}

#[test]
fn typed_checking_needs_no_reader_download() {
    let mut d = Desk::new();
    d.app.can.reader_download = true;
    assert_eq!(d.app.reader_download, ReaderDownload::Off);
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("2x+6=14\n2x=8\nx=5");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    assert!(matches!(d.app.paragraph_state(0, 2), Some(LineState::Wrong { .. })), "typed lines still check with no reader installed");
}

#[test]
fn the_name_sort_matches_the_plain_lowered_key() {
    // Every shape of name the sort has to agree on: ASCII, mixed case,
    // non-ASCII, empty, and pairs that lower to the same text.
    let names = ["banana", "Apple", "apple", "École", "école", "zeta", "", "ZZ", "zz", "Ápple", "3", "#1", "  lead", "ÉCOLE"];
    let d = Desk::with(|a| {
        a.notes.clear();
        for (k, name) in names.iter().enumerate() {
            a.notes.push(smartnotes::model::Note::blank(100 + k as u64, name, smartnotes::theme::INK));
        }
        a.shelf.sort = smartnotes::store::Sort::Name;
        a.go_home();
    });
    // The order the plain key has always given.
    let mut want: Vec<usize> = (0..names.len()).collect();
    want.sort_by_key(|&i| names[i].to_lowercase());
    assert_eq!(d.app.shown(), want, "the kept key sorts exactly as the plain one");
}

#[test]
fn a_renamed_note_moves_in_the_name_order() {
    let mut d = Desk::with(|a| {
        a.notes.clear();
        for (k, name) in ["alpha", "mike", "zulu"].iter().enumerate() {
            a.notes.push(smartnotes::model::Note::blank(100 + k as u64, name, smartnotes::theme::INK));
        }
        a.shelf.sort = smartnotes::store::Sort::Name;
        a.go_home();
    });
    assert_eq!(d.app.shown(), [0, 1, 2], "alpha, mike, zulu");
    // A rename shows in the order without an ink edit.
    d.app.notes[2].name = "aaa".into();
    assert_eq!(d.app.shown(), [2, 0, 1], "the kept name follows the note");
}

#[test]
fn live_stroke_redraw_cost_does_not_grow_with_length() {
    fn redraw(n: usize) -> f64 {
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.new_note();
        app.frame(0.0);
        let mut t = 1.0;
        let mut p = Pointer { id: 1, kind: Kind::Pen, phase: Phase::Down, x: 100.0, y: 300.0, pressure: 0.5, time: t };
        app.pointer(&p);
        for i in 1..n {
            t += 0.002;
            p.time = t;
            p.phase = Phase::Move;
            p.x = 100.0 + (i % 500) as f32 * 2.0;
            p.y = 300.0 + (i / 500) as f32 * 16.0;
            app.pointer(&p);
        }
        app.frame(t + 0.001);
        let mut times = Vec::new();
        for _ in 0..5 {
            let start = std::time::Instant::now();
            app.frame(t + 0.002);
            times.push(start.elapsed().as_secs_f64());
        }
        times.sort_by(f64::total_cmp);
        times[times.len() / 2]
    }
    // The deterministic `built <= 2` unit test is the primary proof. This
    // guards the frame path too, with a wide margin for a loaded CI host.
    let small = redraw(200);
    let large = redraw(50_000);
    assert!(
        large < small * 4.0 + 0.0005,
        "a live redraw grew with the stroke: 200 points {:.3} ms, 50000 points {:.3} ms",
        small * 1e3,
        large * 1e3
    );
}

// ---- a reader the copy came with, with nothing to download ----

#[test]
fn a_shell_without_downloads_can_still_turn_its_reader_off_and_on() {
    use smartnotes::settings::Topic;
    let good = || vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")];
    let mut d = checked_step_desk(good());
    d.app.set_reader_installed(true);
    assert!(d.app.reader_active());
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Check));

    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.5);
    let offered = |d: &Desk, hit: Hit| d.app.place(hit).is_some();
    assert!(!offered(&d, Hit::ReaderDownload), "there is nothing to download from");
    assert!(!offered(&d, Hit::Sure(Sure::DeleteReader)), "or to delete and fetch again");
    let _ = std::mem::take(&mut d.app.asks);
    d.press(Hit::ReaderDisable);
    assert_eq!(d.app.asks, [Ask::ReaderEnabled(false)]);
    assert!(!d.app.shelf.prefs.reader_on);

    // Back on the note: grey, nothing sent, and the app comes to rest.
    d.press(Hit::Home);
    d.app.set_read_pause(0.1);
    d.wait(3.0);
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Unavailable));
    assert!(d.app.take_reader_batch().is_none(), "no batch leaves while reading is off");
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Unavailable), "asking did not turn it back on");
    assert_eq!(d.app.wake(), None);

    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.5);
    d.press(Hit::ReaderEnable);
    d.press(Hit::Home);
    d.wait(1.5);
    let batch = d.app.take_reader_batch().expect("the question is read again");
    assert!(d.app.finish_reader_batch(batch.id, good()));
    assert_eq!(d.app.live_mark(0, 1), Some(LiveMark::Check));
}

#[test]
fn a_reader_turned_off_stays_off_when_the_shell_reports_it_again() {
    let mut d = Desk::new();
    d.app.shelf.prefs.reader_on = false;
    d.app.reader_available();
    assert_eq!(d.app.reader_download, ReaderDownload::Disabled);
    assert!(!d.app.reader_active());
    d.app.enable_reader();
    assert!(d.app.reader_active());
}

#[test]
fn a_notice_to_an_app_at_rest_stays_long_enough_to_read() {
    let mut d = Desk::new();
    d.wait(1.0);
    assert_eq!(d.app.wake(), None);
    // A minute in the save picker, with no frames drawn.
    d.t += 60.0;
    d.app.export_saved();
    d.wait(2.0);
    assert_eq!(d.app.shown_toast(), Some("Saved"));
    d.wait(1.0);
    assert_eq!(d.app.shown_toast(), None);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_narrow_strip_keeps_its_controls_on_screen() {
    // The settings strip is laid out for a tablet's width; a phone-narrow
    // window squeezes it rather than drawing controls past the screen.
    // Words and Question are not checked: their right-hand controls share
    // a Hit with ones to their left, so place() cannot single them out.
    for w in [320.0, 360.0, 400.0] {
        let mut d = Desk::of(App::new(w, 640.0, 2.0), |a| a.new_note());
        // Half the widest each control gets: a narrow strip's are smaller.
        let inside = |d: &Desk, h: Hit, half: f32| {
            let [x, _] = d.find(h);
            assert!(x - half >= 0.0 && x + half <= w, "{h:?} at {x} is off a {w}-wide screen");
        };
        inside(&d, Hit::Menu(Menu::Pen), 19.0);
        d.press(Hit::Tool(Tool::Marker));
        inside(&d, Hit::Marker(smartnotes::theme::MARKERS.len() as u8 - 1), 18.5);
        d.press(Hit::Tool(Tool::Shape));
        inside(&d, Hit::Menu(Menu::Pen), 23.0);
    }
}

#[test]
fn narrow_window_look_at_and_pen_menu_stay_finite_and_on_screen() {
    // Regression for #292 and look_at negative zoom on small windows.
    let mut d = Desk::of(App::new(280.0, 300.0, 2.0), |a| a.new_note());
    assert!(d.app.scene.camera.zoom.is_finite() && d.app.scene.camera.zoom >= 0.1);
    assert!(d.app.scene.camera.x.is_finite() && d.app.scene.camera.y.is_finite());

    let before_zoom = d.app.scene.camera.zoom;
    d.app.zoom(140.0, 150.0, 0.0);
    d.app.zoom(140.0, 150.0, -1.5);
    d.wait(0.1);
    assert_eq!(d.app.scene.camera.zoom, before_zoom, "non-positive zoom factors are ignored");

    // Open the pen menu at phone-narrow width: every swatch and nib control must sit inside 0..280.
    d.press(Hit::Menu(Menu::Pen));
    for nib in [Nib::Ball, Nib::Fountain, Nib::Brush] {
        let [x, y] = d.find(Hit::Nib(nib));
        assert!((0.0..=280.0).contains(&x) && (0.0..=300.0).contains(&y), "nib {nib:?} out of bounds: ({x}, {y})");
    }
    let [x, y] = d.find(Hit::Menu(Menu::Colors));
    assert!((0.0..=280.0).contains(&x) && (0.0..=300.0).contains(&y), "color wheel trigger out of bounds: ({x}, {y})");
}

#[test]
fn small_pan_within_overscan_reuses_ink_buffer() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [300.0, 300.0], [500.0, 320.0]);
    d.wait(0.5);
    let rev0 = d.app.scene.ink_rev;
    // Small pan stays well inside the 160-unit overscan band.
    d.app.scroll(600.0, 375.0, 0.0, -30.0);
    d.wait(0.1);
    assert_eq!(d.app.scene.ink_rev, rev0, "small pan within overscan should not rebuild scene.ink");
    // Large pan outside the overscan band must rebuild.
    d.app.scroll(600.0, 375.0, 0.0, -900.0);
    d.wait(0.1);
    assert!(d.app.scene.ink_rev > rev0, "pan past overscan must rebuild scene.ink");
}

#[test]
fn undo_back_and_leave_cancel_active_gestures_without_panicking() {
    let mut d = Desk::new();
    d.drag(Kind::Pen, [400.0, 300.0], [520.0, 300.0]);
    d.wait(2.0);
    assert_eq!(d.ink(), 1);
    // Select with lasso and start dragging (Live::Grab), then undo mid-drag.
    d.press(Hit::Tool(Tool::Lasso));
    d.path(Kind::Pen, &[[360.0, 260.0], [560.0, 260.0], [560.0, 340.0], [360.0, 340.0], [360.0, 260.0]]);
    d.send(1, Kind::Pen, Phase::Down, 450.0, 300.0);
    d.send(1, Kind::Pen, Phase::Move, 500.0, 340.0);
    // Mid-grab undo must cancel the drag cleanly and undo the stroke without panicking.
    d.app.undo();
    d.send(1, Kind::Pen, Phase::Move, 540.0, 360.0);
    d.send(1, Kind::Pen, Phase::Up, 540.0, 360.0);
    d.wait(2.0);
    assert_eq!(d.ink(), 0);

    // Mid-stroke Back cancels the active stroke instead of leaving the note.
    d.press(Hit::Tool(Tool::Pen));
    d.send(1, Kind::Pen, Phase::Down, 400.0, 300.0);
    d.send(1, Kind::Pen, Phase::Move, 480.0, 320.0);
    assert!(d.app.back(), "Back consumes the active stroke");
    assert!(d.app.note().is_some(), "note stays open when Back cancels an active stroke");
    d.send(1, Kind::Pen, Phase::Up, 480.0, 320.0);
    d.wait(0.2);
    assert_eq!(d.ink(), 0);
}

#[test]
fn clearing_a_text_box_restores_original_text_on_undo_and_undo_closes_typing() {
    let mut d = Desk::new();
    d.press(Hit::Tool(Tool::Words));
    d.tap(420.0, 300.0);
    d.write("2x + 3 = 7");
    d.app.key('\n');
    // Finish typing with Escape.
    d.app.key('\u{1b}');
    d.wait(0.2);
    assert_eq!(d.words(), vec!["2x + 3 = 7\n"]);

    // Re-open the box, clear all characters, and finish -> box disappears, Undo must restore original text!
    d.tap(430.0, 310.0);
    for _ in 0..20 {
        d.app.key('\u{8}');
    }
    d.app.key('\u{1b}');
    d.wait(0.2);
    assert!(d.words().is_empty(), "cleared text box is removed");
    d.app.undo();
    d.wait(0.2);
    assert_eq!(d.words(), vec!["2x + 3 = 7\n"], "undo after clearing restores original text");

    // Re-open the box, edit, finish, then re-open and Undo (which swaps the box back): typing must close cleanly.
    d.tap(430.0, 310.0);
    d.write("x = 2");
    d.app.key('\u{1b}');
    d.wait(0.2);
    d.tap(430.0, 310.0);
    assert!(d.app.is_typing(), "typing is active");
    d.app.undo();
    d.wait(0.2);
    assert!(!d.app.is_typing(), "undo that mutates the open words box closes typing cleanly");
    assert_eq!(d.words(), vec!["2x + 3 = 7\n"]);
}

#[test]
fn insert_space_preserves_later_premises_and_arrange_keeps_cross_page_strokes() {
    use smartnotes::model::{Item, Note, Page, PageText, Point, Question, SpanText, PAGE_GAP, PAGE_H};
    use smartnotes::theme::INK;
    let page_step = PAGE_H + PAGE_GAP;

    // 1. insert_space overflowing pages updates later questions' premise page/region/fingerprint
    //    and moves loose items in the 1500..1514 bottom band to the next page.
    let mut n = Note::blank(501, "premise shift", INK);
    n.pages.push(Page::default());
    n.pages[1].back = Some(77);
    n.pages[1].text = Some(PageText {
        spans: vec![SpanText {
            text: "2x + 1 = 9".into(),
            region: smartnotes::draw::rect(60.0, 120.0, 200.0, 32.0),
        }],
        fingerprint: 0x1234_5678,
    });
    n.questions.push(Question {
        frame: smartnotes::draw::rect(40.0, 1200.0, 600.0, 260.0),
        alive: true,
        script: None,
        completed: false,
        formatted: false,
        premise: None,
        division: None,
        auto: false,
    });
    n.questions.push(Question {
        frame: smartnotes::draw::rect(40.0, page_step + 100.0, 600.0, 260.0),
        alive: true,
        script: None,
        completed: false,
        formatted: false,
        premise: None,
        division: None,
        auto: false,
    });
    n.set_premise(1, 0).expect("set premise on page 1");
    assert!(n.valid_premise(1).is_some());
    // Loose item sitting at y = 1480 (so after +30 shift it lands at 1510, in 1500..1514).
    let loose_id = n.place(Item::ink(
        vec![Point { x: 100.0, y: 1480.0, r: 2.0 }, Point { x: 200.0, y: 1480.0, r: 2.0 }],
        Nib::Ball,
        INK,
    ));
    let pages_before = n.pages.len();
    n.insert_space(0, 1100.0, 300.0, None, false);
    assert!(n.pages.len() > pages_before, "overflow inserted a page");
    assert!(n.valid_premise(1).is_some(), "premise on shifted later page must remain valid");
    assert!(n.items()[loose_id].bounds.y >= page_step, "loose item moved cleanly to the next page, not stranded in gap");

    // 2. arrange keeps cross-page question strokes attached when both pages move together.
    let mut m = Note::blank(502, "cross page", INK);
    m.pages.push(Page::default());
    m.pages.push(Page::default());
    m.questions.push(Question {
        frame: smartnotes::draw::rect(40.0, page_step + 1200.0, 600.0, 500.0),
        alive: true,
        script: None,
        completed: false,
        formatted: false,
        premise: None,
        division: None,
        auto: false,
    });
    let mut cross = Item::ink(
        vec![Point { x: 100.0, y: 2.0 * page_step + 80.0, r: 2.0 }, Point { x: 200.0, y: 2.0 * page_step + 80.0, r: 2.0 }],
        Nib::Ball,
        INK,
    );
    cross.question = Some(0);
    let cid = m.place(cross);
    // Drop page 0: pages 1 and 2 both shift up by 1 page.
    m.arrange(&[Some(1), Some(2)]);
    assert_eq!(m.items()[cid].question, Some(0), "cross-page stroke stays attached to its question");
}

#[test]
fn empty_trash_from_settings_never_bypasses_pin_or_panics_on_resume() {
    use smartnotes::model::Note;
    use smartnotes::settings::Topic;
    use smartnotes::theme::INK;

    // Case 1: [trashed, live unlocked, PIN-locked]. Opening settings from live note (index 1)
    // and emptying trash removes index 0, shifting PIN-locked note into index 1.
    // Back must return to the original live note, NEVER the PIN-locked note.
    let dir = folder("came-pin-bypass");
    let mut app = App::load(1200.0, 750.0, 2.0, &dir);
    app.notes.clear();
    let mut n0 = Note::blank(10, "trashed", INK);
    n0.trashed = Some(1);
    let n1 = Note::blank(11, "live-unlocked", INK);
    let n2 = Note::blank(12, "secret-locked", INK);
    app.notes.extend([n0, n1, n2]);
    let mut d = Desk::of(app, |_| {});
    d.app.tap(Hit::LockNote(2));
    d.write("12341234");
    assert!(d.app.shelf.prefs.pin.is_some() && d.app.notes[2].locked);
    d.app.open(1);
    assert_eq!(d.app.note().unwrap().id, 11);
    d.app.tap(Hit::Settings(Topic::Ai));
    assert_eq!(d.app.screen, Screen::Settings);
    d.app.tap(Hit::Settings(Topic::Backup));
    d.app.tap(Hit::EmptyTrash);
    assert_eq!(d.app.notes.len(), 2);
    // Returning from Settings must open note 11 (now at index 0), never locked note 12 (now at index 1).
    assert!(d.app.back());
    assert_eq!(d.app.note().map(|n| n.id), Some(11), "must return to the original unlocked note, never the shifted locked note");

    // Case 2: [trashed, live]. Emptying trash shrinks notes.len() to 1; show() must not panic OOB.
    d.app.notes.clear();
    let mut t0 = Note::blank(20, "trashed2", INK);
    t0.trashed = Some(1);
    let live = Note::blank(21, "live2", INK);
    d.app.notes.extend([t0, live]);
    d.app.open(1);
    d.app.tap(Hit::Settings(Topic::Backup));
    d.app.tap(Hit::EmptyTrash);
    assert_eq!(d.app.notes.len(), 1);
    d.app.hide();
    d.app.show();
    assert!(d.app.back());
    assert_eq!(d.app.note().map(|n| n.id), Some(21));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn concurrent_explainer_save_is_refused_while_first_save_is_pending() {
    use smartnotes::app::Ask;
    use smartnotes::settings::Topic;

    let dir = folder("explainer-concurrent-save");
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    let mut d = Desk::of(app, |_| {});
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: "https://a.example.com".into(),
        model: "model-a".into(),
        key_saved: true,
        key_from_environment: false,
    });
    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.3);

    // Save #1: change URL to B (sets explainer_pending and explainer_before = A).
    d.app.tap(Hit::ExplainerEndpoint);
    for _ in 0..40 {
        d.app.key('\u{8}');
    }
    d.write("https://b.example.com");
    d.app.key('\n');
    let _ = std::mem::take(&mut d.app.asks);
    d.app.tap(Hit::ExplainerSaveSettings);
    let asks1 = std::mem::take(&mut d.app.asks);
    assert!(asks1.iter().any(|a| matches!(a, Ask::ExplainerSave(_))), "first save is queued");

    // Save #2 while Save #1 is still in flight: must be refused without overwriting explainer_before.
    d.app.tap(Hit::ExplainerEndpoint);
    for _ in 0..40 {
        d.app.key('\u{8}');
    }
    d.write("https://c.example.com");
    d.app.key('\n');
    d.app.tap(Hit::ExplainerKey);
    d.write("secret-k2");
    d.app.key('\n');
    d.app.tap(Hit::ExplainerSaveSettings);
    d.app.tap(Hit::ExplainerRemoveKey);
    let asks2 = std::mem::take(&mut d.app.asks);
    assert!(
        !asks2.iter().any(|a| matches!(a, Ask::ExplainerSave(_))),
        "second save/remove while first is pending must be refused"
    );

    // When Save #1 fails, core rolls back cleanly to A (never unconfirmed B or C).
    d.app.explainer_saved(false);
    assert_eq!(d.app.explainer_settings().base_url, "https://a.example.com");
    assert!(d.app.explainer_settings().key_saved);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn palm_cancel_pointer_does_not_abort_active_stylus_stroke() {
    let mut d = Desk::new();
    let before = d.ink();

    // Stylus (id=0) starts writing.
    d.send(0, Kind::Pen, Phase::Down, 300.0, 300.0);
    d.send(0, Kind::Pen, Phase::Move, 360.0, 310.0);
    // Palm (id=1) touches down and Android sends FLAG_CANCELED for pointer 1 only.
    d.send(1, Kind::Finger, Phase::Down, 500.0, 500.0);
    d.send(1, Kind::Finger, Phase::Cancel, 500.0, 500.0);
    // Stylus finishes the stroke.
    d.send(0, Kind::Pen, Phase::Move, 440.0, 320.0);
    d.send(0, Kind::Pen, Phase::Up, 440.0, 320.0);
    d.app.frame(d.t);

    assert_eq!(d.ink(), before + 1, "cancelling a palm pointer must not cancel the active stylus stroke");
}

#[test]
fn cyclic_folders_and_overflow_trashed_timestamp_never_hang_or_delete() {
    use smartnotes::model::Note;
    use smartnotes::store::{self, Folder, Shelf};
    use smartnotes::theme::INK;
    let dir = folder("cyclic-folders-sweep");
    std::fs::create_dir_all(&dir).unwrap();
    let mut shelf = Shelf::default();
    shelf.prefs.keep = 30;
    shelf.folders.push(Folder { id: 1, name: "Root".into(), color: INK, parent: None });
    shelf.folders.push(Folder { id: 1, name: "Loop".into(), color: INK, parent: Some(1) });
    let mut n = Note::blank(5, "corrupt-trash-ts", INK);
    n.trashed = Some(u64::MAX);
    store::save_shelf(&dir, &shelf).unwrap();
    store::save_note(&dir, &n).unwrap();

    // Load must not panic or destroy the note with trashed = u64::MAX.
    let mut app = App::load(1200.0, 750.0, 2.0, &dir);
    assert_eq!(app.notes.len(), 1, "overflowing trashed timestamp must not delete the note");
    // Even if duplicate cyclic folders are injected into shelf in memory, rendering library must terminate.
    app.shelf.folders.push(Folder { id: 1, name: "LoopInMem".into(), color: INK, parent: Some(1) });
    app.frame(0.1);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn clipboard_picture_and_shared_clip_survive_note_or_clip_deletion() {
    use smartnotes::model::{Body, Clip, Item, Note};
    use smartnotes::store;
    use smartnotes::theme::INK;

    let dir = folder("clipboard-and-shared-clip");
    let mut app = App::load(1200.0, 750.0, 2.0, &dir);
    app.notes.clear();

    // Create note A with picture 70 and clip 80, save both files on disk.
    let mut a = Note::blank(1, "A", INK);
    a.items_mut().push(Item::new(Body::Picture(70), smartnotes::draw::rect(100.0, 100.0, 120.0, 120.0)));
    a.clips.push(Clip { id: 80, seconds: 3 });
    let mut b = Note::blank(2, "B", INK);
    b.clips.push(Clip { id: 80, seconds: 3 });
    store::save_note(&dir, &a).unwrap();
    store::save_note(&dir, &b).unwrap();
    let bmp = store::Bitmap { w: 2, h: 2, rgba: vec![200; 16] };
    store::save_picture(&dir, 70, &bmp).unwrap();
    std::fs::write(dir.join("clip-80.m4a"), b"audio-bytes").unwrap();
    std::fs::write(dir.join("clip-80.m4a.new"), b"audio-temp").unwrap();
    app.notes.extend([a, b]);

    // Copy picture 70 from note A to clipboard, then trash & permanently destroy note A.
    app.open(0);
    app.frame(0.1);
    app.tap(Hit::SelectAll);
    app.tap(Hit::Copy);
    app.go_home();
    app.notes[0].trashed = Some(1);
    app.tap(Hit::EmptyTrash);
    assert!(store::asset(&dir, 70).exists(), "clipboard picture must survive deletion of source note");
    assert!(dir.join("clip-80.m4a").exists(), "shared clip must survive deletion of note A");

    // Dropping clip 80 from remaining note B removes both clip-80.m4a and clip-80.m4a.new.
    app.open(0);
    app.tap(Hit::DropClipSure(0, 0));
    assert!(!dir.join("clip-80.m4a").exists());
    assert!(!dir.join("clip-80.m4a.new").exists());
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn lock_zoom_preserves_zoom_and_shows_unlock_button() {
    use smartnotes::settings::Set;
    let mut d = Desk::new();
    d.app.zoom(500.0, 300.0, 1.6);
    d.wait(0.1);
    let locked_z = d.app.scene.camera.zoom;
    assert!(locked_z > 1.2);
    assert!(d.app.place(Hit::Set(Set::Still)).is_none(), "no lock icon while unlocked");

    d.app.tap(Hit::Set(Set::Still));
    d.wait(0.1);
    assert!(d.app.shelf.prefs.still);
    assert!(d.app.place(Hit::Set(Set::Still)).is_some(), "top bar shows lock icon when zoom is locked");

    // Manual zoom, go_page, and look_at must preserve zoom when locked.
    d.app.zoom(500.0, 300.0, 0.5);
    assert!((d.app.scene.camera.zoom - locked_z).abs() < 1e-4);
    d.app.look_at(Some(0));
    d.wait(0.6);
    assert!((d.app.scene.camera.zoom - locked_z).abs() < 1e-4);
    d.app.look_at(None);
    d.wait(0.6);
    assert!((d.app.scene.camera.zoom - locked_z).abs() < 1e-4);

    // Tapping the top-bar lock button unlocks zoom again.
    d.press(Hit::Set(Set::Still));
    d.wait(0.1);
    assert!(!d.app.shelf.prefs.still);
    assert!(d.app.place(Hit::Set(Set::Still)).is_none());
    d.app.zoom(500.0, 300.0, 0.8);
    d.wait(0.1);
    assert!(d.app.scene.camera.zoom < locked_z * 0.9);
}

#[test]
fn horizontal_two_finger_zoom_starts_immediately_over_a_live_step() {
    let mut d = wrong_step_desk();
    let c = step_screen(&d, 2);
    let z0 = d.app.scene.camera.zoom;
    // Finger 0 lands on the live step, finger 1 beside it; moving horizontally
    // zooms immediately without waiting for an 18px single-finger drag threshold.
    pinch(&mut d, [c[0] - 20.0, c[1]], [c[0] - 80.0, c[1]], [c[0] + 20.0, c[1]], [c[0] + 80.0, c[1]], 6, 0.0);
    assert!(d.app.scene.camera.zoom > z0 * 1.25, "two-finger zoom started cleanly over LiveStep");
}

#[test]
fn forgiving_step_spread_opens_tip_even_beside_short_equation() {
    let mut d = wrong_step_desk();
    dismiss_step_tip(&mut d, 2);
    let c = step_screen(&d, 2);
    // Slightly diagonal spread positioned to the right of the equation inside the question frame.
    let x = c[0] + 180.0;
    pinch(&mut d, [x - 5.0, c[1] - 20.0], [x - 15.0, c[1] - 75.0], [x + 5.0, c[1] + 20.0], [x + 15.0, c[1] + 75.0], 6, 0.0);
    assert!(d.app.shown_live_tip().is_some(), "diagonal spread in question band opens the step tip");
}

#[test]
fn wrong_step_auto_opens_local_explanation_and_respects_dismissal() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.4);
    // Local explanation auto-opens with no tap and no network call.
    // #261's wording names the witness: "x = 5 fits one line but not the other".
    assert!(d.app.shown_live_tip().unwrap().contains("x = 5"));
    assert!(d.app.explain_consent().is_none());
    // Dismissing via pinch keeps it closed across a re-read of the same mistake.
    dismiss_step_tip(&mut d, 2);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]);
    d.app.read_due(&mut reader);
    assert_eq!(d.app.shown_live_tip(), None);
}

#[test]
fn wrong_step_has_no_consent_card_and_drags_equation_then_answer_then_closes() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=9")]);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.4);
    // No consent card or "Explain online" button on wrong math steps.
    assert!(d.app.shown_live_tip().is_some());
    assert!(d.app.explain_consent().is_none());
    assert_eq!(d.app.place(Hit::ExplainOnline), None);
    // Starts at Issue level (corrected equation hidden until dragged down).
    assert_eq!(d.app.place(Hit::LiveTipGhost(0, 1)), None);
    // Drag down on the wrong step -> expands to show corrected equation `2x=8`.
    let step = step_screen(&d, 1);
    d.send(1, Kind::Finger, Phase::Down, step[0], step[1]);
    d.send(1, Kind::Finger, Phase::Move, step[0], step[1] + 44.0);
    d.send(1, Kind::Finger, Phase::Up, step[0], step[1] + 44.0);
    d.wait(0.3);
    assert!(d.app.explain_consent().is_none());
    assert!(d.app.place(Hit::LiveTipGhost(0, 1)).is_some(), "corrected equation row revealed");
    assert_eq!(d.app.shown_live_equation(), Some("2x=8"));
    assert_eq!(d.app.shown_live_answer(), None);
    // Drag down on the corrected equation row -> reveals final answer `x = 4`.
    let ghost = d.find(Hit::LiveTipGhost(0, 1));
    d.send(1, Kind::Finger, Phase::Down, ghost[0], ghost[1]);
    d.send(1, Kind::Finger, Phase::Move, ghost[0], ghost[1] + 44.0);
    d.send(1, Kind::Finger, Phase::Up, ghost[0], ghost[1] + 44.0);
    d.wait(0.3);
    assert_eq!(d.app.shown_live_answer(), Some("x = 4"));
    // Drag up easily closes the tip (from the equation row itself).
    let ghost = d.find(Hit::LiveTipGhost(0, 1));
    d.send(1, Kind::Finger, Phase::Down, ghost[0], ghost[1]);
    d.send(1, Kind::Finger, Phase::Move, ghost[0], ghost[1] - 44.0);
    d.send(1, Kind::Finger, Phase::Up, ghost[0], ghost[1] - 44.0);
    d.wait(0.4);
    assert_eq!(d.app.shown_live_tip(), None);
}

#[test]
fn wrong_step_tip_is_quiet_until_a_tap_or_pull_on_the_line() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=9")]);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.4);
    let message = d.app.shown_live_tip().expect("the wrong step's tip is open").to_string();
    // At rest nothing is written under the line: no sentence, no labels,
    // no instructions, and no hit area over the empty paper.
    d.app.scene.text.record_text(true);
    d.app.resize(1200.0, 750.0, 2.0);
    d.wait(0.1);
    let words = d.app.scene.text.drawn_text().to_vec();
    assert!(!words.contains(&message), "no sentence at rest: {words:?}");
    assert!(
        !words.iter().any(|s| s == "Fix" || s == "Answer" || s.contains("Pull ") || s.contains("close")),
        "no labels or how-to text: {words:?}"
    );
    assert!(!words.iter().any(|s| s == "8"), "the fix 2x=8 waits: {words:?}");
    assert_eq!(d.app.place(Hit::LiveTipCard(0, 1)), None, "empty paper stays paper");

    // A short pull on the line lets the fix show through without committing.
    let line = d.find(Hit::LiveStep(0, 1));
    d.app.scene.text.record_text(true);
    d.send(1, Kind::Finger, Phase::Down, line[0], line[1]);
    d.send(1, Kind::Finger, Phase::Move, line[0], line[1] + 14.0);
    d.wait(0.1);
    let words = d.app.scene.text.drawn_text().to_vec();
    assert!(words.iter().any(|s| s == "8"), "the fix 2x=8 peeks while pulling: {words:?}");
    d.send(1, Kind::Finger, Phase::Move, line[0], line[1]);
    d.send(1, Kind::Finger, Phase::Up, line[0], line[1]);
    d.wait(0.3);
    assert_eq!(d.app.shown_live_equation(), None, "letting go early keeps the tip as it was");
    assert!(d.app.shown_live_tip().is_some());

    // Taps on the line show one more level each, then close.
    d.app.tap(Hit::LiveStep(0, 1));
    d.wait(0.2);
    assert_eq!(d.app.shown_live_equation(), Some("2x=8"));
    assert_eq!(d.app.shown_live_answer(), None);
    d.app.scene.text.record_text(true);
    d.app.resize(1200.0, 750.0, 2.0);
    d.wait(0.1);
    let words = d.app.scene.text.drawn_text().to_vec();
    assert!(!words.contains(&message), "the fix shows without the sentence: {words:?}");
    d.app.tap(Hit::LiveTipCard(0, 1));
    d.wait(0.2);
    assert_eq!(d.app.shown_live_answer(), Some("x = 4"));
    assert!(d.app.wake().is_none(), "a settled tip draws nothing more");
    d.app.tap(Hit::LiveStep(0, 1));
    d.wait(0.5);
    assert_eq!(d.app.shown_live_tip(), None, "one more tap closes it");
    assert!(d.app.wake().is_none());
}

#[test]
fn freeform_blocks_reflexive_tautologies_and_keeps_contradiction_chains() {
    let mut cache = smartnotes::check::CheckCache::new();
    for tautology in ["6=6", "0=0", "x=x"] {
        let (states, _) =
            smartnotes::check::check_freeform_with_cache_and_deps(&["2x+6=14", tautology], &mut cache);
        assert_eq!(states.lines[0], LineState::Premise);
        assert!(
            matches!(states.lines[1], LineState::Wrong { .. }),
            "reflexive tautology {tautology} after 2x+6=14 must be Wrong, got {:?}",
            states.lines
        );
    }
    let (contra, _) =
        smartnotes::check::check_freeform_with_cache_and_deps(&["x+1=x", "1=0", "0=1"], &mut cache);
    assert_eq!(contra.lines, vec![LineState::Premise, LineState::Proven, LineState::Proven]);
}

#[test]
fn a_new_sum_in_a_box_is_judged_on_its_own() {
    use smartnotes::check::check;
    let page = ["12×3 = 36", "36+4 = 40", "1/3 ≈ 0.33"];
    assert_eq!(check(&page).lines, [LineState::Premise, LineState::Proven, LineState::Proven]);
    // A sum that is false stays wrong, and the true one below it recovers.
    let slip = check(&["12×3 = 36", "36+4 = 41", "41-1 = 40"]).lines;
    assert!(matches!(slip[1], LineState::Wrong { .. }), "{slip:?}");
    assert_eq!(slip[2], LineState::Recovered);
}

#[test]
fn the_last_line_of_checking_an_answer_is_not_wrong() {
    let freeform = |page: &[&str]| {
        let mut cache = smartnotes::check::CheckCache::new();
        smartnotes::check::check_freeform_with_cache_and_deps(page, &mut cache).0.lines.pop()
    };
    for page in [
        &["2x+6=14", "x=4", "2(4)+6=14", "14=14"][..],
        &["2x+6=14", "x=4", "14=14"],
        &["log_2(x)=3", "x=8", "3=3"],
        &["sqrt(x+1)=3", "x=8", "sqrt(9)=3", "3=3"],
    ] {
        assert_eq!(freeform(page), Some(LineState::Proven), "{page:?}");
        assert_eq!(smartnotes::check::check(page).lines.pop(), Some(LineState::Proven), "{page:?}");
    }
    // A value that no check came to still drops the equation.
    for page in [&["2x+6=14", "x=4", "6=6"][..], &["2x+6=14", "2(5)+6=14", "14=14"]] {
        assert!(matches!(freeform(page), Some(LineState::Wrong { .. })), "{page:?}");
    }
}

#[test]
fn work_that_shows_an_equation_has_no_solution_is_right() {
    let freeform = |page: &[&str]| {
        let mut cache = smartnotes::check::CheckCache::new();
        smartnotes::check::check_freeform_with_cache_and_deps(page, &mut cache).0.lines
    };
    for page in [
        &["2x-5=2x+3", "-5=3"][..],
        &["3x-6=3(x-5)", "3x-6=3x-15", "0=-9"],
        &["(x+3)/(x+5)=1", "x+3=x+5", "3=5"],
        &["sqrt(x+4)=sqrt(x+1)", "x+4=x+1", "4=1"],
        &["2^(x+1)=2^(x+3)", "x+1=x+3"],
    ] {
        for lines in [freeform(page), smartnotes::check::check(page).lines] {
            assert_eq!(lines[0], LineState::Premise, "{page:?}");
            assert!(lines[1..].iter().all(|s| *s == LineState::Proven), "{page:?}: {lines:?}");
        }
    }
    // The exercise under it starts afresh.
    let next = freeform(&["2x-5=2x+3", "-5=3", "2x+6=14", "x=4", "x=5"]);
    assert_eq!(next[2..4], [LineState::Premise, LineState::Proven]);
    assert!(matches!(next[4], LineState::Wrong { .. }), "{next:?}");
    // An equation that has a solution, or a sum beside the work, excuses nothing.
    for page in [&["2x+6=14", "x+1=x+3"][..], &["2x+6=14", "-5=3"], &["1/(x-1)=1/(x+2)", "2+2=5"]] {
        assert!(matches!(freeform(page)[1], LineState::Wrong { .. }), "{page:?}");
    }
}

#[test]
fn invisible_auto_region_stays_hidden_from_worksheet_header_and_helper_ui() {
    let mut d = Desk::new();
    d.app.reader_available();
    // Write ink on a blank note to create an invisible auto freeform region.
    let (a, b) = (screen(&d, 160.0, 140.0), screen(&d, 320.0, 180.0));
    d.path(Kind::Pen, &[a, b]);
    d.wait(0.2);

    let n = d.app.note().unwrap();
    assert_eq!(n.questions.len(), 1);
    assert!(n.questions[0].auto);
    assert!(!n.worksheet(), "blank note with auto region is not a worksheet");
    assert_eq!(n.number(0), 0, "invisible auto region has no visible question number");
    assert_eq!(
        d.app.place(Hit::Question(0)),
        None,
        "header bar must not show a question chip for an invisible auto region"
    );

    // Spark menu must not list the invisible auto region as "Question 1".
    d.press(Hit::Menu(Menu::Ai));
    assert_eq!(d.app.place(Hit::Question(0)), None);
    d.press(Hit::Menu(Menu::Ai));

    // Adding a manual box on page 2 gives it visible number 1 (not 2).
    if let Screen::Note(i) = d.app.screen {
        let manual = d.app.notes[i]
            .frame(smartnotes::draw::rect(80.0, smartnotes::model::STRIDE + 80.0, 400.0, 300.0))
            .expect("manual box on page 2");
        assert_eq!(d.app.notes[i].number(manual), 1);
        assert!(d.app.notes[i].worksheet());
    }
}

#[test]
fn freeform_multi_block_feedback_stays_isolated_per_column() {
    let mut d = Desk::new();
    d.app.reader_available();
    let draw_at = |d: &mut Desk, x: f32, y: f32, w: f32| {
        let (a, b) = (screen(d, x, y), screen(d, x + w, y + 44.0));
        d.path(Kind::Pen, &[a, b]);
    };
    draw_at(&mut d, 140.0, 140.0, 200.0); // idx 0: left  2x+6=14
    draw_at(&mut d, 520.0, 140.0, 200.0); // idx 1: right 3x-1=8
    draw_at(&mut d, 140.0, 220.0, 160.0); // idx 2: left  2x=8 (sits before idx 3 globally!)
    draw_at(&mut d, 520.0, 220.0, 160.0); // idx 3: right 3x=10 (wrong vs right column's 3x-1=8)
    d.wait(1.2);
    let batch = d.app.take_reader_batch().expect("four lines reach the reader");
    assert_eq!(batch.freeform_blocks.as_deref(), Some(&[0, 1, 0, 1][..]));
    assert!(d.app.finish_reader_batch(
        batch.id,
        vec![
            strong_read("2x+6=14"),
            strong_read("3x-1=8"),
            strong_read("2x=8"),
            strong_read("3x=10"),
        ],
    ));
    d.wait(0.4);
    // The auto-opened feedback for right-column idx 3 must derive its repair
    // from right-column idx 1 (`3x-1=8` -> `3x=9`), NOT left-column idx 2 (`2x=8`).
    assert!(d.app.shown_live_tip().is_some());
    assert_eq!(d.app.live_tip_answer(), Some("3x=9"));
}

#[test]
fn tip_drag_up_dismiss_never_pans_or_flings_canvas() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=9")]);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.4);
    assert!(d.app.shown_live_tip().is_some());

    // Drag down on wrong step to reveal corrected equation, then settle camera.
    let step = step_screen(&d, 1);
    d.send(1, Kind::Finger, Phase::Down, step[0], step[1]);
    d.send(1, Kind::Finger, Phase::Move, step[0], step[1] + 44.0);
    d.send(1, Kind::Finger, Phase::Up, step[0], step[1] + 44.0);
    d.wait(0.5);
    let cam_before = d.app.scene.camera;

    // Drag up past the close threshold (-22px) and keep moving up -100px across
    // multiple events before lifting: must close the tip with zero pan or fling.
    let ghost = d.find(Hit::LiveTipGhost(0, 1));
    d.send(1, Kind::Finger, Phase::Down, ghost[0], ghost[1]);
    d.send(1, Kind::Finger, Phase::Move, ghost[0], ghost[1] - 20.0);
    d.send(1, Kind::Finger, Phase::Move, ghost[0], ghost[1] - 32.0);
    d.send(1, Kind::Finger, Phase::Move, ghost[0], ghost[1] - 72.0);
    d.send(1, Kind::Finger, Phase::Move, ghost[0], ghost[1] - 120.0);
    d.send(1, Kind::Finger, Phase::Up, ghost[0], ghost[1] - 120.0);
    d.wait(0.6);
    assert_eq!(d.app.shown_live_tip(), None);
    let cam_after = d.app.scene.camera;
    assert!(
        (cam_after.x - cam_before.x).abs() < 0.5 && (cam_after.y - cam_before.y).abs() < 0.5,
        "drag-up dismiss must not pan or fling canvas: before={cam_before:?} after={cam_after:?}"
    );
}

#[test]
fn hardware_stylus_eraser_on_checked_line_erases_even_under_lasso_tool() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=9")]);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.4);
    let before = d.app.note().unwrap().live_items().count();
    // Switch active tool to Lasso; hardware stylus eraser must still erase ink
    // when starting directly on a checked Hit::LiveStep.
    d.press(Hit::Tool(Tool::Lasso));
    let step = step_screen(&d, 1);
    d.send(1, Kind::Eraser, Phase::Down, step[0], step[1]);
    d.send(1, Kind::Eraser, Phase::Move, step[0] + 40.0, step[1]);
    d.send(1, Kind::Eraser, Phase::Move, step[0] - 40.0, step[1]);
    d.send(1, Kind::Eraser, Phase::Up, step[0] - 40.0, step[1]);
    d.wait(0.2);
    let after = d.app.note().unwrap().live_items().count();
    assert!(
        after < before,
        "hardware Kind::Eraser over Hit::LiveStep under Tool::Lasso must erase ink ({before} -> {after})"
    );
}

#[test]
fn live_answer_refuses_mixed_numbers_in_the_main_read_or_an_alternative() {
    use smartnotes::check::CheckCache;
    use smartnotes::reader::{outcome_from_reads_cached, Read, TextFormat};

    for (format, mixed) in [
        (TextFormat::Exact, "2 1/2 + 1/2 ="),
        (TextFormat::Exact, "2\u{2009}1/2 + 1/2 ="),
        (TextFormat::Latex, r"2\,1/2 + 1/2 ="),
    ] {
        let reads = [
            strong_read(mixed),
            Read::sure_with_alternatives("10 + 1 =", vec![mixed.into()]),
            strong_read("12 × 4 ="),
            strong_read("x + 2 ="),
        ];
        let outcome = outcome_from_reads_cached(&reads, format, &mut CheckCache::new());
        assert_eq!(outcome.texts.len(), reads.len(), "every sample must reach live sums");
        assert_eq!(
            outcome.answers,
            [None, None, Some("48".into()), None],
            "don't join a mixed number's digits, even when the resulting wrong answer would agree with the main reading: {mixed}"
        );
    }
}

#[test]
fn live_answer_draws_on_boxed_question_when_enabled_and_survives_draw_live() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    d.app.shelf.prefs.live_sums = true;
    // Place a typed box right where line 0's answer would sit (just past x=240).
    d.app.notes.last_mut().unwrap().items_mut().push({
        let mut it = smartnotes::model::Item::new(
            Body::Words { text: "blocker".into(), size: 16.0, color: smartnotes::theme::INK, look: Default::default(), ticks: 0 },
            smartnotes::draw::rect(248.0, 65.0, 80.0, 32.0),
        );
        it.question = Some(0);
        it
    });
    d.app.set_read_pause(0.1);
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    // Line 0 (y=80) is blocked right past x=240;
    // line 1 (y=180) is clear to the right and should show "15".
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("6+7="), strong_read("12+3="), strong_read("x=4")]);
    assert!(d.app.read_due(&mut reader));
    d.app.scene.text.record_text(true);
    d.wait(0.2);
    let drawn = d.app.scene.text.drawn_text().to_vec();
    assert!(drawn.iter().any(|s| s == "15"), "expected live answer 15 on boxed line: {drawn:?}");
    assert!(!drawn.iter().any(|s| s == "13"), "blocked line must not draw 13: {drawn:?}");
    assert!(d.app.scene.live.shapes.is_empty(), "live answer must not live in scene.live where draw_live clears it");

    d.app.shelf.prefs.live_sums = false;
    d.app.scene.text.record_text(true);
    d.wait(0.2);
    assert!(!d.app.scene.text.drawn_text().iter().any(|s| s == "15"), "live answer hides when setting is off");
}

#[test]
fn live_answer_draws_on_freeform_page_when_enabled() {
    use smartnotes::model::{Note, Question};
    use smartnotes::reader::Fixture;
    use smartnotes::theme::INK;
    let mut d = Desk::with(|a| {
        let mut n = Note::blank(902, "freeform-live", INK);
        n.questions.push(Question {
            frame: smartnotes::draw::rect(20.0, 20.0, 700.0, 500.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
            auto: true,
        });
        a.notes.push(n);
        a.open(a.notes.len() - 1);
    });
    d.app.shelf.prefs.live_sums = true;
    d.app.set_read_pause(0.1);
    draw_line(&mut d, 120.0);
    let open = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&open, 0, &[strong_read("12+3=")]);
    assert!(d.app.read_due(&mut reader));
    d.app.scene.text.record_text(true);
    d.wait(0.2);
    let drawn = d.app.scene.text.drawn_text();
    assert!(drawn.iter().any(|s| s == "15"), "expected live answer 15 on freeform line: {drawn:?}");
}

#[test]
fn the_provider_list_says_what_each_needs_and_keeps_picks() {
    use smartnotes::app::Ask;
    use smartnotes::explainer::{ExplainerReply, ExplainerRequest, ExplainerSink, Transport};
    use smartnotes::settings::Topic;
    struct Catch(std::cell::RefCell<Option<ExplainerRequest>>);
    impl ExplainerSink for Catch {
        fn send(&self, request: ExplainerRequest) -> bool {
            *self.0.borrow_mut() = Some(request);
            true
        }
    }
    fn drawn(d: &mut Desk) -> Vec<String> {
        d.app.scene.text.record_text(true);
        // Same size, but it makes the page draw again.
        d.app.resize(1200.0, 750.0, 2.0);
        d.wait(0.1);
        let words = d.app.scene.text.drawn_text().to_vec();
        d.app.scene.text.record_text(false);
        words
    }
    fn saved(d: &mut Desk) -> smartnotes::app::ExplainerSave {
        d.app.tap(Hit::ExplainerSaveSettings);
        let save = std::mem::take(&mut d.app.asks)
            .into_iter()
            .find_map(|a| match a {
                Ask::ExplainerSave(s) => Some(s),
                _ => None,
            })
            .expect("Save goes to the shell");
        d.app.explainer_saved(true);
        save
    }
    let kilo = "https://api.kilo.ai/api/gateway";
    let app = App::load(1200.0, 750.0, 2.0, &folder("explainer-rail"));
    let mut d = Desk::of(app, |_| {});
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: kilo.into(),
        model: "kilo-auto/free".into(),
        key_saved: true,
        key_from_environment: false,
    });
    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.3);
    let words = drawn(&mut d);
    for want in ["In use · No key needed", "Needs a free key", "On this device", "Custom", "Saved"] {
        assert!(words.iter().any(|s| s == want), "{want:?} is on the page: {words:?}");
    }

    // Tapping the provider already shown keeps the model picked for it.
    d.app.tap(Hit::ExplainerPickModel(1));
    d.app.tap(Hit::ExplainerPreset(0));
    assert!(drawn(&mut d).iter().any(|s| s == "Not saved yet"), "an unsaved pick says so");
    let save = saved(&mut d);
    assert_eq!((save.base_url.as_str(), save.model.as_str()), (kilo, "kilo-auto/efficient"));

    // Another provider's draft never claims Kilo's key, and going back to
    // Kilo shows what is saved for it, key and model included.
    d.app.tap(Hit::ExplainerPreset(1));
    let words = drawn(&mut d);
    assert!(words.iter().any(|s| s == "Needed - tap to add"), "OpenRouter has no key yet: {words:?}");
    d.app.tap(Hit::ExplainerPreset(0));
    let words = drawn(&mut d);
    assert!(words.iter().any(|s| s == "kilo-auto/efficient"), "the saved model is back: {words:?}");
    assert!(words.iter().any(|s| s == "Saved"), "and so is the key: {words:?}");

    // A long model list shows a few rows, then more on request.
    d.app.tap(Hit::ExplainerLoadModels);
    let sink = Catch(std::cell::RefCell::new(None));
    d.app.pump_explainer(&sink);
    let request = sink.0.borrow_mut().take().expect("a catalog request");
    let ids: Vec<String> = (0..12).map(|k| format!(r#"{{"id":"vendor/model-{k}:free"}}"#)).collect();
    assert!(d.app.finish_explainer(
        request.id,
        ExplainerReply {
            status: 200,
            retry_after: None,
            body: format!(r#"{{"data":[{}]}}"#, ids.join(",")).into_bytes(),
            transport: Transport::None,
        },
    ));
    let words = drawn(&mut d);
    assert!(words.iter().any(|s| s == "Show 4 more"), "{words:?}");
    assert!(!words.iter().any(|s| s == "model-11"), "the last model waits: {words:?}");
    d.app.tap(Hit::ExplainerModelMore);
    let words = drawn(&mut d);
    assert!(words.iter().any(|s| s == "model-11"), "now every model is listed: {words:?}");
    assert!(!words.iter().any(|s| s.starts_with("Show ") && s.ends_with(" more")), "{words:?}");
    d.app.tap(Hit::ExplainerPickModel(11));
    assert_eq!(saved(&mut d).model, "vendor/model-11:free", "the exact wire slug is kept");

    // Custom starts from an empty address, not the listed provider's.
    d.app.tap(Hit::ExplainerCustom);
    d.write("https://llm.example.com/v1");
    d.app.key('\n');
    let words = drawn(&mut d);
    assert!(words.iter().any(|s| s == "Custom provider"), "{words:?}");
    assert_eq!(saved(&mut d).base_url, "https://llm.example.com/v1");
}

/// A model list goes out with the saved key only to the saved provider's
/// own address, and a model list that is retired or never answered never
/// leaves the list waiting or blocks the next one.
#[test]
fn model_lists_keep_the_key_home_and_never_get_stuck() {
    use smartnotes::explainer::{ExplainerReply, ExplainerRequest, ExplainerSink, Transport};
    use smartnotes::settings::Topic;
    struct Catch(std::cell::RefCell<Option<ExplainerRequest>>);
    impl ExplainerSink for Catch {
        fn send(&self, request: ExplainerRequest) -> bool {
            *self.0.borrow_mut() = Some(request);
            true
        }
    }
    let missing = || ExplainerReply { status: 404, retry_after: None, body: Vec::new(), transport: Transport::None };
    let kilo = "https://api.kilo.ai/api/gateway";
    let app = App::load(1200.0, 750.0, 2.0, &folder("explainer-key-home"));
    let mut d = Desk::of(app, |_| {});
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: kilo.into(),
        model: "kilo-auto/free".into(),
        key_saved: true,
        key_from_environment: false,
    });
    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.3);
    let sink = Catch(std::cell::RefCell::new(None));

    // Browsing another provider: its list is fetched with no key.
    d.app.tap(Hit::ExplainerPreset(1));
    d.app.tap(Hit::ExplainerLoadModels);
    d.app.pump_explainer(&sink);
    let other = sink.0.borrow_mut().take().expect("a catalog request");
    assert!(!other.url.starts_with(kilo), "{}", other.url);
    assert!(!other.with_key, "the saved key stays with the saved provider");
    d.app.finish_explainer(other.id, missing());

    // An address only typed gets no key either.
    d.app.tap(Hit::ExplainerCustom);
    d.write("https://llm.example.com/v1");
    d.app.key('\n');
    d.app.tap(Hit::ExplainerLoadModels);
    d.app.pump_explainer(&sink);
    let typed = sink.0.borrow_mut().take().expect("a catalog request");
    assert_eq!(typed.url, "https://llm.example.com/v1/models");
    assert!(!typed.with_key, "a typed address never gets the saved key");
    d.app.finish_explainer(typed.id, missing());

    // The saved provider's own list may carry its key.
    d.app.tap(Hit::ExplainerPreset(0));
    d.app.tap(Hit::ExplainerLoadModels);
    d.app.pump_explainer(&sink);
    let home = sink.0.borrow_mut().take().expect("a catalog request");
    assert!(home.url.starts_with(kilo) && home.with_key, "{}", home.url);

    // That list never answers: it gives up at its deadline, the app can go
    // idle, and the next list can be asked for.
    d.wait(30.0);
    assert_eq!(d.app.wake(), None, "nothing still waits on the lost list");
    d.app.tap(Hit::ExplainerLoadModels);
    d.app.pump_explainer(&sink);
    let again = sink.0.borrow_mut().take().expect("a new catalog request after the timeout");
    d.app.finish_explainer(again.id, missing());

    // A list asked for but not yet sent is retired with the key; the next
    // one still goes.
    d.app.tap(Hit::ExplainerLoadModels);
    d.app.tap(Hit::ExplainerRemoveKey);
    d.app.explainer_saved(true);
    d.app.pump_explainer(&sink);
    assert!(sink.0.borrow_mut().take().is_none(), "the retired list never reaches the shell");
    d.app.tap(Hit::ExplainerLoadModels);
    d.app.pump_explainer(&sink);
    assert!(sink.0.borrow_mut().take().is_some(), "a list can be asked for again");
}

/// A key typed for one address is never saved for another, however the
/// address was changed after it was typed.
#[test]
fn a_typed_key_is_saved_only_for_the_address_it_was_typed_for() {
    use smartnotes::settings::Topic;
    let dirpath = folder("explainer-key-origin");
    let app = App::load(1200.0, 750.0, 2.0, &dirpath);
    let mut d = Desk::of(app, |_| {});
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: "https://api.example.com".into(),
        model: "demo-model".into(),
        key_saved: false,
        key_from_environment: false,
    });
    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.3);
    let address = |d: &mut Desk, to: &str| {
        d.app.tap(Hit::ExplainerEndpoint);
        for _ in 0..60 {
            d.app.key('\u{8}');
        }
        d.write(to);
        d.app.key('\n');
    };
    address(&mut d, "https://a.example.com/v1");
    d.app.tap(Hit::ExplainerKey);
    d.write("key-for-a");
    d.app.key('\n');
    // The address moves on before Save: the key must not go with it.
    address(&mut d, "https://b.example.com/v1");
    let _ = std::mem::take(&mut d.app.asks);
    d.app.tap(Hit::ExplainerSaveSettings);
    let saves: Vec<_> = std::mem::take(&mut d.app.asks)
        .into_iter()
        .filter_map(|a| match a {
            smartnotes::app::Ask::ExplainerSave(s) => Some(s),
            _ => None,
        })
        .collect();
    assert_eq!(saves.len(), 1, "the address still saves");
    assert_eq!(saves[0].base_url, "https://b.example.com/v1");
    assert!(saves[0].key.is_none(), "the key typed for a.example.com is never saved for b.example.com");
    d.app.explainer_saved(true);

    // Typed again for this address, it saves.
    d.app.tap(Hit::ExplainerKey);
    d.write("key-for-b");
    d.app.key('\n');
    d.app.tap(Hit::ExplainerSaveSettings);
    let save = std::mem::take(&mut d.app.asks)
        .into_iter()
        .find_map(|a| match a {
            smartnotes::app::Ask::ExplainerSave(s) => Some(s),
            _ => None,
        })
        .expect("Save goes to the shell");
    assert_eq!(save.base_url, "https://b.example.com/v1");
    assert_eq!(save.key.as_deref(), Some("key-for-b"));

    // With a key saved for b.example.com, a key typed for it never goes
    // to c.example.com, and Save waits rather than leave no key at all,
    // however often it is tapped.
    d.app.explainer_saved(true);
    d.app.tap(Hit::ExplainerKey);
    d.write("another-key-for-b");
    d.app.key('\n');
    address(&mut d, "https://c.example.com/v1");
    let _ = std::mem::take(&mut d.app.asks);
    for _ in 0..2 {
        d.app.tap(Hit::ExplainerSaveSettings);
        assert!(
            !d.app.asks.iter().any(|a| matches!(a, smartnotes::app::Ask::ExplainerSave(_))),
            "nothing is saved and b.example.com keeps its key"
        );
    }
    assert!(d.app.explainer_settings().key_saved);

    // A key typed before any address is set belongs to the first one given.
    let fresh = folder("explainer-key-first-address");
    let mut e = Desk::of(App::load(1200.0, 750.0, 2.0, &fresh), |_| {});
    e.app.tap(Hit::Settings(Topic::Ai));
    e.wait(0.3);
    e.app.tap(Hit::ExplainerKey);
    e.write("early-key");
    e.app.key('\n');
    address(&mut e, "https://c.example.com/v1");
    e.app.tap(Hit::ExplainerModel);
    e.write("demo-model");
    e.app.key('\n');
    e.app.tap(Hit::ExplainerSaveSettings);
    let save = std::mem::take(&mut e.app.asks)
        .into_iter()
        .find_map(|a| match a {
            smartnotes::app::Ask::ExplainerSave(s) => Some(s),
            _ => None,
        })
        .expect("Save goes to the shell");
    assert_eq!(save.key.as_deref(), Some("early-key"));
    let _ = std::fs::remove_dir_all(&fresh);
    let _ = std::fs::remove_dir_all(&dirpath);
}

#[test]
fn undoing_reading_correction_drops_stale_verdict() {
    use smartnotes::check::LineState;
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    d.app.set_read_pause(0.1);
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=9"), strong_read("x=4")]);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.2);
    let before_fix = d.app.note().unwrap().line_states().get(&0).cloned().unwrap_or_default();
    assert!(!matches!(before_fix.get(1), Some(LineState::Proven)), "precondition: line 1 must not be Proven: {before_fix:?}");

    // Fix line 1 from misread "2x=9" to "2x=8" -> line 1 turns Proven.
    d.app.tap(Hit::LiveFix(0, 1));
    assert!(d.app.is_typing());
    d.app.key('\u{8}');
    d.write("8");
    d.app.key('\n');
    d.wait(0.2);
    let after_fix = d.app.note().unwrap().line_states().get(&0).cloned().unwrap_or_default();
    assert!(matches!(after_fix.get(1), Some(LineState::Proven)), "expected Proven after correction: {after_fix:?}");

    // Undo must drop the stale Proven verdict immediately and re-read cleanly.
    d.app.undo();
    assert!(d.app.note().unwrap().corrections.is_empty());
    assert!(
        d.app.note().unwrap().line_states().get(&0).is_none(),
        "stale verdicts must be dropped on undo of a reading correction"
    );
    assert!(!d.app.note().unwrap().line_texts.contains_key(&0));
    assert!(!d.app.note().unwrap().line_sigs.contains_key(&0));
    d.wait(0.2);
    assert!(d.app.read_due(&mut reader), "undo must re-queue and re-read the note");
    let after_undo = d.app.note().unwrap().line_states().get(&0).cloned().unwrap_or_default();
    assert_eq!(after_undo, before_fix, "undo re-read must restore the pre-fix verdict");

    // Redo restores the correction, clears cached verdicts, and re-reads back to Proven.
    d.app.redo();
    assert_eq!(d.app.note().unwrap().corrections.len(), 1);
    assert!(d.app.note().unwrap().line_states().get(&0).is_none());
    d.wait(0.2);
    assert!(d.app.read_due(&mut reader), "redo must re-queue and re-read the note");
    let after_redo = d.app.note().unwrap().line_states().get(&0).cloned().unwrap_or_default();
    assert!(matches!(after_redo.get(1), Some(LineState::Proven)), "expected Proven after redo re-read: {after_redo:?}");
}

#[test]
fn a_moved_reading_correction_can_be_edited_then_cleared() {
    let mut d = live_desk();
    d.app.tap(Hit::LiveFix(0, 1));
    assert!(d.app.is_typing());
    d.write("x=4");
    d.app.key('\n');
    let original = d.app.note().unwrap().corrections[0].clone();

    // Move the intact second line sideways within its question using the lasso.
    let c = d.app.scene.camera;
    let at = |x, y| [c.x + c.zoom * x, c.y + c.zoom * y];
    d.app.tool = Tool::Lasso;
    d.path(Kind::Pen, &[at(28.0, 158.0), at(255.0, 158.0), at(255.0, 201.0), at(28.0, 201.0), at(28.0, 160.0)]);
    d.drag(Kind::Pen, at(145.0, 180.0), at(195.0, 180.0));
    d.wait(0.3);

    d.app.tap(Hit::LiveFix(0, 1));
    assert!(d.app.is_typing());
    d.app.key('\u{8}');
    d.write("5");
    d.app.key('\n');
    let corrections = &d.app.note().unwrap().corrections;
    assert_eq!(corrections.len(), 1, "editing the moved line replaces its statement");
    assert_eq!(corrections[0].text, "x=5", "the moved line opens with its previous correction");
    assert_eq!(corrections[0].key, original.key);
    assert!(corrections[0].anchor[0] - original.anchor[0] > 1.0);

    d.app.tap(Hit::LiveFix(0, 1));
    for _ in "x=5".chars() {
        d.app.key('\u{8}');
    }
    d.app.key('\n');
    assert!(d.app.note().unwrap().corrections.is_empty(), "Clear cannot revive the old statement");
}

#[test]
fn full_screen_hides_the_header_and_back_brings_it_back() {
    let mut d = Desk::demo();
    assert!(d.app.place(Hit::Home).is_some(), "the header is there to begin with");
    d.app.tap(Hit::Full);
    d.wait(0.4);
    assert!(d.app.asks.iter().any(|a| matches!(a, Ask::Full(true))), "the shell is asked for full screen");
    assert_eq!(d.app.place(Hit::Home), None, "the header goes in full screen");
    // The one way out stays on screen.
    d.press(Hit::Full);
    d.wait(0.4);
    assert!(d.app.asks.iter().any(|a| matches!(a, Ask::Full(false))), "the shell is asked to leave full screen");
    assert!(d.app.place(Hit::Home).is_some(), "the header is back");

    // Back leaves full screen before it leaves the note.
    d.app.tap(Hit::Full);
    d.wait(0.4);
    assert!(d.app.back());
    d.wait(0.4);
    assert!(d.app.note().is_some(), "still in the note");
    assert!(d.app.place(Hit::Home).is_some(), "the header is back");

    // A new window is told again.
    d.app.asks.clear();
    d.app.shell_attached();
    d.wait(0.1);
    assert!(d.app.asks.iter().any(|a| matches!(a, Ask::Full(false))), "a new window hears full screen again");
}

#[test]
fn a_note_keeps_its_place_when_the_window_changes() {
    let mut d = Desk::new();
    for _ in 0..3 {
        d.app.tap(Hit::AddPage);
    }
    d.app.tap(Hit::GoPage(2));
    d.wait(1.0);
    d.app.zoom(600.0, 400.0, 2.0);
    d.wait(0.5);
    let c = d.app.scene.camera;
    let top = |d: &Desk| d.page(600.0, 80.0);
    let was = top(&d);

    // Coming back to the app sends the size again.
    d.app.resize(1200.0, 750.0, 2.0);
    d.wait(0.1);
    assert_eq!(d.app.scene.camera, c, "the view stays where it was");

    // Turned and back, or shared with another app and back.
    for (w, h) in [(750.0, 1200.0), (420.0, 750.0)] {
        d.app.resize(w, h, 2.0);
        d.wait(0.1);
        let [x, y] = d.page(w / 2.0, 80.0);
        assert!((x - was[0]).abs() < 0.5 && (y - was[1]).abs() < 0.5, "{w}: {:?} is at the top, not {was:?}", [x, y]);
        let zoomed = d.app.scene.camera.zoom / c.zoom;
        assert!(zoomed < 0.7, "a narrower window shows as much of the line: {zoomed}");
        d.app.resize(1200.0, 750.0, 2.0);
        d.wait(0.1);
        let back = top(&d);
        assert!((back[0] - was[0]).abs() < 0.5 && (back[1] - was[1]).abs() < 0.5, "{back:?} not {was:?}");
        assert!((d.app.scene.camera.zoom - c.zoom).abs() < 0.001);
    }
    // Minimised, it has no size for a while.
    d.app.resize(0.0, 0.0, 2.0);
    d.wait(0.1);
    d.app.resize(1200.0, 750.0, 2.0);
    d.wait(0.1);
    assert_eq!(top(&d), was);
    assert!(d.app.wake().is_none());
}

#[test]
fn full_screen_never_moves_the_page_under_a_stroke() {
    let mut d = Desk::new();
    d.send(1, Kind::Pen, Phase::Down, 400.0, 400.0);
    for i in 1..=20 {
        if i == 10 {
            d.app.toggle_full();
        }
        d.send(1, Kind::Pen, Phase::Move, 400.0 + i as f32 * 10.0, 400.0);
        d.app.frame(d.t);
    }
    d.send(1, Kind::Pen, Phase::Up, 600.0, 400.0);
    assert!(d.app.note().unwrap().items()[0].bounds.h < 10.0, "a level stroke is level");
}

#[test]
fn a_question_zoomed_to_is_framed_again_in_a_new_window() {
    let mut d = Desk::demo();
    d.app.look_at(Some(1));
    d.wait(1.0);
    let c = d.app.scene.camera;
    d.app.resize(1200.0, 750.0, 2.0);
    d.wait(0.1);
    assert_eq!(d.app.scene.camera, c);
    d.app.resize(700.0, 1100.0, 2.0);
    d.wait(0.5);
    let f = d.app.note().unwrap().questions[1].frame;
    let r = d.app.scene.camera.to_screen(f);
    assert!(r.x >= 0.0 && r.x + r.w <= 700.0 && r.y >= 64.0 && r.y + r.h <= 1100.0, "{r:?} is all on screen");
    assert!((r.x + r.w / 2.0 - 350.0).abs() < 1.0, "{r:?} is in the middle");
}

#[test]
fn leaving_full_screen_keeps_the_page_clear_of_the_header() {
    let mut d = Desk::new();
    let c = d.app.scene.camera;
    d.app.tap(Hit::Full);
    d.wait(0.4);
    d.app.scroll(600.0, 400.0, 0.0, 200.0);
    d.wait(0.4);
    assert!(d.app.scene.camera.y < c.y, "the page has the header's room");
    d.press(Hit::Full);
    d.wait(0.4);
    assert_eq!(d.app.scene.camera, c, "the top of the page is below the header again");
}

#[test]
fn reading_correction_refreshes_visible_live_answer_without_waiting_for_reader() {
    use smartnotes::reader::{Fixture, Read};
    let mut d = live_desk();
    d.app.shelf.prefs.live_sums = true;
    draw_line(&mut d, 280.0);
    let note = d.app.note().unwrap().clone();
    let reads = [
        Read::sure_with_alternatives("24+5=", vec!["24+6=".into()]).with_min_prob(1.0),
        strong_read("12+3="),
        strong_read("x=4"),
    ];
    let mut reader = Fixture::for_lines(&note, 0, &reads);
    assert!(d.app.read_due(&mut reader));
    d.app.scene.text.record_text(true);
    d.wait(0.2);
    assert!(d.app.scene.text.drawn_text().iter().any(|s| s == "15"));

    assert!(!d.app.scene.text.drawn_text().iter().any(|s| s == "29"));

    tap_live_line(&mut d, 0, 1);
    d.wait(0.4);
    d.press(Hit::LiveFix(0, 1));
    assert!(d.app.is_typing());
    for _ in "12+3=".chars() {
        d.app.key('\u{8}');
    }
    d.write("12+7=");
    d.app.key('\n');
    assert_eq!(d.app.note().unwrap().line_texts[&0][1], "12+7=");
    d.app.scene.text.record_text(true);
    d.wait(0.2);
    let drawn = d.app.scene.text.drawn_text();
    assert!(!drawn.iter().any(|s| s == "15"), "don't show the stale answer: {drawn:?}");
    assert!(!drawn.iter().any(|s| s == "29"), "do not turn an untouched ambiguous reading into an answer: {drawn:?}");
    assert!(drawn.iter().any(|s| s == "19"), "expected the corrected answer immediately: {drawn:?}");

    // New ink queues another read. The reader still disagrees with the
    // typed line, and its alternatives still govern the untouched line.
    draw_line(&mut d, 380.0);
    let note = d.app.note().unwrap().clone();
    let mut reads = reads.to_vec();
    reads.push(strong_read("x=4"));
    let mut reader = Fixture::for_lines(&note, 0, &reads);
    assert!(d.app.read_due(&mut reader));
    d.app.scene.text.record_text(true);
    d.wait(0.2);
    let drawn = d.app.scene.text.drawn_text();
    assert!(drawn.iter().any(|s| s == "19"), "the reader cannot overwrite the correction: {drawn:?}");
    assert!(!drawn.iter().any(|s| s == "29"), "the untouched reading remains ambiguous: {drawn:?}");
}

/// Types over what line `l` of the first question is read as, and saves.
fn fix_reading(d: &mut Desk, l: usize, was: &str, says: &str) {
    d.app.tap(Hit::LiveFix(0, l));
    assert!(d.app.is_typing());
    was.chars().for_each(|_| d.app.key('\u{8}'));
    d.write(says);
    d.app.key('\n');
}

fn first_states(d: &Desk) -> Vec<smartnotes::check::LineState> {
    d.app.note().unwrap().line_states().get(&0).cloned().unwrap_or_default()
}

/// A live note with three lines read as given, and the reader that did.
fn three_lines_read(reads: &[smartnotes::reader::Read]) -> (Desk, smartnotes::reader::Fixture) {
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let mut reader = smartnotes::reader::Fixture::for_lines(d.app.note().unwrap(), 0, reads);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.2);
    (d, reader)
}

#[test]
fn fixing_one_line_makes_no_other_reading_more_certain() {
    use smartnotes::reader::Read;
    // The first line is misread. The last one may be too: the reader is
    // unsure of it, so it stays grey whatever is typed over the first.
    let weak = LineState::Unsupported(StepError::WeakReading);
    let torn = LineState::Unsupported(StepError::AmbiguousReading);
    for (last, expected) in [
        (Read::sure("2x=3").with_min_prob(0.91), &weak),
        (Read::sure("2x=3"), &weak),
        (Read::sure_with_alternatives("2x=3", vec!["2x=8".into()]).with_min_prob(0.99), &torn),
        (Read::sure_with_alternatives("2x=8", vec!["2x=3".into()]).with_min_prob(0.99), &torn),
    ] {
        let (mut d, mut reader) = three_lines_read(&[strong_read("2x+6=1"), strong_read("x+3=7"), last.clone()]);
        fix_reading(&mut d, 0, "2x+6=1", "2x+6=14");
        let states = first_states(&d);
        assert_eq!(states[1], LineState::Proven, "{last:?}");
        assert_eq!(&states[2], expected, "on the spot: {last:?}");
        // The reader says the first line wrong again, and is still unsure.
        draw_line(&mut d, 380.0);
        assert!(d.app.read_due(&mut reader));
        let states = first_states(&d);
        assert_eq!(states[1], LineState::Proven, "{last:?}");
        assert_eq!(&states[2], expected, "read again: {last:?}");
        // Fixing a second line starts from the same readings.
        fix_reading(&mut d, 1, "x+3=7", "x+3 = 7");
        assert_eq!(&first_states(&d)[2], expected, "fixed again: {last:?}");
    }
    // A last line the reader is sure of is still marked wrong at once.
    let (mut d, _) = three_lines_read(&[strong_read("2x+6=1"), strong_read("x+3=7"), strong_read("2x=3")]);
    fix_reading(&mut d, 0, "2x+6=1", "2x+6=14");
    assert!(matches!(first_states(&d)[2], LineState::Wrong { .. }), "{:?}", first_states(&d));
}

#[test]
fn clearing_a_reading_correction_asks_the_reader_again() {
    let (mut d, mut reader) = three_lines_read(&[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")]);
    let good = [LineState::Premise, LineState::Proven, LineState::Proven];
    assert_eq!(first_states(&d), good);
    fix_reading(&mut d, 1, "2x=8", "2x=9");
    fix_reading(&mut d, 1, "2x=9", "");
    d.wait(0.3);
    assert!(d.app.read_due(&mut reader), "the cleared line is read again");
    assert_eq!(first_states(&d), good);
    d.wait(3.0);
    assert_eq!(d.app.wake(), None, "and then nothing more is due");
}

#[test]
fn leaving_the_note_never_saves_a_reading_nobody_typed() {
    let mut d = three_lines_read(&[strong_read("2x+6=14"), strong_read("2x=9"), strong_read("x=4")]).0;
    d.app.tap(Hit::LiveFix(0, 1));
    d.app.go_home();
    let i = d.app.notes.len() - 1;
    assert_eq!(d.app.notes[i].corrections, [], "the line was only looked at");
    // What was typed is kept, as leaving any other field keeps it.
    let mut d = three_lines_read(&[strong_read("2x+6=14"), strong_read("2x=9"), strong_read("x=4")]).0;
    d.app.tap(Hit::LiveFix(0, 1));
    d.app.key('\u{8}');
    d.write("8");
    d.app.go_home();
    assert_eq!(d.app.notes[i].corrections[0].text, "2x=8");
}

#[test]
fn a_reading_correction_stays_on_its_ink_wherever_the_ink_goes() {
    use smartnotes::draw::rect;
    use smartnotes::model::{Item, Note, Question};
    use smartnotes::theme::INK;
    let dir = folder("correction-moves");
    for seed in 0..12u32 {
        let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| {
            let id = 7000 + seed as u64;
            let mut n = Note::blank(id, "moves", INK);
            n.questions.push(Question { frame: rect(20.0, 20.0, 700.0, 500.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
            for (_, strokes) in smartnotes::hand::write("2x+6=14", 40.37, 120.0 + seed as f32 * 7.123, 48.0, seed) {
                for points in strokes.into_iter().filter(|p| !p.is_empty()) {
                    let mut item = Item::ink(points, Nib::Ball, INK);
                    item.question = Some(0);
                    n.items_mut().push(item);
                }
            }
            a.reader_available();
            a.notes.push(n);
            a.open(a.notes.len() - 1);
        });
        fix_reading(&mut d, 0, "", "2x+6=14");
        let said = |d: &Desk| {
            let n = d.app.note().unwrap();
            n.alive().filter(|&q| !n.questions[q].auto).map(|q| n.stated(q)).collect::<Vec<_>>()
        };
        let on = |pages: usize| vec![vec![Some("2x+6=14".to_owned())]; pages];
        // Pages put in front move the ink down by sums that round.
        for step in 0..3 {
            d.app.tap(Hit::PageBefore(0));
            assert_eq!(said(&d), on(1), "seed {seed}, {step} pages before");
        }
        // A copied page keeps it on both.
        d.app.tap(Hit::PageCopy(3));
        assert_eq!(said(&d), on(2), "seed {seed}, copied");
        // And the file holds what the page shows, twice over.
        for _ in 0..2 {
            d.app.save();
            let id = d.app.note().unwrap().id;
            d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| {
                let i = a.notes.iter().position(|n| n.id == id).unwrap();
                a.open(i);
            });
            assert_eq!(said(&d), on(2), "seed {seed}, reopened");
            assert_eq!(d.app.note().unwrap().corrections.len(), 1, "seed {seed}: one statement, not one per copy");
            d.app.tap(Hit::PageBefore(0));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_reading_correction_opens_and_closes_the_green_frame() {
    // Green shapes on screen once the box has settled: the reader's third
    // line, then what is typed over it.
    let green = |read: &str, typed: Option<&str>| {
        let (mut d, _) = three_lines_read(&[strong_read("d/dx(x^2)=2x"), strong_read("d/dx(x^3)=3x^2"), strong_read(read)]);
        d.wait(3.0);
        if let Some(typed) = typed {
            fix_reading(&mut d, 2, read, typed);
            d.wait(3.0);
        }
        d.app.scene.mid.shapes.iter().filter(|s| s.fill == smartnotes::theme::OK).count()
    };
    let (right, wrong) = ("d/dx(x^4)=4x^3", "d/dx(x^4)=4x^2");
    let (closed, open) = (green(right, None), green(wrong, None));
    assert!(closed > open, "a solved box is framed in green");
    assert_eq!(green(right, Some(wrong)), open, "a wrong step opens it");
    assert_eq!(green(wrong, Some(right)), closed, "a right one closes it");
}

#[test]
fn typing_an_unreadable_line_lets_the_lines_below_it_be_checked() {
    use smartnotes::reader::Read;
    let grey = |s: &LineState| matches!(s, LineState::Unsupported(_));
    // Nobody could read line 2, so line 3 was never read either.
    for (third, wrong) in [("x=5", true), ("x=4", false)] {
        let (mut d, mut reader) = three_lines_read(&[strong_read("2x+6=14"), Read::unsure(), strong_read(third)]);
        assert!(first_states(&d)[1..].iter().all(grey));
        fix_reading(&mut d, 1, "", "2x=8");
        assert_eq!(first_states(&d)[1], LineState::Proven, "the typed line is judged at once");
        assert!(grey(&first_states(&d)[2]), "{third} is not read yet");
        d.wait(0.3);
        assert!(d.app.read_due(&mut reader), "the lines below are asked for");
        let states = first_states(&d);
        assert_eq!(states[..2], [LineState::Premise, LineState::Proven]);
        assert_eq!(matches!(states[2], LineState::Wrong { .. }), wrong, "{third}: {states:?}");
        assert_eq!(states[2] == LineState::Proven, !wrong, "{third}: {states:?}");
        // The note says the same when it is opened again.
        d.app.reader_available();
        let i = d.app.notes.len() - 1;
        d.app.open(i);
        d.wait(2.0);
        assert!(d.app.read_due(&mut reader));
        assert_eq!(first_states(&d), states);
    }
    // Typing line 2 says nothing about a line 3 that is unsure or unread.
    for third in [Read::sure("x=5").with_min_prob(0.91), Read::unsure()] {
        let (mut d, mut reader) = three_lines_read(&[strong_read("2x+6=14"), Read::unsure(), third.clone()]);
        fix_reading(&mut d, 1, "", "2x=8");
        d.wait(0.3);
        assert!(d.app.read_due(&mut reader));
        assert!(grey(&first_states(&d)[2]), "{third:?}");
        d.wait(3.0);
        assert!(!d.app.read_due(&mut reader), "asked once, not for ever");
    }
}

#[test]
fn a_shell_reads_past_a_typed_line_and_a_reply_from_before_it_is_dropped() {
    use smartnotes::check::CheckCache;
    use smartnotes::reader::{outcome_from_batch_cached, Read, TextFormat};
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let first = d.app.take_reader_batch().expect("a batch");
    assert_eq!([0, 1, 2].map(|l| first.needs_read(l)), [true; 3]);
    // Typed while the batch is out: its reply knows nothing of the line.
    fix_reading(&mut d, 1, "", "2x=8");
    let before = first_states(&d);
    assert!(!d.app.finish_reader_batch(first.id, vec![strong_read("2x+6=14"), strong_read("2x=9"), strong_read("x=4")]));
    assert_eq!(first_states(&d), before);
    d.wait(0.5);
    let second = d.app.take_reader_batch().expect("read again");
    assert_eq!([0, 1, 2].map(|l| second.needs_read(l)), [true, false, true]);
    // The shell leaves the typed line out and reads on in its own notation.
    let reads = [strong_read("\\frac{4x}{2}+6=14"), Read::unsure(), strong_read("x=\\frac{8}{2}")];
    let outcome = outcome_from_batch_cached(&second, &reads, TextFormat::Latex, &mut CheckCache::new());
    assert_eq!(outcome.texts.len(), 3);
    assert_eq!(outcome.texts[1], "2x=8");
    assert!(d.app.apply_checked_batch(second.id, outcome));
    assert_eq!(first_states(&d), [LineState::Premise, LineState::Proven, LineState::Proven]);
    // Cleared while a batch is out: a reply made with it is dropped too.
    draw_line(&mut d, 380.0);
    let third = d.app.take_reader_batch().expect("new ink");
    fix_reading(&mut d, 1, "2x=8", "");
    assert!(!d.app.finish_reader_batch(third.id, vec![strong_read("2x+6=14"); 4]));
    d.wait(0.5);
    assert!(d.app.take_reader_batch().expect("read again").needs_read(1));
}
