use smartnotes::app::*;
use smartnotes::check::LineState;
use smartnotes::math::{
    ApplicationEvidence, Counterexample, DerivativeDomain, DerivativeEvidence, ExtremumKind,
    ProbabilityEvidence, Rational, TrigEvidence, TrigProof,
};
use smartnotes::model::{page_at, Body, Nib, State, STRIDE};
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
    /// Picks `h` from the menu on question `q`'s number.
    fn pick(&mut self, q: usize, h: Hit) {
        self.app.tap(Hit::Menu(Menu::Question(q)));
        self.wait(0.4);
        self.press(h);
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
    // The tools are gone, so nothing under the pen can be pressed by accident.
    assert_eq!(d.app.place(Hit::Tool(Tool::Eraser)), None);
    d.send(1, Kind::Pen, Phase::Move, x, y - 120.0);
    d.send(1, Kind::Pen, Phase::Up, x, y - 120.0);
    assert_eq!(d.ink(), 1);
    d.wait(2.0);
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

// ---- text ----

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
        Some(LineState::Unsupported(_))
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
    let Some(LineState::Wrong { counterexample }) = &states[2] else {
        panic!("a missing domain must be red: {states:?}");
    };
    assert!(
        matches!(
            counterexample.derivative_evidence(),
            Some(DerivativeEvidence::TrigDomain { at }) if at.turns() == Rational::ZERO
        ),
        "the exact missing-domain angle is named: {counterexample:?}"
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
    let hint = d.app.shown_hint().expect("the hint is showing").to_string();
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
    let hint = d.app.shown_hint().expect("the hint is showing").to_string();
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

#[test]
fn a_note_always_has_a_page() {
    let mut d = Desk::new();
    d.app.tap(Hit::PageGone(0));
    assert_eq!(d.app.note().unwrap().pages.len(), 1);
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

// ---- library ----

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
fn a_tag_section_shows_every_note_that_wears_that_tag() {
    let mut d = Desk::with(|_| {});
    d.app.notes[2].tags = vec!["beta".into(), "alpha".into()];
    d.app.notes[3].tags = vec!["alpha".into(), "alpha".into()];
    d.app.notes[4].tags = vec!["alpha".into()];
    // The drawer numbers its tag rows from the same sorted list the section
    // is indexed by, so 0 is `alpha` and 1 is `beta`.
    assert_eq!(d.app.tags(), ["alpha", "beta"]);
    let shown = |d: &mut Desk, i: usize| {
        d.app.section = Section::Tag(i);
        let mut v = d.app.shown();
        v.sort_unstable();
        v
    };
    assert_eq!(shown(&mut d, 0), [2, 3, 4]);
    assert_eq!(shown(&mut d, 1), [2]);
    // A note in the trash leaves the tag it wore, and the row stays.
    d.app.section = Section::Tag(0);
    d.app.tap(Hit::Trash(3));
    assert_eq!(shown(&mut d, 0), [2, 4]);
    assert_eq!(d.app.tags(), ["alpha", "beta"]);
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
fn a_truncated_or_empty_note_file_is_set_aside_not_overwritten() {
    // A save cut short, or a file emptied on disk: the bytes are set
    // aside exactly as they were, and the other notes still open.
    let dir = folder("truncated-note");
    App::load(1200.0, 750.0, 2.0, &dir);
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "bin"))
        .collect();
    files.sort();
    assert!(files.len() >= 3, "the samples saved their note files: {}", files.len());
    let id_of = |p: &Path| p.file_stem().unwrap().to_string_lossy().strip_prefix("note-").unwrap().parse::<u64>().unwrap();
    let (cut_path, empty_path) = (files[0].clone(), files[1].clone());
    let kept_id = id_of(&files[2]);
    let whole = std::fs::read(&cut_path).unwrap();
    let truncated = whole[..whole.len() / 2].to_vec();
    std::fs::write(&cut_path, &truncated).unwrap();
    std::fs::write(&empty_path, b"").unwrap();
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    assert_eq!(std::fs::read(cut_path.with_extension("unreadable")).unwrap(), truncated, "the truncated bytes survive whole");
    assert!(!cut_path.exists(), "and are out of the way, not read again next time");
    assert_eq!(std::fs::read(empty_path.with_extension("unreadable")).unwrap(), b"", "the empty file is kept too");
    assert!(!empty_path.exists());
    assert!(app.notes.iter().any(|n| n.id == kept_id), "the other notes still open");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_failed_save_keeps_the_old_file_and_says_so() {
    // The save writes a fresh file then renames it over the old one.
    // Block the fresh file and the save must fail without touching
    // the old one, stay unsaved, say so, and land on the retry.
    let dir = folder("failed-save");
    let mut app = App::load(1200.0, 750.0, 2.0, &dir);
    let i = 0;
    let id = app.notes[i].id;
    let path = dir.join(format!("note-{id}.bin"));
    let before = std::fs::read(&path).unwrap();
    app.notes[i].name = "Changed offline".into();
    app.notes[i].unsaved = true;
    let blocked = path.with_extension("new");
    std::fs::create_dir_all(&blocked).unwrap();
    app.save();
    assert_eq!(app.shown_toast(), Some("Couldn't save. Is the tablet full?"));
    assert!(app.notes[i].unsaved, "still unsaved, so the next save retries it");
    assert_eq!(std::fs::read(&path).unwrap(), before, "the file on disk is untouched");
    std::fs::remove_dir_all(&blocked).unwrap();
    app.save();
    assert!(!app.notes[i].unsaved, "the retry saves");
    let again = App::load(1200.0, 750.0, 2.0, &dir);
    assert!(again.notes.iter().any(|n| n.id == id && n.name == "Changed offline"), "the retried save landed");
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
    // Loose ink is read without a box now; this test is about the boxed
    // flow alone, so the automatic check stays off here.
    d.app.shelf.prefs.auto_check = false;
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
    let k = d.app.note().unwrap().items().iter().position(|i| i.alive && matches!(i.body, Body::Words { .. })).unwrap();
    // The mark stands past the line as it is set, and takes the tap.
    let [x, y] = d.app.place(Hit::Word(k, 2)).expect("the mark shows");
    d.tap(x, y);
    assert_eq!(d.app.shown_hint(), Some("Check the arithmetic on the right side."));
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
    assert_eq!(d.app.shown_hint(), Some("Check the arithmetic on the right side."));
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
    assert_eq!(d.app.shown_hint(), Some("Check the arithmetic on the right side."));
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
fn typed_wrong_calculus_claims_open_exact_evidence_without_a_prior_line() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("lim_{x->1} (x+1) = 3\nd/dx (x^2) = 3x\nint_0^1 x^2 dx = 1/2");
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    let expected = [
        "Not the limit: the limit is 2, not 3. It is defined at x = 1, so it is continuous there.",
        // One proved change puts this right, so where to look comes first.
        "Check which derivative rule fits on the right side.",
        "Not the integral: the integral is 1/3, not 1/2.",
    ];
    for (para, want) in expected.iter().enumerate() {
        assert!(
            matches!(d.app.paragraph_state(0, para), Some(LineState::Wrong { .. })),
            "paragraph {para} is proven wrong on its own"
        );
        d.app.tap(Hit::Word(0, para));
        assert_eq!(d.app.shown_hint(), Some(*want), "paragraph {para} explains itself");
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
    assert_eq!(d.app.shown_hint(), Some("Check the arithmetic on the right side."));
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
    assert_eq!(d.app.shown_hint(), Some("Check the arithmetic on the right side."));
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
    assert_eq!(d.app.shown_hint(), Some("Check the arithmetic on the right side."));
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

    d.app.tap(Hit::Menu(Menu::More));
    d.wait(0.4);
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
fn the_bar_steps_through_questions_only_while_one_is_in_front() {
    let mut d = Desk::demo();
    let all: Vec<usize> = d.app.note().unwrap().alive().collect();
    assert!(d.app.place(Hit::Menu(Menu::Question(all[0]))).is_none(), "nothing about questions is in the bar yet");
    d.press(Hit::Question(all[0]));
    d.wait(1.0);
    assert!(d.app.place(Hit::Focus(None)).is_none(), "and nothing sits over the page");
    // Next, next again, then nowhere further to go.
    for at in [1, 2] {
        d.press(Hit::Focus(Some(all[at])));
        d.wait(1.0);
        assert_eq!(d.app.focus, Some(all[at]));
        // Its own writing is in full colour.
        let f = d.app.note().unwrap().questions[all[at]].frame;
        let mut ink = d.app.scene.ink.shapes.iter().filter(|s| f.has(s.a[0], s.a[1])).peekable();
        assert!(ink.peek().is_some());
        assert!(ink.all(|s| s.fill == smartnotes::theme::INK));
    }
    d.press(Hit::Focus(Some(all[1])));
    d.wait(1.0);
    assert_eq!(d.app.focus, Some(all[1]));
    // Its number opens its menu, which has the way back out.
    d.press(Hit::Question(all[1]));
    d.wait(0.4);
    d.press(Hit::Focus(None));
    assert_eq!(d.app.focus, None);
}

#[test]
fn full_screen_leaves_the_page_and_one_pill() {
    let mut d = Desk::demo();
    let top = d.page(0.0, 64.0 + 16.0)[1];
    d.press(Hit::Full);
    d.wait(1.0);
    assert!(d.app.full);
    assert!(d.app.asks.iter().any(|a| matches!(a, smartnotes::app::Ask::Full(true))), "the window gives up its bars");
    for gone in [Hit::Home, Hit::Menu(Menu::More), Hit::Tool(Tool::Pen), Hit::Redo] {
        assert!(d.app.place(gone).is_none(), "{gone:?} is out of the way");
    }
    assert!((d.page(0.0, 16.0)[1] - top).abs() < 1.0, "the page keeps its place");
    assert!(d.app.wake().is_none(), "nothing moves once it settles");
    // The tool in use brings the tray up, and writing puts it away.
    d.press(Hit::Tools);
    d.wait(0.4);
    d.press(Hit::Tool(Tool::Marker));
    d.wait(0.4);
    d.app.tap(Hit::Dismiss);
    d.drag(Kind::Pen, [300.0, 300.0], [500.0, 400.0]);
    d.wait(2.0);
    assert!(d.app.place(Hit::Tool(Tool::Pen)).is_none());
    assert!(d.app.place(Hit::Undo).is_some(), "the pill is back");
    d.press(Hit::Full);
    d.wait(0.5);
    assert!(!d.app.full);
    assert!((d.page(0.0, 64.0 + 16.0)[1] - top).abs() < 1.0, "and keeps it on the way out");
    // Back leaves full screen before it leaves the note.
    d.press(Hit::Full);
    d.wait(0.5);
    d.app.back();
    assert!(!d.app.full && matches!(d.app.screen, Screen::Note(_)));
    // Where the system still takes taps, the pill stays above.
    let h = d.app.h;
    d.app.set_shut(56.0);
    d.press(Hit::Full);
    d.wait(0.5);
    assert!(d.app.place(Hit::Tools).unwrap()[1] + 26.0 <= h - 56.0);
    d.press(Hit::Tools);
    d.wait(0.5);
    assert!(d.app.place(Hit::Tool(Tool::Eraser)).unwrap()[1] + 20.0 <= h - 56.0);
    d.app.tap(Hit::Full);
    // Leaving the note never leaves the library without its bars.
    d.app.tap(Hit::Full);
    d.app.tap(Hit::Home);
    assert!(!d.app.full);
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
    // With hiding off, the bar stays put under the pen.
    d.app.tap(Hit::Set(Set::Hide));
    d.send(1, Kind::Pen, Phase::Down, 400.0, 300.0);
    d.wait(0.4);
    d.send(1, Kind::Pen, Phase::Up, 500.0, 300.0);
    d.press(Hit::Tool(Tool::Eraser));
    assert_eq!(d.app.tool, Tool::Eraser);
    // The pen's button erases at first, then selects once asked to.
    d.app.tap(Hit::Tool(Tool::Pen));
    d.drag(Kind::Pen, [400.0, 400.0], [500.0, 400.0]);
    d.wait(1.0);
    assert_eq!(d.ink(), 2);
    d.drag(Kind::Button, [450.0, 380.0], [450.0, 420.0]);
    assert_eq!(d.ink(), 1);
    d.app.tap(Hit::Set(Set::Button(Button::Select)));
    d.path(Kind::Button, &[[300.0, 200.0], [600.0, 200.0], [600.0, 350.0], [300.0, 350.0], [300.0, 210.0]]);
    assert_eq!(d.ink(), 1);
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
    assert!(!to.join("restore").exists());
    drop(app);
    assert_eq!(App::load(1200.0, 750.0, 2.0, &to).notes.len(), had + 1);
    std::fs::remove_dir_all(from).unwrap();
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
    // question has nowhere left to go there, so its box carries on to a
    // blank page and keeps the stroke.
    d.app.scroll(0.0, -1800.0);
    d.wait(0.1);
    let (a, b) = (screen(&d, 150.0, 1390.0), screen(&d, 150.0, 1550.0));
    d.drag(Kind::Pen, a, b);
    let (bounds, frames) = {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the drawn stroke");
        let s = &n.items()[item];
        assert!(s.alive, "the ink stays on the page");
        assert_eq!(s.question, Some(last), "the stroke stays in the question it was written in");
        assert!(s.middle()[1] < page_rect(1).y, "its middle never leaves page one");
        assert!(s.bounds.y < page_rect(1).y && s.bounds.bottom() > page_rect(1).y, "its end crosses onto page two");
        let f = n.questions[last].frame;
        assert_eq!((f.x, f.y, f.w), (frame.x, frame.y, frame.w), "the prompt stays where it is");
        assert!(f.bottom() >= s.bounds.bottom() + 110.0, "with room for the next line on the blank page");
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
    assert_eq!(n.items()[item].question, Some(last));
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
    for q in d.app.note().unwrap().alive().collect::<Vec<_>>() {
        d.app.look_at(Some(q));
        d.wait(1.0);
        assert!(d.app.place(Hit::Question(q)).is_some(), "compact card {q} can be tapped");
    }
    d.app.tap(Hit::GoPage(0));
    d.wait(1.0);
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
            "a stroke drawn through the print moves no other card"
        );
        assert!(
            n.alive().all(|q| q == first || !f.overlaps(&n.questions[q].frame)),
            "the grown card covers no neighbour"
        );
        (item, f)
    };
    d.app.undo();
    assert_eq!(d.app.note().unwrap().questions.iter().map(|q| q.frame).collect::<Vec<_>>(), before, "one undo takes back the stroke and its room");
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
    d.pick(q1, Hit::QuestionRoom(q1));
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
    let mut checked = 0;
    for n in &app.notes {
        for q in n.alive() {
            if let Some(grip) = smartnotes::room::grow_handle(n, q) {
                grips += 1;
                for o in n.alive().filter(|&o| o != q) {
                    checked += 1;
                    assert!(!n.questions[o].frame.overlaps(&grip), "grip of {q} over box {o}");
                }
            }
        }
    }
    assert!(grips > 0 && checked > 0, "the sample notes show grips over other boxes: {grips} grips, {checked} pairs");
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

/// A finger taps `at` and then drags from there, `by` dp down the page.
fn tap_and_drag(d: &mut Desk, at: [f32; 2], by: f32) {
    d.wait(1.0);
    d.send(3, Kind::Finger, Phase::Down, at[0], at[1]);
    d.send(3, Kind::Finger, Phase::Up, at[0], at[1]);
    d.wait(0.1);
    drag_slowly(d, at, by);
    d.wait(0.6);
}

/// A finger drags `by` dp down from `at`, stopping before it lifts.
fn drag_slowly(d: &mut Desk, [x, y]: [f32; 2], by: f32) {
    d.send(3, Kind::Finger, Phase::Down, x, y);
    for k in 1..=20 {
        d.send(3, Kind::Finger, Phase::Move, x, y + by * k as f32 / 20.0);
        d.wait(0.01);
    }
    d.wait(0.2);
    d.send(3, Kind::Finger, Phase::Up, x, y + by);
    d.app.frame(d.t);
}

/// The middle of a live line on screen.
fn step_middle(d: &Desk, l: usize) -> [f32; 2] {
    let line = d.app.note().unwrap().lines(0)[l];
    screen(d, (line.left + line.right) / 2.0, (line.top + line.bottom) / 2.0)
}

/// Brings the answer out from under a live line.
fn pull_step(d: &mut Desk, l: usize) {
    let at = step_middle(d, l);
    tap_and_drag(d, at, 120.0);
}

#[test]
fn spreading_on_a_wrong_step_shows_how_it_should_go_and_sends_nothing() {
    let mut d = wrong_step_desk();
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    let (cam, ink) = (d.app.scene.camera, d.ink());
    let c = step_screen(&d, 2);
    // A small spread says where to look and gives nothing away.
    pinch(&mut d, [c[0], c[1] - 35.0], [c[0], c[1] - 50.0], [c[0], c[1] + 35.0], [c[0], c[1] + 50.0], 6, 0.0);
    d.wait(0.6);
    assert_eq!(d.app.shown_steps(), Some(vec!["Check the arithmetic on the right side."]), "first where it slipped");
    // Spreading on shows the line it should have been.
    spread_on_step(&mut d, 2);
    d.wait(0.6);
    assert_eq!(d.app.shown_steps(), Some(vec!["Check the arithmetic on the right side.", "x=4"]), "then every step");
    assert_eq!(d.app.scene.camera.zoom, cam.zoom, "a claimed spread does not zoom");
    assert_eq!((d.app.scene.camera.x, d.app.scene.camera.y), (cam.x, cam.y), "and does not pan");
    assert_eq!(d.ink(), ink, "and writes no ink");
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong), "proof is untouched");
    assert!(!d.app.note().unwrap().solved(0));
    assert!(d.app.explain_consent().is_none() && d.app.shown_live_tip().is_none(), "the steps alone are shown");
    no_request(&mut d, &sink);
    d.wait(1.0);
    assert_eq!(d.app.wake(), None, "settled idle after opening");
}

#[test]
fn steps_unfold_with_the_fingers_and_fold_back_with_them() {
    let mut d = checked_step_desk(vec![strong_read("2(x-3)+4=10")]);
    let c = step_screen(&d, 0);
    let count = |d: &Desk| d.app.shown_steps().map_or(0, |s| s.len());
    let (zoom, start) = (d.app.scene.camera.zoom, 35.0);
    d.send(1, Kind::Finger, Phase::Down, c[0], c[1] - start);
    d.send(2, Kind::Finger, Phase::Down, c[0], c[1] + start);
    let go = |d: &mut Desk, from: f32, to: f32| {
        for k in 1..=10 {
            let span = from + (to - from) * k as f32 / 10.0;
            d.send(1, Kind::Finger, Phase::Move, c[0], c[1] - span);
            d.send(2, Kind::Finger, Phase::Move, c[0], c[1] + span);
            d.wait(0.01);
        }
    };
    let mut seen = vec![count(&d)];
    for (from, to) in [(35.0, 55.0), (55.0, 75.0), (75.0, 95.0), (95.0, 135.0)] {
        go(&mut d, from, to);
        seen.push(count(&d));
    }
    assert!(seen.windows(2).all(|w| w[0] <= w[1]), "spreading only ever shows more: {seen:?}");
    let all = *seen.last().unwrap();
    assert!(all >= 3, "fingers wide apart show every step: {seen:?}");
    assert!(seen.iter().any(|&n| n > 0 && n < all), "and some on the way: {seen:?}");
    assert_eq!(d.app.shown_steps().unwrap().last(), Some(&"x = 6"), "down to the answer");
    // The same fingers, closing, put them away again.
    go(&mut d, 135.0, 36.0);
    assert!(count(&d) < all, "closing takes steps back");
    d.send(1, Kind::Finger, Phase::Up, c[0], c[1] - 36.0);
    d.send(2, Kind::Finger, Phase::Up, c[0], c[1] + 36.0);
    d.wait(0.6);
    assert_eq!(d.app.shown_steps(), None, "let go where it began, nothing stays open");
    assert_eq!(d.app.scene.camera.zoom, zoom);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn steps_unfold_on_a_phone_where_fingers_reach_past_the_next_line() {
    let mut d = wrong_step_desk();
    d.app.resize(400.0, 800.0, 2.0);
    d.wait(0.6);
    let zoom = d.app.scene.camera.zoom;
    assert!(zoom < 0.7, "the page is small: {zoom}");
    let c = step_screen(&d, 2);
    assert!(c[1] - 35.0 < step_screen(&d, 1)[1], "the upper finger rests on a line above the one it is about");
    spread_on_step(&mut d, 2);
    d.wait(0.6);
    assert_eq!(d.app.shown_steps().and_then(|s| s.last().copied()), Some("x=4"));
    assert_eq!(d.app.scene.camera.zoom, zoom, "the page did not zoom");
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_calculus_question_unfolds_its_working() {
    let shown = |lines: &[&str], l: usize| {
        let mut d = checked_step_desk(lines.iter().map(|l| strong_read(*l)).collect());
        spread_on_step(&mut d, l);
        d.wait(0.6);
        assert_eq!(d.app.wake(), None, "settled idle");
        d.app.shown_steps().map(|s| s.iter().map(|s| s.to_string()).collect::<Vec<_>>())
    };
    // The line that asks is not yet a claim, so it has no mark of its own.
    let slope = shown(&["x^2+y^2=25", "dy/dx ="], 1).expect("the question unfolds");
    assert_eq!(slope, ["2x + 2y dy/dx = 0", "2y dy/dx = -2x", "dy/dx = -x/y"]);
    assert_eq!(shown(&["A=pi r^2", "dA/dt ="], 1).unwrap(), ["dA/dt = 2 pi r dr/dt"]);
    let limit = shown(&["lim_{x->0} sin(3x)/x ="], 0).expect("a limit unfolds");
    assert_eq!(limit.last().unwrap(), "= 3");
    // Once every step is on the page there is nothing more to show.
    assert_eq!(shown(&["A=pi r^2", "dA/dt =", "dA/dt = 2pi r dr/dt"], 1), None);
    // Words and scribbles are no question.
    assert_eq!(shown(&["hello there"], 0), None);
    let mut d = checked_step_desk(vec![strong_read("x^2+y^2=25"), strong_read("dy/dx =")]);
    d.app.look_at(Some(0));
    d.wait(1.0);
    assert_eq!(d.app.steps_left(), Some(3), "and its steps are counted");
}

#[test]
fn the_question_in_front_counts_the_steps_left() {
    // Nothing while no question is in front.
    let mut d = checked_step_desk(vec![strong_read("2(x-3)+4=10")]);
    assert_eq!(d.app.steps_left(), None);
    d.app.look_at(Some(0));
    d.wait(1.0);
    let all = d.app.steps_left().expect("a given equation counts every step");
    assert!(all >= 3, "{all}");
    assert_eq!(d.app.wake(), None, "the dots are still");
    let left = |lines: &[&str]| {
        let mut d = checked_step_desk(lines.iter().map(|l| strong_read(*l)).collect());
        d.app.look_at(Some(0));
        d.wait(1.0);
        d.app.steps_left()
    };
    // Any right way on brings it down, the shown one or not.
    assert_eq!(left(&["2x+6=14", "2x=8"]), Some(1));
    assert_eq!(left(&["2x+6=14", "x+3=7"]), Some(1));
    // Finished, wrong and unread say nothing.
    assert_eq!(left(&["2x+6=14", "2x=8", "x=4"]), None);
    assert_eq!(left(&["2x+6=14", "2x=20"]), None);
    assert_eq!(left(&["2x+6=14", "2x=8", "hello there"]), None);
    assert_eq!(left(&["sin(x)+cos(x)=1"]), None, "no proved way, no count");
}

#[test]
fn a_third_finger_puts_unfolding_steps_back() {
    let mut d = checked_step_desk(vec![strong_read("2(x-3)+4=10")]);
    let c = step_screen(&d, 0);
    d.send(1, Kind::Finger, Phase::Down, c[0], c[1] - 35.0);
    d.send(2, Kind::Finger, Phase::Down, c[0], c[1] + 35.0);
    for k in 1..=10 {
        d.send(1, Kind::Finger, Phase::Move, c[0], c[1] - 35.0 - 6.0 * k as f32);
        d.send(2, Kind::Finger, Phase::Move, c[0], c[1] + 35.0 + 6.0 * k as f32);
    }
    assert!(d.app.shown_steps().is_some());
    d.send(3, Kind::Finger, Phase::Down, c[0] + 80.0, c[1]);
    for id in 1..=3 {
        d.send(id, Kind::Finger, Phase::Up, c[0], c[1]);
    }
    d.wait(0.6);
    assert_eq!(d.app.shown_steps(), None);
    assert_eq!(d.app.wake(), None);
}

// ---- tap a line and drag it ----

#[test]
fn tapping_and_dragging_a_wrong_step_brings_out_the_correct_one() {
    let mut d = wrong_step_desk();
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    let (cam, ink) = (d.app.scene.camera, d.ink());
    pull_step(&mut d, 2);
    assert_eq!(d.app.live_tip_level(), Some(2), "straight to the answer");
    assert_eq!(d.app.shown_answer(), Some("x=4"));
    assert!(d.app.shown_live_tip().unwrap().contains("x = 5"), "with what went wrong");
    assert_eq!((d.app.scene.camera.x, d.app.scene.camera.y, d.app.scene.camera.zoom), (cam.x, cam.y, cam.zoom), "the page stays put");
    assert_eq!(d.ink(), ink, "and nothing is written");
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong), "nor is the verdict changed");
    no_request(&mut d, &sink);
    assert_eq!(d.app.wake(), None, "settled idle");
}

#[test]
fn tapping_and_dragging_a_right_step_says_what_was_done_and_where_it_leads() {
    let mut d = checked_step_desk(vec![strong_read("2x+6=14"), strong_read("2x=8")]);
    tap_live_line(&mut d, 0, 1);
    assert_eq!(d.app.shown_answer(), None, "a tap alone gives no answer away");
    pull_step(&mut d, 1);
    assert_eq!(d.app.shown_answer(), Some("x = 4"));
    assert_eq!(d.app.shown_live_tip(), Some("This step: Subtract 6 from both sides."));
    // The equation itself.
    pull_step(&mut d, 0);
    assert_eq!(d.app.shown_answer(), Some("x = 4"));
    assert_eq!(d.app.shown_live_tip(), Some("Start here: Subtract 6 from both sides."));
    assert_eq!(d.app.line_check(0, 0), Some(CheckState::Context), "the given line gains no verdict");
}

#[test]
fn a_drag_let_go_early_goes_back_to_what_was_there() {
    let mut d = wrong_step_desk();
    let at = step_middle(&d, 2);
    // Resting a finger on the line and then dragging does it too.
    let rest_and_drag = |d: &mut Desk, by: f32| {
        d.send(3, Kind::Finger, Phase::Down, at[0], at[1]);
        d.wait(0.35);
        for k in 1..=20 {
            d.send(3, Kind::Finger, Phase::Move, at[0], at[1] + by * k as f32 / 20.0);
            d.wait(0.01);
        }
        d.wait(0.2);
        d.send(3, Kind::Finger, Phase::Up, at[0], at[1] + by);
        d.wait(0.6);
    };
    rest_and_drag(&mut d, 30.0);
    assert_eq!(d.app.shown_live_tip(), None, "let go early, nothing stays");
    rest_and_drag(&mut d, 110.0);
    assert_eq!(d.app.shown_answer(), Some("x=4"), "drawn all the way, it does");
    // With the hint open, a drag down and back leaves the hint.
    let mut d = wrong_step_desk();
    tap_live_line(&mut d, 0, 2);
    let y = at[1];
    d.wait(1.0);
    d.send(3, Kind::Finger, Phase::Down, at[0], y);
    for by in [10.0, 20.0, 40.0, 60.0, 80.0] {
        d.send(3, Kind::Finger, Phase::Move, at[0], y + by);
    }
    assert_eq!(d.app.shown_answer(), Some("x=4"), "the answer comes with the finger");
    for by in [60.0, 40.0, 20.0, 5.0] {
        d.send(3, Kind::Finger, Phase::Move, at[0], y + by);
    }
    d.wait(0.2);
    d.send(3, Kind::Finger, Phase::Up, at[0], y + 5.0);
    d.wait(0.6);
    assert_eq!(d.app.shown_live_tip(), Some("Check the arithmetic on the right side."));
    assert_eq!(d.app.shown_answer(), None);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_plain_drag_on_a_line_still_scrolls() {
    let mut d = wrong_step_desk();
    let at = step_middle(&d, 2);
    let y = d.app.scene.camera.y;
    d.send(3, Kind::Finger, Phase::Down, at[0], at[1]);
    for k in 1..=10 {
        d.send(3, Kind::Finger, Phase::Move, at[0], at[1] - 12.0 * k as f32);
    }
    d.send(3, Kind::Finger, Phase::Up, at[0], at[1] - 120.0);
    d.wait(1.0);
    assert!(d.app.scene.camera.y < y - 60.0, "the page moved");
    assert_eq!(d.app.shown_live_tip(), None);
    // Nor does an unread line pull, however long it is held.
    use smartnotes::reader::Read;
    let mut d = checked_step_desk(vec![strong_read("2x+6=14"), Read::unsure()]);
    pull_step(&mut d, 1);
    assert_eq!(d.app.shown_answer(), None, "grey ink has no answer to give");
}

#[test]
fn a_second_finger_or_the_pen_takes_a_pull_away() {
    for kind in [Kind::Finger, Kind::Pen] {
        let mut d = wrong_step_desk();
        let at = step_middle(&d, 2);
        d.send(3, Kind::Finger, Phase::Down, at[0], at[1]);
        d.wait(0.35);
        for k in 1..=10 {
            d.send(3, Kind::Finger, Phase::Move, at[0], at[1] + 11.0 * k as f32);
        }
        assert_eq!(d.app.shown_answer(), Some("x=4"));
        d.send(4, kind, Phase::Down, at[0] + 90.0, at[1] + 200.0);
        d.send(4, kind, Phase::Move, at[0] + 130.0, at[1] + 200.0);
        d.send(4, kind, Phase::Up, at[0] + 130.0, at[1] + 200.0);
        d.send(3, Kind::Finger, Phase::Up, at[0], at[1] + 110.0);
        d.wait(4.0);
        assert_eq!(d.app.shown_live_tip(), None, "{kind:?}");
        assert_eq!(d.app.wake(), None, "{kind:?}");
    }
}

// ---- writing on lines ----

#[test]
fn dots_and_strokes_on_a_line_are_written() {
    let mut d = wrong_step_desk();
    let line = d.app.note().unwrap().lines(0)[2];
    // Adding a decimal point and a digit to a line already marked.
    let p = screen(&d, line.right + 3.0, line.bottom);
    let ink = d.ink();
    d.path(Kind::Pen, &[p, [p[0] + 0.5, p[1]]]);
    assert_eq!((d.ink(), d.app.shown_live_tip()), (ink + 1, None), "a dot beside the ink is a dot");
    let mut d = wrong_step_desk();
    let p = screen(&d, line.left + 20.0, (line.top + line.bottom) / 2.0);
    d.path(Kind::Pen, &[p, [p[0] + 60.0, p[1] + 4.0]]);
    assert_eq!(d.ink(), ink + 1, "a stroke across a marked line is a stroke");
    // While writing, a touch on the ink itself is a dot as well.
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let line = *d.app.note().unwrap().lines(0).last().unwrap();
    let ink = d.ink();
    let p = screen(&d, line.left, (line.top + line.bottom) / 2.0);
    d.path(Kind::Pen, &[p, p]);
    assert_eq!(d.ink(), ink + 1);
    // And the mark is always there to be tapped.
    let mut d = wrong_step_desk();
    let line = d.app.note().unwrap().lines(0)[2];
    let p = screen(&d, line.right + 18.0, (line.top + line.bottom) / 2.0);
    d.path(Kind::Pen, &[p, p]);
    assert!(d.app.shown_live_tip().is_some());
}

/// Tapping a question's number puts it in focus and opens its panel, so
/// help has to open there as well.
#[test]
fn lines_give_their_help_while_their_question_is_in_focus() {
    let texts = ["2x + 6 = 14", "2x = 8", "x = 5"];
    let (mut d, _) = panel_desk(&texts, &panel_states(&texts), false);
    open_panel(&mut d, 0);
    let cam = d.app.scene.camera;
    spread_on_step(&mut d, 2);
    assert!(d.app.shown_steps().is_some_and(|s| s.contains(&"x = 4")), "{:?}", d.app.shown_steps());
    pull_step(&mut d, 2);
    assert_eq!(d.app.shown_answer(), Some("x = 4"));
    assert_eq!(d.app.scene.camera.zoom, cam.zoom, "the page stays put");
    assert_eq!(d.app.focus, Some(0), "and the question stays in focus");
    assert_eq!(d.app.shown_question_panel(), Some(0), "with its panel open");
}

#[test]
fn closing_fingers_back_out_of_consent_one_level_at_a_time() {
    let mut d = wrong_step_desk();
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    pull_step(&mut d, 2);
    assert!(d.app.explain_consent().is_none(), "no consent beside the answer");
    let zoom = d.app.scene.camera.zoom;
    d.app.tap(Hit::ExplainOnline);
    let (host, preview) = d.app.explain_consent().expect("the button asks first");
    assert!(host.contains("explainer.example.com"), "consent names the destination: {host}");
    assert!(preview.contains("x=5"), "consent shows the exact step: {preview}");
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    no_request(&mut d, &sink);
    // One pinch-in hides only the consent layer, back to the evidence.
    pinch_on_step(&mut d, 2);
    assert!(d.app.explain_consent().is_none(), "pinching in hid consent");
    assert!(d.app.shown_live_tip().unwrap().contains("x = 5"), "the evidence remains");
    // A second pinch-in folds back to the located hint.
    pinch_on_step(&mut d, 2);
    assert_eq!(d.app.shown_live_tip(), Some("Check the arithmetic on the right side."), "pinching in again shows the located hint");
    // A third pinch-in closes the tip itself.
    pinch_on_step(&mut d, 2);
    d.wait(0.6);
    assert_eq!(d.app.shown_live_tip(), None, "pinching in again closed the tip");
    assert_eq!(d.app.scene.camera.zoom, zoom, "none of it zoomed");
    // Pinching in on a closed tip is ordinary zoom, opening nothing.
    pinch_on_step(&mut d, 2);
    assert!(d.app.scene.camera.zoom < zoom * 0.9, "a closing pinch on a closed tip zooms out");
    assert_eq!(d.app.shown_live_tip(), None);
    no_request(&mut d, &sink);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong), "proof never moved");
    d.wait(1.0);
    assert_eq!(d.app.wake(), None, "settled idle");
}

#[test]
fn reversing_a_step_spread_past_its_start_leaves_a_closed_tip_closed() {
    let mut d = wrong_step_desk();
    let c = step_screen(&d, 2);
    let zoom = d.app.scene.camera.zoom;
    reverse_step_pinch(&mut d, c, 80.0, 10.0);
    assert_eq!(d.app.scene.camera.zoom, zoom, "the spread claimed the gesture");
    assert!(d.app.shown_live_tip().is_none() && d.app.shown_steps().is_none(), "release ended pinched in");
}

#[test]
fn reversing_a_step_pinch_past_its_start_unfolds_instead() {
    let mut d = wrong_step_desk();
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    spread_on_step(&mut d, 2);
    d.wait(0.6);
    let all = d.app.shown_steps().unwrap().len();
    let c = step_screen(&d, 2);
    let zoom = d.app.scene.camera.zoom;
    reverse_step_pinch(&mut d, c, 8.0, 65.0);
    assert_eq!(d.app.scene.camera.zoom, zoom, "the inward pinch claimed the gesture");
    assert_eq!(d.app.shown_steps().map(|s| s.len()), Some(all), "release ended spread out, so every step is back");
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
fn spreading_between_proven_lines_opens_the_steps_between_and_pinching_folds_them() {
    let mut d = checked_step_desk(vec![strong_read("3(x-2)+4=13"), strong_read("x=5")]);
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    assert_eq!(d.app.line_check(0, 1), Some(CheckState::Proven));
    assert_eq!(d.app.line_check(0, 0), Some(CheckState::Context), "the first line is the given");
    let line = d.app.note().unwrap().lines(0)[1];
    let c = screen(&d, line.left + 60.0, line.top);
    let (cam, ink) = (d.app.scene.camera, d.ink());
    pinch(&mut d, [c[0], c[1] - 35.0], [c[0], c[1] - 95.0], [c[0], c[1] + 35.0], [c[0], c[1] + 95.0], 6, 0.0);
    assert_eq!(
        d.app.shown_steps(),
        Some(vec!["3x - 6 + 4 = 13", "3x - 2 = 13", "3x = 15"]),
        "the skipped steps open between the lines"
    );
    assert_eq!(d.app.scene.camera.zoom, cam.zoom, "a claimed spread does not zoom");
    assert_eq!(d.ink(), ink, "the between lines are drawn, never written");
    assert!(d.app.explain_consent().is_none());
    no_request(&mut d, &sink);
    d.wait(0.6);
    // The line's mark and its taps moved down with its ink; the line above stayed.
    let y = |d: &Desk, l| d.app.place(Hit::LiveStep(0, l)).expect("the line shows")[1] / d.app.scene.camera.zoom;
    let opened = (y(&d, 0), y(&d, 1));
    // Pinching back in across the same edge folds them away.
    pinch(&mut d, [c[0], c[1] - 35.0], [c[0], c[1] - 8.0], [c[0], c[1] + 35.0], [c[0], c[1] + 8.0], 6, 0.0);
    d.wait(0.6);
    assert_eq!(d.app.shown_steps(), None, "pinching in folded the between lines");
    d.wait(0.6);
    assert_eq!(y(&d, 0), opened.0);
    let room = opened.1 - y(&d, 1);
    assert!((120.0..320.0).contains(&room), "room for three steps: {room}");
    no_request(&mut d, &sink);
}

#[test]
fn a_proven_step_with_nothing_left_opens_its_tip_and_no_consent() {
    let mut d = checked_step_desk(vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")]);
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven));
    spread_on_step(&mut d, 2);
    assert!(d.app.shown_live_tip().is_some(), "a proven step's tip opens");
    assert_eq!(d.app.shown_steps(), None, "there are no steps left to show");
    d.wait(0.6);
    // No online level exists for a proven step: spreading is zoom again.
    let z = d.app.scene.camera.zoom;
    spread_on_step(&mut d, 2);
    assert!(d.app.scene.camera.zoom > z * 1.2, "spreading past the only level zooms");
    assert!(d.app.explain_consent().is_none(), "no consent for a proven step");
    assert!(d.app.shown_live_tip().is_some(), "zooming leaves the tip open");
    no_request(&mut d, &sink);
    // Pinching in still backs the local tip out.
    pinch_on_step(&mut d, 2);
    d.wait(0.6);
    assert_eq!(d.app.shown_live_tip(), None, "pinching in closed the proven tip");
    no_request(&mut d, &sink);
}

#[test]
fn sideways_and_off_step_spreads_still_zoom() {
    let sink = CountingExplainerSink(std::sync::Mutex::new(Vec::new()));
    let mut d = wrong_step_desk();
    let z = d.app.scene.camera.zoom;
    let c = step_screen(&d, 2);
    pinch(&mut d, [c[0] - 35.0, c[1]], [c[0] - 95.0, c[1]], [c[0] + 35.0, c[1]], [c[0] + 95.0, c[1]], 6, 0.0);
    assert!(d.app.scene.camera.zoom > z * 1.3, "a sideways spread zooms");
    assert_eq!((d.app.shown_live_tip(), d.app.shown_steps()), (None, None), "and opens nothing");
    no_request(&mut d, &sink);
    // Both fingers well below the last line.
    let mut d = wrong_step_desk();
    let c = step_screen(&d, 2);
    pinch(&mut d, [c[0], c[1] + 30.0], [c[0], c[1] - 10.0], [c[0], c[1] + 90.0], [c[0], c[1] + 150.0], 6, 0.0);
    assert!(d.app.scene.camera.zoom > z * 1.2, "a spread off every step zooms");
    assert_eq!((d.app.shown_live_tip(), d.app.shown_steps()), (None, None), "and opens nothing");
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
    tap_live_line(&mut d, 0, 2);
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
    tap_live_line(&mut d, 0, 2);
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
        let next = n.questions[q2].frame;
        assert!(grown.bottom() <= next.y - 8.0, "and stays clear of the next question");
        assert!(next.y >= f2.y && (next.w, next.h) == (f2.w, f2.h), "which only ever moves down whole");
    }
    // Writing below the box that would reach the next question's print
    // does not grow over it, and stays unassigned.
    let (f1, f2) = (d.app.note().unwrap().questions[q1].frame, d.app.note().unwrap().questions[q2].frame);
    let (a, b) = (screen(&d, f1.x + 30.0, f1.bottom() - 20.0), screen(&d, f1.x + 30.0, f2.y + 30.0));
    d.drag(Kind::Pen, a, b);
    {
        let n = d.app.note().unwrap();
        let item = n.items().iter().rposition(|s| s.alive && s.is_writing()).expect("the stroke");
        assert_eq!(n.items()[item].question, None, "ink that reaches the next print fits no box");
        assert_eq!(n.questions[q1].frame, f1, "the box does not grow over print");
        assert_eq!(n.questions[q2].frame, f2, "and print a stroke was drawn onto never moves from under it");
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
    // It reached the last of the box's space, so more opened below; one
    // undo takes back exactly that stroke and that room.
    assert!(grown.bottom() <= d.app.note().unwrap().questions[q2].frame.y - 8.0, "the boxes stay apart");
    d.app.undo();
    assert_eq!((frame(&d), d.app.note().unwrap().questions[q2].frame.y), (f, q2y), "undo closes the room with the stroke");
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
    only_moved_down(&d, q1, q2, below);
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
    only_moved_down(&d, q1, q2, below);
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
    // handle, is ink that belongs to the box, kept in full. It is never
    // taken as a gesture, though it may fill the box's space and so open
    // more under it like any other writing.
    let (mut d, dir) = fresh("worksheet-glyph-straight");
    d.wait(0.5);
    let (q1, q2) = (d.app.note().unwrap().alive().next().unwrap(), d.app.note().unwrap().alive().nth(1).unwrap());
    let f = d.app.note().unwrap().questions[q1].frame;
    let below = d.app.note().unwrap().questions[q2].frame;
    let (asked, _, points) = glyph(&mut d, &[(f.x + 30.0, f.bottom() - 2.0), (f.x + 30.0, f.bottom() + 148.0)]);
    assert_eq!(asked, Some(q1), "a straight drag from the edge, off the handle, is ink");
    assert!(points >= 5, "the straight stroke keeps its points: {points}");
    only_moved_down(&d, q1, q2, below);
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
    d.pick(q1, Hit::QuestionRoom(q1));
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
    d.pick(last, Hit::QuestionRoom(last));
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
    d.pick(q1, Hit::QuestionRoom(q1));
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
    d.pick(q1, Hit::QuestionRoom(q1));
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
    d.pick(q1, Hit::QuestionRoom(q1));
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
    d.pick(q1, Hit::QuestionRoom(q1));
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
    let number = d.app.place(Hit::Question(0)).unwrap()[0];
    d.pick(0, Hit::QuestionDone(0));
    d.wait(0.1);
    assert!(d.app.place(Hit::Question(0)).unwrap()[0] < number - 5.0, "its number has a tick beside it");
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
    d.pick(0, Hit::QuestionDone(0));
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
    d.pick(q, Hit::QuestionDone(q));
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
    let mut d = Desk::new();
    d.type_at(800.0, 250.0, "notes");
    assert!(d.app.asks.contains(&Ask::Keyboard(Keys::Text)));
    assert!(!d.app.asks.contains(&Ask::Keyboard(Keys::Literal)));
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
    use smartnotes::model::{Item, Note, Point, Question};
    use smartnotes::reader::{read_question, LineReader, Read};
    use smartnotes::theme::INK;

    struct Script(std::vec::IntoIter<Read>);
    impl LineReader for Script { fn read(&mut self, _: &Input) -> Read { self.0.next().expect("one read per line") }
    }

    let mut n = Note::blank(9, "reader", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 500.0, 400.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
    let mut reader = Script(vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")].into_iter());
    assert!(matches!(read_question(&n, 0, &mut reader)[2], LineState::Wrong { .. }));
    let mut reader = Script(vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")].into_iter());
    assert_eq!(read_question(&n, 0, &mut reader), [LineState::Premise, LineState::Proven, LineState::Proven]);
}

#[test]
fn a_reader_cache_reuses_siblings_and_undo_states() {
    use smartnotes::model::{Body, Item, Note, Point, Question};
    use smartnotes::reader::{Cache, Fixture};
    use smartnotes::theme::INK;

    let mut n = Note::blank(9, "cache", INK);
    for x in [20.0, 520.0] {
        n.questions.push(Question { frame: smartnotes::draw::rect(x, 20.0, 300.0, 200.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 700.0, 500.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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

fn tap_live_line(d: &mut Desk, q: usize, l: usize) {
    // Straight after writing, a tap on a line is a dot.
    d.wait(1.0);
    let line = d.app.note().unwrap().lines(q)[l];
    let c = d.app.scene.camera;
    d.tap(
        c.x + c.zoom * (line.left + line.right) / 2.0,
        c.y + c.zoom * (line.top + line.bottom) / 2.0,
    );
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
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 700.0, 500.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
    tap_live_line(&mut d, 0, 2);
    let tip = d.app.shown_live_tip().expect("the red tip opens");
    assert_eq!(tip, "Check the arithmetic on the right side.", "a tap locates without the correction");
    assert_eq!(d.app.live_tip_level(), Some(1));
    pull_step(&mut d, 2);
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
    tap_live_line(&mut d, 0, 2);
    assert_eq!(d.app.shown_live_tip(), Some("Check the arithmetic on the right side."), "a tap locates the slip first");
    pull_step(&mut d, 2);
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
    tap_live_line(&mut d, 0, 2);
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
    tap_live_line(&mut d, 0, 3);
    pull_step(&mut d, 3);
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
    tap_live_line(&mut d, 0, 2);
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
    tap_live_line(&mut d, 0, 0);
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
    assert_eq!(d.app.shown_live_tip(), Some("Check which derivative rule fits on the right side."), "a tap names the rule to recheck");
    pull_step(&mut d, 1);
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
    assert_eq!(d.app.live_mark(0, 2), Some(LiveMark::Cross));

    tap_live_line(&mut d, 0, 1);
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
    tap_live_line(&mut d, 0, 2);
    assert!(d.app.shown_live_tip().is_some());
    d.app.tap(Hit::Menu(Menu::More));
    d.wait(0.4);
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
        n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 900.0, 700.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 500.0, 400.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
        n.questions.push(Question { frame: smartnotes::draw::rect(20.0, top, 700.0, 250.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
    d.pick(0, Hit::QuestionRoom(0));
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
    let (_, notes) = smartnotes::store::load(&dir).unwrap().expect("the saved note loads");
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
    // The copy is made off the drawing path; frames pick it up when ready.
    for _ in 0..100 {
        if !exported(&dir).is_empty() {
            break;
        }
        // The thread runs on the real clock, not the desk's.
        std::thread::sleep(std::time::Duration::from_millis(20));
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
    use smartnotes::model::{Question, Undo};
    use smartnotes::theme::INK;
    let mut n = smartnotes::model::Note::blank(7, "undo test", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(0.0, 0.0, 100.0, 100.0), alive: true, script: None, completed: false, formatted: true, premise: None, division: None });
    n.done.push(Undo::Formatted(3));
    n.done.push(Undo::Completed(3));
    assert!(n.undo(), "the formatted undo is consumed");
    assert!(n.undo(), "the completed undo is consumed");
    assert!(n.questions[0].formatted && !n.questions[0].completed, "undoing the missing entries touched no question");
    assert!(!n.undo(), "the done stack is drained");
    assert!(n.redo(), "redo of a missing question is consumed too");
    assert!(n.redo());
    assert!(!n.redo(), "the undone stack is drained");
    assert!(n.questions[0].formatted && !n.questions[0].completed, "the missing entries touched no question");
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
    tap_live_line(&mut d, 0, 2);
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
    assert_eq!(d.app.shown_live_tip(), Some("Check the arithmetic on the right side."), "the tap locates the slip");
    pull_step(&mut d, 2);
    assert!(d.app.shown_live_tip().unwrap().contains("x = 5"), "dragging shows the evidence");

    // Consent shows the destination and the exact payload; nothing is sent.
    d.app.tap(Hit::ExplainOnline);
    let (host, preview) = d.app.explain_consent().expect("consent card");
    assert_eq!(host, format!("http://127.0.0.1:{port}/v1/chat/completions"), "card names the full destination");
    assert!(preview.contains("Previous step (already checked): 2x=8"), "{preview}");
    assert!(preview.contains("This step: x=5"), "{preview}");
    assert!(preview.contains("Exact witness:"), "{preview}");
    assert!(preview.contains("Kind: equation"), "{preview}");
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
fn an_online_explanation_is_not_offered_until_it_can_work() {
    let (port, seen) = mock_explainer(vec![ok_answer("unused")]);
    let here = format!("http://127.0.0.1:{port}");
    for (url, model, key) in [(here.as_str(), "demo-model", false), (here.as_str(), "", true), ("", "demo-model", true), ("garbage-address", "demo-model", true), ("", "", false)] {
        let mut d = explainer_desk(port, true);
        d.app.apply_explainer_settings(ExplainerSettings { base_url: url.into(), model: model.into(), key_saved: key, key_from_environment: false });
        d.wait(0.5);
        let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
        assert_eq!(d.app.place(Hit::ExplainOnline), None, "no button for {url:?} {model:?} {key}");
        // The drag stops at the checker's own evidence too.
        pull_step(&mut d, 2);
        assert!(d.app.shown_live_tip().unwrap().contains("x = 5"), "the evidence still opens");
        d.app.tap(Hit::ExplainOnline);
        d.app.tap(Hit::ExplainSend);
        d.app.pump_explainer(&sink);
        assert_eq!((d.app.explain_consent(), d.app.shown_explanation_error()), (None, None));
        assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
        d.wait(2.0);
        assert_eq!(d.app.wake(), None);
    }
    assert!(seen.lock().unwrap().is_empty(), "nothing is ever sent");
}

#[test]
fn a_key_that_could_not_be_removed_still_works() {
    let (port, seen) = mock_explainer(vec![ok_answer("Check the division.")]);
    let mut d = explainer_desk(port, true);
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    d.app.tap(Hit::ExplainOnline);
    assert!(d.app.explain_consent().is_some());

    // Until the shell answers, nothing can be asked or sent.
    d.app.tap(Hit::ExplainerRemoveKey);
    d.app.tap(Hit::ExplainSend);
    d.app.tap(Hit::ExplainOnline);
    d.app.tap(Hit::ExplainSend);
    d.app.pump_explainer(&sink);
    assert!(!d.app.explain_waiting() && d.app.explain_consent().is_none());
    assert!(seen.lock().unwrap().is_empty());
    assert!(sink.bodies.lock().unwrap().is_empty());

    // The shell kept the key, so it is still there to use and to remove.
    d.app.explainer_saved(false);
    assert!(d.app.explainer_settings().key_saved);
    assert!(ask_online(&mut d, &sink));
    assert_eq!(d.app.shown_explanation(), Some("Check the division."));
    assert_eq!(seen.lock().unwrap().len(), 1);
    // The notice fades, then nothing is left to draw.
    d.wait(8.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn explainer_failures_are_short_and_leave_local_feedback_alone() {
    let cases: Vec<(MockAnswer, &str, Duration)> = vec![
        (
            MockAnswer { status: 401, retry_after: None, body: b"{}".to_vec(), delay_ms: 0 },
            "key was refused",
            Duration::from_secs(5),
        ),
        (
            MockAnswer { status: 200, retry_after: None, body: b"not json".to_vec(), delay_ms: 0 },
            "could not be read",
            Duration::from_secs(5),
        ),
        (
            MockAnswer { status: 200, retry_after: None, body: vec![b'x'; 300_000], delay_ms: 0 },
            "too long",
            Duration::from_secs(5),
        ),
        (
            MockAnswer { status: 200, retry_after: None, body: ok_answer("late").body, delay_ms: 1500 },
            "took too long",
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
        assert!(d.app.shown_live_tip().unwrap().contains("x = 5"), "local hint untouched: {}", d.app.shown_live_tip().unwrap());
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
    assert!(d.app.shown_explanation_error().unwrap().contains("Too many"));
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
fn settings_never_ask_for_a_provider_and_only_offer_to_remove_a_saved_key() {
    use smartnotes::app::Ask;
    use smartnotes::settings::Topic;
    let dirpath = folder("explainer-settings");
    let app = App::load(1200.0, 2600.0, 2.0, &dirpath);
    let mut d = Desk::of(app, |_| {});
    d.app.tap(Hit::Settings(Topic::Ai));
    d.wait(0.5);
    assert_eq!(d.app.place(Hit::ExplainerRemoveKey), None, "nothing about online explanations");

    let saved = ExplainerSettings { base_url: "https://api.example.com".into(), model: "demo-model".into(), key_saved: true, key_from_environment: false };
    d.app.apply_explainer_settings(saved.clone());
    d.wait(0.5);
    let _ = std::mem::take(&mut d.app.asks);
    d.press(Hit::ExplainerRemoveKey);
    let asks = std::mem::take(&mut d.app.asks);
    let [Ask::ExplainerSave(save)] = &asks[..] else { panic!("{asks:?}") };
    assert!(save.remove_key && save.key.is_none());
    assert_eq!((save.base_url.as_str(), save.model.as_str()), ("https://api.example.com", "demo-model"));
    assert!(d.app.explainer_settings().key_saved, "saved until the shell says otherwise");
    d.app.explainer_saved(true);
    assert!(!d.app.explainer_settings().key_saved);
    d.wait(8.0);
    assert_eq!(d.app.place(Hit::ExplainerRemoveKey), None, "the row goes with the key");

    // A key the shell finds for itself is not ours to remove.
    d.app.apply_explainer_settings(ExplainerSettings { key_saved: false, key_from_environment: true, ..saved });
    d.wait(0.5);
    assert_eq!(d.app.place(Hit::ExplainerRemoveKey), None);

    // The provider never lands in the notes.
    d.app.save();
    let shelf = std::fs::read_to_string(dirpath.join("library.json")).unwrap();
    assert!(!shelf.contains("api.example.com"), "provider stays out of notes");
    let _ = std::fs::remove_dir_all(&dirpath);
}

#[test]
fn an_environment_key_sends() {
    use smartnotes::reader::Fixture;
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
    tap_live_line(&mut d, 0, 2);
    let sink = HttpSink::new(Some("test-key-123"), Duration::from_secs(5));
    assert!(ask_online(&mut d, &sink), "an environment key may send");
    assert_eq!(d.app.shown_explanation(), Some("Because 2x=8 gives x=4."));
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

    // Asking again does nothing: the offer goes with the key.
    d.app.tap(Hit::ExplainOnline);
    assert_eq!((d.app.shown_explanation(), d.app.explain_consent()), (None, None));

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
        d.app.shown_explanation_error().unwrap().contains("took too long"),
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
    d.app.scroll(0.0, -800.0);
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
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 1300.0, 600.0, 190.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 500.0, 400.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 500.0, 400.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
    let (_, notes) = smartnotes::store::load(&dir).unwrap().unwrap();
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
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 520.0, 400.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
        n.questions.push(Question { frame: smartnotes::draw::rect(20.0, y, 520.0, 400.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
    d.app.scroll(0.0, -2600.0);
    d.wait(1.0);
    assert!(ink_near(&d.app, 3190.0, 3240.0), "bottom stroke appears after the jump");
    assert!(!ink_near(&d.app, 1590.0, 1640.0), "middle stroke is not in view after the jump");
    d.app.scroll(0.0, 1400.0);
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
                d.app.scroll(dx, dy);
            }
            1 => {
                let by = 0.55 + (next() % 140) as f32 / 100.0;
                d.app.zoom(600.0, 375.0, by);
            }
            _ => {
                let dy = (next() % 801) as f32 - 400.0;
                d.app.scroll(0.0, dy);
            }
        }
        d.wait(0.05);
        let cam = d.app.scene.camera;
        let view = smartnotes::draw::rect(-cam.x / cam.zoom, -cam.y / cam.zoom, d.app.w / cam.zoom, d.app.h / cam.zoom).grow(160.0);
        let note = d.app.note().unwrap();
        let expected = |marker: bool| -> Vec<usize> {
            note.items()
                .iter()
                .enumerate()
                .filter(|(_, s)| s.alive && matches!(&s.body, Body::Ink { nib, .. } if (*nib == Nib::Marker) == marker) && s.bounds.overlaps(&view))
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
        assert_eq!(drawn(&d.app.scene.ink.shapes), expected(false), "step {step}: pen ink is exactly the view's strokes, in item order");
        assert_eq!(drawn(&d.app.scene.marker.shapes), expected(true), "step {step}: marker ink is exactly the view's strokes, in item order");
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
    d.app.scroll(0.0, -800.0);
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
    tap_live_line(&mut d, 0, 2);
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

    // The writer closes the tip, reopens it and asks again while the
    // first ask is still out: a fresh consent card is up.
    tap_live_line(&mut d, 0, 2);
    tap_live_line(&mut d, 0, 2);
    d.app.tap(Hit::ExplainOnline);
    assert!(d.app.explain_consent().is_some(), "a fresh consent card");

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
    tap_live_line(&mut d, q, 2);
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
    let d = division_desk(DivKind::Bracket, &bracket_cells());
    let n = d.app.note().unwrap();
    assert_eq!(n.lines(0).len(), 9, "header, quotient and three work steps: {:?}", n.lines(0));
    assert!(
        n.line_states()[&0].iter().all(|s| *s == LineState::LongDivision),
        "{:?}",
        n.line_states()[&0]
    );
    assert!(n.lines(0).iter().all(|l| l.state == State::Right));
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
    tap_live_line(&mut d, 0, 7);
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

// ---- a question never runs out of space ----

/// Question `q2` is where it was, or further down, but still whole and
/// clear of question `q1`.
fn only_moved_down(d: &Desk, q1: usize, q2: usize, was: smartnotes::draw::Rect) {
    let n = d.app.note().unwrap();
    let (f, g) = (n.questions[q1].frame, n.questions[q2].frame);
    assert!(g.y >= was.y && (g.x, g.w, g.h) == (was.x, was.w, was.h), "the next box only moves down whole: {was:?} -> {g:?}");
    assert!(!f.overlaps(&g), "and stays clear of the one above it");
}

/// One pen stroke through points in note coordinates, with the page
/// scrolled so that they are on screen.
fn write_at(d: &mut Desk, points: &[[f32; 2]]) -> usize {
    let on = screen(d, 0.0, points[0][1])[1];
    d.app.scroll(0.0, 250.0 - on);
    d.wait(0.6);
    let on: Vec<[f32; 2]> = points.iter().map(|p| screen(d, p[0], p[1])).collect();
    let before = d.app.note().unwrap().items().len();
    d.path(Kind::Pen, &on);
    d.wait(0.1);
    let n = d.app.note().unwrap();
    assert_eq!(n.items().len(), before + 1, "every stroke is ink");
    before
}

/// Writes one more line, 40 units high, under everything in question `q`.
fn write_line(d: &mut Desk, q: usize) -> usize {
    let n = d.app.note().unwrap();
    let f = n.questions[q].frame;
    // The first line of a tight box goes beside its print, the rest under it.
    let Some(low) = n.in_question(q).map(|s| s.bounds.bottom()).reduce(f32::max) else {
        let (x, y) = (f.x + 600.0, f.y + 4.0);
        return write_at(d, &[[x, y], [x + 50.0, y + 30.0], [x + 100.0, y], [x + 150.0, y + 30.0]]);
    };
    // Nobody writes on the desk between two pages.
    let y = if page_at(low + 10.0) != page_at(low + 70.0) { page_at(low + 70.0) as f32 * STRIDE + 10.0 } else { low + 24.0 };
    write_at(d, &[[f.x + 40.0, y], [f.x + 90.0, y + 40.0], [f.x + 140.0, y], [f.x + 190.0, y + 40.0]])
}

fn no_overlaps(n: &smartnotes::model::Note) {
    let frames: Vec<_> = n.alive().map(|q| n.questions[q].frame).collect();
    for a in 0..frames.len() {
        for b in a + 1..frames.len() {
            assert!(!frames[a].overlaps(&frames[b]), "boxes {a} and {b} overlap: {frames:?}");
        }
    }
}

/// How much print each page picture holds in all.
fn print_total(d: &Desk, dir: &Path) -> u32 {
    let n = d.app.note().unwrap();
    n.pages.iter().filter_map(|p| smartnotes::store::picture(dir, p.back?)).map(|b| dark_rows(&b).iter().sum::<u32>()).sum()
}

type Laid = (Vec<smartnotes::draw::Rect>, Vec<Option<u64>>);
fn laid(d: &Desk) -> Laid {
    let n = d.app.note().unwrap();
    (n.questions.iter().map(|q| q.frame).collect(), n.pages.iter().map(|p| p.back).collect())
}

#[test]
fn writing_on_and_on_never_runs_out_of_question() {
    let dir = folder("room-on-and-on");
    std::fs::create_dir_all(&dir).unwrap();
    // Four questions close together, with no room laid out on import.
    let mut d = import_generated(&dir, 1000, &cramped_sheet(), false);
    d.wait(0.5);
    let q = d.app.note().unwrap().alive().next().unwrap();
    let (start, print) = (laid(&d), print_total(&d, &dir));
    let top = start.0[q];
    let mut steps = vec![start.clone()];
    for line in 0..45 {
        let k = write_line(&mut d, q);
        let n = d.app.note().unwrap();
        let s = &n.items()[k];
        assert_eq!(s.question, Some(q), "line {line} is in the question: {:?} in {:?}", s.bounds, n.questions[q].frame);
        let f = n.questions[q].frame;
        assert_eq!((f.x, f.y), (top.x, top.y), "the prompt stays put");
        assert!(f.bottom() >= s.bounds.bottom(), "line {line} is inside the box");
        let end = n.alive().filter(|&o| o != q).map(|o| n.questions[o].frame.y).filter(|y| *y > f.y).fold(f32::MAX, f32::min);
        assert!(end - s.bounds.bottom() >= 100.0, "line {line} leaves space for another: {f:?} {:?}", s.bounds);
        assert_eq!(n.alive().count(), 4);
        no_overlaps(n);
        steps.push(laid(&d));
    }
    assert!(d.app.note().unwrap().questions[q].frame.h > 2.0 * 1500.0, "the box runs over several pages");
    assert_eq!(print_total(&d, &dir), print, "not a pixel of print is lost or doubled");
    // The ink outlives a save, and belongs where it was written.
    d.app.save();
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    let was = d.app.note().unwrap();
    let n = app.notes.iter().find(|n| n.id == was.id).expect("the saved note");
    assert_eq!(n.questions, was.questions);
    assert_eq!(n.pages, was.pages);
    let owners = |n: &smartnotes::model::Note| n.live_items().map(|s| (s.question, s.bounds)).collect::<Vec<_>>();
    assert_eq!(owners(n), owners(was));
    let mut again = n.clone();
    again.adopt();
    assert_eq!(owners(&again), owners(was), "working out the owners again changes nothing");
    // Each undo takes back one line and the room it made, nothing else.
    for k in (0..45).rev() {
        d.app.undo();
        assert_eq!(laid(&d), steps[k], "undo {k}");
    }
    assert_eq!(d.ink(), 0);
    for (k, step) in steps.iter().enumerate().skip(1) {
        d.app.redo();
        assert_eq!(laid(&d), *step, "redo {k}");
    }
    d.wait(5.0);
    assert_eq!(d.app.wake(), None, "and it settles");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_question_carried_onto_a_blank_page_leaves_later_pages_alone() {
    let dir = folder("room-carry");
    std::fs::create_dir_all(&dir).unwrap();
    let one = smartnotes::print::page(
        &[smartnotes::print::print(65., 200., 24., "1. Solve x + 2 = 3"), smartnotes::print::print(65., 1200., 24., "2. Solve x + 1 = 5"), smartnotes::print::print(500., 1470., 16., "Page 1 of 2")],
        &[],
    );
    let two = smartnotes::print::page(&[smartnotes::print::print(65., 200., 24., "3. Solve x - 2 = 6"), smartnotes::print::print(65., 700., 24., "4. Solve x + 9 = 4")], &[]);
    smartnotes::store::save_picture(&dir, 1000, &one).unwrap();
    smartnotes::store::save_picture(&dir, 1001, &two).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| {
        a.new_note();
        a.tap(Hit::Set(smartnotes::settings::Set::Room));
        a.pages_ready(1000, 2, "Two pages");
    });
    d.wait(0.5);
    let n = d.app.note().unwrap();
    assert_eq!((n.alive().count(), n.pages.len()), (4, 2));
    let (f3, f4) = (n.questions[2].frame, n.questions[3].frame);
    let third = write_at(&mut d, &[[f3.x + 40.0, f3.y + 100.0], [f3.x + 200.0, f3.y + 130.0]]);
    let ink3 = d.app.note().unwrap().items()[third].bounds;
    let f3 = { let n = d.app.note().unwrap(); (n.questions[2].frame, f3).0 };
    // Enough lines under question 2 to pass the foot of page one.
    for _ in 0..6 {
        let k = write_line(&mut d, 1);
        assert_eq!(d.app.note().unwrap().items()[k].question, Some(1));
    }
    let n = d.app.note().unwrap();
    assert_eq!(n.pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![Some(1000), None, Some(1001)], "a blank page, and no print touched");
    assert!(n.questions[1].frame.bottom() > STRIDE, "question 2 runs onto it");
    assert_eq!((n.questions[2].frame.y, n.questions[3].frame.y), (f3.y + STRIDE, f4.y + STRIDE), "later questions go with their page");
    assert_eq!((n.items()[third].bounds.y, n.items()[third].question), (ink3.y + STRIDE, Some(2)), "and so does their ink");
    no_overlaps(n);
    // Add room goes on there too, rather than refusing at the foot.
    let before = n.questions[1].frame;
    d.app.tap(Hit::QuestionRoom(1));
    let n = d.app.note().unwrap();
    assert!(n.questions[1].frame.bottom() >= before.bottom() + 100.0, "Add room works past the foot of the page");
    no_overlaps(n);
    // Taking the blank page out ends the box at its own page again.
    let mut n = n.clone();
    n.arrange(&[Some(0), Some(2)]);
    no_overlaps(&n);
    assert!(n.questions[1].frame.bottom() <= 1500.0);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn marks_on_the_print_move_nothing() {
    let dir = folder("room-marks");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = import_generated(&dir, 1000, &cramped_sheet(), false);
    d.wait(0.5);
    let start = laid(&d);
    let (f1, f2) = (start.0[0], start.0[1]);
    // Underline the first question, then draw an arrow down to the second.
    write_at(&mut d, &[[70.0, 204.0], [200.0, 206.0], [300.0, 204.0]]);
    assert_eq!(laid(&d).1, start.1, "underlining opens nothing");
    write_at(&mut d, &[[120.0, f1.y + 10.0], [120.0, f2.y + 25.0]]);
    let now = laid(&d);
    assert_eq!((now.1, now.0[1]), (start.1, f2), "an arrow to the next question leaves it there");
    assert_eq!(d.ink(), 2);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn room_opening_by_itself_keeps_the_printed_premise() {
    let dir = folder("room-premise");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| {
        a.new_note();
        a.tap(Hit::Set(smartnotes::settings::Set::Room));
    });
    import_premise_sheet(&mut d, &dir, &premise_rows_pdf(&["2x = 4"]));
    let q = premise_accept(&mut d, "2x = 4");
    let back = d.app.note().unwrap().pages[0].back;
    let mut lines = 0;
    while d.app.note().unwrap().pages[0].back == back {
        write_line(&mut d, q);
        lines += 1;
        assert!(lines < 30, "room opens in the end");
    }
    let n = d.app.note().unwrap();
    assert_eq!(n.premise_text(q), Some("2x = 4"), "the accepted row still stands on the new page picture");
    d.app.undo();
    assert_eq!(d.app.note().unwrap().premise_text(q), Some("2x = 4"));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_box_beside_keeps_its_ink_when_room_cannot_open() {
    let dir = folder("room-columns");
    std::fs::create_dir_all(&dir).unwrap();
    let mut d = import_generated(&dir, 1000, &cramped_sheet(), false);
    d.wait(0.5);
    let i = match d.app.screen {
        Screen::Note(i) => i,
        _ => panic!("a note is open"),
    };
    // A tall box down the right with the first question's whole column
    // beside it: no cut across the page can miss it.
    let n = &mut d.app.notes[i];
    let f = n.questions[0].frame;
    n.questions[0].frame.w = 400.0;
    n.questions[1].frame.w = 400.0;
    n.questions[3].frame = smartnotes::draw::rect(600.0, f.y, 400.0, 1200.0);
    n.questions[2].frame.w = 400.0;
    let start = laid(&d);
    let k = write_at(&mut d, &[[300.0, f.y + 10.0], [310.0, start.0[1].y + 12.0]]);
    let n = d.app.note().unwrap();
    assert!(n.items()[k].alive, "the ink is never dropped");
    assert_eq!(laid(&d), start, "nothing is torn or moved");
    assert!(d.app.shown_toast().is_some(), "and it says so");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_growing_box_on_a_plain_page_carries_everything_below_it() {
    use smartnotes::model::{Item, Point};
    let mut d = Desk::new();
    let i = match d.app.screen {
        Screen::Note(i) => i,
        _ => panic!("a note is open"),
    };
    let dash = |x: f32, y: f32, w: f32| Item::ink(vec![Point { x, y, r: 1.0 }, Point { x: x + w, y: y + 20.0, r: 1.0 }], Nib::Ball, smartnotes::theme::INK);
    let n = &mut d.app.notes[i];
    let q = n.frame(smartnotes::draw::rect(100.0, 100.0, 400.0, 100.0)).unwrap();
    // A loose word that starts under the box and runs on past its right
    // edge, something beside it all, and something far below.
    let word = [n.place(dash(430.0, 225.0, 30.0)), n.place(dash(470.0, 225.0, 30.0)), n.place(dash(510.0, 225.0, 30.0))];
    let beside = n.place(dash(800.0, 150.0, 30.0));
    let far = n.place(dash(150.0, 1000.0, 30.0));
    let was = n.items().to_vec();
    let frame = n.questions[q].frame;
    let s = n.add(dash(120.0, 165.0, 60.0));
    assert_eq!(n.items()[s].question, Some(q));
    let f = n.questions[q].frame;
    let moves: Vec<f32> = word.iter().map(|&k| n.items()[k].bounds.y - was[k].bounds.y).collect();
    assert!(moves[0] > 0.0 && moves.iter().all(|m| *m == moves[0]), "the loose word moves down in one piece: {moves:?}");
    assert!(word.iter().all(|&k| n.items()[k].bounds.y >= f.bottom()), "clear of the box");
    assert_eq!((&n.items()[beside], &n.items()[far]), (&was[beside], &was[far]), "nothing else moves");
    n.adopt();
    assert!(word.iter().all(|&k| n.items()[k].question.is_none()), "loose ink is not swallowed into the question");
    assert!(n.undo());
    assert_eq!(n.questions[q].frame, frame, "undo takes back the room with the stroke");
    assert_eq!(n.items()[..was.len()], was[..], "and puts what it pushed back exactly");
}

/// Every colour drawn in the ink layer.
fn ink_colours(d: &Desk) -> std::collections::BTreeSet<[u8; 4]> {
    d.app.scene.ink.shapes.iter().map(|m| m.fill).collect()
}

#[test]
fn a_wrong_steps_ink_stands_out_while_its_help_is_open() {
    use smartnotes::theme::{contrast, seen, INK, READABLE, TINTS};
    for (tint, paper) in TINTS.into_iter().enumerate() {
        let mut d = wrong_step_desk();
        d.app.tap(Hit::Tint(tint as u8));
        d.wait(1.0);
        let ink = d.app.note().unwrap().items().to_vec();
        let pen = seen(INK, paper);
        assert_eq!(ink_colours(&d).into_iter().collect::<Vec<_>>(), vec![pen], "closed, the ink is all the writer's own");
        // Steps unfolded under it or its card, it is the same.
        spread_on_step(&mut d, 2);
        d.wait(1.0);
        let colours = ink_colours(&d);
        let new: Vec<_> = colours.iter().filter(|c| **c != pen).collect();
        assert_eq!((colours.len(), new.len()), (2, 1), "the wrong step alone changes colour on paper {tint}: {colours:?}");
        assert!(contrast(*new[0], paper) >= READABLE, "{:?} reads on paper {tint}", new[0]);
        assert_eq!(d.app.note().unwrap().items(), ink, "only the drawing changes, never the ink");
        // Highlighter over half the line changes the colour of all of it.
        let mut half = wrong_step_desk();
        half.app.tap(Hit::Tint(tint as u8));
        half.app.tap(Hit::Tool(Tool::Marker));
        let line = half.app.note().unwrap().lines(0)[2];
        let y = (line.top + line.bottom) / 2.0;
        let (a, b) = (screen(&half, (line.left + line.right) / 2.0, y), screen(&half, line.right + 20.0, y));
        half.drag(Kind::Pen, a, b);
        half.app.tap(Hit::LiveStep(0, 2));
        half.wait(1.0);
        assert!(half.app.shown_live_tip().is_some());
        assert_eq!(ink_colours(&half).len(), 2, "one colour for the whole wrong line on paper {tint}");
        pinch_on_step(&mut d, 2);
        d.wait(1.0);
        assert_eq!(ink_colours(&d).into_iter().collect::<Vec<_>>(), vec![pen], "folded away, it is as written");
        assert_eq!(d.app.wake(), None, "and it settles");
    }
}

/// A desk whose third line the checker calls wrong, written with the
/// generated hand so its strokes can be told apart. Returns the desk
/// and the bounds of the wrong term (`5`) and of the line's `=`.
fn tint_desk() -> (Desk, smartnotes::draw::Rect, smartnotes::draw::Rect) {
    use smartnotes::model::{Item, Nib, Note, Question};
    use smartnotes::theme::INK;
    let mut d = Desk::with(|a| {
        a.set_read_pause(0.1);
        a.reader_available();
        let mut n = Note::blank(903, "tinted", INK);
        n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 900.0, 700.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
        for (row, text) in ["2x+6=14", "2x=8", "x=5"].iter().enumerate() {
            let y = 120.0 + row as f32 * 100.0;
            let pieces = smartnotes::hand::write(text, 40.0, y, 48.0, 11 + row as u32);
            for (_, strokes) in pieces.iter() {
                for points in strokes.iter().filter(|p| !p.is_empty()) {
                    let mut item = Item::ink(points.clone(), Nib::Ball, INK);
                    item.question = Some(0);
                    n.items_mut().push(item);
                }
            }
        }
        a.notes.push(n);
        let last = a.notes.len() - 1;
        a.open(last);
    });
    let n = d.app.note().unwrap().clone();
    let reads = vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")];
    let mut reader = smartnotes::reader::Fixture::for_lines(&n, 0, &reads);
    assert!(d.app.read_due(&mut reader));
    d.wait(1.2);
    // The hand is seeded, so the same pieces recount the items: the
    // wrong term is the third line's last character, the `=` before it.
    let items = d.app.note().unwrap().items();
    let union = |from: usize, count: usize| {
        let (mut x0, mut y0, mut x1, mut y1) = (f32::MAX, f32::MAX, f32::MIN, f32::MIN);
        for it in &items[from..from + count] {
            x0 = x0.min(it.bounds.x);
            y0 = y0.min(it.bounds.y);
            x1 = x1.max(it.bounds.x + it.bounds.w);
            y1 = y1.max(it.bounds.y + it.bounds.h);
        }
        smartnotes::draw::rect(x0, y0, x1 - x0, y1 - y0)
    };
    let (mut at, mut five, mut equals) = (0usize, None, None);
    for (row, text) in ["2x+6=14", "2x=8", "x=5"].iter().enumerate() {
        let y = 120.0 + row as f32 * 100.0;
        for (ci, (_, strokes)) in smartnotes::hand::write(text, 40.0, y, 48.0, 11 + row as u32).iter().enumerate() {
            let count = strokes.iter().filter(|p| !p.is_empty()).count();
            if row == 2 && ci == 1 {
                equals = Some(union(at, count));
            }
            if row == 2 && ci == 2 {
                five = Some(union(at, count));
            }
            at += count;
        }
    }
    (d, five.expect("the wrong term was written"), equals.expect("the equals sign was written"))
}

/// The error colour a line on white paper should stand in, for a pen
/// of `pen` over plain paper.
fn standing_error(pen: [u8; 4]) -> [u8; 4] {
    use smartnotes::theme::{stand_out, wrong_ink, BAD, PAPER, READABLE};
    let base = stand_out(BAD, &[PAPER], READABLE);
    wrong_ink(pen, &[PAPER], base)
}

fn mid_in(s: &smartnotes::draw::Shape, r: smartnotes::draw::Rect, grow: f32) -> bool {
    let (x, y) = ((s.a[0] + s.a[2]) / 2.0, (s.a[1] + s.a[3]) / 2.0);
    x >= r.x - grow && x <= r.x + r.w + grow && y >= r.y - grow && y <= r.y + r.h + grow
}

#[test]
fn a_wrong_term_stands_in_the_error_colour_without_opening_anything() {
    use smartnotes::theme::{contrast, seen, INK, PAPER};
    let (mut d, five, equals) = tint_desk();
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    let ink_before = d.app.note().unwrap().items().to_vec();
    d.wait(0.5);
    let pen = seen(INK, PAPER);
    let err = standing_error(pen);
    assert_ne!(err, pen, "the error colour differs from the pen");
    assert!(contrast(err, PAPER) >= 3.0, "the error colour reads on the paper");
    let colours = ink_colours(&d);
    assert_eq!(colours.len(), 2, "only the pen and the error colour are drawn: {colours:?}");
    assert!(colours.contains(&err), "the wrong term stands in the error colour");
    let shapes = &d.app.scene.ink.shapes;
    assert!(shapes.iter().filter(|s| s.fill == err).count() >= 2, "the wrong term's strokes are drawn");
    assert!(shapes.iter().filter(|s| s.fill == err).all(|s| mid_in(s, five, 3.0)), "nothing outside the wrong term is tinted");
    let eq_shapes: Vec<_> = shapes.iter().filter(|s| mid_in(s, equals, 2.0)).collect();
    assert!(!eq_shapes.is_empty() && eq_shapes.iter().all(|s| s.fill == pen), "the rest of the line keeps the pen's colour");
    assert_eq!(d.app.note().unwrap().items(), ink_before, "the tint changes the drawing only, never the ink or what is saved");
    assert_eq!(d.app.wake(), None, "and it settles");
}

#[test]
fn erasing_a_wrong_term_drops_its_tint_and_undo_and_a_new_verdict_restore_it() {
    use smartnotes::theme::{seen, INK, PAPER};
    let (mut d, five, _) = tint_desk();
    let pen = seen(INK, PAPER);
    let err = standing_error(pen);
    assert!(ink_colours(&d).contains(&err));
    let cx = five.x + five.w / 2.0;
    d.drag(Kind::Eraser, screen(&d, cx, five.y - 6.0), screen(&d, cx, five.y + five.h + 6.0));
    d.wait(1.0);
    assert!(!ink_colours(&d).contains(&err), "editing the line drops the tint at once");
    d.app.undo();
    d.wait(0.5);
    // The verdict comes back with the stroke, through the read cache.
    let n = d.app.note().unwrap().clone();
    let reads = vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")];
    let mut reader = smartnotes::reader::Fixture::for_lines(&n, 0, &reads);
    let _ = d.app.read_due(&mut reader);
    d.wait(1.2);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    assert!(ink_colours(&d).contains(&err), "restored ink under a fresh verdict is tinted again");
    assert_eq!(d.app.wake(), None, "and it settles");
}

#[test]
fn open_help_takes_the_error_colour_over_and_closing_gives_it_back() {
    use smartnotes::theme::{pointed, seen, INK, PAPER};
    let (mut d, five, _) = tint_desk();
    let pen = seen(INK, PAPER);
    let err = standing_error(pen);
    let help = pointed(pen, &[PAPER]);
    assert_ne!(help, err);
    tap_live_line(&mut d, 0, 2);
    d.wait(1.0);
    let colours = ink_colours(&d);
    assert!(colours.contains(&help), "with help open the wrong term keeps the help tint: {colours:?}");
    assert!(!colours.contains(&err), "and not the standing error colour");
    assert!(d.app.scene.ink.shapes.iter().filter(|s| s.fill == help).all(|s| mid_in(s, five, 3.0)), "the help tint covers only the wrong term");
    tap_live_line(&mut d, 0, 2);
    d.wait(1.0);
    let colours = ink_colours(&d);
    assert!(colours.contains(&err), "closing help returns the error colour: {colours:?}");
    assert!(!colours.contains(&help), "and drops the help tint");
    assert_eq!(d.app.wake(), None, "and it settles");
}

/// A worksheet line marked wrong, written with the generated hand.
fn script_desk(ignored: bool) -> Desk {
    use smartnotes::model::{Item, Nib, Note, Question, Reading, Script};
    use smartnotes::theme::INK;
    Desk::with(|a| {
        let mut n = Note::blank(904, "sheet", INK);
        let pieces = smartnotes::hand::write("x=5", 40.0, 140.0, 48.0, 3);
        let count = pieces.iter().map(|p| p.1.iter().filter(|s| !s.is_empty()).count()).sum();
        n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 900.0, 700.0), alive: true, script: Some(Script { lines: vec![count], hint: "check the sign".into(), answer: "x=5".into(), ignored }), completed: false, formatted: false, premise: None, division: None });
        for (_, strokes) in &pieces {
            for points in strokes.iter().filter(|p| !p.is_empty()) {
                let mut item = Item::ink(points.clone(), Nib::Ball, INK);
                item.question = Some(0);
                item.reading = Some(Reading { line: 0, wrong: true });
                n.items_mut().push(item);
            }
        }
        a.notes.push(n);
        let last = a.notes.len() - 1;
        a.open(last);
    })
}

#[test]
fn an_ignored_line_gets_no_tint() {
    use smartnotes::theme::{pointed, seen, INK, PAPER};
    let pen = seen(INK, PAPER);
    let help = pointed(pen, &[PAPER]);
    // A worksheet line is tapped on its margin bar, not on the ink.
    let tap_sheet_line = |d: &mut Desk| {
        let line = d.app.note().unwrap().lines(0)[0];
        let p = screen(d, 30.0, (line.top + line.bottom) / 2.0);
        d.tap(p[0], p[1]);
    };
    let mut d = script_desk(true);
    d.wait(0.5);
    tap_sheet_line(&mut d);
    d.wait(1.0);
    assert_eq!(ink_colours(&d), std::collections::BTreeSet::from([pen]), "an ignored line is never tinted");
    let mut d = script_desk(false);
    d.wait(0.5);
    tap_sheet_line(&mut d);
    d.wait(1.0);
    assert!(ink_colours(&d).contains(&help), "the same line unignored takes the help tint when its help opens: {:?}", ink_colours(&d));
    assert_eq!(d.app.wake(), None, "and it settles");
}

/// The colours of the words drawn over the page inside `r`.
fn words_over(d: &Desk, r: smartnotes::draw::Rect) -> Vec<[u8; 4]> {
    let mut found: Vec<[u8; 4]> =
        d.app.scene.over.shapes.iter().filter(|s| s.kind == 2 && r.has(s.a[0], s.a[1])).map(|s| s.fill).collect();
    found.sort();
    found.dedup();
    found
}

#[test]
fn help_reads_on_every_paper_and_over_the_work_below_it() {
    use smartnotes::theme::{contrast, READABLE, TINTS};
    for (tint, paper) in TINTS.into_iter().enumerate() {
        // The wrong step has more work right below it.
        let mut d = checked_step_desk(vec![strong_read("2x+6=14"), strong_read("2x=20"), strong_read("x=10")]);
        d.app.tap(Hit::Tint(tint as u8));
        d.app.tap(Hit::LiveStep(0, 1));
        d.wait(1.0);
        assert!(d.app.shown_live_tip().is_some());
        let lines = d.app.note().unwrap().lines(0);
        let below = smartnotes::draw::rect(lines[1].left - 4.0, lines[1].bottom + 10.0, 640.0, 160.0);
        let words = words_over(&d, below);
        assert!(words.len() >= 2, "the help and its button are drawn: {words:?}");
        for c in words {
            assert!(contrast(c, paper) >= READABLE, "{c:?} reads on paper {tint}");
        }
        let spot = [lines[2].left + 10.0, (lines[2].top + lines[2].bottom) / 2.0];
        let covered = d.app.scene.over.shapes.iter().any(|s| s.kind != 2 && s.fill == paper && s.a[2] > 170.0 && s.a[1] <= spot[1] - 4.0 && s.a[1] + s.a[3] >= spot[1]);
        assert!(covered, "the next line does not show through the help on paper {tint}");
    }
}

#[test]
fn ink_on_a_worksheet_stays_dark_in_a_note_on_night_paper() {
    use smartnotes::theme::{contrast, NIGHT, PAPER, READABLE};
    let mut d = Desk::with(|a| a.open(6));
    d.app.tap(Hit::Tint(4));
    d.wait(1.0);
    let (a, b) = (screen(&d, 300.0, 440.0), screen(&d, 420.0, 450.0));
    d.drag(Kind::Pen, a, b);
    d.wait(1.0);
    let n = d.app.note().unwrap();
    assert!(n.pages[0].back.is_some());
    assert_eq!(n.paper_at(440.0), PAPER);
    assert!(ink_colours(&d).iter().all(|c| contrast(*c, PAPER) >= READABLE), "{:?} on the white print", ink_colours(&d));
    d.app.tap(Hit::AddPage);
    d.wait(1.0);
    let n = d.app.note().unwrap();
    let blank = n.pages.iter().rposition(|p| p.back.is_none()).expect("a blank page");
    assert_eq!(n.paper_at(smartnotes::model::page_rect(blank).y + 40.0), NIGHT, "a blank page keeps the note's paper");
}

// ---- automatic questions and live answers ----

fn auto_write(n: &mut smartnotes::model::Note, text: &str, x: f32, baseline: f32, seed: u32) {
    use smartnotes::model::{Item, Nib, Point};
    use smartnotes::theme::INK;
    for (_, strokes) in smartnotes::hand::write(text, x, baseline, 48.0, seed) {
        for s in strokes {
            let points = s.iter().map(|p| Point { x: p.x, y: p.y, r: p.r }).collect();
            n.items_mut().push(Item::ink(points, Nib::Ball, INK));
        }
    }
}

/// A note of loose handwriting, no box anywhere: (text, x, baseline, seed).
fn auto_note(id: u64, lines: &[(&str, f32, f32, u32)]) -> smartnotes::model::Note {
    use smartnotes::theme::INK;
    let mut n = smartnotes::model::Note::blank(id, "loose", INK);
    for &(text, x, y, seed) in lines {
        auto_write(&mut n, text, x, y, seed);
    }
    n
}

/// The note open, a reader available, reads due at once.
fn auto_desk(n: smartnotes::model::Note) -> Desk {
    Desk::with(|a| {
        a.set_read_pause(0.1);
        a.reader_available();
        a.notes.push(n.clone());
        a.open(a.notes.len() - 1);
    })
}

/// Reads the loose lines in reading order through a fixture reader.
fn auto_read(d: &mut Desk, reads: Vec<smartnotes::reader::Read>) -> bool {
    use smartnotes::reader::Fixture;
    let n = d.app.note().unwrap().clone();
    let mut fixture = Fixture::new();
    let mut it = reads.into_iter();
    for spec in d.app.auto_specs() {
        let refs: Vec<&smartnotes::model::Item> = spec.strokes().iter().map(|&k| &n.items()[k]).collect();
        for g in spec.groups() {
            let input = smartnotes::line_input::build(&refs, &g).expect("a loose line builds");
            if let Some(read) = it.next() {
                fixture.set(input.fingerprint, read);
            }
        }
    }
    d.app.read_due(&mut fixture)
}

fn auto_states(d: &Desk, key: u64) -> Vec<LineState> {
    d.app.note().unwrap().auto_states.get(&key).cloned().unwrap_or_default()
}

#[test]
fn loose_lines_are_checked_without_a_box_and_count_nothing() {
    let n = auto_note(910, &[("2x+6=14", 100.0, 200.0, 7), ("2x=8", 100.0, 310.0, 11), ("x=4", 100.0, 420.0, 13)]);
    let mut d = auto_desk(n);
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")]));
    let n = d.app.note().unwrap();
    assert!(n.questions.is_empty(), "no box was drawn or implied");
    assert_eq!(n.completed_count(), 0, "loose verdicts never count as completed work");
    assert!(!n.worksheet(), "a plain page is not a worksheet");
    let key = d.app.auto_specs()[0].key;
    let states = auto_states(&d, key);
    assert_eq!(states.len(), 3);
    assert!(matches!(states[0], LineState::Premise));
    assert!(matches!(states[1], LineState::Proven), "{states:?}");
    assert!(matches!(states[2], LineState::Proven), "{states:?}");
    d.wait(1.0);
    assert_eq!(d.app.wake(), None, "a settled loose page draws nothing");
}

#[test]
fn a_wrong_loose_step_is_wrong_and_typed_words_show_nothing() {
    let n = auto_note(911, &[("2x+6=14", 100.0, 200.0, 7), ("2x=8", 100.0, 310.0, 11), ("x=5", 100.0, 420.0, 13)]);
    let mut d = auto_desk(n);
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]));
    let key = d.app.auto_specs()[0].key;
    let states = auto_states(&d, key);
    assert!(matches!(states[2], LineState::Wrong { .. }), "{states:?}");
    assert_eq!(d.app.note().unwrap().auto_texts[&key][2], "x=5");

    // The same words typed, not written: nothing is read or marked.
    use smartnotes::model::{Body, Item};
    use smartnotes::theme::INK;
    let mut words = smartnotes::model::Note::blank(912, "words", INK);
    words.items_mut().push(Item::new(
        Body::Words { text: "2x+6=14\n2x=8\nx=5".into(), size: 28.0, color: INK, look: Default::default(), ticks: 0 },
        smartnotes::draw::rect(80.0, 120.0, 400.0, 300.0),
    ));
    let mut d = auto_desk(words);
    assert!(d.app.auto_specs().is_empty(), "typed words are not loose handwriting");
    assert!(!auto_read(&mut d, vec![strong_read("x=5")]));
    assert!(d.app.note().unwrap().auto_states.is_empty());
}

#[test]
fn writing_below_never_changes_the_loose_question_above() {
    let n = auto_note(913, &[("2x+6=14", 100.0, 200.0, 7), ("2x=8", 100.0, 310.0, 11), ("x=4", 100.0, 420.0, 13)]);
    let mut d = auto_desk(n);
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")]));
    let above = d.app.auto_specs()[0].clone();
    assert!(matches!(auto_states(&d, above.key)[2], LineState::Proven));

    draw_line(&mut d, 700.0);
    draw_line(&mut d, 810.0);
    d.wait(0.5);
    let specs = d.app.auto_specs();
    assert_eq!(specs[0].key, above.key, "the question above keeps its identity");
    assert_eq!(specs[0].stamp, above.stamp, "and its reading is untouched by the writing below");
    assert!(matches!(auto_states(&d, above.key)[2], LineState::Proven), "its verdict stands without a re-read");
}

#[test]
fn two_columns_of_loose_writing_stay_separate() {
    let n = auto_note(
        914,
        &[
            ("2x+6=14", 80.0, 200.0, 7),
            ("x+5=9", 620.0, 206.0, 11),
            ("2x=8", 80.0, 310.0, 13),
            ("x=4", 620.0, 316.0, 17),
        ],
    );
    let mut d = auto_desk(n);
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x+5=9"), strong_read("x=4")]));
    let specs = d.app.auto_specs();
    assert_eq!(specs.len(), 2, "{specs:?}");
    assert!(specs[0].lines[0].left < specs[1].lines[0].left, "left column first");
    for spec in &specs {
        assert_eq!(spec.lines.len(), 2);
        assert!(matches!(auto_states(&d, spec.key)[1], LineState::Proven), "{:?}", auto_states(&d, spec.key));
    }
}

#[test]
fn a_box_over_loose_ink_hands_it_to_the_box() {
    let n = auto_note(915, &[("2x+6=14", 100.0, 200.0, 7), ("2x=8", 100.0, 310.0, 11)]);
    let mut d = auto_desk(n);
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=8")]));
    let spec = d.app.auto_specs()[0].clone();
    assert!(matches!(auto_states(&d, spec.key)[1], LineState::Proven));

    // Box wins: one undo step, and the loose verdicts for that ink drop.
    let line = &spec.lines[0];
    let a = screen(&d, line.left - 24.0, line.top - 24.0);
    let b = screen(&d, line.right + 24.0, line.bottom + 24.0);
    d.app.tool = Tool::Question;
    d.drag(Kind::Pen, a, b);
    d.wait(0.5);
    let n = d.app.note().unwrap();
    assert_eq!(n.alive().count(), 1, "the drawn box is the one question now");
    assert!(n.items()[spec.lines[0].strokes[0]].question.is_some(), "the ink belongs to the box");
    assert!(!n.auto_states.contains_key(&spec.key), "loose verdicts never stand on boxed ink");
    assert!(d.app.auto_specs().iter().all(|s| s.key != spec.key));

    // Undoing the box hands the ink back, and it is read loose again.
    d.app.undo();
    d.wait(0.5);
    assert!(d.app.note().unwrap().questions.iter().all(|q| !q.alive));
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=8")]));
    assert!(matches!(auto_states(&d, spec.key)[1], LineState::Proven));
}

#[test]
fn undo_and_redo_of_a_lasso_move_drop_and_restore_loose_verdicts() {
    let n = auto_note(916, &[("2x+6=14", 100.0, 200.0, 7), ("2x=8", 100.0, 310.0, 11)]);
    let mut d = auto_desk(n);
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=8")]));
    let spec = d.app.auto_specs()[0].clone();
    assert!(matches!(auto_states(&d, spec.key)[1], LineState::Proven));

    let line = &spec.lines[1];
    let (x0, y0) = (line.left - 16.0, line.top - 16.0);
    let (x1, y1) = (line.right + 16.0, line.bottom + 16.0);
    d.app.tool = Tool::Lasso;
    d.path(Kind::Pen, &[
        screen(&d, x0, y0),
        screen(&d, x1, y0),
        screen(&d, x1, y1),
        screen(&d, x0, y1),
        screen(&d, x0, y0 + 8.0),
    ]);
    d.wait(2.0);
    // The drag takes hold of the selection just above the line: on the
    // decided line's own ink the press belongs to its tap feedback, as
    // it does for a boxed line.
    let a = screen(&d, line.left + 4.0, line.top - 10.0);
    d.drag(Kind::Pen, a, [a[0], a[1] + 160.0]);
    d.wait(0.5);
    assert!(!d.app.note().unwrap().auto_states.contains_key(&spec.key), "moved ink is a new question until re-read");

    d.app.undo();
    d.wait(0.5);
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=8")]));
    assert!(matches!(auto_states(&d, spec.key)[1], LineState::Proven), "undo puts the verdicts back");

    d.app.redo();
    d.wait(0.5);
    assert!(!d.app.note().unwrap().auto_states.contains_key(&spec.key), "redo moves the ink again, verdicts drop again");
}

#[test]
fn erasing_loose_ink_drops_only_its_verdicts() {
    let n = auto_note(917, &[("2x+6=14", 100.0, 200.0, 7), ("2x=8", 100.0, 310.0, 11), ("x+5=9", 100.0, 560.0, 13)]);
    let mut d = auto_desk(n);
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x+5=9")]));
    let specs = d.app.auto_specs();
    assert_eq!(specs.len(), 2, "{specs:?}");
    let (first, second) = (specs[0].clone(), specs[1].clone());
    assert!(matches!(auto_states(&d, first.key)[1], LineState::Proven));

    // Rub out the first line of the first question.
    let line = &first.lines[0];
    let (top, bottom) = (line.top + 4.0, line.bottom - 4.0);
    let steps = 10;
    let rub: Vec<[f32; 2]> = (0..=steps)
        .map(|i| {
            let x = line.left + 4.0 + (line.right - line.left - 8.0) * i as f32 / steps as f32;
            screen(&d, x, if i % 2 == 0 { top } else { bottom })
        })
        .collect();
    d.path(Kind::Eraser, &rub);
    d.wait(0.5);
    let n = d.app.note().unwrap();
    assert!(!n.auto_states.contains_key(&first.key), "the erased question's verdicts are gone");
    assert!(n.auto_states.contains_key(&second.key), "the other question is untouched: {:?}", n.auto_states.keys().collect::<Vec<_>>());
}

#[test]
fn page_reorder_and_clear_keep_loose_checks_honest() {
    use smartnotes::model::Page;
    use smartnotes::theme::INK;
    let h = smartnotes::model::PAGE_H;
    let mut n = smartnotes::model::Note::blank(918, "pages", INK);
    n.pages.push(Page::default());
    auto_write(&mut n, "2x+6=14", 100.0, 200.0, 7);
    auto_write(&mut n, "2x=8", 100.0, 310.0, 11);
    auto_write(&mut n, "x+5=9", 100.0, h + 200.0, 13);
    auto_write(&mut n, "x=4", 100.0, h + 310.0, 17);
    let mut d = auto_desk(n);
    let reads = || vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x+5=9"), strong_read("x=4")];
    assert!(auto_read(&mut d, reads()));
    assert_eq!(d.app.auto_specs().len(), 2);

    // The second page comes first; both questions are still found and read.
    d.app.tap(Hit::PageDown(0));
    d.wait(0.5);
    assert!(auto_read(&mut d, reads()));
    let specs = d.app.auto_specs();
    assert_eq!(specs.len(), 2, "{specs:?}");
    for spec in &specs {
        assert!(matches!(auto_states(&d, spec.key)[1], LineState::Proven));
    }

    // Clearing the page on screen takes its question with it; the other stands.
    d.app.tap(Hit::ClearPage);
    d.wait(0.5);
    let specs = d.app.auto_specs();
    assert_eq!(specs.len(), 1, "{specs:?}");
    assert!(d.app.note().unwrap().auto_states.contains_key(&specs[0].key));
}

#[test]
fn the_auto_check_setting_off_keeps_loose_ink_unread() {
    let n = auto_note(919, &[("2x+6=14", 100.0, 200.0, 7), ("2x=8", 100.0, 310.0, 11)]);
    let mut d = Desk::with(|a| {
        a.set_read_pause(0.1);
        a.reader_available();
        a.shelf.prefs.auto_check = false;
        a.notes.push(n.clone());
        a.open(a.notes.len() - 1);
    });
    assert!(d.app.auto_specs().is_empty(), "nothing is derived while the setting is off");
    assert!(!auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=8")]));
    assert!(d.app.note().unwrap().auto_states.is_empty());
}

#[test]
fn without_a_reader_loose_ink_is_never_read() {
    let n = auto_note(920, &[("2x+6=14", 100.0, 200.0, 7), ("2x=8", 100.0, 310.0, 11)]);
    let mut d = Desk::with(|a| {
        a.set_read_pause(0.1);
        a.notes.push(n.clone());
        a.open(a.notes.len() - 1);
    });
    assert!(d.app.auto_specs().is_empty(), "no reader, no automatic questions");
    assert!(!auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=8")]));
    assert!(d.app.note().unwrap().auto_states.is_empty());
}

#[test]
fn a_stale_reply_after_an_edit_is_dropped() {
    let n = auto_note(921, &[("2x+6=14", 100.0, 200.0, 7), ("2x=8", 100.0, 310.0, 11)]);
    let mut d = auto_desk(n);
    let spec = d.app.auto_specs()[0].clone();
    let batch = d.app.take_reader_batch().expect("the loose question is handed to the reader");
    assert!(batch.auto, "the batch says its lines are loose handwriting");
    assert_eq!(batch.lines.len(), 2);

    // The ink changes while the reply is away.
    let line = &spec.lines[0];
    let (top, bottom) = (line.top + 4.0, line.bottom - 4.0);
    let steps = 10;
    let rub: Vec<[f32; 2]> = (0..=steps)
        .map(|i| {
            let x = line.left + 4.0 + (line.right - line.left - 8.0) * i as f32 / steps as f32;
            screen(&d, x, if i % 2 == 0 { top } else { bottom })
        })
        .collect();
    d.path(Kind::Eraser, &rub);
    d.wait(0.5);

    assert!(!d.app.finish_reader_batch(batch.id, vec![strong_read("2x+6=14"), strong_read("2x=8")]), "a reply for other ink never lands");
    assert!(!d.app.note().unwrap().auto_states.contains_key(&spec.key));
}

#[test]
fn a_written_question_number_is_set_aside_on_loose_lines() {
    let n = auto_note(922, &[("1. 2x+6=14", 100.0, 200.0, 7), ("2x=8", 100.0, 310.0, 11)]);
    let mut d = auto_desk(n);
    assert!(auto_read(&mut d, vec![strong_read("1. 2x+6=14"), strong_read("2x=8")]));
    let key = d.app.auto_specs()[0].key;
    assert!(matches!(auto_states(&d, key)[1], LineState::Proven), "{:?}", auto_states(&d, key));
    assert_eq!(d.app.note().unwrap().auto_texts[&key][0], "2x+6=14", "feedback shows the mathematics, not the number");

    // A numbered line further down starts a fresh derivation in the same group.
    let n = auto_note(923, &[("2x+6=14", 100.0, 200.0, 7), ("2) 2x=8", 100.0, 310.0, 11), ("x=4", 100.0, 420.0, 13)]);
    let mut d = auto_desk(n);
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2) 2x=8"), strong_read("x=4")]));
    let key = d.app.auto_specs()[0].key;
    let n = d.app.note().unwrap();
    assert_eq!(n.auto_texts[&key][1], "2x=8");
    assert!(matches!(n.auto_states[&key][2], LineState::Proven), "{:?}", n.auto_states[&key]);
}

#[test]
fn live_answers_match_the_typed_sums_and_drop_on_ambiguity() {
    use smartnotes::reader::Read;
    let live_desk_with = |id: u64| {
        let n = auto_note(id, &[("12x4=", 100.0, 200.0, 7)]);
        Desk::with(|a| {
            a.set_read_pause(0.1);
            a.reader_available();
            a.shelf.prefs.live_sums = true;
            a.notes.push(n.clone());
            a.open(a.notes.len() - 1);
        })
    };

    // A confident reading ending in a bare '=': the typed sum's answer.
    let mut d = live_desk_with(924);
    assert!(auto_read(&mut d, vec![strong_read("12×4=")]));
    let key = d.app.auto_specs()[0].key;
    assert_eq!(d.app.note().unwrap().auto_answers[&key][0].as_deref(), Some("48"));

    // Every alternative must agree: a rival reading drops the answer.
    let mut d = live_desk_with(925);
    assert!(auto_read(&mut d, vec![Read::sure_with_alternatives("12×4=", vec!["12×9=".into()])]));
    let key = d.app.auto_specs()[0].key;
    assert_eq!(d.app.note().unwrap().auto_answers[&key][0], None, "12×9 is also possible, so no answer is drawn");

    // An alternative that only respaces the same sum keeps it.
    let mut d = live_desk_with(926);
    assert!(auto_read(&mut d, vec![Read::sure_with_alternatives("12×4=", vec!["12×4 =".into()])]));
    let key = d.app.auto_specs()[0].key;
    assert_eq!(d.app.note().unwrap().auto_answers[&key][0].as_deref(), Some("48"));

    // The answer belongs to the ink: erase the line and it is gone.
    let line = d.app.auto_specs()[0].lines[0].clone();
    let (top, bottom) = (line.top + 4.0, line.bottom - 4.0);
    let steps = 10;
    let rub: Vec<[f32; 2]> = (0..=steps)
        .map(|i| {
            let x = line.left + 4.0 + (line.right - line.left - 8.0) * i as f32 / steps as f32;
            screen(&d, x, if i % 2 == 0 { top } else { bottom })
        })
        .collect();
    d.path(Kind::Eraser, &rub);
    d.wait(0.5);
    assert!(!d.app.note().unwrap().auto_answers.contains_key(&key), "no ink, no answer");
}

#[test]
fn checking_loose_ink_changes_no_saved_byte() {
    let dir = folder("loose-save");
    std::fs::create_dir_all(&dir).unwrap();
    let saved = |dir: &Path| -> Vec<(String, Vec<u8>)> {
        let mut v: Vec<(String, Vec<u8>)> = std::fs::read_dir(dir)
            .unwrap()
            .flatten()
            .map(|e| (e.file_name().to_string_lossy().into_owned(), std::fs::read(e.path()).unwrap()))
            .collect();
        v.sort();
        v
    };
    let n = auto_note(928, &[("2x+6=14", 100.0, 200.0, 7), ("2x=8", 100.0, 310.0, 11)]);
    smartnotes::store::save_note(&dir, &n).unwrap();
    let before = saved(&dir);

    let mut d = auto_desk(n);
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=8")]));
    let checked = d.app.note().unwrap().clone();
    smartnotes::store::save_note(&dir, &checked).unwrap();

    assert_eq!(before, saved(&dir), "automatic verdicts are derived, never saved");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn help_on_loose_writing_points_at_that_line_alone() {
    use smartnotes::theme::{BAD, INK, OK};

    let n = auto_note(940, &[("2x+6=14", 100.0, 200.0, 7), ("2x=20", 100.0, 310.0, 11), ("x=10", 100.0, 420.0, 13)]);
    let mut d = auto_desk(n);
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=20"), strong_read("x=10")]));
    d.app.apply_explainer_settings(ExplainerSettings { base_url: "https://explainer.example.com".into(), model: "demo-model".into(), key_saved: true, key_from_environment: false });
    d.wait(0.5);
    let key = d.app.auto_specs()[0].key;
    let marks: Vec<_> = (0..3).map(|l| d.app.live_mark_auto(key, l)).collect();
    use smartnotes::app::LiveMark;
    assert_eq!(marks, [None, Some(LiveMark::Cross), Some(LiveMark::Link)]);
    // Neither the wrong line nor the one that follows from it is green.
    let colours: Vec<_> = d.app.scene.over.shapes.iter().map(|s| s.fill).collect();
    assert!(colours.contains(&BAD) && !colours.contains(&OK), "only red is shown: {colours:?}");
    assert_eq!(ink_colours(&d).into_iter().collect::<Vec<_>>(), vec![INK, BAD], "the wrong term stands in the error colour already");
    d.app.tap(Hit::LiveStepAuto(key, 1));
    d.wait(1.0);
    assert_eq!(d.app.shown_live_tip(), Some("Check the arithmetic on the right side."), "where to look comes first");
    assert_eq!(ink_colours(&d).len(), 2, "the wrong line alone changes colour");
    assert!(d.app.place(Hit::ExplainOnline).is_some(), "a proven wrong line can be explained");
    // The line carried along from it is not the one that slipped.
    d.app.tap(Hit::LiveStepAuto(key, 2));
    d.wait(1.0);
    assert_eq!(ink_colours(&d).into_iter().collect::<Vec<_>>(), vec![INK, BAD], "the carried line gets no tint of its own; the wrong line keeps its standing colour");
    assert!(d.app.place(Hit::ExplainOnline).is_none());
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_loose_domain_only_identity_is_yellow_and_never_green() {
    use smartnotes::app::LiveMark;
    use smartnotes::theme::{BAD, OK, YELLOW};

    let n = auto_note(941, &[("tan(x)cos(x)=sin(x)", 100.0, 200.0, 7)]);
    let mut d = auto_desk(n);
    assert!(auto_read(&mut d, vec![strong_read("tan(x)cos(x)=sin(x)")]));
    d.wait(0.5);
    let key = d.app.auto_specs()[0].key;
    assert!(matches!(auto_states(&d, key)[0], LineState::TrigDomainOnly { .. }));
    assert_eq!(d.app.live_mark_auto(key, 0), Some(LiveMark::Diamond));
    let near = |a: smartnotes::theme::Rgba| d.app.scene.over.shapes.iter().any(|s| s.fill == a);
    assert!(!near(OK) && !near(BAD), "a partly defined line is neither right nor wrong");
    let yellow = smartnotes::theme::stand_out(YELLOW, &[d.app.note().unwrap().paper_at(200.0)], smartnotes::theme::READABLE);
    assert!(near(yellow), "the mark is yellow");
    d.app.tap(Hit::LiveStepAuto(key, 0));
    d.wait(1.0);
    assert!(d.app.shown_live_tip().unwrap().contains("undefined"));
    // It proves nothing on the full domain, so it is not progress.
    assert!(d.app.progress.events.is_empty());
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_written_question_with_no_answer_yet_is_dragged_for_it() {
    const ASKED: &str = "int_0^2 (3x^2-2x+1) dx =";
    let said = "Not answered yet. Spread on it for the steps, or drag it down for the answer.";
    let mut boxed = checked_step_desk(vec![strong_read(ASKED)]);
    let tap = step_middle(&boxed, 0);
    let mut loose = auto_desk(auto_note(943, &[(ASKED, 100.0, 200.0, 7)]));
    assert!(auto_read(&mut loose, vec![strong_read(ASKED)]));
    loose.wait(0.5);
    let line = loose.app.auto_specs()[0].lines[0].clone();
    let at = screen(&loose, (line.left + line.right) / 2.0, (line.top + line.bottom) / 2.0);
    for (d, at) in [(&mut boxed, tap), (&mut loose, at)] {
        d.send(3, Kind::Finger, Phase::Down, at[0], at[1]);
        d.send(3, Kind::Finger, Phase::Up, at[0], at[1]);
        d.wait(0.6);
        assert_eq!((d.app.shown_live_tip(), d.app.shown_answer()), (Some(said), None), "a tap gives nothing away");
        tap_and_drag(d, at, 120.0);
        assert_eq!(d.app.shown_answer(), Some("= 6"));
    }
}

#[test]
fn loose_steps_unfold_and_pull_like_boxed_ones() {
    let n = auto_note(942, &[("2x+6=14", 100.0, 200.0, 7), ("2x=20", 100.0, 310.0, 11)]);
    let mut d = auto_desk(n);
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=20")]));
    d.app.apply_explainer_settings(ExplainerSettings { base_url: "https://explainer.example.com".into(), model: "demo-model".into(), key_saved: true, key_from_environment: false });
    d.wait(0.5);
    let key = d.app.auto_specs()[0].key;
    let lines = d.app.auto_specs()[0].lines.clone();
    let c = screen(&d, (lines[1].left + lines[1].right) / 2.0, lines[1].bottom);
    let spread = |d: &mut Desk, out: bool| {
        let end = if out { 95.0 } else { 8.0 };
        pinch(d, [c[0], c[1] - 35.0], [c[0], c[1] - end], [c[0], c[1] + 35.0], [c[0], c[1] + end], 6, 0.0);
        d.wait(0.6);
    };
    let (zoom, ink) = (d.app.scene.camera.zoom, d.ink());
    spread(&mut d, true);
    assert_eq!(d.app.shown_steps(), Some(vec!["Check the arithmetic on the right side.", "2x=8", "x = 4"]));
    spread(&mut d, false);
    assert_eq!(d.app.shown_steps(), None, "closing folds them away");
    d.app.tap(Hit::LiveStepAuto(key, 1));
    d.wait(0.6);
    assert_eq!((d.app.live_tip_level(), d.app.shown_live_tip()), (Some(1), Some("Check the arithmetic on the right side.")));
    d.app.tap(Hit::LiveStepAuto(key, 1));
    d.wait(0.6);
    let middle = |d: &Desk, l: usize| screen(d, (lines[l].left + lines[l].right) / 2.0, (lines[l].top + lines[l].bottom) / 2.0);
    let at = middle(&d, 1);
    tap_and_drag(&mut d, at, 120.0);
    assert_eq!(d.app.live_tip_level(), Some(2));
    assert_eq!(d.app.shown_answer(), Some("2x=8"));
    assert!(d.app.shown_live_tip().unwrap().contains("x = 10"), "with the checker's evidence");
    d.app.tap(Hit::ExplainOnline);
    assert!(d.app.explain_consent().is_some() && !d.app.explain_waiting(), "asked, not sent");
    for level in [Some(2), Some(1), None] {
        spread(&mut d, false);
        assert_eq!(d.app.live_tip_level(), level);
    }
    // The given line has no mark, but its answer comes out all the same.
    let at = middle(&d, 0);
    tap_and_drag(&mut d, at, 120.0);
    assert_eq!(d.app.shown_answer(), Some("x = 4"));
    assert_eq!((d.app.scene.camera.zoom, d.ink()), (zoom, ink), "none of it zoomed or wrote");
    assert_eq!(d.app.wake(), None);
}



#[test]
fn only_the_characters_that_slipped_change_colour() {
    use smartnotes::theme::INK;
    let n = auto_note(943, &[("2x+6=14", 100.0, 200.0, 7), ("2x=20", 100.0, 310.0, 11)]);
    let strokes = |text: &str| smartnotes::hand::write(text, 0.0, 0.0, 48.0, 11).iter().map(|(_, s)| s.len()).sum::<usize>();
    let mut d = auto_desk(n);
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=20")]));
    d.wait(0.5);
    let spec = d.app.auto_specs()[0].clone();
    let changed = |d: &Desk| d.app.scene.ink.shapes.iter().filter(|s| s.fill != INK).map(|s| s.a[0].min(s.a[2])).fold(f32::MAX, f32::min);
    let equals = spec.lines[1].left + (spec.lines[1].right - spec.lines[1].left) * 0.5;
    assert!(changed(&d) > equals, "the wrong term stands in the error colour before help opens: {} past {equals}", changed(&d));
    assert!(ink_colours(&d).contains(&smartnotes::theme::BAD), "and it is the error colour");
    d.app.tap(Hit::LiveStepAuto(spec.key, 1));
    d.wait(1.0);
    assert!(strokes("2x=20") > strokes("20"));
    assert_eq!(ink_colours(&d).len(), 2);
    assert!(changed(&d) > equals, "only the 20 changes: {} past {equals}", changed(&d));
}

#[test]
fn a_line_that_climbs_is_levelled_with_its_signs() {
    use smartnotes::model::{Item, Nib, Point};
    use smartnotes::theme::INK;
    let line = |slope: f32, text: &str| -> Vec<Item> {
        let strokes = smartnotes::hand::write(text, 100.0, 300.0, 48.0, 5).into_iter().flat_map(|(_, s)| s);
        strokes.map(|s| Item::ink(s.iter().map(|p| Point { x: p.x, y: p.y + slope * (p.x - 100.0), r: p.r }).collect(), Nib::Ball, INK)).collect()
    };
    let level = |items: &[Item]| smartnotes::clean::level(&items.iter().enumerate().collect::<Vec<_>>());
    let (flat, tilted) = (line(0.0, "2x+6=14"), line(-0.1, "2x+6=14"));
    assert!(level(&flat).is_empty(), "a level line is left alone");
    let moved = level(&tilted);
    assert_eq!(moved.len(), tilted.len(), "every stroke moves, signs too");
    let foot = |k: usize| moved[k].1.iter().map(|p| p.y).fold(f32::MIN, f32::max) - flat[k].bounds.bottom();
    let feet: Vec<f32> = (0..flat.len()).map(foot).collect();
    let (lo, hi) = feet.iter().fold((f32::MAX, f32::MIN), |(a, b), f| (a.min(*f), b.max(*f)));
    assert!(hi - lo < 4.0, "the climb is gone: {feet:?}");
    for (k, points) in &moved {
        assert!(points.iter().zip(tilted[*k].points()).all(|(a, b)| a.x == b.x && a.r == b.r), "only up or down");
    }
    assert!(level(&line(-0.4, "2x+6=14")).is_empty(), "writing on purpose at an angle stays");
    assert!(level(&line(-0.1, "2")).is_empty());
}

// ---- progress history ----

#[test]
fn handwritten_checked_lines_are_recorded_once() {
    use smartnotes::concepts::Concept;
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let reads = vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")];
    let mut reader = Fixture::for_lines(&n, 0, &reads);
    assert!(d.app.read_due(&mut reader));
    // The premise is not evidence; the proved step and the wrong step are.
    assert_eq!(d.app.progress.events.len(), 2);
    let (right, wrong) = (&d.app.progress.events[0], &d.app.progress.events[1]);
    assert!(right.right && right.first_try && !right.help);
    assert!(!wrong.right && !wrong.first_try);
    assert_eq!(right.topic, Concept::LinearEquations);
    assert_eq!(wrong.topic, Concept::LinearEquations);
    // Reopening the note reads the same ink again and adds nothing.
    let idx = d.app.notes.len() - 1;
    d.app.go_home();
    d.app.open(idx);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &reads);
    let _ = d.app.read_due(&mut reader);
    assert_eq!(d.app.progress.events.len(), 2, "a re-read of the same lines is not new evidence");
    // Undo and redo bring the same ink back; reading it again adds nothing.
    d.app.undo();
    d.app.redo();
    d.wait(0.5);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &reads);
    let _ = d.app.read_due(&mut reader);
    assert_eq!(d.app.progress.events.len(), 2, "undo and redo are not new work");
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "a settled app draws nothing");
}

#[test]
fn typed_lines_record_when_the_box_closes_not_at_keystrokes() {
    use smartnotes::concepts::Concept;
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    for c in "2x+6=14\n2x=8\nx=5".chars() {
        d.app.key(c);
        assert!(d.app.progress.events.is_empty(), "an open text box records nothing");
    }
    d.app.tap(Hit::Tool(Tool::Pen));
    assert_eq!(d.app.progress.events.len(), 2);
    assert!(d.app.progress.events[0].right);
    assert!(!d.app.progress.events[1].right);
    assert_eq!(d.app.progress.events[0].topic, Concept::LinearEquations);
    // Fixing the wrong line in the same box: right, but not first try.
    d.app.tap(Hit::Word(0, 2));
    d.app.tap(Hit::Word(0, 2));
    assert!(d.app.is_typing());
    d.app.key('\u{8}');
    d.write("4");
    d.app.tap(Hit::Tool(Tool::Pen));
    assert_eq!(d.app.progress.events.len(), 3);
    let fixed = &d.app.progress.events[2];
    assert!(fixed.right && !fixed.first_try, "right after a wrong try at the same step");
    assert!(fixed.help, "the hint opened on that line before fixing it counts");
}

#[test]
fn unsure_premise_and_demo_lines_leave_no_history() {
    let mut d = Desk::demo();
    d.wait(2.0);
    assert!(d.app.progress.events.is_empty(), "the scripted demo is not the writer's work");
    drop(d);
    let mut t = Desk::new();
    t.app.tool = Tool::Words;
    t.tap(300.0, 240.0);
    t.write("helo world\n2x+6=14");
    t.app.tap(Hit::Tool(Tool::Pen));
    assert!(t.app.progress.events.is_empty(), "prose and a premise are not evidence");
}

#[test]
fn turning_progress_off_records_nothing_and_keeps_what_is_there() {
    use smartnotes::settings::Set;
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("2x+6=14\n2x=9");
    d.app.tap(Hit::Tool(Tool::Pen));
    assert_eq!(d.app.progress.events.len(), 1);
    assert!(!d.app.progress.events[0].right);
    d.app.tap(Hit::Set(Set::Progress));
    assert!(!d.app.shelf.prefs.progress);
    d.app.tap(Hit::Word(0, 1));
    d.app.tap(Hit::Word(0, 1));
    assert!(d.app.is_typing());
    d.app.key('\u{8}');
    d.write("8");
    d.app.tap(Hit::Tool(Tool::Pen));
    assert_eq!(d.app.progress.events.len(), 1, "off means nothing is recorded");
    d.app.tap(Hit::Set(Set::Progress));
    assert!(d.app.shelf.prefs.progress);
    assert_eq!(d.app.progress.events.len(), 1, "the history stays until it is cleared");
}

#[test]
fn a_progress_file_that_wont_open_is_set_aside() {
    let dir = folder("progress-corrupt");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("progress.json"), b"not json").unwrap();
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    assert!(app.progress.events.is_empty());
    assert!(dir.join("progress.unreadable").exists(), "the unreadable file is kept, not overwritten");
    assert!(!dir.join("progress.json").exists());
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn restoring_a_backup_merges_progress_without_duplicates() {
    use smartnotes::concepts::Concept;
    use smartnotes::progress::Event;
    let ev = |key: u64| Event { time: 1000 + key, topic: Concept::Limits, right: true, first_try: true, help: false, key, step: key };
    let dir = folder("progress-restore");
    let backup = folder("progress-backup");
    let app = App::load(1200.0, 750.0, 2.0, &dir);
    let mut h = smartnotes::progress::History { events: vec![ev(1)] };
    smartnotes::progress::save(&dir, &mut h).unwrap();
    let bk = App::load(1200.0, 750.0, 2.0, &backup);
    let mut h2 = smartnotes::progress::History { events: vec![ev(1), ev(2)] };
    smartnotes::progress::save(&backup, &mut h2).unwrap();
    let mut shelf = app.shelf.clone();
    let notes = app.notes.clone();
    smartnotes::store::restore(&dir, &backup, &mut shelf, &notes).unwrap();
    let merged = smartnotes::progress::load(&dir);
    assert_eq!(merged.events.len(), 2, "the backup's new event joins, the shared one stays single");
    smartnotes::store::restore(&dir, &backup, &mut shelf, &notes).unwrap();
    assert_eq!(smartnotes::progress::load(&dir).events.len(), 2, "restoring again adds nothing");
    drop(app);
    drop(bk);
    std::fs::remove_dir_all(dir).unwrap();
    std::fs::remove_dir_all(backup).unwrap();
}

#[test]
fn the_progress_screen_opens_clears_and_settles() {
    use smartnotes::concepts::Concept;
    let mut d = Desk::with(|a| a.go_home());
    d.app.progress.events = vec![
        smartnotes::progress::Event { time: 1000, topic: Concept::Limits, right: true, first_try: true, help: false, key: 11, step: 11 },
        smartnotes::progress::Event { time: 2000, topic: Concept::Limits, right: false, first_try: false, help: false, key: 12, step: 12 },
    ];
    d.app.tap(Hit::Progress);
    assert_eq!(d.app.screen, Screen::Progress);
    d.wait(1.0);
    d.app.frame(d.t);
    // Clearing asks first, then clears only the history.
    d.app.tap(Hit::Sure(Sure::ClearProgress));
    d.app.frame(d.t);
    assert_eq!(d.app.progress.events.len(), 2, "nothing is cleared before the confirm");
    d.app.tap(Hit::ClearProgress);
    assert!(d.app.progress.events.is_empty());
    d.wait(3.0);
    assert_eq!(d.app.wake(), None, "a settled Progress screen draws nothing");
}

#[test]
fn loose_lines_are_recorded_once_wherever_the_work_is_moved() {
    let lines = ["2x+6=14", "2x=20", "x=10"];
    let at = |dy: f32| [(lines[0], 100.0, 200.0 + dy, 7), (lines[1], 100.0, 310.0 + dy, 11), (lines[2], 100.0, 420.0 + dy, 13)];
    let reads = || lines.iter().map(|t| strong_read(*t)).collect::<Vec<_>>();
    let mut d = auto_desk(auto_note(950, &at(0.0)));
    assert!(auto_read(&mut d, reads()));
    assert_eq!(d.app.progress.events.len(), 1, "a premise and a carried line are not evidence");
    assert!(!d.app.progress.events[0].right);
    let key = d.app.auto_specs()[0].key;
    d.app.tap(Hit::LiveStepAuto(key, 1));
    // The same work lower down the page is still the same work.
    let i = d.app.notes.len() - 1;
    d.app.notes[i] = auto_note(950, &at(60.0));
    while d.app.notes[i].rev() < 50 {
        d.app.notes[i].items_mut();
    }
    d.app.go_home();
    d.app.open(i);
    d.wait(0.5);
    assert!(auto_read(&mut d, reads()));
    assert_eq!(d.app.progress.events.len(), 1);
    // Put right after its help was opened: neither a first try nor unaided.
    d.app.notes[i] = auto_note(950, &[(lines[0], 100.0, 200.0, 7), ("2x=8", 100.0, 310.0, 11)]);
    while d.app.notes[i].rev() < 90 {
        d.app.notes[i].items_mut();
    }
    d.app.go_home();
    d.app.open(i);
    d.wait(0.5);
    assert!(auto_read(&mut d, vec![strong_read("2x+6=14"), strong_read("2x=8")]));
    let last = d.app.progress.events.last().unwrap();
    assert_eq!(d.app.progress.events.len(), 2);
    assert!(last.right && last.help && !last.first_try);
}

#[test]
fn restoring_keeps_progress_that_was_not_saved_yet() {
    let (from, to) = (folder("progress-unsaved-from"), folder("progress-unsaved-to"));
    let typed = |dir: &std::path::Path, text: &str| {
        let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, dir), |a| a.new_note());
        d.app.tool = Tool::Words;
        d.tap(300.0, 240.0);
        d.write(text);
        d.app.tap(Hit::Tool(Tool::Pen));
        assert_eq!(d.app.progress.events.len(), 1);
        d
    };
    typed(&from, "2x+6=14\n2x=8").app.save();
    let mut d = typed(&to, "3x=12\nx=5");
    std::fs::create_dir_all(to.join("restore")).unwrap();
    for e in std::fs::read_dir(&from).unwrap().flatten() {
        std::fs::copy(e.path(), to.join("restore").join(e.file_name())).unwrap();
    }
    d.app.restored();
    assert_eq!(d.app.progress.events.len(), 2, "both the backup's line and the unsaved one");
    d.app.save();
    drop(d);
    assert_eq!(App::load(1200.0, 750.0, 2.0, &to).progress.events.len(), 2);
    std::fs::remove_dir_all(from).unwrap();
    std::fs::remove_dir_all(to).unwrap();
}

#[test]
fn seeded_steps_never_leak_a_correction_and_between_always_proves() {
    use smartnotes::math::{check_step, Step};
    // A small deterministic generator (no external crates): linear
    // steps, their expansions, and the usual slips made in them.
    let mut seed: u64 = 0x5eed_1234;
    let mut next = move || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as i64
    };
    let signed = |v: i64| if v >= 0 { format!("+{v}") } else { format!("{v}") };
    let mut located_found = 0usize;
    let mut between_shown = 0usize;
    for _ in 0..1200 {
        let a = next().rem_euclid(9) + 1;
        let b = next().rem_euclid(19) - 9;
        let s = next().rem_euclid(21) - 10;
        let c = a * s + b;
        let prev = format!("{a}x{}={c}", signed(b));
        match next().rem_euclid(6) {
            0 => {
                // Correct divide: between must prove in sequence.
                let cur = format!("x={s}");
                assert_eq!(check_step(&prev, &cur), Step::Right, "{prev} -> {cur}");
                let got = smartnotes::insight::between(&prev, &cur);
                assert!(got.len() <= 5);
                let mut at = prev.as_str();
                for line in &got {
                    assert_eq!(check_step(at, line), Step::Right, "{at} -> {line}");
                    at = line;
                }
                assert_eq!(check_step(at, &cur), Step::Right, "{at} -> {cur}");
                if !got.is_empty() {
                    between_shown += 1;
                }
            }
            1 => {
                // Wrong constant after dividing.
                let cur = format!("x={}", s + 1);
                assert_ne!(check_step(&prev, &cur), Step::Right, "{prev} -> {cur}");
                if let Some(loc) = smartnotes::insight::locate(&prev, &cur) {
                    located_found += 1;
                    let hint = smartnotes::insight::located_hint(&loc);
                    assert!(hint.starts_with("Check"), "{hint}");
                    assert!(!hint.chars().any(|ch| ch.is_ascii_digit()), "hint carries no correction value: {hint}");
                    assert!(!hint.contains(&cur), "hint never contains the line: {hint}");
                }
            }
            2 => {
                // Dropped term: the constant never moved.
                if b == 0 {
                    continue;
                }
                let cur = format!("{a}x={c}");
                assert_ne!(check_step(&prev, &cur), Step::Right, "{prev} -> {cur}");
                if let Some(loc) = smartnotes::insight::locate(&prev, &cur) {
                    located_found += 1;
                    let hint = smartnotes::insight::located_hint(&loc);
                    assert!(!hint.chars().any(|ch| ch.is_ascii_digit()), "{hint}");
                }
            }
            3 => {
                // Sign slip: the constant moved the wrong way.
                let cur = format!("{a}x={}", c + b);
                if b == 0 {
                    continue;
                }
                assert_ne!(check_step(&prev, &cur), Step::Right, "{prev} -> {cur}");
                if let Some(loc) = smartnotes::insight::locate(&prev, &cur) {
                    located_found += 1;
                    let hint = smartnotes::insight::located_hint(&loc);
                    assert!(!hint.chars().any(|ch| ch.is_ascii_digit()), "{hint}");
                }
            }
            4 => {
                // A distributive start, correctly opened then solved.
                let prev2 = format!("{a}(x{})={}", signed(b), a * (s + b));
                let cur = format!("x={s}");
                assert_eq!(check_step(&prev2, &cur), Step::Right, "{prev2} -> {cur}");
                let got = smartnotes::insight::between(&prev2, &cur);
                assert!(got.len() <= 5);
                let mut at = prev2.as_str();
                for line in &got {
                    assert_eq!(check_step(at, line), Step::Right, "{at} -> {line}");
                    at = line;
                }
                assert_eq!(check_step(at, &cur), Step::Right, "{at} -> {cur}");
                if !got.is_empty() {
                    between_shown += 1;
                }
            }
            _ => {
                // Arithmetic slip on the right side after moving terms.
                let d = next().rem_euclid(5) + 1;
                let cur = format!("{a}x={}", c - b + d);
                assert_ne!(check_step(&prev, &cur), Step::Right, "{prev} -> {cur}");
                if let Some(loc) = smartnotes::insight::locate(&prev, &cur) {
                    located_found += 1;
                    let hint = smartnotes::insight::located_hint(&loc);
                    assert!(!hint.chars().any(|ch| ch.is_ascii_digit()), "{hint}");
                }
            }
        }
    }
    assert!(located_found > 100, "the seeded slips locate often enough to matter: {located_found}");
    assert!(between_shown > 100, "the seeded skips open often enough to matter: {between_shown}");
    assert!(smartnotes::insight::between("x=4", "x=4").is_empty(), "nothing skipped shows nothing");
}

#[test]
fn typed_rows_unfold_and_pull_like_handwritten_ones() {
    let (mut d, c) = typed_wrong_desk();
    d.app.apply_explainer_settings(ExplainerSettings {
        base_url: "https://explainer.example.com".into(),
        model: "demo-model".into(),
        key_saved: true,
        key_from_environment: false,
    });
    let zoom = d.app.scene.camera.zoom;
    spread_typed_row(&mut d, c, true);
    assert_eq!(d.app.shown_steps(), Some(vec!["Check the arithmetic on the right side.", "x=4"]));
    spread_typed_row(&mut d, c, false);
    assert_eq!(d.app.shown_steps(), None);
    d.app.tap(Hit::Word(0, 2));
    assert_eq!(d.app.word_hint_level(), Some(1), "a tap opens the located hint");
    assert_eq!(d.app.shown_hint(), Some("Check the arithmetic on the right side."));
    d.app.tap(Hit::WordExplainOnline);
    assert_eq!(d.app.word_hint_level(), Some(3));
    assert!(d.app.explain_consent().is_some(), "the consent card shows");
    assert!(!d.app.explain_waiting(), "nothing was sent");
    // Closing hides consent, back to the evidence.
    spread_typed_row(&mut d, c, false);
    assert_eq!(d.app.word_hint_level(), Some(2));
    assert!(d.app.explain_consent().is_none());
    assert_eq!(d.app.shown_hint(), Some("x = 5 fits one line but not the other. Check this number."));
    assert_eq!(d.app.scene.camera.zoom, zoom);
    assert_eq!(d.app.wake(), None);
}

/// A typed desk whose third paragraph is a proved wrong step, with the
/// screen point of its row's bottom edge.
fn typed_wrong_desk() -> (Desk, [f32; 2]) {
    typed_desk("2x+6=14\n2x=8\nx=5", 2)
}

/// A desk with `text` typed on it, and the screen point of the bottom edge
/// of paragraph `para`.
fn typed_desk(text: &str, para: usize) -> (Desk, [f32; 2]) {
    typed_desk_at(240.0, text, para)
}

/// [`typed_desk`] with the text starting `y` down the screen.
fn typed_desk_at(y: f32, text: &str, para: usize) -> (Desk, [f32; 2]) {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, y);
    d.write(text);
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    let c = {
        let n = d.app.note().unwrap();
        let k = (0..n.items().len()).find(|&i| n.items()[i].alive && matches!(n.items()[i].body, Body::Words { .. })).unwrap();
        let Body::Words { text, size, look, ticks, .. } = &n.items()[k].body else { unreachable!() };
        let runs = smartnotes::words::runs(&d.app.scene.text, text, *size, look, *ticks, n.items()[k].bounds.w, false);
        let n0 = runs.iter().position(|r| r.para == para).unwrap();
        let r = &runs[n0];
        let b = n.items()[k].bounds;
        screen(&d, b.x + r.x + r.w / 2.0, b.y + r.y + r.h)
    };
    (d, c)
}

fn spread_typed_row(d: &mut Desk, c: [f32; 2], out: bool) {
    let end = if out { 95.0 } else { 8.0 };
    pinch(d, [c[0], c[1] - 35.0], [c[0], c[1] - end], [c[0], c[1] + 35.0], [c[0], c[1] + end], 6, 0.0);
    d.wait(0.6);
}

/// Drags the mark beside the wrong typed row down, its card being open.
fn pull_typed_row(d: &mut Desk) {
    let at = d.app.place(Hit::Word(0, 2)).expect("the mark shows");
    d.wait(1.0);
    drag_slowly(d, at, 120.0);
    d.wait(0.6);
}

/// The middle of the typed row whose bottom edge is `c`.
fn row_middle(c: [f32; 2]) -> [f32; 2] {
    [c[0], c[1] - 14.0]
}

#[test]
fn a_typed_question_is_dragged_for_its_answer_like_a_handwritten_one() {
    // A finger with the pen in hand, or with the text tool still up.
    for tool in [Tool::Pen, Tool::Words] {
        let (mut d, c) = typed_desk_at(460.0, "int_0^2 (3x^2-2x+1) dx =", 0);
        // Typing lifted the line. Put it back down where the tools, which go
        // to the top while typing, do not land on it.
        let was = d.app.scene.camera.y;
        d.drag(Kind::Finger, [800.0, 420.0], [800.0, 620.0]);
        d.wait(1.5);
        let c = [c[0], c[1] + d.app.scene.camera.y - was];
        assert!(c[1] > 380.0, "{c:?}");
        d.app.tool = tool;
        let (cam, at) = (d.app.scene.camera, row_middle(c));
        tap_and_drag(&mut d, at, 120.0);
        assert_eq!(d.app.shown_answer(), Some("= 6"), "with {tool:?}");
        assert!(!d.app.is_typing());
        // What it says has to fit what is typed.
        d.app.tool = Tool::Words;
        d.tap(at[0], at[1]);
        d.wait(0.6);
        assert!(d.app.is_typing(), "a tap still edits the line");
        assert_eq!(d.app.shown_answer(), None);
        assert!(d.app.scene.camera.zoom == cam.zoom);
    }
    // Resting on it first does the same, and lets go early to put it back.
    let (mut d, c) = typed_desk("int_0^2 (3x^2-2x+1) dx =", 0);
    let [x, y] = row_middle(c);
    for (far, shown) in [(30.0, None), (120.0, Some("= 6"))] {
        d.wait(1.0);
        d.send(3, Kind::Finger, Phase::Down, x, y);
        d.wait(0.7);
        d.app.frame(d.t);
        for k in 1..=20 {
            d.send(3, Kind::Finger, Phase::Move, x, y + far * k as f32 / 20.0);
            d.wait(0.02);
        }
        d.wait(0.2);
        d.send(3, Kind::Finger, Phase::Up, x, y + far);
        d.wait(0.6);
        assert_eq!(d.app.shown_answer(), shown, "after {far}");
    }
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_mouse_drags_a_typed_question_for_its_answer() {
    let (mut d, c) = typed_desk("d/dx (x^2 sin(x)) =", 0);
    d.app.tool = Tool::Words;
    let [x, y] = row_middle(c);
    d.drag(Kind::Mouse, [x, y], [x, y + 120.0]);
    d.wait(0.6);
    assert!(d.app.shown_answer().is_some_and(|a| a.contains("cos(x)")), "{:?}", d.app.shown_answer());
    assert!(!d.app.is_typing(), "and does not start typing");
}

#[test]
fn a_drag_on_typed_words_still_scrolls() {
    let (mut d, c) = typed_desk("read chapter 4", 0);
    let y0 = d.app.scene.camera.y;
    let at = row_middle(c);
    tap_and_drag(&mut d, at, -120.0);
    assert!(d.app.scene.camera.y < y0 - 60.0, "nothing to show, so the page moves");
    assert_eq!(d.app.shown_answer(), None);
}

/// A trackpad pinch at `at` that ends `wide` times as wide as it began.
fn trackpad(d: &mut Desk, at: [f32; 2], wide: f32) {
    d.app.pinch(at[0], at[1], 1.0, Phase::Down);
    for _ in 0..10 {
        d.app.pinch(at[0], at[1], wide.powf(0.1), Phase::Move);
        d.wait(0.01);
    }
    d.app.pinch(at[0], at[1], 1.0, Phase::Up);
    d.wait(0.6);
}

#[test]
fn a_trackpad_pinch_over_a_line_opens_its_steps_and_zooms_elsewhere() {
    let (mut d, c) = typed_desk("int_0^2 (3x^2-2x+1) dx =", 0);
    let (at, zoom) = (row_middle(c), d.app.scene.camera.zoom);
    trackpad(&mut d, at, 1.2);
    let some = d.app.shown_steps().expect("a small pinch shows a step").len();
    trackpad(&mut d, at, 3.0);
    let all = d.app.shown_steps().expect("a full one shows them all");
    assert!(all.len() > some, "{some} then {}", all.len());
    assert_eq!(all.last(), Some(&"= 6"));
    assert_eq!(d.app.scene.camera.zoom, zoom, "and the page stays put");
    trackpad(&mut d, at, 0.3);
    assert_eq!(d.app.shown_steps(), None, "closing folds them");
    trackpad(&mut d, at, 0.8);
    assert!(d.app.scene.camera.zoom < zoom, "with nothing to fold it zooms out");
    let zoom = d.app.scene.camera.zoom;
    trackpad(&mut d, [at[0], at[1] + 300.0], 1.5);
    assert!(d.app.scene.camera.zoom > zoom && d.app.shown_steps().is_none(), "and away from the line it zooms in");
    d.wait(1.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typed_maths_stands_as_maths_until_it_is_typed_in_again() {
    let mut d = Desk::new();
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.write("Week 3\nint_0^1 (x^2+1)/2 dx = 2/3\nx=4");
    d.wait(0.3);
    // Typed out it takes a sign for every `_`, `^`, `/` and bracket over a
    // fraction; set as maths those are gone.
    let signs = |d: &Desk| d.app.scene.mid.shapes.iter().filter(|s| s.kind == 2).count();
    let typed = signs(&d);
    let h = d.app.note().unwrap().items()[0].bounds.h;
    d.app.tap(Hit::Tool(Tool::Pen));
    d.wait(0.6);
    assert!(signs(&d) < typed, "it is set once it is put down: {} of {typed}", signs(&d));
    let Body::Words { text, .. } = &d.app.note().unwrap().items()[0].body else { unreachable!() };
    assert_eq!(text, "Week 3\nint_0^1 (x^2+1)/2 dx = 2/3\nx=4", "the note keeps what was typed");
    assert_eq!(d.app.note().unwrap().items()[0].bounds.h, h, "nothing moves when it is put down");
    let b = d.app.note().unwrap().items()[0].bounds;
    d.app.tool = Tool::Words;
    let c = d.app.scene.camera;
    d.tap(c.x + c.zoom * (b.x + 20.0), c.y + c.zoom * (b.y + 10.0));
    d.wait(0.3);
    assert_eq!((d.app.is_typing(), signs(&d)), (true, typed), "typing in it again shows what was typed");
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_typed_question_unfolds_its_working() {
    let page = "d/dx (x^2 sin(x)) =\n\nint_0^2 (3x^2-2x+1) dx =";
    for (para, last) in [(0, "x^2 cos(x)"), (2, "= 6")] {
        let (mut d, c) = typed_desk(page, para);
        let zoom = d.app.scene.camera.zoom;
        spread_typed_row(&mut d, c, true);
        let steps = d.app.shown_steps().unwrap_or_else(|| panic!("paragraph {para} unfolds"));
        assert!(steps.last().unwrap().contains(last), "{steps:?}");
        assert_eq!(d.app.scene.camera.zoom, zoom);
        assert_eq!(d.app.wake(), None);
    }
    // It works straight from typing, and typing on folds it away.
    let (mut d, c) = typed_desk("d/dx (x^2 sin(x)) =", 0);
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    assert!(d.app.is_typing());
    spread_typed_row(&mut d, c, true);
    assert!(d.app.shown_steps().is_some());
    assert!(!d.app.is_typing(), "the first finger put the box down");
    d.tap(300.0, 240.0);
    d.write("7");
    d.wait(0.6);
    assert_eq!(d.app.shown_steps(), None, "the line they went under has changed");
}

#[test]
fn steps_that_would_end_behind_the_tools_lift_the_page() {
    let (mut d, c) = typed_desk("x^3 + y^3 = 6xy\ndy/dx =", 1);
    let before = d.app.scene.camera;
    spread_typed_row(&mut d, c, true);
    assert_eq!(d.app.shown_steps().map(|s| s.len()), Some(4));
    let after = d.app.scene.camera;
    assert!(after.y < before.y, "{} then {}", before.y, after.y);
    assert_eq!((after.x, after.zoom), (before.x, before.zoom), "it only moves up");
    assert!(c[1] + after.y - before.y > 90.0, "and the line they explain stays in sight");
    assert_eq!(d.app.wake(), None);
}

#[test]
fn typing_gives_back_the_room_it_took_for_the_tools() {
    let mut d = Desk::new();
    let rest = d.app.scene.camera;
    d.app.tool = Tool::Words;
    d.tap(400.0, 110.0);
    assert!(d.app.scene.camera.y > rest.y, "the page came down to clear the tools");
    d.write("hi");
    d.press(Hit::Tool(Tool::Pen));
    d.wait(1.0);
    assert_eq!(d.app.scene.camera.y, rest.y, "and went back up after");
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_typed_wrong_row_typesets_its_correction() {
    let (mut d, c) = typed_wrong_desk();
    d.app.tap(Hit::Word(0, 2));
    assert_eq!(d.app.word_hint_level(), Some(1), "a tap opens the located hint");
    assert_eq!(d.app.shown_hint(), Some("Check the arithmetic on the right side."));
    assert_eq!(d.app.word_tip_correction(), None, "the hint gives no answer away");
    pull_typed_row(&mut d);
    assert_eq!(d.app.word_hint_level(), Some(2), "dragging shows the answer");
    assert_eq!(
        d.app.word_tip_correction().map(|s| s.replace(' ', "")),
        Some("x=4".to_string()),
        "the typed paragraph's corrected line typeset"
    );
    assert_eq!(d.app.shown_hint(), Some("x = 5 fits one line but not the other. Check this number."), "the evidence words stay");
    assert_eq!(d.app.wake(), None, "the answer settles idle");
    spread_typed_row(&mut d, c, false);
    assert_eq!(d.app.word_hint_level(), Some(1), "pinching folds back to the hint");
    assert_eq!(d.app.word_tip_correction(), None);
    assert_eq!(d.app.shown_hint(), Some("Check the arithmetic on the right side."));
    pull_typed_row(&mut d);
    assert!(d.app.word_tip_correction().is_some(), "and dragging shows the answer again");
    // Fixing the paragraph closes the card instead of leaving its answer.
    d.app.tool = Tool::Words;
    d.tap(300.0, 240.0);
    d.app.key('\u{8}');
    d.app.key('4');
    d.wait(0.6);
    assert_eq!(d.app.shown_hint(), None, "the corrected paragraph closes its card");
    assert_eq!(d.app.word_tip_correction(), None);
}

#[test]
fn the_answers_setting_opens_a_typed_card_at_its_answer() {
    let (mut d, c) = typed_wrong_desk();
    d.app.shelf.prefs.answers = true;
    d.app.tap(Hit::Word(0, 2));
    assert_eq!(d.app.word_hint_level(), Some(1), "the answer level is first when answers are asked for");
    assert_eq!(d.app.shown_hint(), Some("x=4"), "the answer in words, for anything that reads them");
    assert_eq!(
        d.app.word_tip_correction().map(|s| s.replace(' ', "")),
        Some("x=4".to_string()),
        "and typeset on the page"
    );
    spread_typed_row(&mut d, c, false);
    assert_eq!(d.app.shown_hint(), None, "pinching from the answer closes: no hint was passed");
    assert_eq!(d.app.word_tip_correction(), None);
}

#[test]
fn the_answers_setting_puts_the_evidence_at_the_first_level() {
    let mut d = wrong_step_desk();
    d.app.shelf.prefs.answers = true;
    tap_live_line(&mut d, 0, 2);
    assert_eq!(d.app.live_tip_level(), Some(1), "the first level is still level one");
    assert!(d.app.shown_live_tip().unwrap().contains("x = 5"), "but it shows the answer the writer asked for");
    assert_eq!(d.app.live_tip_correction(), Some("x=4"), "asking for answers opens at the typeset corrected line");
    pinch_on_step(&mut d, 2);
    d.wait(0.6);
    assert_eq!(d.app.shown_live_tip(), None, "pinching from the answer closes: no hint was passed");
}

#[test]
fn the_answer_level_typesets_the_corrected_line_under_the_hint() {
    let mut d = wrong_step_desk();
    tap_live_line(&mut d, 0, 2);
    assert_eq!(d.app.live_tip_level(), Some(1));
    assert_eq!(d.app.shown_live_tip(), Some("Check the arithmetic on the right side."), "the hint gives no answer away");
    assert_eq!(d.app.live_tip_correction(), None, "nothing typeset at the hint");
    pull_step(&mut d, 2);
    assert_eq!(d.app.live_tip_level(), Some(2), "a drag goes on to the answer");
    assert_eq!(d.app.live_tip_correction(), Some("x=4"), "the whole corrected line, proved by the checker");
    assert!(d.app.shown_live_tip().unwrap().contains("x = 5"), "the evidence words stay for anything that reads them");
    assert_eq!(d.app.wake(), None, "the answer settles idle");
    pinch_on_step(&mut d, 2);
    assert_eq!(d.app.live_tip_level(), Some(1), "pinching folds back to the hint");
    assert_eq!(d.app.live_tip_correction(), None);
    pinch_on_step(&mut d, 2);
    d.wait(0.6);
    assert_eq!(d.app.shown_live_tip(), None, "pinching again closes");
}

#[test]
fn an_ink_edit_closes_an_open_answer() {
    let mut d = wrong_step_desk();
    pull_step(&mut d, 2);
    assert!(d.app.live_tip_correction().is_some(), "the answer is showing");
    d.app.tap(Hit::Undo);
    assert_eq!(d.app.shown_live_tip(), None, "new ink closes the help");
    assert_eq!(d.app.live_tip_correction(), None, "no correction for text that is no longer there");
}

#[test]
fn a_dropped_term_shows_with_the_added_part() {
    let mut d = checked_step_desk(vec![strong_read("x^2+3x+2=0"), strong_read("x^2+2=0")]);
    pull_step(&mut d, 1);
    d.wait(0.6);
    assert_eq!(d.app.live_tip_level(), Some(2));
    let corr = d.app.live_tip_correction().expect("the dropped term is restored");
    assert_eq!(corr.replace(' ', ""), "x^2+3x+2=0", "the corrected line carries the term that was dropped");
    assert_eq!(d.app.wake(), None);
}

#[test]
fn a_fraction_answer_typesets_as_a_stacked_fraction() {
    // The proved line is a fraction; the answer level hands the
    // typesetter a plain slash form, which it stacks.
    let mut d = checked_step_desk(vec![strong_read("2x=1"), strong_read("2x=1"), strong_read("x=1/3"), strong_read("x=1/2")]);
    pull_step(&mut d, 2);
    d.wait(0.6);
    let shown = d.app.live_tip_correction().expect("the correction is showing").replace(' ', "");
    assert_eq!(shown, "x=1/2");
}

#[test]
fn a_wrong_line_without_a_proof_shows_no_answer() {
    // Two changes at once: proved wrong, but no single change repairs it.
    let mut d = checked_step_desk(vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("3x=9")]);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    d.app.tap(Hit::LiveStep(0, 2));
    d.wait(1.0);
    let shown = d.app.shown_live_tip().expect("the words still open");
    assert_eq!(d.app.live_tip_correction(), None, "no proved correction, no typeset answer");
    assert!(!shown.contains("Try "), "and no invented answer in words: {shown}");
}

#[test]
fn a_carried_line_never_shows_an_answer() {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    draw_line(&mut d, 380.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5"), strong_read("2x=10")]);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.8);
    assert!(matches!(d.app.note().unwrap().line_states()[&0][3], LineState::Carried { root: 2, .. }));
    d.app.tap(Hit::LiveStep(0, 3));
    d.wait(1.0);
    let shown = d.app.shown_live_tip().expect("a carried line still explains itself");
    assert!(shown.contains("step 3"), "the root mistake is named: {shown}");
    assert_eq!(d.app.live_tip_correction(), None, "grey and carried lines never gain an answer");
}

#[test]
fn spreads_reach_consent_only_where_no_steps_are_proved() {
    // Proved wrong at a point, with no small change that mends it.
    let desk = |key_saved| {
        let mut d = checked_step_desk(vec![strong_read("sin(x)+cos(x)=1")]);
        d.app.apply_explainer_settings(ExplainerSettings { base_url: "https://explainer.example.com".into(), model: "demo-model".into(), key_saved, key_from_environment: false });
        d.wait(0.5);
        d
    };
    for key_saved in [true, false] {
        let mut d = desk(key_saved);
        assert_eq!(d.app.line_check(0, 0), Some(CheckState::Wrong));
        let zoom = d.app.scene.camera.zoom;
        spread_on_step(&mut d, 0);
        assert_eq!((d.app.live_tip_level(), d.app.shown_steps()), (Some(2), None), "the evidence, as no step is proved");
        assert_eq!(d.app.shown_answer(), None, "and no answer is made up");
        assert_eq!(d.app.scene.camera.zoom, zoom);
        d.wait(0.6);
        spread_on_step(&mut d, 0);
        assert_eq!(d.app.explain_consent().is_some(), key_saved, "asked only where there is someone to ask");
        assert_eq!(d.app.scene.camera.zoom > zoom * 1.2, !key_saved, "and otherwise it is ordinary zoom");
        assert!(!d.app.explain_waiting());
    }
}

#[test]
fn pen_down_folds_the_opened_between_lines() {
    let mut d = checked_step_desk(vec![strong_read("3(x-2)+4=13"), strong_read("x=5")]);
    let line = d.app.note().unwrap().lines(0)[1];
    let c = screen(&d, line.left + 60.0, line.top);
    pinch(&mut d, [c[0], c[1] - 35.0], [c[0], c[1] - 95.0], [c[0], c[1] + 35.0], [c[0], c[1] + 95.0], 6, 0.0);
    assert!(d.app.shown_steps().is_some(), "the between lines opened");
    let p = screen(&d, 300.0, 700.0);
    d.path(Kind::Pen, &[p, [p[0] + 60.0, p[1]]]);
    assert_eq!(d.app.shown_steps(), None, "pen down folds them away");
}

/// Three tall strokes on one row whose bottoms disagree by a little:
/// inside the tidy's budgets, worth straightening.
fn tidy_desk() -> Desk {
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    d.app.set_read_pause(0.1);
    for base in [288.0f32, 293.0, 283.0] {
        let pts: Vec<[f32; 2]> = [[240.0, base - 48.0], [300.0, base - 24.0], [360.0, base - 48.0], [420.0, base - 24.0], [480.0, base]]
            .iter()
            .map(|&[x, y]| screen(&d, x, y))
            .collect();
        d.path(Kind::Pen, &pts);
        d.wait(0.2);
    }
    d.wait(0.5);
    let n = d.app.note().unwrap().clone();
    // The desk already carries two lines above ours; ours is third.
    let mut reader = Fixture::for_lines(&n, 0, &[strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=4")]);
    assert!(d.app.read_due(&mut reader));
    d.wait(0.5);
    d
}

fn writing_points(d: &Desk) -> Vec<Vec<smartnotes::model::Point>> {
    d.app
        .note()
        .unwrap()
        .live_items()
        .filter(|i| i.is_writing() && i.bounds.bottom() > 200.0)
        .map(|i| i.points().to_vec())
        .collect()
}

#[test]
fn tidy_lines_as_i_write_straightens_once_and_undo_restores_exactly() {
    let mut d = tidy_desk();
    d.app.shelf.prefs.tidy_lines = true;
    let before = writing_points(&d);
    assert_eq!(before.len(), 3, "three strokes on one line");
    let check_before = d.app.line_check(0, 2);
    assert_eq!(check_before, Some(CheckState::Proven), "our line is proven before tidying");
    d.wait(6.0);
    let after = writing_points(&d);
    assert_ne!(after, before, "the idle pause tidied the line");
    assert!(
        after.iter().zip(&before).all(|(a, b)| a.len() == b.len() && a.iter().zip(b).all(|(p, q)| p.x == q.x)),
        "points moved vertically only, none added or removed"
    );
    let bottoms: Vec<f32> = after.iter().map(|s| s.iter().map(|p| p.y).fold(f32::MIN, f32::max)).collect();
    assert!(bottoms.windows(2).all(|w| (w[0] - w[1]).abs() < 0.01), "the baselines agree now: {bottoms:?}");
    assert_eq!(d.app.line_check(0, 2), check_before, "the verdict never flashed or moved");
    // One undo restores the exact points.
    d.app.tap(Hit::Undo);
    d.wait(0.6);
    assert_eq!(writing_points(&d), before, "undo restored the exact points");
    // Undone, the line is left alone until edited: another idle pause
    // (and fresh pen work elsewhere) does not tidy it again.
    d.wait(6.0);
    assert_eq!(writing_points(&d), before, "an undone tidy is not redone");
    d.wait(1.0);
    assert_eq!(d.app.wake(), None, "settled idle after tidying");
}

#[test]
fn tidy_lines_as_i_write_stays_off_until_asked() {
    let mut d = tidy_desk();
    assert!(!d.app.shelf.prefs.tidy_lines, "off by default");
    let before = writing_points(&d);
    d.wait(6.0);
    assert_eq!(writing_points(&d), before, "nothing moved while the setting is off");
}

/// A worksheet note with ink lines in question 0 and their readings and
/// verdicts set directly, as the reader would leave them. The returned
/// index is the note's.
fn panel_desk(texts: &[&str], states: &[LineState], two: bool) -> (Desk, usize) {
    let owned_texts: Vec<String> = texts.iter().map(|s| s.to_string()).collect();
    let owned_states: Vec<LineState> = states.to_vec();
    let d = Desk::with(|a| {
        use smartnotes::model::{Item, Nib, Note, Question};
        use smartnotes::theme::INK;
        let mut questions = vec![Question {
            frame: smartnotes::draw::rect(96.0, 64.0, 700.0, 520.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
        }];
        if two {
            questions.push(Question {
                frame: smartnotes::draw::rect(96.0, 640.0, 700.0, 300.0),
                alive: true,
                script: None,
                completed: false,
                formatted: false,
                premise: None,
                division: None,
            });
        }
        let mut n = Note::blank(901, "panel", INK);
        for question in questions {
            n.questions.push(question);
        }
        for (i, text) in owned_texts.iter().enumerate() {
            for (_, strokes) in smartnotes::hand::write(text, 140.0, 120.0 + i as f32 * 100.0, 34.0, 3) {
                for points in strokes {
                    let mut item = Item::ink(points, Nib::Ball, INK);
                    item.question = Some(0);
                    n.items_mut().push(item);
                }
            }
        }
        n.line_texts.insert(0, owned_texts.clone());
        n.set_line_states(0, owned_states.clone());
        a.notes.push(n);
        a.open(a.notes.len() - 1);
    });
    let Screen::Note(i) = d.app.screen else { panic!("the panel note is open") };
    (d, i)
}

fn panel_states(texts: &[&str]) -> Vec<LineState> {
    smartnotes::check::check(texts).lines
}

fn open_panel(d: &mut Desk, q: usize) {
    d.pick(q, Hit::QuestionPanel(q));
    d.wait(0.8);
    assert_eq!(d.app.shown_question_panel(), Some(q), "the menu opened the panel");
    assert_eq!(d.app.focus, Some(q), "and the question came to the front");
}

#[test]
fn a_questions_number_brings_it_up_with_nothing_beside_it() {
    let texts = ["2x + 6 = 14", "2x = 8"];
    let (mut d, _) = panel_desk(&texts, &panel_states(&texts), false);
    d.press(Hit::Question(0));
    d.wait(0.8);
    assert_eq!((d.app.focus, d.app.shown_question_panel()), (Some(0), None), "no panel unless it is asked for");
    let f = d.app.note().unwrap().questions[0].frame;
    let (a, b) = (screen(&d, f.x, f.y), screen(&d, f.right(), f.bottom()));
    assert!(b[0] - a[0] > 1200.0 * 0.6 || b[1] - a[1] > 750.0 * 0.7, "it fills the window: {a:?} to {b:?}");
    assert!(d.app.wake().is_none(), "settled");
}

#[test]
fn the_panel_close_button_keeps_focus_and_back_takes_layers_in_turn() {
    let texts = ["2x + 6 = 14", "2x = 9"];
    let (mut d, _) = panel_desk(&texts, &panel_states(&texts), false);
    open_panel(&mut d, 0);
    d.press(Hit::QuestionPanelClose);
    d.wait(0.8);
    assert_eq!(d.app.shown_question_panel(), None, "the close button put the panel away");
    assert_eq!(d.app.focus, Some(0), "focus stayed where it was");
    // Going back to the whole page lets the question go, panel and all.
    d.pick(0, Hit::Focus(None));
    d.wait(0.8);
    assert_eq!((d.app.focus, d.app.shown_question_panel()), (None, None), "the menu closed the question");
    open_panel(&mut d, 0);
    d.app.back();
    d.wait(0.8);
    assert_eq!(d.app.shown_question_panel(), None, "back took the panel first");
    assert_eq!(d.app.focus, Some(0), "focus is the next layer down");
    d.app.back();
    d.wait(0.8);
    assert_eq!(d.app.focus, None, "a second back unfocuses");
}

#[test]
fn escape_closes_the_panel_and_changing_tool_does_not() {
    let texts = ["2x + 6 = 14", "2x = 8"];
    let (mut d, _) = panel_desk(&texts, &panel_states(&texts), false);
    open_panel(&mut d, 0);
    d.app.key('\u{1b}');
    d.wait(0.8);
    assert_eq!(d.app.shown_question_panel(), None, "escape closed the panel");
    assert_eq!(d.app.focus, Some(0));
    open_panel(&mut d, 0);
    d.press(Hit::Tool(Tool::Eraser));
    d.wait(0.8);
    assert_eq!(d.app.shown_question_panel(), Some(0), "the panel stays while working beside it");
    d.press(Hit::Panel);
    d.wait(0.8);
    assert!(d.app.panel, "the pages opened");
    assert_eq!(d.app.shown_question_panel(), None, "and took the question panel's place");
}

#[test]
fn a_wrong_line_shows_the_hint_before_the_answer() {
    let texts = ["2x + 6 = 14", "2x = 9"];
    let (mut d, _) = panel_desk(&texts, &panel_states(&texts), false);
    assert_eq!(d.app.question_check(0), CheckState::Wrong);
    open_panel(&mut d, 0);
    assert!(d.app.place(Hit::QuestionPanelShow).is_some(), "the hint stands where the answer will");
    d.press(Hit::QuestionPanelShow);
    d.wait(0.3);
    assert!(d.app.place(Hit::QuestionPanelShow).is_none(), "the corrected step replaced the hint");
    assert_eq!(d.app.shown_question_panel(), Some(0));
}

#[test]
fn with_answers_on_the_correction_shows_at_once() {
    let texts = ["2x + 6 = 14", "2x = 9"];
    let (mut d, _) = panel_desk(&texts, &panel_states(&texts), false);
    d.app.shelf.prefs.answers = true;
    open_panel(&mut d, 0);
    assert!(d.app.place(Hit::QuestionPanelShow).is_none(), "no hint stands in front of the answer");
}

#[test]
fn a_right_box_and_a_grey_box_offer_no_answer() {
    let texts = ["2x + 6 = 14", "2x = 8", "x = 4"];
    let (mut d, _) = panel_desk(&texts, &panel_states(&texts), false);
    assert_eq!(d.app.question_check(0), CheckState::Proven);
    open_panel(&mut d, 0);
    assert!(d.app.place(Hit::QuestionPanelShow).is_none(), "right work has nothing to correct");
    // The same box read as unsure: grey, and still nothing offered.
    let (mut d, _) = panel_desk(
        &texts[..2],
        &[LineState::Premise, LineState::Unsupported(smartnotes::math::StepError::Overflow)],
        false,
    );
    assert_eq!(d.app.question_check(0), CheckState::Uncertain);
    open_panel(&mut d, 0);
    assert!(d.app.place(Hit::QuestionPanelShow).is_none(), "unsure is never pointed at");
}

#[test]
fn a_box_not_read_yet_updates_live_when_the_reading_lands() {
    // Ink in the box, but no reading and no verdicts yet.
    let (mut d, i) = panel_desk(&["2x + 6 = 14", "2x = 9"], &[], false);
    d.app.notes[i].line_texts.remove(&0);
    d.app.notes[i].set_line_states(0, vec![]);
    open_panel(&mut d, 0);
    assert!(d.app.place(Hit::QuestionPanelShow).is_none(), "nothing read, nothing shown");
    // The reading lands while the panel is open: it must not go stale.
    let texts = ["2x + 6 = 14", "2x = 9"];
    d.app.notes[i].line_texts.insert(0, texts.iter().map(|s| s.to_string()).collect());
    d.app.notes[i].set_line_states(0, panel_states(&texts));
    d.wait(0.3);
    assert_eq!(d.app.shown_question_panel(), Some(0));
    assert!(d.app.place(Hit::QuestionPanelShow).is_some(), "the new wrong line reached the open panel");
}

#[test]
fn the_panel_follows_the_bar_between_questions() {
    let texts = ["2x + 6 = 14", "2x = 8"];
    let (mut d, _) = panel_desk(&texts, &panel_states(&texts), true);
    open_panel(&mut d, 0);
    assert!(d.app.place(Hit::Focus(Some(0))).is_none(), "nowhere previous from the first");
    d.press(Hit::Focus(Some(1)));
    d.wait(0.8);
    assert_eq!((d.app.focus, d.app.shown_question_panel()), (Some(1), Some(1)), "the panel moved with the page");
    d.press(Hit::Focus(Some(0)));
    d.wait(0.8);
    assert_eq!((d.app.focus, d.app.shown_question_panel()), (Some(0), Some(0)));
}

#[test]
fn marking_done_is_not_a_verdict_in_the_panel() {
    let texts = ["2x + 6 = 14", "2x = 8", "x = 4"];
    let (mut d, _) = panel_desk(&texts, &panel_states(&texts), false);
    open_panel(&mut d, 0);
    d.app.tap(Hit::QuestionDone(0));
    d.wait(0.3);
    assert!(d.app.note().unwrap().completed(0), "the writer's mark landed");
    assert_eq!(d.app.question_check(0), CheckState::Proven, "the verdict is the checker's, marked or not");
    assert_eq!(d.app.shown_question_panel(), Some(0), "the panel stayed open");
}

#[test]
fn a_done_question_whose_status_is_too_long_for_the_row_still_frames() {
    // No reader has run and no verdicts are stored, so the status is
    // the checker's long "Checking unavailable", and the writer's
    // done mark shares its row: clipping the words must end, not loop.
    use smartnotes::model::{Item, Nib, Note, Question};
    use smartnotes::theme::INK;
    let texts = ["2x + 6 = 14", "2x = 8"];
    let mut d = Desk::with(|a| {
        let mut n = Note::blank(978, "unread", INK);
        n.questions.push(Question {
            frame: smartnotes::draw::rect(96.0, 64.0, 700.0, 520.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
        });
        for (i, text) in texts.iter().enumerate() {
            for (_, strokes) in smartnotes::hand::write(text, 140.0, 120.0 + i as f32 * 100.0, 34.0, 3) {
                for points in strokes {
                    let mut item = Item::ink(points, Nib::Ball, INK);
                    item.question = Some(0);
                    n.items_mut().push(item);
                }
            }
        }
        n.line_texts.insert(0, texts.iter().map(|s| s.to_string()).collect());
        a.notes.push(n);
        a.open(a.notes.len() - 1);
    });
    open_panel(&mut d, 0);
    assert_eq!(d.app.question_check(0), CheckState::Unavailable);
    d.app.tap(Hit::QuestionDone(0));
    d.wait(2.0);
    assert!(d.app.note().unwrap().completed(0));
    assert_eq!(d.app.shown_question_panel(), Some(0), "the panel framed with the long status clipped");
}

#[test]
fn a_box_deleted_or_undone_takes_its_panel_with_it() {
    let texts = ["2x + 6 = 14", "2x = 8"];
    let (mut d, i) = panel_desk(&texts, &panel_states(&texts), false);
    open_panel(&mut d, 0);
    d.app.notes[i].unframe(0);
    d.wait(0.3);
    assert_eq!(d.app.shown_question_panel(), None, "no panel for a box that is gone");
    // Undoing the stroke that drew a box away takes its panel too.
    let mut d = Desk::new();
    d.app.tool = Tool::Question;
    d.drag(Kind::Pen, [200.0, 180.0], [700.0, 420.0]);
    d.wait(2.0);
    assert_eq!(d.app.note().unwrap().questions.len(), 1, "the box was drawn");
    open_panel(&mut d, 0);
    d.app.undo();
    d.wait(0.8);
    assert_eq!(d.app.shown_question_panel(), None);
    assert_eq!(d.app.focus, None);
}

#[test]
fn leaving_the_note_puts_the_panel_away() {
    let texts = ["2x + 6 = 14", "2x = 8"];
    let (mut d, _) = panel_desk(&texts, &panel_states(&texts), false);
    open_panel(&mut d, 0);
    d.app.go_home();
    d.wait(0.5);
    assert_eq!(d.app.shown_question_panel(), None, "the panel does not follow you home");
    assert!(!matches!(d.app.screen, Screen::Note(_)), "off the note");
}

#[test]
fn writing_in_the_box_carries_on_under_the_open_panel() {
    let texts = ["2x + 6 = 14", "2x = 8"];
    let (mut d, _) = panel_desk(&texts, &panel_states(&texts), false);
    open_panel(&mut d, 0);
    let before = d.app.note().unwrap().items().len();
    let a = screen(&d, 200.0, 300.0);
    let b = screen(&d, 420.0, 330.0);
    d.drag(Kind::Pen, a, b);
    d.wait(0.5);
    assert!(d.app.note().unwrap().items().len() > before, "the stroke landed in the box");
    assert_eq!(d.app.shown_question_panel(), Some(0), "the panel stayed for the new reading");
}

#[test]
fn the_panel_docks_at_the_bottom_on_a_phone_and_back() {
    let texts = ["2x + 6 = 14", "2x = 9"];
    let (mut d, _) = panel_desk(&texts, &panel_states(&texts), false);
    open_panel(&mut d, 0);
    let wide = d.app.place(Hit::QuestionPanelClose).expect("close on screen");
    assert!(wide[0] > 900.0, "docked right on a wide screen, at {wide:?}");
    d.app.resize(400.0, 800.0, 2.0);
    d.wait(0.8);
    assert_eq!(d.app.shown_question_panel(), Some(0), "the panel survived the turn");
    let phone = d.app.place(Hit::QuestionPanelClose).expect("close on a phone");
    assert!(phone[1] > 400.0, "at the bottom on a phone, at {phone:?}");
    assert!(phone[0] <= 400.0 && phone[1] <= 800.0, "inside the phone screen");
    // Opened on a phone, it leaves the question on show above it.
    d.press(Hit::Question(0));
    d.wait(0.8);
    d.app.look_at(None);
    d.app.tap(Hit::Question(0));
    d.wait(0.8);
    let top = d.app.place(Hit::QuestionPanelClose).expect("open again")[1];
    let f = d.app.note().unwrap().questions[0].frame;
    let foot = screen(&d, f.x, f.bottom())[1];
    assert!(foot < top, "the whole box ends at {foot}, above the panel at {top}");
    d.app.resize(1200.0, 300.0, 2.0);
    d.wait(0.8);
    let short = d.app.place(Hit::QuestionPanelClose).expect("close on a short screen");
    assert!(short[1] < 300.0, "inside a short screen, at {short:?}");
    d.app.resize(1200.0, 750.0, 2.0);
    d.wait(0.8);
    assert!(d.app.place(Hit::QuestionPanelClose).unwrap()[0] > 900.0, "back on the side");
}

#[test]
fn no_questions_means_no_panel() {
    let mut d = Desk::new();
    d.wait(0.3);
    assert_eq!(d.app.shown_question_panel(), None);
    assert!(d.app.place(Hit::QuestionPanelClose).is_none());
    assert!(d.app.place(Hit::Question(0)).is_none(), "no tab to tap");
}

#[test]
fn a_photo_question_opens_a_panel_without_printed_text() {
    use smartnotes::model::{Item, Nib, Note, Question};
    use smartnotes::theme::INK;
    let texts = ["2x + 6 = 14", "2x = 9"];
    let mut d = Desk::with(|a| {
        let mut n = Note::blank(977, "photo", INK);
        // A photographed page: a picture, no text layer to read.
        n.pages[0].back = Some(77);
        n.questions.push(Question {
            frame: smartnotes::draw::rect(96.0, 64.0, 700.0, 520.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
        });
        for (i, text) in texts.iter().enumerate() {
            for (_, strokes) in smartnotes::hand::write(text, 140.0, 120.0 + i as f32 * 100.0, 34.0, 3) {
                for points in strokes {
                    let mut item = Item::ink(points, Nib::Ball, INK);
                    item.question = Some(0);
                    n.items_mut().push(item);
                }
            }
        }
        n.line_texts.insert(0, texts.iter().map(|s| s.to_string()).collect());
        n.set_line_states(0, smartnotes::check::check(&texts).lines);
        a.notes.push(n);
        a.open(a.notes.len() - 1);
    });
    open_panel(&mut d, 0);
    assert!(d.app.place(Hit::QuestionPanelShow).is_some(), "its wrong line still gets a hint");
}

#[test]
fn a_long_printed_question_scrolls_in_the_panel() {
    use smartnotes::model::{Item, Nib, Note, PageText, Question, SpanText};
    use smartnotes::theme::INK;
    let texts = ["2x + 6 = 14", "2x = 9"];
    let long = "Solve the equation and show each step clearly. ".repeat(18);
    let mut d = Desk::with(|a| {
        let mut n = Note::blank(978, "long", INK);
        n.pages[0].back = Some(77);
        n.pages[0].text = Some(PageText {
            spans: vec![SpanText { text: long.clone(), region: smartnotes::draw::rect(120.0, 90.0, 600.0, 28.0) }],
            fingerprint: 9,
        });
        n.questions.push(Question {
            frame: smartnotes::draw::rect(96.0, 64.0, 700.0, 520.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
        });
        for (i, text) in texts.iter().enumerate() {
            for (_, strokes) in smartnotes::hand::write(text, 140.0, 120.0 + i as f32 * 100.0, 34.0, 3) {
                for points in strokes {
                    let mut item = Item::ink(points, Nib::Ball, INK);
                    item.question = Some(0);
                    n.items_mut().push(item);
                }
            }
        }
        n.line_texts.insert(0, texts.iter().map(|s| s.to_string()).collect());
        n.set_line_states(0, smartnotes::check::check(&texts).lines);
        a.notes.push(n);
        a.open(a.notes.len() - 1);
    });
    open_panel(&mut d, 0);
    assert!(d.app.place(Hit::QuestionPanelShow).is_none(), "the answer is below the fold at first");
    // A finger drag on the panel scrolls it, not the page.
    let page_before = d.page(600.0, 400.0);
    for _ in 0..8 {
        if d.app.place(Hit::QuestionPanelShow).is_some() {
            break;
        }
        d.drag(Kind::Finger, [1040.0, 420.0], [1040.0, 140.0]);
        d.wait(0.2);
    }
    assert_eq!(d.page(600.0, 400.0), page_before, "scrolling the panel left the page where it was");
    assert_eq!(d.app.shown_question_panel(), Some(0));
    assert!(d.app.place(Hit::QuestionPanelShow).is_some(), "scrolling brought the hint into reach");
    assert!(d.app.place(Hit::QuestionPanelClose).is_some(), "the close stayed put while scrolling");
}

#[test]
fn the_panel_shows_the_accepted_printed_premise() {
    let (mut d, dir) = premise_desk(&premise_rows_pdf(&["2x = 4"]));
    let q = premise_accept(&mut d, "2x = 4");
    premise_draw(&mut d, q, 110.0);
    premise_read(&mut d, q, &["x = 2"]);
    d.wait(2.0);
    open_panel(&mut d, q);
    assert_eq!(d.app.question_check(q), CheckState::Proven);
    assert!(d.app.place(Hit::QuestionPanelShow).is_none(), "right work offers no correction");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn the_wheel_scrolls_what_the_pointer_is_over() {
    let mut d = Desk::new();
    {
        let n = d.app.notes.iter_mut().find(|n| n.pages.len() > 1 || !n.pages.is_empty()).unwrap();
        n.pages = vec![Default::default(); 12];
    }
    let i = d.app.notes.iter().position(|n| n.pages.len() == 12).unwrap();
    d.app.open(i);
    d.wait(0.8);
    d.press(Hit::Panel);
    d.wait(0.8);
    let [x, y] = d.find(Hit::GoPage(0));
    let page = d.page(100.0, 100.0);
    d.app.scroll_at(x, y, 0.0, -90.0);
    d.wait(0.4);
    assert!((y - d.find(Hit::GoPage(0))[1] - 90.0).abs() < 1.0, "the pages moved");
    assert_eq!(d.page(100.0, 100.0), page, "the note under them did not");
    d.app.scroll_at(300.0, 400.0, 0.0, -90.0);
    d.wait(0.4);
    assert!((y - d.find(Hit::GoPage(0))[1] - 90.0).abs() < 1.0, "over the note, the pages stay");
    assert!(d.page(100.0, 100.0)[1] > page[1], "and the note moves");
    assert!(d.app.wake().is_none(), "nothing is left running");
}

#[test]
fn the_wheel_scrolls_the_question_panel_under_it() {
    let texts = ["2x + 6 = 14", "2x = 9"];
    let (mut d, _) = panel_desk(&texts, &panel_states(&texts), false);
    open_panel(&mut d, 0);
    d.app.resize(1200.0, 230.0, 2.0);
    d.wait(1.0);
    let [x, y] = d.find(Hit::QuestionPanelClose);
    let page = d.page(100.0, 100.0);
    assert!(d.app.place(Hit::QuestionPanelShow).is_none(), "the hint's button is below the fold");
    for _ in 0..6 {
        d.app.scroll_at(x, y + 60.0, 0.0, -60.0);
        d.wait(0.1);
    }
    d.wait(0.5);
    assert!(d.app.place(Hit::QuestionPanelShow).is_some(), "the wheel brings it up");
    assert_eq!(d.page(100.0, 100.0), page, "and the page stays");
}

#[test]
fn the_wheel_scrolls_the_sidebar_or_the_notes() {
    let mut d = Desk::new();
    d.app.back();
    d.app.resize(1200.0, 260.0, 2.0);
    d.wait(1.0);
    let before = d.find(Hit::Card(0));
    d.app.scroll_at(40.0, 200.0, 0.0, -60.0);
    d.wait(0.3);
    assert_eq!(d.find(Hit::Card(0)), before, "over the sidebar, the notes stay");
    d.app.scroll_at(900.0, 200.0, 0.0, -30.0);
    d.wait(0.3);
    assert!(d.app.place(Hit::Card(0)).is_none_or(|p| p[1] < before[1]), "over the notes, they move");
}

// ---- saying what you wrote ----

/// Opens a live line's card and presses its reading control.
fn fix_reading_of(d: &mut Desk, l: usize) {
    tap_live_line(d, 0, l);
    d.press(Hit::LiveFix);
    d.wait(0.3);
}

/// Clears the typed line and writes `text` in its place.
fn retype_line(d: &mut Desk, text: &str) {
    for _ in 0..80 {
        d.app.key('\u{8}');
    }
    d.write(text);
}

/// The readings the checker last judged, in line order.
fn said_lines(d: &Desk) -> Vec<String> {
    d.app.note().unwrap().line_texts.get(&0).cloned().unwrap_or_default()
}

/// Item indices of one boxed line's strokes.
fn boxed_rows(n: &smartnotes::model::Note, l: usize) -> Vec<usize> {
    let line = n.lines(0)[l];
    n.items()
        .iter()
        .enumerate()
        .filter(|(_, it)| it.question == Some(0) && matches!(it.body, Body::Ink { .. }) && (it.bounds.y + it.bounds.bottom()) / 2.0 >= line.top && (it.bounds.y + it.bounds.bottom()) / 2.0 <= line.bottom)
        .map(|(i, _)| i)
        .collect()
}

#[test]
fn a_wrong_reading_is_one_tap_from_being_fixed() {
    let mut d = wrong_step_desk();
    let ink = d.ink();
    tap_live_line(&mut d, 0, 2);
    assert!(d.app.place(Hit::LiveFix).is_some(), "a wrong line offers fixing its reading");
    d.press(Hit::LiveFix);
    d.wait(0.5);
    assert!(d.app.place(Hit::ReadingDone).is_some(), "the typed line opens under the ink");
    assert_eq!(d.app.wake(), None, "a settled typed line draws nothing");
    retype_line(&mut d, "x=4");
    d.press(Hit::ReadingDone);
    d.wait(1.0);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven), "the writer's line is judged like a read one");
    assert_eq!(said_lines(&d)[2], "x=4");
    assert_eq!(d.ink(), ink, "a statement adds no ink and no words to the page");
    let n = d.app.note().unwrap();
    assert_eq!(n.corrections.len(), 1);
    assert_eq!(n.corrections[0].text, "x=4");
    d.wait(2.0);
    assert_eq!(d.app.wake(), None, "settled idle after the fix");
}

#[test]
fn a_statement_is_checked_with_no_reader_at_all() {
    // No reader was ever offered: boxed ink is checked from the
    // writer's own typed lines alone.
    let mut d = live_desk();
    draw_line(&mut d, 280.0);
    d.wait(1.0);
    tap_live_line(&mut d, 0, 1);
    assert!(d.app.place(Hit::LiveFix).is_some(), "unread ink offers typing the line");
    d.press(Hit::LiveFix);
    d.write("2x=8");
    d.app.key('\n');
    d.wait(0.5);
    tap_live_line(&mut d, 0, 0);
    d.press(Hit::LiveFix);
    d.write("2x+6=14");
    d.app.key('\n');
    d.wait(1.0);
    assert!(d.app.line_check(0, 0).is_some(), "the first typed line stands as the premise");
    assert_eq!(d.app.line_check(0, 1), Some(CheckState::Proven), "the second typed line follows from the first");
    assert_eq!(said_lines(&d)[1], "2x=8");
    d.wait(2.0);
    assert_eq!(d.app.wake(), None);
}

#[test]
fn an_empty_typed_line_takes_the_statement_back() {
    use smartnotes::reader::Fixture;
    let mut d = wrong_step_desk();
    fix_reading_of(&mut d, 2);
    retype_line(&mut d, "x=4");
    d.press(Hit::ReadingDone);
    d.wait(1.0);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven));
    // Fix it again and clear the line: the reader's own reading returns.
    fix_reading_of(&mut d, 2);
    retype_line(&mut d, "");
    d.app.key('\n');
    d.wait(0.5);
    assert!(d.app.note().unwrap().corrections.is_empty(), "the statement is gone");
    assert_ne!(d.app.line_check(0, 2), Some(CheckState::Proven));
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &same_wrong_reads());
    assert!(d.app.read_due(&mut reader), "the line is read afresh");
    assert_eq!(said_lines(&d)[2], "x=5");
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
}

/// The misreading the wrong-step desk is built on.
fn same_wrong_reads() -> Vec<smartnotes::reader::Read> {
    vec![strong_read("2x+6=14"), strong_read("2x=8"), strong_read("x=5")]
}

#[test]
fn cancelling_the_typed_line_changes_nothing() {
    let mut d = wrong_step_desk();
    for mode in 0..3 {
        fix_reading_of(&mut d, 2);
        retype_line(&mut d, "x=9");
        match mode {
            0 => d.app.key('\u{1b}'),
            1 => {
                d.app.back();
            }
            _ => d.tap(650.0, 680.0),
        }
        d.wait(0.5);
        assert!(d.app.place(Hit::ReadingDone).is_none(), "the typed line has closed");
        assert!(d.app.note().unwrap().corrections.is_empty(), "nothing was said (mode {mode})");
        assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong), "the verdict stands (mode {mode})");
        assert_eq!(said_lines(&d)[2], "x=5");
    }
}

#[test]
fn the_statement_follows_its_ink_and_rejudges_what_comes_after() {
    use smartnotes::reader::Fixture;
    let mut d = wrong_step_desk();
    fix_reading_of(&mut d, 2);
    retype_line(&mut d, "x=4");
    d.press(Hit::ReadingDone);
    d.wait(1.0);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven));
    // Lasso the line and drag it down the box.
    d.tap(650.0, 700.0);
    d.wait(0.5);
    d.app.tool = Tool::Lasso;
    let line = d.app.note().unwrap().lines(0)[2];
    let a = screen(&d, line.left - 15.0, line.top - 15.0);
    let b = screen(&d, line.right + 15.0, line.bottom + 15.0);
    d.path(Kind::Pen, &[[a[0], a[1]], [b[0], a[1]], [b[0], b[1]], [a[0], b[1]], [a[0], a[1] + 6.0]]);
    d.wait(0.5);
    let mid = screen(&d, (line.left + line.right) / 2.0, (line.top + line.bottom) / 2.0);
    d.drag(Kind::Pen, mid, [mid[0], mid[1] + 55.0]);
    d.wait(0.5);
    // A further line below, then the reader reads the page afresh.
    d.app.tool = Tool::Pen;
    draw_line(&mut d, 430.0);
    d.wait(0.4);
    let n = d.app.note().unwrap().clone();
    assert_eq!(n.lines(0).len(), 4);
    let mut reads = same_wrong_reads();
    reads.push(strong_read("x=9"));
    let mut reader = Fixture::for_lines(&n, 0, &reads);
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven), "the statement moved with the ink");
    let said = said_lines(&d);
    assert_eq!(said[2], "x=4");
    assert_eq!(said[3], "x=9", "the line after the corrected one is judged again");
    assert_eq!(d.app.line_check(0, 3), Some(CheckState::Wrong));
}

#[test]
fn the_statement_never_lands_on_a_matching_twin_line() {
    use smartnotes::model::{Item, Point};
    use smartnotes::reader::Fixture;
    let mut d = live_desk();
    d.app.set_read_pause(0.1);
    draw_line(&mut d, 280.0);
    // A second line with exactly the same strokes, 95 units lower.
    let rows = boxed_rows(d.app.note().unwrap(), 2);
    let points: Vec<Point> = d.app.note().unwrap().items()[rows[0]].points().iter().map(|p| Point { x: p.x, y: p.y + 95.0, r: p.r }).collect();
    let mut twin = Item::ink(points, Nib::Ball, smartnotes::theme::INK);
    twin.question = Some(0);
    let at = d.app.notes.iter().position(|n| n.id == 901).unwrap();
    d.app.notes[at].items_mut().push(twin);
    // A stroke written and undone sends the note for reading again.
    let c = screen(&d, 60.0, 470.0);
    d.drag(Kind::Pen, c, [c[0] + 30.0, c[1]]);
    d.app.undo();
    d.wait(0.4);
    let n = d.app.note().unwrap();
    assert_eq!(n.lines(0).len(), 4, "the twin is its own line");
    assert_eq!(
        smartnotes::reading::key_of_items(n, &boxed_rows(n, 2)),
        smartnotes::reading::key_of_items(n, &boxed_rows(n, 3)),
        "the strokes share a key, so only the anchor tells them apart"
    );
    let clone = n.clone();
    let mut reads = same_wrong_reads();
    reads.push(strong_read("x=5"));
    let mut reader = Fixture::for_lines(&clone, 0, &reads);
    assert!(d.app.read_due(&mut reader));
    fix_reading_of(&mut d, 2);
    retype_line(&mut d, "x=4");
    d.press(Hit::ReadingDone);
    d.wait(1.0);
    let said = said_lines(&d);
    assert_eq!(said[2], "x=4");
    assert_eq!(said[3], "x=5", "the twin keeps the reader's own reading");
    assert_eq!(d.app.line_check(0, 3), Some(CheckState::Wrong));
    assert_eq!(d.app.note().unwrap().corrections.len(), 1);
}

#[test]
fn changing_the_lines_ink_drops_the_statement() {
    use smartnotes::reader::Fixture;
    let mut d = wrong_step_desk();
    fix_reading_of(&mut d, 2);
    retype_line(&mut d, "x=4");
    d.press(Hit::ReadingDone);
    d.wait(1.0);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven));
    let n = d.app.note().unwrap();
    let (old_key, anchor) = (n.corrections[0].key, n.corrections[0].anchor);
    let line = n.lines(0)[2];
    d.app.tool = Tool::Pen;
    // One more stroke through the line, begun beside it: it is no
    // longer the same ink.
    let a = screen(&d, line.left - 10.0, line.bottom + 18.0);
    let b = screen(&d, line.left + 70.0, (line.top + line.bottom) / 2.0);
    d.path(Kind::Pen, &[a, b]);
    d.wait(0.5);
    let n = d.app.note().unwrap();
    let new_key = smartnotes::reading::key_of_items(n, &boxed_rows(n, 2));
    assert_ne!(new_key, old_key, "the strokes changed their key");
    assert!(n.correction_for(new_key, anchor).is_none(), "the statement does not follow changed ink");
    let clone = n.clone();
    let mut reader = Fixture::for_lines(&clone, 0, &same_wrong_reads());
    assert!(d.app.read_due(&mut reader), "the line is read afresh");
    assert_eq!(said_lines(&d)[2], "x=5");
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
}

#[test]
fn undo_and_redo_take_the_statement_as_one_step() {
    use smartnotes::reader::Fixture;
    let mut d = wrong_step_desk();
    fix_reading_of(&mut d, 2);
    retype_line(&mut d, "x=4");
    d.press(Hit::ReadingDone);
    d.wait(1.0);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven));
    d.app.undo();
    d.wait(0.5);
    assert!(d.app.note().unwrap().corrections.is_empty(), "one undo takes the statement back");
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &same_wrong_reads());
    assert!(d.app.read_due(&mut reader));
    assert_eq!(said_lines(&d)[2], "x=5", "undoing restores the reader's reading");
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
    d.app.redo();
    d.wait(0.5);
    assert_eq!(d.app.note().unwrap().corrections.len(), 1, "one redo puts it back");
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &same_wrong_reads());
    assert!(d.app.read_due(&mut reader));
    assert_eq!(said_lines(&d)[2], "x=4");
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven));
}

#[test]
fn a_stale_reader_reply_loses_to_the_statement() {
    let mut d = wrong_step_desk();
    // A fourth line sends the question for reading again.
    draw_line(&mut d, 380.0);
    d.wait(0.4);
    let batch = d.app.take_reader_batch().expect("the new line is due a read");
    // While that read is away, the writer says what the third line is.
    fix_reading_of(&mut d, 2);
    retype_line(&mut d, "x=4");
    d.press(Hit::ReadingDone);
    d.wait(0.5);
    assert_eq!(d.app.note().unwrap().corrections[0].text, "x=4", "the statement stands while the read is away");
    // The late reply still prefers its own reading. It was made under
    // the old reading, so it does not land; the question is read
    // again with the statement in it, and the statement wins.
    let mk = || {
        let mut reads = same_wrong_reads();
        reads.push(smartnotes::reader::Read::unsure());
        reads
    };
    assert!(!d.app.finish_reader_batch(batch.id, mk()), "a reply made under the old reading is dropped as stale");
    d.wait(0.5);
    let fresh = d.app.take_reader_batch().expect("the question is read again after the statement");
    assert!(d.app.finish_reader_batch(fresh.id, mk()));
    d.wait(0.5);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven), "the statement wins over the reader's reading");
    assert_eq!(said_lines(&d)[2], "x=4");
}

#[test]
fn the_readers_alternatives_are_chips_above_the_typed_line() {
    let mut d = live_desk();
    d.app.set_read_pause(0.1);
    draw_line(&mut d, 280.0);
    d.wait(0.4);
    let batch = d.app.take_reader_batch().expect("the lines are due a read");
    let third = smartnotes::reader::Read::sure_with_alternatives("x=5", vec!["x=4".into(), "x=44".into(), "x=54".into(), "x=5.4".into()]).with_min_prob(0.99);
    let mut reads = same_wrong_reads();
    reads[2] = third;
    assert!(d.app.finish_reader_batch(batch.id, reads));
    d.wait(0.5);
    let stored = &d.app.note().unwrap().line_alternatives[&0][2];
    assert_eq!(stored.len(), 4, "the reader's alternatives are kept with the reading");
    assert_eq!(stored[0], "x=4");
    fix_reading_of(&mut d, 2);
    assert!(d.app.place(Hit::ReadingChip(0)).is_some());
    assert!(d.app.place(Hit::ReadingChip(1)).is_some());
    assert!(d.app.place(Hit::ReadingChip(2)).is_some());
    assert!(d.app.place(Hit::ReadingChip(3)).is_none(), "at most three chips are offered");
    d.press(Hit::ReadingChip(1));
    d.press(Hit::ReadingDone);
    d.wait(1.0);
    assert_eq!(d.app.note().unwrap().corrections[0].text, "x=44", "the chip's reading became the statement");
    assert_eq!(said_lines(&d)[2], "x=44");
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Wrong));
}

#[test]
fn a_statement_survives_saving_and_reopening() {
    use smartnotes::reader::Fixture;
    let dir = folder("reading-fix-save");
    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| {
        a.set_read_pause(0.1);
        a.notes.push(live_note());
        a.open(a.notes.len() - 1);
    });
    draw_line(&mut d, 280.0);
    let n = d.app.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &same_wrong_reads());
    assert!(d.app.read_due(&mut reader));
    fix_reading_of(&mut d, 2);
    retype_line(&mut d, "x=4");
    d.press(Hit::ReadingDone);
    d.wait(1.0);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven));
    d.app.save();
    drop(d);

    let mut d = Desk::of(App::load(1200.0, 750.0, 2.0, &dir), |a| {
        a.set_read_pause(0.1);
        let i = a.notes.iter().position(|n| n.id == 901).expect("the note came back");
        a.open(i);
    });
    let n = d.app.note().unwrap();
    assert_eq!(n.corrections.len(), 1, "the statement was saved with the note");
    assert_eq!(n.corrections[0].text, "x=4");
    // A fresh line sends the note for reading again; the statement applies.
    draw_line(&mut d, 380.0);
    d.wait(0.4);
    let clone = d.app.note().unwrap().clone();
    let mut reads = same_wrong_reads();
    reads.push(smartnotes::reader::Read::unsure());
    let mut reader = Fixture::for_lines(&clone, 0, &reads);
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven), "the reopened statement judges the line");
    assert_eq!(said_lines(&d)[2], "x=4");
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn a_statement_survives_the_ink_changing_pages() {
    use smartnotes::reader::Fixture;
    let mut d = wrong_step_desk();
    fix_reading_of(&mut d, 2);
    retype_line(&mut d, "x=4");
    d.press(Hit::ReadingDone);
    d.wait(1.0);
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven));
    // Move the whole question one page down, as room-making does.
    let at = d.app.notes.iter().position(|n| n.id == 901).unwrap();
    {
        let n = &mut d.app.notes[at];
        for item in n.items_mut().iter_mut() {
            if item.question.is_some() {
                if let Body::Ink { points, .. } = &mut item.body {
                    for p in points.iter_mut() {
                        p.y += STRIDE;
                    }
                }
            }
        }
        n.questions[0].frame.y += STRIDE;
    }
    draw_line(&mut d, 380.0 + STRIDE);
    d.wait(0.4);
    let clone = d.app.note().unwrap().clone();
    let mut reads = same_wrong_reads();
    reads.push(smartnotes::reader::Read::unsure());
    let mut reader = Fixture::for_lines(&clone, 0, &reads);
    assert!(d.app.read_due(&mut reader));
    assert_eq!(d.app.line_check(0, 2), Some(CheckState::Proven), "the statement followed the ink to its new page");
    assert_eq!(said_lines(&d)[2], "x=4");
}

/// Page bounds of one loose (unboxed) line, from its strokes.
fn loose_bounds(d: &Desk, l: usize) -> (f32, f32, f32, f32) {
    let n = d.app.note().unwrap();
    let spec = &smartnotes::auto::find(n)[0];
    let group = &spec.groups()[l];
    let ids: Vec<usize> = group.strokes.iter().map(|&s| spec.strokes()[s]).collect();
    let first = n.items()[ids[0]].bounds;
    let (mut left, mut top, mut right, mut bottom) = (first.x, first.y, first.right(), first.bottom());
    for &k in &ids[1..] {
        let o = n.items()[k].bounds;
        left = left.min(o.x);
        top = top.min(o.y);
        right = right.max(o.right());
        bottom = bottom.max(o.bottom());
    }
    (left, top, right, bottom)
}

#[test]
fn loose_ink_is_corrected_from_the_selection_with_no_reader() {
    // Loose handwriting, no box, and no reader anywhere: the
    // selection's one-line action is the way in.
    let n = auto_note(920, &[("2x+6=14", 100.0, 200.0, 7), ("2x=8", 100.0, 310.0, 11), ("x=5", 100.0, 420.0, 13)]);
    let mut d = Desk::with(|a| {
        a.notes.push(n.clone());
        a.open(a.notes.len() - 1);
    });
    d.wait(0.5);
    let key = smartnotes::auto::find(d.app.note().unwrap())[0].key;
    for (l, text) in [(0, "2x+6=14"), (1, "2x=8"), (2, "x=5")] {
        let (left, top, right, bottom) = loose_bounds(&d, l);
        let a = screen(&d, left - 12.0, top - 12.0);
        let b = screen(&d, right + 12.0, bottom + 12.0);
        d.app.tool = Tool::Lasso;
        d.path(Kind::Pen, &[[a[0], a[1]], [b[0], a[1]], [b[0], b[1]], [a[0], b[1]], [a[0], a[1] + 6.0]]);
        d.wait(0.5);
        assert!(d.app.place(Hit::CheckLine).is_some(), "a one-line selection offers checking the line");
        d.press(Hit::CheckLine);
        d.wait(0.3);
        assert!(d.app.place(Hit::ReadingDone).is_some(), "the typed line opens under the ink");
        d.write(text);
        d.app.key('\n');
        d.wait(0.6);
    }
    let states = auto_states(&d, key);
    assert!(matches!(states[0], LineState::Premise), "{states:?}");
    assert!(matches!(states[1], LineState::Proven), "{states:?}");
    assert!(matches!(states[2], LineState::Wrong { .. }), "the typed third line is judged wrong: {states:?}");
    assert_eq!(d.app.note().unwrap().auto_texts[&key][2], "x=5");
    assert_eq!(d.app.note().unwrap().corrections.len(), 3, "each loose line carries its statement");
    d.wait(1.0);
    assert_eq!(d.app.wake(), None, "a settled loose page draws nothing");
}

#[test]
fn a_spread_of_fingers_over_unread_loose_ink_opens_the_typed_line() {
    let n = auto_note(921, &[("2x=8", 100.0, 200.0, 11), ("x=5", 100.0, 310.0, 13)]);
    let mut d = Desk::with(|a| {
        a.notes.push(n.clone());
        a.open(a.notes.len() - 1);
    });
    d.wait(0.5);
    let (_, _, _, bottom) = loose_bounds(&d, 1);
    let (left, ..) = loose_bounds(&d, 1);
    let c = screen(&d, left + 60.0, bottom);
    let zoom = d.app.scene.camera.zoom;
    // Fingers astride the line's bottom edge, spreading away from it:
    // the spread that asks for help, here on ink nobody has read.
    pinch(&mut d, [c[0], c[1] - 35.0], [c[0], c[1] - 95.0], [c[0], c[1] + 35.0], [c[0], c[1] + 95.0], 6, 0.0);
    d.wait(0.5);
    assert!(d.app.place(Hit::ReadingDone).is_some(), "the spread over unread ink opens the typed line");
    assert_eq!(d.app.scene.camera.zoom, zoom, "a claimed spread does not zoom");
    d.app.key('\u{1b}');
    d.wait(0.3);
    assert!(d.app.note().unwrap().corrections.is_empty(), "escaping said nothing");
    assert!(d.app.place(Hit::ReadingDone).is_none());
    // Fingers spreading sideways over the same line still zoom.
    let zoom = d.app.scene.camera.zoom;
    pinch(&mut d, [c[0] - 90.0, c[1]], [c[0] - 170.0, c[1]], [c[0] + 90.0, c[1]], [c[0] + 170.0, c[1]], 6, 0.0);
    d.wait(0.3);
    assert!(d.app.scene.camera.zoom > zoom, "a sideways spread zooms");
    assert!(d.app.place(Hit::ReadingDone).is_none(), "zooming does not open the typed line");
}
