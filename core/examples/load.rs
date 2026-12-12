//! How long the app spends per frame on very full pages, and what a steady
//! frame allocates. Scenarios: pen moving and lifting on a page of ink,
//! settled frames, finger scrolling, zooming, and a multi-page note with
//! question boxes, typed equations and an imported worksheet page.
//!
//! Timings on a shared machine are noisy; run several times and compare
//! medians. The allocation and rebuild counts are deterministic.
use smartnotes::app::*;
use smartnotes::hand;
use smartnotes::model::{Body, Item, Look, Nib, Page, Point, Question, PAGE_H, PAGE_W, STRIDE};
use smartnotes::theme::INK;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

static ALLOCS: AtomicUsize = AtomicUsize::new(0);
static BYTES: AtomicUsize = AtomicUsize::new(0);

struct Counting;

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        BYTES.fetch_add(layout.size(), Ordering::Relaxed);
        System.alloc(layout)
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        System.dealloc(ptr, layout)
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        BYTES.fetch_add(new_size.saturating_sub(layout.size()), Ordering::Relaxed);
        System.realloc(ptr, layout, new_size)
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

fn allocs_now() -> (usize, usize) {
    (ALLOCS.load(Ordering::Relaxed), BYTES.load(Ordering::Relaxed))
}

struct Meter {
    times: Vec<f64>,
    allocs: usize,
    bytes: usize,
    ink_rebuilds: usize,
    frames: usize,
}

impl Meter {
    fn new() -> Meter {
        Meter { times: Vec::new(), allocs: 0, bytes: 0, ink_rebuilds: 0, frames: 0 }
    }
    /// Times one `frame` call (the pointer event is fed before this).
    fn frame(&mut self, app: &mut App, t: f64) {
        let (a0, b0) = allocs_now();
        let rev = app.scene.ink_rev;
        let c = Instant::now();
        app.frame(t);
        let d = c.elapsed().as_secs_f64() * 1e3;
        let (a1, b1) = allocs_now();
        self.times.push(d);
        self.allocs += a1 - a0;
        self.bytes += b1.saturating_sub(b0);
        self.ink_rebuilds += usize::from(app.scene.ink_rev != rev);
        self.frames += 1;
    }
    fn report(&self, name: &str) {
        if self.times.is_empty() {
            return;
        }
        let mut v = self.times.clone();
        v.sort_by(f64::total_cmp);
        let median = v[v.len() / 2];
        let p99 = v[((v.len() - 1) as f64 * 0.99) as usize];
        println!(
            "{name}: median {median:.3} ms, p99 {p99:.3} ms, worst {:.3} ms | allocs/frame {:.1}, bytes/frame {:.0} | ink rebuilds {}/{} frames",
            v[v.len() - 1],
            self.allocs as f64 / self.frames.max(1) as f64,
            self.bytes as f64 / self.frames.max(1) as f64,
            self.ink_rebuilds,
            self.frames,
        );
    }
}

fn pointer(app: &mut App, kind: Kind, phase: Phase, x: f32, y: f32, t: f64) {
    app.pointer(&Pointer { id: 1, kind, phase, x, y, pressure: 0.5, time: t });
}

fn main() {
    // ---- A: a very full page of ink (the original load scenario) ----
    let mut app = App::new(1200.0, 750.0, 2.0);
    app.new_note();
    let mut t = 1.0;
    let (mut draw, mut lift) = (Meter::new(), Meter::new());
    for s in 0..2000 {
        let (x, y) = (90.0 + (s % 50) as f32 * 21.0, 90.0 + (s / 50 % 40) as f32 * 15.0);
        for i in 0..40 {
            let phase = match i { 0 => Phase::Down, 39 => Phase::Up, _ => Phase::Move };
            let a = i as f32 * 0.3;
            pointer(&mut app, Kind::Pen, phase, x + a.cos() * 8.0 + a, y + a.sin() * 6.0, t);
            t += 0.004;
            if s > 1900 {
                if i == 39 { lift.frame(&mut app, t) } else { draw.frame(&mut app, t) }
            } else {
                app.frame(t);
            }
        }
    }
    draw.report("A pen moving (full page)");
    lift.report("A pen lifted (full page)");
    println!("A ink shapes kept: {}", app.scene.ink.shapes.len());

    // Settled frames on the full page: layout still runs per frame() call.
    let mut settle = Meter::new();
    for _ in 0..180 {
        t += 1.0 / 60.0;
        settle.frame(&mut app, t);
    }
    settle.report("A settled frames");

    // Scrolling with a finger over the full page.
    let mut scroll = Meter::new();
    for _round in 0..3 {
        pointer(&mut app, Kind::Finger, Phase::Down, 600.0, 400.0, t);
        for i in 0..40 {
            t += 1.0 / 60.0;
            let y = 400.0 - i as f32 * 6.0;
            app.pointer(&Pointer { id: 1, kind: Kind::Finger, phase: Phase::Move, x: 600.0, y, pressure: 0.5, time: t });
            scroll.frame(&mut app, t);
        }
        pointer(&mut app, Kind::Finger, Phase::Up, 600.0, 160.0, t);
        for i in 0..40 {
            t += 1.0 / 60.0;
            let y = 160.0 + i as f32 * 6.0;
            pointer(&mut app, Kind::Finger, Phase::Down, 600.0, y, t);
            app.frame(t);
        }
        pointer(&mut app, Kind::Finger, Phase::Up, 600.0, 400.0, t);
    }
    scroll.report("A scrolling (full page)");

    // Zooming in and out over the full page.
    let mut zoom = Meter::new();
    for i in 0..120 {
        t += 1.0 / 60.0;
        app.zoom(600.0, 375.0, if i % 20 < 10 { 1.04 } else { 0.96 });
        zoom.frame(&mut app, t);
    }
    zoom.report("A zooming (full page)");

    // ---- B: several pages, question boxes, typed equations, worksheet ----
    let mut app = App::new(1200.0, 750.0, 2.0);
    app.new_note();
    let idx = app.notes.len() - 1;
    {
        let n = &mut app.notes[idx];
        n.pages.push(Page::default());
        n.pages.push(Page::default());
        n.pages[1].back = Some(smartnotes::demo::BUILT_IN + 3);
        // Six question boxes: four on page 0, two on the worksheet page.
        let rects = [
            (60.0, 60.0, 480.0, 560.0),
            (580.0, 60.0, 480.0, 560.0),
            (60.0, 660.0, 480.0, 560.0),
            (580.0, 660.0, 480.0, 560.0),
            (60.0, STRIDE + 60.0, 480.0, 560.0),
            (580.0, STRIDE + 60.0, 480.0, 560.0),
        ];
        for &(x, y, w, h) in &rects {
            n.questions.push(Question {
                frame: smartnotes::draw::rect(x, y, w, h),
                alive: true,
                script: None,
                completed: false,
                formatted: false,
        division: None,
            });
        }
        // Ink inside every box: hand-generated strokes, 30 per box.
        for (q, &(x, y, _, _)) in rects.iter().enumerate() {
            for (_, strokes) in hand::write("2x + 6 = 14", x + 40.0, y + 60.0, 44.0, 11 + q as u32) {
                for points in strokes {
                    if points.is_empty() {
                        continue;
                    }
                    let mut item = Item::ink(points, Nib::Ball, INK);
                    item.question = Some(q);
                    n.items.push(item);
                }
            }
            for s in 0..24 {
                let (sx, sy) = (x + 40.0 + (s % 6) as f32 * 70.0, y + 150.0 + (s / 6) as f32 * 60.0);
                let points: Vec<Point> = (0..24)
                    .map(|i| {
                        let a = i as f32 * 0.5;
                        Point { x: sx + a.cos() * 10.0 + i as f32, y: sy + a.sin() * 8.0, r: 1.2 }
                    })
                    .collect();
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(q);
                n.items.push(item);
            }
        }
        // Typed boxes with derivations (the words checker runs per frame).
        let words = [
            "2x+6=14\n2x=8\nx=4\nx=5",
            "3x=9\nx=3\nx=4",
            "12 × 4 =\n7 + 8 =",
            "y = x^2 - 4",
        ];
        for (k, text) in words.iter().enumerate() {
            let x = 80.0 + (k % 2) as f32 * 560.0;
            let y = 1300.0 + (k / 2) as f32 * 80.0;
            n.items.push(Item::new(
                Body::Words { text: (*text).into(), size: 24.0, color: INK, look: Look::default(), ticks: 0 },
                smartnotes::draw::rect(x, y, 440.0, 150.0),
            ));
        }
        // Ink on the third page too, so the note has several pages of ink.
        for s in 0..120 {
            let (x, y) = (90.0 + (s % 20) as f32 * 50.0, 2.0 * STRIDE + 90.0 + (s / 20) as f32 * 60.0);
            let points: Vec<Point> = (0..20)
                .map(|i| {
                    let a = i as f32 * 0.4;
                    Point { x: x + a.cos() * 8.0 + i as f32, y: y + a.sin() * 6.0, r: 1.2 }
                })
                .collect();
            n.items.push(Item::ink(points, Nib::Ball, INK));
        }
        let _ = (PAGE_W, PAGE_H);
    }
    // Settle, then measure steady frames (pen moving inside a box).
    let mut t = 50.0;
    for _ in 0..60 {
        t += 1.0 / 60.0;
        app.frame(t);
    }
    let mut idle = Meter::new();
    for _ in 0..180 {
        t += 1.0 / 60.0;
        idle.frame(&mut app, t);
    }
    idle.report("B settled frames (questions+words+worksheet)");

    let mut bdraw = Meter::new();
    let mut blift = Meter::new();
    for stroke in 0..30 {
        let (x, y) = (200.0 + (stroke % 5) as f32 * 30.0, 220.0 + (stroke / 5) as f32 * 24.0);
        for i in 0..30 {
            let phase = match i { 0 => Phase::Down, 29 => Phase::Up, _ => Phase::Move };
            let a = i as f32 * 0.3;
            t += 0.008;
            pointer(&mut app, Kind::Pen, phase, x + a.cos() * 8.0 + a, y + a.sin() * 6.0, t);
            if i == 29 { blift.frame(&mut app, t) } else { bdraw.frame(&mut app, t) }
        }
    }
    bdraw.report("B pen moving (questions)");
    blift.report("B pen lifted (questions)");
    println!(
        "B shapes: ink {} marker {} mid {} under {} ui {} pictures {}",
        app.scene.ink.shapes.len(),
        app.scene.marker.shapes.len(),
        app.scene.mid.shapes.len(),
        app.scene.under.shapes.len(),
        app.scene.ui.shapes.len(),
        app.scene.pictures.len()
    );
    println!("wake after settle: {:?}", app.wake());
}
