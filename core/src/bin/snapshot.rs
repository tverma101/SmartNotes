//! Draws the app to PNG files without a window.
//! `cargo run --release -- OUT_DIR [SCENE...]`, or `-- OUT_DIR film` for a
//! frame-by-frame run of it being used.
use smartnotes::app::*;
use smartnotes::gpu::{Gpu, FORMAT};
use smartnotes::hand;
use smartnotes::model::Template;
use smartnotes::settings::{Set, Theme, Topic};
use smartnotes::shapes::Shape;
use smartnotes::store::View;
use std::{fs::File, path::Path};
use wgpu::*;

struct Studio {
    gpu: Gpu,
    target: Texture,
    w: u32,
    h: u32,
}

impl Studio {
    fn open(w: u32, h: u32) -> Self {
        let inst = Instance::default();
        let (_, dev, queue) = pollster::block_on(Gpu::open(&inst, None)).expect("a GPU");
        let target = dev.create_texture(&TextureDescriptor {
            label: None,
            size: Extent3d { width: w, height: h, depth_or_array_layers: 1 },
            mip_level_count: 1,
            sample_count: 1,
            dimension: TextureDimension::D2,
            format: FORMAT,
            usage: TextureUsages::RENDER_ATTACHMENT | TextureUsages::COPY_SRC,
            view_formats: &[],
            texture_binding_view_dimension: None,
        });
        Studio { gpu: Gpu::new(dev, queue, FORMAT), target, w, h }
    }

    fn shoot(&mut self, app: &mut App, now: f64, path: &Path) {
        let (w, h) = (self.w, self.h);
        let scene = app.frame(now);
        self.gpu.draw(&self.target.create_view(&Default::default()), w, h, scene);
        let row = (w * 4).div_ceil(256) * 256;
        let buf = self.gpu.dev.create_buffer(&BufferDescriptor {
            label: None,
            size: (row * h) as u64,
            usage: BufferUsages::COPY_DST | BufferUsages::MAP_READ,
            mapped_at_creation: false,
        });
        let mut enc = self.gpu.dev.create_command_encoder(&Default::default());
        enc.copy_texture_to_buffer(
            self.target.as_image_copy(),
            TexelCopyBufferInfo { buffer: &buf, layout: TexelCopyBufferLayout { offset: 0, bytes_per_row: Some(row), rows_per_image: None } },
            self.target.size(),
        );
        self.gpu.queue.submit([enc.finish()]);
        buf.slice(..).map_async(MapMode::Read, |r| r.unwrap());
        self.gpu.dev.poll(PollType::wait_indefinitely()).unwrap();
        let data = buf.slice(..).get_mapped_range().unwrap();
        let pixels: Vec<u8> = data.chunks(row as usize).flat_map(|r| &r[..(w * 4) as usize]).copied().collect();
        let mut png = png::Encoder::new(File::create(path).unwrap(), w, h);
        png.set_color(png::ColorType::Rgba);
        png.write_header().unwrap().write_image_data(&pixels).unwrap();
        println!("{}", path.display());
    }
}

/// Runs the clock forward the way a real screen would.
fn run(app: &mut App, from: f64, to: f64) {
    let mut t = from;
    while t < to {
        app.frame(t);
        t += 1.0 / 60.0;
    }
}

/// The app being used, filmed at 30 frames a second.
struct Film<'a> {
    studio: Studio,
    app: App,
    out: &'a Path,
    t: f64,
    shots: usize,
}

impl Film<'_> {
    fn wait(&mut self, seconds: f64) {
        let end = self.t + seconds;
        while self.shots as f64 / 30.0 < end {
            let t = self.shots as f64 / 30.0;
            self.studio.shoot(&mut self.app, t, &self.out.join(format!("{:04}.png", self.shots)));
            self.shots += 1;
        }
        self.t = end;
    }
    fn tap(&mut self, h: Hit, then: f64) {
        self.app.tap(h);
        self.wait(then);
    }
    /// One pen stroke at about this many pixels a second.
    fn stroke(&mut self, points: &[[f32; 2]], speed: f32) {
        let mut p = Pointer { id: 1, kind: Kind::Pen, phase: Phase::Down, x: points[0][0], y: points[0][1], pressure: 0.5, time: self.t };
        self.app.pointer(&p);
        for s in points.windows(2) {
            let d = (s[1][0] - s[0][0]).hypot(s[1][1] - s[0][1]);
            let n = (d / 8.0).ceil().max(1.0);
            for i in 1..=n as usize {
                self.wait((d / n / speed) as f64);
                let k = i as f32 / n;
                (p.x, p.y, p.time, p.phase) = (s[0][0] + (s[1][0] - s[0][0]) * k, s[0][1] + (s[1][1] - s[0][1]) * k, self.t, Phase::Move);
                self.app.pointer(&p);
            }
        }
        p.phase = Phase::Up;
        self.app.pointer(&p);
    }
    fn write(&mut self, s: &str, x: f32, y: f32, size: f32) {
        for (_, strokes) in hand::write(s, x, y, size, 7) {
            for s in strokes {
                let points: Vec<[f32; 2]> = s.iter().map(|p| [p.x, p.y]).collect();
                self.stroke(&points, 900.0);
            }
        }
    }
    fn say(&mut self, s: &str) {
        for c in s.chars() {
            self.app.key(c);
            self.wait(0.05);
        }
    }
}

impl Film<'_> {
    /// Sketches a graph wrongly, and checks it against its equation.
    fn graph(&mut self) {
        let wobbly = |f: &dyn Fn(f32) -> [f32; 2]| -> Vec<[f32; 2]> {
            (0..=40).map(|i| (i as f32, f(i as f32 / 40.0))).map(|(i, p)| [p[0] + (i * 0.6).sin() * 2.5, p[1] + (i * 0.7).cos() * 2.5]).collect()
        };
        self.tap(Hit::New, 0.8);
        self.app.tap(Hit::Color(0));
        self.stroke(&wobbly(&|t| [170.0 + 400.0 * t, 386.0 - 8.0 * t]), 1100.0);
        self.stroke(&wobbly(&|t| [372.0 - 6.0 * t, 560.0 - 400.0 * t]), 1100.0);
        for k in [-3, -2, -1, 1, 2, 3] {
            let at = 50.0 * k as f32;
            self.stroke(&[[370.0 + at, 373.0], [371.0 + at, 390.0]], 500.0);
            self.stroke(&[[362.0, 382.0 + at], [378.0, 382.0 + at]], 500.0);
        }
        self.app.tap(Hit::Color(4));
        let f = |x: f32| if x < 0.7 { x * x - 2.0 } else { -1.51 + (x - 0.7) * 0.5 };
        self.stroke(&wobbly(&|t| [370.0 + 50.0 * (4.6 * t - 2.4), 382.0 - 50.0 * f(4.6 * t - 2.4)]), 800.0);
        self.wait(2.6);
        self.app.tap(Hit::Tool(Tool::Words));
        self.stroke(&[[760.0, 260.0], [760.0, 260.0]], 900.0);
        self.wait(0.3);
        self.say("y = x^2 - 2");
        self.wait(0.6);
        self.tap(Hit::Tool(Tool::Pen), 0.6);
        // Held, then carried over.
        let mut p = Pointer { id: 1, kind: Kind::Finger, phase: Phase::Down, x: 790.0, y: 262.0, pressure: 0.5, time: self.t };
        self.app.pointer(&p);
        self.wait(1.0);
        p.phase = Phase::Move;
        for i in 1..=24 {
            let k = i as f32 / 24.0;
            (p.x, p.y, p.time) = (790.0 - 360.0 * k, 262.0 + 130.0 * k, self.t);
            self.app.pointer(&p);
            self.wait(0.03);
        }
        p.phase = Phase::Up;
        self.app.pointer(&p);
        self.wait(1.6);
        let k = self.app.note().expect("a note").items().len() - 1;
        if let Some([x, y]) = self.app.place(Hit::Peek(k)) {
            (p.phase, p.x, p.y) = (Phase::Down, x, y);
            self.app.pointer(&p);
            self.wait(1.2);
            p.phase = Phase::Up;
            self.app.pointer(&p);
            self.wait(0.5);
        }
        let k = self.app.note().expect("a note").items().iter().position(|i| matches!(i.body, smartnotes::model::Body::Words { .. })).expect("an equation");
        self.tap(Hit::GraphIt(k), 1.8);
    }
}

fn film(out: &Path) {
    let (mut f, round) = (
        Film { studio: Studio::open(1200, 750), app: App::new(1200.0, 750.0, 1.0), out, t: 0.0, shots: 0 },
        |x: f32, y: f32, r: f32| -> Vec<[f32; 2]> {
            (0..=24).map(|i| i as f32 / 24.0 * 6.3 - 1.6).map(|a| [x + a.cos() * (r + (a * 3.0).sin() * 4.0), y + a.sin() * r]).collect()
        },
    );
    f.wait(1.0);
    f.tap(Hit::Look(View::Blocks), 1.6);
    f.tap(Hit::Look(View::Grid), 0.7);
    f.tap(Hit::New, 0.8);
    f.write("water cycle", 150.0, 180.0, 62.0);
    f.app.tap(Hit::Tool(Tool::Marker));
    f.stroke(&[[140.0, 168.0], [545.0, 168.0]], 1100.0);
    f.wait(0.9);
    f.tap(Hit::Tool(Tool::Pen), 0.2);
    f.tap(Hit::Menu(Menu::Pen), 0.7);
    f.tap(Hit::Color(8), 0.4);
    f.app.tool = Tool::Shape;
    f.stroke(&round(900.0, 230.0, 74.0), 800.0);
    f.wait(0.2);
    f.app.tap(Hit::Color(4));
    f.app.tool = Tool::Shape;
    f.stroke(&[[180.0, 520.0], [470.0, 514.0], [476.0, 632.0], [184.0, 640.0], [181.0, 524.0]], 1300.0);
    f.app.tap(Hit::Shape(Shape::Arrow));
    f.app.tool = Tool::Shape;
    f.stroke(&[[330.0, 500.0], [560.0, 330.0], [800.0, 270.0]], 900.0);
    f.wait(0.2);
    f.app.tool = Tool::Pen;
    f.write("sea", 270.0, 600.0, 50.0);
    f.write("sun", 1010.0, 250.0, 50.0);
    f.wait(0.9);
    f.app.tool = Tool::Lasso;
    f.stroke(&round(900.0, 230.0, 100.0), 1500.0);
    f.wait(0.7);
    f.stroke(&[[900.0, 230.0], [890.0, 300.0]], 300.0);
    f.wait(0.4);
    f.app.menu_at = [800.0, 150.0];
    f.tap(Hit::Menu(Menu::Recolor), 0.7);
    f.tap(Hit::Color(7), 0.7);
    f.app.tool = Tool::Words;
    f.stroke(&[[150.0, 290.0], [150.0, 290.0]], 900.0);
    f.wait(0.3);
    f.say("The sun warms the sea. Water rises.");
    f.wait(0.5);
    f.tap(Hit::Tool(Tool::Pen), 0.3);
    f.tap(Hit::Menu(Menu::Style), 0.7);
    f.tap(Hit::Tint(4), 0.4);
    f.tap(Hit::Template(Template::Grid), 0.8);
    f.tap(Hit::Home, 0.8);
    f.graph();
    f.tap(Hit::Home, 1.0);
    f.tap(Hit::Card(0), 0.9);
    f.tap(Hit::Question(0), 1.2);
    f.tap(Hit::Question(1), 1.2);
    f.tap(Hit::Focus(None), 0.8);
    f.tap(Hit::Home, 1.2);
}

/// Handwritten lines in a box, read back as `reads`: the last line's
/// mistake stands in the error colour with nothing open.
fn wrong_term(a: &mut App, written: &[&str], reads: &[&str]) {
    use smartnotes::model::{Item, Nib, Note, Question};
    use smartnotes::reader::{Fixture, Read};
    use smartnotes::theme::INK;
    let mut n = Note::blank(995, "wrong term", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 900.0, 700.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
    for (row, text) in written.iter().enumerate() {
        let y = 120.0 + row as f32 * 110.0;
        for (_, strokes) in smartnotes::hand::write(text, 40.0, y, 48.0, 21 + row as u32) {
            for points in strokes.into_iter().filter(|p| !p.is_empty()) {
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(0);
                n.items_mut().push(item);
            }
        }
    }
    a.set_read_pause(0.1);
    a.reader_available();
    a.notes.push(n);
    a.open(a.notes.len() - 1);
    let mut t = 0.0;
    for _ in 0..60 {
        a.frame(t);
        t += 1.0 / 60.0;
    }
    let note = a.note().unwrap().clone();
    let strong = |text: &str| Read::sure(text).with_min_prob(0.99);
    let owned: Vec<Read> = reads.iter().map(|r| strong(r)).collect();
    let mut reader = Fixture::for_lines(&note, 0, &owned);
    a.read_due(&mut reader);
}

/// The right edge of written pieces, for chaining the next segment on.
fn written_right(pieces: &[(char, Vec<Vec<smartnotes::model::Point>>)]) -> f32 {
    pieces
        .iter()
        .flat_map(|(_, strokes)| strokes.iter().flat_map(|s| s.iter()))
        .map(|p| p.x)
        .fold(0.0, f32::max)
}

/// Lines `x=2`, then `x` with a raised `3`: the exponent is the mistake.
fn wrong_exponent_scene(a: &mut App) {
    use smartnotes::model::{Item, Nib, Note, Question};
    use smartnotes::reader::{Fixture, Read};
    use smartnotes::theme::INK;
    let mut n = Note::blank(995, "wrong term", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 900.0, 700.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
    let lay = |n: &mut Note, text: &str, x: f32, y: f32, size: f32, seed: u32| {
        let pieces = smartnotes::hand::write(text, x, y, size, seed);
        let right = written_right(&pieces);
        for (_, strokes) in pieces {
            for points in strokes.into_iter().filter(|p| !p.is_empty()) {
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(0);
                n.items_mut().push(item);
            }
        }
        right
    };
    lay(&mut n, "x=2", 40.0, 120.0, 48.0, 21);
    let x_end = lay(&mut n, "x", 40.0, 230.0, 48.0, 22);
    let sup_end = lay(&mut n, "3", x_end + 2.0, 206.0, 30.0, 23);
    lay(&mut n, "=4", sup_end + 4.0, 230.0, 48.0, 24);
    a.set_read_pause(0.1);
    a.reader_available();
    a.notes.push(n);
    a.open(a.notes.len() - 1);
    let mut t = 0.0;
    for _ in 0..60 {
        a.frame(t);
        t += 1.0 / 60.0;
    }
    let note = a.note().unwrap().clone();
    let strong = |text: &str| Read::sure(text).with_min_prob(0.99);
    let mut reader = Fixture::for_lines(&note, 0, &[strong("x=2"), strong("x^3=4")]);
    a.read_due(&mut reader);
}

/// One line, `d/dx (e^(2x)) = e^(2x)`: the chain rule factor is
/// missing, so the answer side is the slip.
fn wrong_chain_scene(a: &mut App) {
    use smartnotes::model::{Item, Nib, Note, Question};
    use smartnotes::reader::{Fixture, Read};
    use smartnotes::theme::INK;
    let mut n = Note::blank(995, "wrong term", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 900.0, 700.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
    let lay = |n: &mut Note, text: &str, x: f32, y: f32, size: f32, seed: u32| {
        let pieces = smartnotes::hand::write(text, x, y, size, seed);
        let right = written_right(&pieces);
        for (_, strokes) in pieces {
            for points in strokes.into_iter().filter(|p| !p.is_empty()) {
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(0);
                n.items_mut().push(item);
            }
        }
        right
    };
    let r = lay(&mut n, "d/dx (e", 40.0, 230.0, 48.0, 31);
    let r = lay(&mut n, "(2x)", r + 2.0, 206.0, 30.0, 32);
    let r = lay(&mut n, ") = e", r + 2.0, 230.0, 48.0, 33);
    lay(&mut n, "(2x)", r + 2.0, 206.0, 30.0, 34);
    a.set_read_pause(0.1);
    a.reader_available();
    a.notes.push(n);
    a.open(a.notes.len() - 1);
    let mut t = 0.0;
    for _ in 0..60 {
        a.frame(t);
        t += 1.0 / 60.0;
    }
    let note = a.note().unwrap().clone();
    let strong = |text: &str| Read::sure(text).with_min_prob(0.99);
    let mut reader = Fixture::for_lines(&note, 0, &[strong("d/dx (e^(2x)) = e^(2x)")]);
    a.read_due(&mut reader);
}

/// One line, `int x^2 dx = 2x + C`: differentiated instead of
/// integrated, so the answer side is the slip.
fn wrong_integral_scene(a: &mut App) {
    use smartnotes::model::{Item, Nib, Note, Point, Question};
    use smartnotes::reader::{Fixture, Read};
    use smartnotes::theme::INK;
    let mut n = Note::blank(995, "wrong term", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 900.0, 700.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
    let lay = |n: &mut Note, text: &str, x: f32, y: f32, size: f32, seed: u32| {
        let pieces = smartnotes::hand::write(text, x, y, size, seed);
        let right = written_right(&pieces);
        for (_, strokes) in pieces {
            for points in strokes.into_iter().filter(|p| !p.is_empty()) {
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(0);
                n.items_mut().push(item);
            }
        }
        right
    };
    // The integral sign as one tall stroke.
    let hook = |n: &mut Note, x: f32, top: f32, bot: f32| {
        let points = vec![
            Point { x: x + 10.0, y: top, r: 2.0 },
            Point { x, y: (top + bot) / 2.0, r: 2.0 },
            Point { x: x + 10.0, y: bot, r: 2.0 },
        ];
        let mut item = Item::ink(points, Nib::Ball, INK);
        item.question = Some(0);
        n.items_mut().push(item);
    };
    hook(&mut n, 40.0, 168.0, 284.0);
    let r = lay(&mut n, "x", 64.0, 230.0, 48.0, 41);
    let r = lay(&mut n, "2", r + 2.0, 206.0, 30.0, 42);
    let r = lay(&mut n, " dx = 2x + ", r + 2.0, 230.0, 48.0, 43);
    // A plain capital C arc (the demo hand has no C glyph).
    let arc: Vec<Point> = (0..=10)
        .map(|i| {
            let a = -0.8 - 4.68 * i as f32 / 10.0;
            Point { x: r + 20.0 + 14.0 * a.cos(), y: 212.0 + 20.0 * a.sin(), r: 2.0 }
        })
        .collect();
    let mut item = Item::ink(arc, Nib::Ball, INK);
    item.question = Some(0);
    n.items_mut().push(item);
    a.set_read_pause(0.1);
    a.reader_available();
    a.notes.push(n);
    a.open(a.notes.len() - 1);
    let mut t = 0.0;
    for _ in 0..60 {
        a.frame(t);
        t += 1.0 / 60.0;
    }
    let note = a.note().unwrap().clone();
    let strong = |text: &str| Read::sure(text).with_min_prob(0.99);
    let mut reader = Fixture::for_lines(&note, 0, &[strong("int x^2 dx = 2x + C")]);
    a.read_due(&mut reader);
}

/// Lines `x=2`, then a stacked fraction whose numerator slip the
/// checker cannot prove unique: the line is marked, but no ink is
/// tinted, because only a proved correction may be pointed at.
fn wrong_fraction_scene(a: &mut App) {
    use smartnotes::model::{Item, Nib, Note, Point, Question};
    use smartnotes::reader::{Fixture, Read};
    use smartnotes::theme::INK;
    let mut n = Note::blank(995, "wrong term", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 900.0, 700.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
    let lay = |n: &mut Note, text: &str, x: f32, y: f32, size: f32, seed: u32| {
        let pieces = smartnotes::hand::write(text, x, y, size, seed);
        let right = written_right(&pieces);
        for (_, strokes) in pieces {
            for points in strokes.into_iter().filter(|p| !p.is_empty()) {
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(0);
                n.items_mut().push(item);
            }
        }
        right
    };
    lay(&mut n, "x=2", 40.0, 120.0, 48.0, 21);
    let num_end = lay(&mut n, "(x+3)", 40.0, 202.0, 30.0, 22);
    let den_end = lay(&mut n, "2", 40.0, 242.0, 28.0, 23);
    let mut bar = Item::ink(vec![Point { x: 30.0, y: 210.0, r: 1.8 }, Point { x: num_end.max(den_end) + 10.0, y: 210.0, r: 1.8 }], Nib::Ball, INK);
    bar.question = Some(0);
    n.items_mut().push(bar);
    lay(&mut n, "=x+x", num_end.max(den_end) + 18.0, 236.0, 48.0, 24);
    a.set_read_pause(0.1);
    a.reader_available();
    a.notes.push(n);
    a.open(a.notes.len() - 1);
    let mut t = 0.0;
    for _ in 0..60 {
        a.frame(t);
        t += 1.0 / 60.0;
    }
    let note = a.note().unwrap().clone();
    let strong = |text: &str| Read::sure(text).with_min_prob(0.99);
    let mut reader = Fixture::for_lines(&note, 0, &[strong("x=2"), strong("(x+3)/2=x+x")]);
    a.read_due(&mut reader);
}

/// Lines `x=2`, then a stacked fraction whose right side is proved
/// wrong: the fraction is accounted for whole before the `6` is tinted.
fn fraction_rhs_scene(a: &mut App) {
    use smartnotes::model::{Item, Nib, Note, Point, Question};
    use smartnotes::reader::{Fixture, Read};
    use smartnotes::theme::INK;
    let mut n = Note::blank(995, "wrong term", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 900.0, 700.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
    let lay = |n: &mut Note, text: &str, x: f32, y: f32, size: f32, seed: u32| {
        let pieces = smartnotes::hand::write(text, x, y, size, seed);
        let right = written_right(&pieces);
        for (_, strokes) in pieces {
            for points in strokes.into_iter().filter(|p| !p.is_empty()) {
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(0);
                n.items_mut().push(item);
            }
        }
        right
    };
    lay(&mut n, "x=2", 40.0, 120.0, 48.0, 21);
    let num_end = lay(&mut n, "(x+3)", 40.0, 202.0, 30.0, 22);
    let den_end = lay(&mut n, "1", 40.0, 242.0, 28.0, 23);
    let mut bar = Item::ink(vec![Point { x: 30.0, y: 210.0, r: 1.8 }, Point { x: num_end.max(den_end) + 10.0, y: 210.0, r: 1.8 }], Nib::Ball, INK);
    bar.question = Some(0);
    n.items_mut().push(bar);
    lay(&mut n, "=6", num_end.max(den_end) + 18.0, 236.0, 48.0, 24);
    a.set_read_pause(0.1);
    a.reader_available();
    a.notes.push(n);
    a.open(a.notes.len() - 1);
    let mut t = 0.0;
    for _ in 0..60 {
        a.frame(t);
        t += 1.0 / 60.0;
    }
    let note = a.note().unwrap().clone();
    let strong = |text: &str| Read::sure(text).with_min_prob(0.99);
    let mut reader = Fixture::for_lines(&note, 0, &[strong("x=2"), strong("(x+3)/1=6")]);
    a.read_due(&mut reader);
}

/// Draws with the pen through these points, in screen units.
/// A live wrong step with its tip open, built with the reader fixture:
/// 2x+6=14, then 2x=8, then x=5, which the checker refutes.
/// A boxed page whose wrong line corrects to a stacked fraction.
fn fraction_line(a: &mut App) {
    use smartnotes::model::{Item, Nib, Note, Point, Question};
    use smartnotes::reader::Fixture;
    use smartnotes::theme::INK;
    let mut n = Note::blank(902, "fraction", INK);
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
    a.notes.push(n);
    a.open(a.notes.len() - 1);
    a.set_read_pause(0.1);
    let mut t = 0.0;
    for _ in 0..30 {
        a.frame(t);
        t += 1.0 / 60.0;
    }
    let c = a.scene.camera;
    for page_y in [280.0, 380.0] {
        let pts = [
            (c.x + c.zoom * 40.0, c.y + c.zoom * page_y),
            (c.x + c.zoom * 140.0, c.y + c.zoom * (page_y - 4.0)),
            (c.x + c.zoom * 240.0, c.y + c.zoom * (page_y + 3.0)),
        ];
        let mut send = |phase, p: (f32, f32), pressure: f32, t: &mut f64| {
            *t += 0.008;
            a.pointer(&Pointer { id: 1, kind: Kind::Pen, phase, x: p.0, y: p.1, pressure, time: *t });
        };
        send(Phase::Down, pts[0], 0.5, &mut t);
        for i in 1..=12 {
            let k = i as f32 / 12.0;
            let (p, q) = if k < 0.5 { (pts[0], pts[1]) } else { (pts[1], pts[2]) };
            let f = if k < 0.5 { k * 2.0 } else { (k - 0.5) * 2.0 };
            send(Phase::Move, (p.0 + (q.0 - p.0) * f, p.1 + (q.1 - p.1) * f), 0.5, &mut t);
        }
        send(Phase::Up, pts[2], 0.5, &mut t);
        for _ in 0..18 {
            t += 1.0 / 60.0;
            a.frame(t);
        }
    }
    let n = a.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong("2x=1"), strong("2x=1"), strong("x=1/3"), strong("x=0")]);
    assert!(a.read_due(&mut reader));
    a.frame(1.2);
    a.tap(Hit::LiveStep(0, 2));
    a.frame(1.6);
}

/// A narrow box whose wrong line corrects to a line too wide for the
/// room at a readable size, so the answer wraps under its equals sign.
fn long_line(a: &mut App) {
    use smartnotes::model::{Item, Nib, Note, Point, Question};
    use smartnotes::reader::Fixture;
    use smartnotes::theme::INK;
    let mut n = Note::blank(903, "long", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 240.0, 520.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
    for y in [80.0, 180.0] {
        let points = vec![
            Point { x: 40.0, y, r: 2.0 },
            Point { x: 120.0, y: y - 4.0, r: 2.0 },
            Point { x: 220.0, y: y + 3.0, r: 2.0 },
        ];
        let mut item = Item::ink(points, Nib::Ball, INK);
        item.question = Some(0);
        n.items_mut().push(item);
    }
    a.notes.push(n);
    a.open(a.notes.len() - 1);
    a.set_read_pause(0.1);
    let mut t = 0.0;
    for _ in 0..30 {
        a.frame(t);
        t += 1.0 / 60.0;
    }
    let c = a.scene.camera;
    for page_y in [280.0, 380.0] {
        let pts = [
            (c.x + c.zoom * 40.0, c.y + c.zoom * page_y),
            (c.x + c.zoom * 120.0, c.y + c.zoom * (page_y - 4.0)),
            (c.x + c.zoom * 220.0, c.y + c.zoom * (page_y + 3.0)),
        ];
        let mut send = |phase, p: (f32, f32), pressure: f32, t: &mut f64| {
            *t += 0.008;
            a.pointer(&Pointer { id: 1, kind: Kind::Pen, phase, x: p.0, y: p.1, pressure, time: *t });
        };
        send(Phase::Down, pts[0], 0.5, &mut t);
        for i in 1..=12 {
            let k = i as f32 / 12.0;
            let (p, q) = if k < 0.5 { (pts[0], pts[1]) } else { (pts[1], pts[2]) };
            let f = if k < 0.5 { k * 2.0 } else { (k - 0.5) * 2.0 };
            send(Phase::Move, (p.0 + (q.0 - p.0) * f, p.1 + (q.1 - p.1) * f), 0.5, &mut t);
        }
        send(Phase::Up, pts[2], 0.5, &mut t);
        for _ in 0..18 {
            t += 1.0 / 60.0;
            a.frame(t);
        }
    }
    let n = a.note().unwrap().clone();
    let mut reader = Fixture::for_lines(&n, 0, &[strong("12345x+45678=891011"), strong("12345x+45678=891011"), strong("12345x+45678=891012"), strong("x=0")]);
    assert!(a.read_due(&mut reader));
    a.frame(1.2);
    a.tap(Hit::LiveStep(0, 2));
    a.frame(1.6);
}

fn wrong_line(a: &mut App) {
    use smartnotes::model::{Body, Item, Nib, Note, Point, Question};
    use smartnotes::reader::{Fixture, Read};
    use smartnotes::theme::INK;
    // The same live note the app tests use: two ink lines and a typed line,
    // then fresh pen lines so the reader has work the pause can release.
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
    a.notes.push(n);
    a.open(a.notes.len() - 1);
    a.set_read_pause(0.1);
    let mut t = 0.0;
    for _ in 0..30 {
        a.frame(t);
        t += 1.0 / 60.0;
    }
    let c = a.scene.camera;
    for page_y in [280.0, 380.0] {
        let pts = [
            (c.x + c.zoom * 40.0, c.y + c.zoom * page_y),
            (c.x + c.zoom * 140.0, c.y + c.zoom * (page_y - 4.0)),
            (c.x + c.zoom * 240.0, c.y + c.zoom * (page_y + 3.0)),
        ];
        let mut send = |phase, p: (f32, f32), pressure: f32, t: &mut f64| {
            *t += 0.008;
            a.pointer(&Pointer { id: 1, kind: Kind::Pen, phase, x: p.0, y: p.1, pressure, time: *t });
        };
        send(Phase::Down, pts[0], 0.5, &mut t);
        for i in 1..=12 {
            let k = i as f32 / 12.0;
            let (p, q) = if k < 0.5 { (pts[0], pts[1]) } else { (pts[1], pts[2]) };
            let f = if k < 0.5 { k * 2.0 } else { (k - 0.5) * 2.0 };
            send(Phase::Move, (p.0 + (q.0 - p.0) * f, p.1 + (q.1 - p.1) * f), 0.5, &mut t);
        }
        send(Phase::Up, pts[2], 0.5, &mut t);
        for _ in 0..18 {
            t += 1.0 / 60.0;
            a.frame(t);
        }
    }
    let note = a.note().unwrap().clone();
    // Strong reads, and the last line carries the error rather than
    // recovering from it: a recovered line would grey the wrong line
    // above it, and this scene needs its red.
    let strong = |text: &str| Read::sure(text).with_min_prob(0.99);
    let mut reader = Fixture::for_lines(
        &note,
        0,
        &[strong("2x+6=14"), strong("2x=8"), strong("x=5"), strong("x=6")],
    );
    a.read_due(&mut reader);
    a.apply_explainer_settings(smartnotes::explainer::ExplainerSettings {
        base_url: "https://api.example.com".into(),
        model: "demo-model".into(),
        key_saved: true,
        key_from_environment: false,
    });
    a.tap(Hit::LiveStep(0, 2));
}

/// A worksheet note for the question panel scenes: ink lines in
/// question 0 with their readings and verdicts already worked out,
/// as the reader would leave them. Opens the panel on the question.
fn panel_note(a: &mut App, texts: &[&str], tint: u8) {
    use smartnotes::model::{Item, Nib, Note, Question};
    use smartnotes::theme::INK;
    let states = smartnotes::check::check(texts).lines;
    let mut n = Note::blank(902, "panel", INK);
    n.tint = tint;
    n.pages[0].text = Some(smartnotes::model::PageText {
        spans: vec![smartnotes::model::SpanText { text: "Solve for x: 2x + 6 = 14".into(), region: smartnotes::draw::rect(130.0, 90.0, 420.0, 30.0) }],
        fingerprint: 7,
    });
    n.questions.push(Question { frame: smartnotes::draw::rect(96.0, 64.0, 700.0, 520.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
    n.set_line_states(0, states);
    a.notes.push(n);
    a.open(a.notes.len() - 1);
    a.tap(Hit::QuestionPanel(0));
}

/// Captures one explainer request so the scene can answer it by hand.
struct DoneSink(std::cell::RefCell<Option<smartnotes::explainer::ExplainerRequest>>);

impl smartnotes::explainer::ExplainerSink for DoneSink {
    fn send(&self, request: smartnotes::explainer::ExplainerRequest) -> bool {
        *self.0.borrow_mut() = Some(request);
        true
    }
}

fn pen(a: &mut App, points: &[[f32; 2]], lift: bool) {
    let mut t = 1.0;
    let mut send = |phase, p: [f32; 2], pressure| {
        t += 0.004;
        a.pointer(&Pointer { id: 1, kind: Kind::Pen, phase, x: p[0], y: p[1], pressure, time: t });
    };
    send(Phase::Down, points[0], 0.3);
    let n = points.len() * 12;
    for i in 0..n {
        let k = i as f32 / n as f32 * (points.len() - 1) as f32;
        let (j, f) = (k as usize, k.fract());
        let (p, q) = (points[j], points[(j + 1).min(points.len() - 1)]);
        let press = 0.2 + 0.7 * (i as f32 / n as f32 * std::f32::consts::PI).sin();
        send(Phase::Move, [p[0] + (q[0] - p[0]) * f, p[1] + (q[1] - p[1]) * f], press);
    }
    if lift {
        send(Phase::Up, points[points.len() - 1], 0.2);
    }
}

fn wave(x: f32, y: f32) -> Vec<[f32; 2]> {
    (0..40).map(|i| [x + i as f32 * 9.0, y + (i as f32 * 0.5).sin() * 26.0]).collect()
}

/// A row of generated strokes, each written with its own baseline error.
fn wobbly_row(a: &mut App) {
    for (k, dy) in [-3.0, -1.0, 2.0, 1.0].into_iter().enumerate() {
        let x = 340.0 + 42.0 * k as f32;
        pen(a, &[[x, 300.0 + dy], [x + 10.0, 326.0 + dy], [x + 18.0, 300.0 + dy]], true);
    }
}

fn lasso(a: &mut App) {
    a.open(5);
    a.frame(0.5);
    a.tool = Tool::Lasso;
    pen(a, &[[560.0, 330.0], [960.0, 330.0], [960.0, 760.0], [560.0, 760.0], [560.0, 340.0]], true);
}

/// A graph by hand: axes, ticks and a curve.
fn graph(a: &mut App, f: &dyn Fn(f32) -> f32) {
    let wobbly = |f: &dyn Fn(f32) -> [f32; 2]| -> Vec<[f32; 2]> {
        (0..=40).map(|i| (i as f32, f(i as f32 / 40.0))).map(|(i, p)| [p[0] + (i * 0.9).sin() * 2.0, p[1] + (i * 0.7).cos() * 2.0]).collect()
    };
    a.tap(Hit::Color(0));
    pen(a, &wobbly(&|t| [290.0 + 420.0 * t, 424.0 - 8.0 * t]), true);
    pen(a, &wobbly(&|t| [504.0 - 8.0 * t, 610.0 - 400.0 * t]), true);
    for k in [-4, -3, -2, -1, 1, 2, 3, 4] {
        let at = 40.0 * k as f32;
        pen(a, &[[500.0 + at, 412.0], [501.0 + at, 428.0]], true);
        pen(a, &[[492.0, 420.0 + at], [508.0, 420.0 + at]], true);
    }
    a.tap(Hit::Color(4));
    pen(a, &wobbly(&|t| [500.0 + 40.0 * (4.8 * t - 2.4), 420.0 - 40.0 * f(4.8 * t - 2.4)]), true);
}

fn say(a: &mut App, s: &str) {
    a.tap(Hit::Tool(Tool::Words));
    pen(a, &[[840.0, 260.0]], true);
    s.chars().for_each(|c| a.key(c));
    run(a, 8.0, 8.1);
}

fn tidied(a: &mut App) {
    a.new_note();
    a.frame(0.5);
    graph(a, &|x| x * x - 2.0);
    run(a, 0.5, 8.0);
}

/// A sketch that goes wrong on the right, and its equation.
fn checked(a: &mut App) {
    a.new_note();
    a.frame(0.5);
    graph(a, &|x| if x < 0.6 { x * x - 2.0 } else { -1.64 + (x - 0.6) * 0.4 });
    run(a, 0.5, 8.0);
    say(a, "y = x^2 - 2");
    let k = a.note().unwrap().items().len() - 1;
    a.tap(Hit::CheckIt(k));
    a.tap(Hit::Tool(Tool::Pen));
}

/// A typed equation, graphed.
fn plotted(a: &mut App, s: &str) {
    a.new_note();
    a.frame(0.5);
    a.tap(Hit::Tool(Tool::Words));
    pen(a, &[[220.0, 220.0]], true);
    s.chars().for_each(|c| a.key(c));
    let k = a.note().unwrap().items().len() - 1;
    a.tap(Hit::GraphIt(k));
    run(a, 1.0, 5.0);
}

const ALL: Can = Can { pictures: true, pdfs: true, audio: true, export: true, share: true, shot: true, print: true, camera: true, dark: true, awake: true, backup: true, owner: true, reader_download: false };


fn division_cells() -> [(smartnotes::scaffold::DivCell, &'static str); 9] {
    use smartnotes::scaffold::DivCell::*;
    [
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

/// A bracket long-division scaffold (CHK-10) with 735 / 7 worked in
/// its cells, for the "division" picture.
fn division_note() -> smartnotes::model::Note {
    use smartnotes::math::DivKind;
    use smartnotes::model::{Item, Nib, Note, Question};
    use smartnotes::scaffold::DivScaffold;
    use smartnotes::theme::INK;
    let frame = smartnotes::draw::rect(20.0, 20.0, 700.0, 896.0);
    let scaffold = DivScaffold { kind: DivKind::Bracket, rel: smartnotes::draw::rect(40.0, 40.0, 560.0, 792.0) };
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
    let cells = division_cells();
    for (cell, text) in cells {
        let all = scaffold.cells(frame);
        let (_, r) = all.iter().find(|(c, _)| *c == cell).expect("named cell");
        for (_, strokes) in smartnotes::hand::write(text, r.x + 10.0, r.bottom() - 8.0, 24.0, 7) {
            for points in strokes.into_iter().filter(|pt| !pt.is_empty()) {
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(0);
                n.items_mut().push(item);
            }
        }
    }
    n
}

/// A note whose lines were confidently read, shown typeset over its ink.
fn formatted_note() -> smartnotes::model::Note {
    use smartnotes::check::LineState;
    use smartnotes::draw::rect;
    use smartnotes::math::{Counterexample, Rational, StepError};
    use smartnotes::model::{Item, Nib, Question};
    use smartnotes::theme::INK;
    let mut n = smartnotes::model::Note::blank(990, "formatted", INK);
    n.questions.push(Question { frame: rect(40.0, 60.0, 900.0, 560.0), alive: true, script: None, completed: false, formatted: true, premise: None, division: None });
    for (text, y) in [("12+3=15", 130.0), ("x=4", 220.0), ("y=2", 310.0), ("z=9", 400.0)] {
        for (_, strokes) in hand::write(text, 90.0, y, 34.0, 7) {
            for points in strokes {
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(0);
                n.items_mut().push(item);
            }
        }
    }
    n.line_texts.insert(0, vec![
        "1/2+x^2=3".into(),
        "sqrt(x+1)=2".into(),
        "lim_(x->0) sin(x)/x=1".into(),
        "int_0^1 x^2 dx=1/3".into(),
    ]);
    n.set_line_states(0, vec![
        LineState::Premise,
        LineState::Wrong { counterexample: Counterexample::x(Rational::from_int(1)) },
        LineState::Unsupported(StepError::NoEquals),
        LineState::Proven,
    ]);
    n
}

/// Twenty Calculus 1 lines typeset over their ink at reading size, to
/// judge the maths faces, spacing, joins and limits against real
/// KaTeX output. The ink is filler; every line is drawn from its text.
fn maths_lines(a: &mut App) {
    use smartnotes::check::LineState;
    use smartnotes::draw::rect;
    use smartnotes::model::{Item, Nib, Question};
    use smartnotes::theme::INK;
    let lines: &[&str] = &[
        "d/dx (x^2) = 2x",
        "lim_{x->0} sin(x)/x = 1",
        "∫_0^1 x^2 dx = 1/3",
        "sqrt(x+1) = 2",
        "∑_{i=1}^n i = n(n+1)/2",
        "e^x · e^{-x} = 1",
        "log(x^2) = 2 log(x)",
        "θ = π/2",
        "x≤3",
        "x≠0",
        "\\frac{1}{2} + \\frac{x}{x+1} = 1",
        "sqrt[3](x) = x^{1/3}",
        "sin^-1(1/2) = pi/6",
        "x^(a+b) = x^a · x^b",
        "(1/2)^{-2} = 4",
        "sqrt(|x-1|)",
        "f(x) = x^3 - 2x + 1",
        "lim_{x->∞} e^{-x} = 0",
        "∑_{k=0}^∞ 1/2^k = 2",
        "60 km/h",
    ];
    let mut n = smartnotes::model::Note::blank(993, "maths typesetting", INK);
    n.questions.push(Question { frame: rect(40.0, 40.0, 1020.0, 1440.0), alive: true, script: None, completed: false, formatted: true, premise: None, division: None });
    for (k, _) in lines.iter().enumerate() {
        for (_, strokes) in hand::write("2x+6=14", 90.0, 100.0 + 68.0 * k as f32, 30.0, 7 + k as u32) {
            for points in strokes {
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(0);
                n.items_mut().push(item);
            }
        }
    }
    n.line_texts.insert(0, lines.iter().map(|s| s.to_string()).collect());
    n.set_line_states(0, vec![LineState::Premise; lines.len()]);
    a.notes.push(n);
    a.open(a.notes.len() - 1);
}

/// A wrong step with its help open, part of it highlighted, on paper `tint`.
fn wrong_ink(a: &mut App, tint: u8) {
    use smartnotes::model::{Item, Nib, Note, Point, Question};
    let mut note = Note::blank(9001, "Wrong step", smartnotes::theme::BLOCKS[0]);
    note.tint = tint;
    note.questions.push(Question { frame: smartnotes::draw::rect(60.0, 100.0, 760.0, 420.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
    let lines = ["2x+6=14", "2x=20", "x=10"];
    for (k, text) in lines.iter().enumerate() {
        for (_, strokes) in hand::write(text, 130.0, 190.0 + 110.0 * k as f32, 46.0, 7 + k as u32) {
            for points in strokes {
                note.add(Item::ink(points, Nib::Ball, smartnotes::theme::INK));
            }
        }
    }
    let swipe = |x: f32| Point { x, y: 280.0, r: 20.0 };
    note.add(Item::ink(vec![swipe(225.0), swipe(330.0)], Nib::Marker, smartnotes::theme::MARKERS[0]));
    let reads: Vec<_> = lines.iter().map(|t| smartnotes::reader::Read::sure(*t).with_min_prob(0.99)).collect();
    let mut reader = smartnotes::reader::Fixture::for_lines(&note, 0, &reads);
    a.notes.push(note);
    a.reader_available();
    a.open(a.notes.len() - 1);
    a.frame(1.0);
    a.read_due(&mut reader);
    a.tap(Hit::LiveStep(0, 1));
}

/// Loose handwriting with no box: generated ink lines on a plain page.
fn loose_note(id: u64, lines: &[(&str, f32, f32, u32)]) -> smartnotes::model::Note {
    use smartnotes::model::{Item, Nib, Note, Point};
    use smartnotes::theme::INK;
    let mut n = Note::blank(id, "loose", INK);
    for &(text, x, y, seed) in lines {
        for (_, strokes) in hand::write(text, x, y, 48.0, seed) {
            for s in strokes {
                let points = s.iter().map(|p| Point { x: p.x, y: p.y, r: p.r }).collect();
                n.items_mut().push(Item::ink(points, Nib::Ball, INK));
            }
        }
    }
    n
}

/// Opens the note with a reader available and reads its loose lines with
/// the given confident transcripts, in reading order.
fn read_loose(a: &mut App, reads: &[smartnotes::reader::Read]) {
    use smartnotes::reader::Fixture;
    a.reader_available();
    a.set_read_pause(0.1);
    a.open(a.notes.len() - 1);
    a.frame(1.0);
    let note = a.note().unwrap().clone();
    let mut fixture = Fixture::new();
    let mut it = reads.iter();
    for spec in smartnotes::auto::find(&note) {
        let refs: Vec<&smartnotes::model::Item> = spec.strokes().iter().map(|&k| &note.items()[k]).collect();
        for g in spec.groups() {
            let input = smartnotes::line_input::build(&refs, &g).expect("a loose line builds");
            if let Some(read) = it.next() {
                fixture.set(input.fingerprint, read.clone());
            }
        }
    }
    a.read_due(&mut fixture);
}

fn strong(text: &str) -> smartnotes::reader::Read {
    smartnotes::reader::Read::sure(text).with_min_prob(0.99)
}

/// A plain page, loose lines checked with no box: the second line is
/// right, the third is wrong, and nothing else is drawn.
fn loose_marks(a: &mut App) {
    a.notes.push(loose_note(991, &[("2x+6=14", 100.0, 200.0, 7), ("2x=8", 100.0, 310.0, 11), ("x=5", 100.0, 420.0, 13)]));
    read_loose(a, &[strong("2x+6=14"), strong("2x=8"), strong("x=5")]);
}

/// A page of typed words and a doodle: nothing is read, nothing marked.
fn loose_words(a: &mut App) {
    use smartnotes::model::{Body, Item, Nib, Note, Point};
    use smartnotes::theme::INK;
    let mut n = Note::blank(992, "words", INK);
    n.items_mut().push(Item::new(
        Body::Words { text: "The water cycle\nEvaporation\nCondensation\nPrecipitation".into(), size: 30.0, color: INK, look: Default::default(), ticks: 0 },
        smartnotes::draw::rect(80.0, 120.0, 520.0, 340.0),
    ));
    let circle: Vec<Point> = (0..=28)
        .map(|i| {
            let t = i as f32 / 28.0 * std::f32::consts::TAU;
            Point { x: 640.0 + t.cos() * 58.0, y: 240.0 + t.sin() * 58.0, r: 2.0 }
        })
        .collect();
    n.items_mut().push(Item::ink(circle, Nib::Ball, INK));
    a.notes.push(n);
    read_loose(a, &[]);
}

/// The wrong line's card, carrying its reading and the way to fix it.
fn fix_reading_row(a: &mut App) {
    wrong_line(a);
}

/// The typed line under a wrong line, changed from the reading toward
/// the truth and not yet handed in.
fn fix_reading_typing(a: &mut App) {
    wrong_line(a);
    a.tap(Hit::LiveFix);
    a.key('\u{8}');
    a.key('4');
}

/// The typed line with the reader's other readings offered above it.
fn fix_reading_alt(a: &mut App) {
    wrong_line(a);
    let i = a.notes.len() - 1;
    a.notes[i].line_alternatives.insert(
        0,
        vec![
            Vec::new(),
            Vec::new(),
            vec!["x = 4".to_string(), "x = 44".to_string(), "x = 54".to_string(), "x = 5.4".to_string()],
            Vec::new(),
        ],
    );
    a.tap(Hit::LiveFix);
}

/// An unread line in a box: grey, with only the way to type it.
fn fix_reading_unread(a: &mut App) {
    use smartnotes::model::{Item, Nib, Note, Question};
    use smartnotes::theme::INK;
    let mut n = Note::blank(904, "unread", INK);
    n.questions.push(Question { frame: smartnotes::draw::rect(96.0, 64.0, 700.0, 520.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
    for (i, text) in ["2x+6=14", "2x=8"].iter().enumerate() {
        for (_, strokes) in smartnotes::hand::write(text, 140.0, 120.0 + i as f32 * 100.0, 34.0, 3) {
            for points in strokes {
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(0);
                n.items_mut().push(item);
            }
        }
    }
    a.notes.push(n);
    a.open(a.notes.len() - 1);
    a.tap(Hit::LiveStep(0, 1));
}

/// A handwritten sum ending in a bare '=' with its grey answer beside it.
fn live_answer(a: &mut App) {
    a.shelf.prefs.live_sums = true;
    a.notes.push(loose_note(993, &[("12x4=", 100.0, 220.0, 7)]));
    read_loose(a, &[smartnotes::reader::Read::sure("12×4=")]);
}

fn seed_progress(a: &mut App) {
    use smartnotes::concepts::Concept;
    use smartnotes::progress::Event;
    let now = smartnotes::store::now();
    let mut key = 0u64;
    let mut events = Vec::new();
    let mut add = |topic: Concept, days_ago: u64, right: bool, first: bool, help: bool| {
        key += 1;
        events.push(Event { time: now - days_ago * 86400, topic, right, first_try: first, help, key, step: key });
    };
    for _ in 0..4 { add(Concept::Derivatives, 2, false, false, false); }
    add(Concept::Derivatives, 40, true, true, false);
    for _ in 0..3 { add(Concept::Limits, 1, true, true, true); }
    for _ in 0..5 { add(Concept::LinearEquations, 3, true, false, false); }
    add(Concept::Units, 0, true, true, false);
    a.progress.events = events;
}

/// Two fingers astride a screen point, spreading vertically out from
/// time `start`, so a scene can end its spread inside its own duration.
fn finger_spread_at(a: &mut App, mid: [f32; 2], start: f64) {
    spread_by(a, mid, 120.0, start);
}

/// [`finger_spread_at`], the fingers ending `by` dp further apart.
fn spread_by(a: &mut App, mid: [f32; 2], by: f32, start: f64) {
    let mut t = start;
    let mut send = |id, phase, x, y| {
        t += 0.03;
        a.pointer(&Pointer { id, kind: Kind::Finger, phase, x, y, pressure: 0.5, time: t });
        a.frame(t);
    };
    send(1, Phase::Down, mid[0], mid[1] - 35.0);
    send(2, Phase::Down, mid[0], mid[1] + 35.0);
    for i in 1..=6 {
        let span = 35.0 + by / 2.0 * i as f32 / 6.0;
        send(1, Phase::Move, mid[0], mid[1] - span);
        send(2, Phase::Move, mid[0], mid[1] + span);
    }
    send(1, Phase::Up, mid[0], mid[1] - 35.0 - by / 2.0);
    send(2, Phase::Up, mid[0], mid[1] + 35.0 + by / 2.0);
}

/// A finger rests on a line and then drags `by` dp down, which brings the
/// answer out from under it.
fn drag_from(a: &mut App, [x, y]: [f32; 2], by: f32, start: f64, lift: bool) {
    let mut t = start;
    let mut send = |phase, y, wait| {
        t += wait;
        a.pointer(&Pointer { id: 1, kind: Kind::Finger, phase, x, y, pressure: 0.5, time: t });
        a.frame(t);
    };
    send(Phase::Down, y, 0.0);
    send(Phase::Move, y, 0.35);
    for i in 1..=10 {
        send(Phase::Move, y + by * i as f32 / 10.0, 0.02);
    }
    if lift {
        send(Phase::Up, y + by, 0.1);
    }
}

/// Written lines with their steps unfolded under line `l` by fingers that
/// spread `by` dp.
fn steps_under(a: &mut App, lines: &[&str], l: usize, by: f32) {
    let ink: Vec<String> = lines.iter().map(|l| l.replace('-', "−").replace("^2", "²")).collect();
    wrong_term(a, &ink.iter().map(String::as_str).collect::<Vec<_>>(), lines);
    run(a, 1.0, 1.8);
    let line = a.note().unwrap().lines(0)[l];
    spread_by(a, scr(a, line.left + 60.0, line.bottom), by, 1.9);
}

/// The same lines with the answer dragged out from under line `l`.
fn dragged_out(a: &mut App, lines: &[&str], l: usize, by: f32, lift: bool) {
    let ink: Vec<String> = lines.iter().map(|l| l.replace('-', "−").replace("^2", "²")).collect();
    wrong_term(a, &ink.iter().map(String::as_str).collect::<Vec<_>>(), lines);
    run(a, 1.0, 1.8);
    let line = a.note().unwrap().lines(0)[l];
    drag_from(a, scr(a, (line.left + line.right) / 2.0, (line.top + line.bottom) / 2.0), by, 1.9, lift);
}

/// Screen point for a world point under the app's current camera.
fn scr(a: &App, x: f32, y: f32) -> [f32; 2] {
    let c = a.scene.camera;
    [x * c.zoom + c.x, y * c.zoom + c.y]
}

/// Two proven handwritten lines with work skipped between them, the
/// spread that opens the gap already made.
fn between_steps(a: &mut App) {
    use smartnotes::model::{Body, Item, Nib, Note, Point, Question};
    use smartnotes::reader::{Fixture, Read};
    use smartnotes::theme::INK;
    let mut n = Note::blank(902, "between", INK);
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
    a.notes.push(n);
    a.open(a.notes.len() - 1);
    a.set_read_pause(0.1);
    let mut t = 0.0;
    for _ in 0..30 {
        a.frame(t);
        t += 1.0 / 60.0;
    }
    let c = a.scene.camera;
    for page_y in [280.0, 380.0] {
        let pts = [
            (c.x + c.zoom * 40.0, c.y + c.zoom * page_y),
            (c.x + c.zoom * 140.0, c.y + c.zoom * (page_y - 4.0)),
            (c.x + c.zoom * 240.0, c.y + c.zoom * (page_y + 3.0)),
        ];
        let mut send = |phase, p: (f32, f32), pressure: f32, t: &mut f64| {
            *t += 0.008;
            a.pointer(&Pointer { id: 1, kind: Kind::Pen, phase, x: p.0, y: p.1, pressure, time: *t });
        };
        send(Phase::Down, pts[0], 0.5, &mut t);
        for i in 1..=12 {
            let k = i as f32 / 12.0;
            let (p, q) = if k < 0.5 { (pts[0], pts[1]) } else { (pts[1], pts[2]) };
            let f = if k < 0.5 { k * 2.0 } else { (k - 0.5) * 2.0 };
            send(Phase::Move, (p.0 + (q.0 - p.0) * f, p.1 + (q.1 - p.1) * f), 0.5, &mut t);
        }
        send(Phase::Up, pts[2], 0.5, &mut t);
        for _ in 0..18 {
            t += 1.0 / 60.0;
            a.frame(t);
        }
    }
    let note = a.note().unwrap().clone();
    let strong = |text: &str| Read::sure(text).with_min_prob(0.99);
    let mut reader = Fixture::for_lines(
        &note,
        0,
        &[strong("3(x-2)+4=13"), strong("x=5"), strong("x=5"), strong("x=5")],
    );
    a.read_due(&mut reader);
    let line = a.note().unwrap().lines(0)[1];
    finger_spread_at(a, scr(a, line.left + 60.0, line.top), 2.2);
    run(a, 2.7, 3.4);
}

/// A climbing handwritten line, read and proven. With the tidy `on` the
/// idle pause it waits for has passed, so the line is level.
fn tidy_auto(a: &mut App, on: bool) {
    use smartnotes::model::{Item, Nib, Note, Question};
    use smartnotes::reader::{Fixture, Read};
    use smartnotes::theme::INK;
    let mut n = Note::blank(903, "tidy", smartnotes::theme::BLOCKS[0]);
    n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 700.0, 500.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
    // Three lines by the demo hand; the middle one climbs as it goes.
    for (k, text) in ["2x+6=14", "2x=4+4"].into_iter().enumerate() {
        for (_, strokes) in hand::write(text, 60.0, 130.0 + 110.0 * k as f32, 46.0, 11 + k as u32) {
            for mut points in strokes {
                points.iter_mut().for_each(|p| p.y -= k as f32 * (p.x - 60.0) * 0.09);
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(0);
                n.items_mut().push(item);
            }
        }
    }
    a.notes.push(n);
    a.open(a.notes.len() - 1);
    a.set_read_pause(0.1);
    if on {
        a.tap(Hit::Set(Set::TidyLines));
    }
    let mut t = 0.0;
    for _ in 0..30 {
        a.frame(t);
        t += 1.0 / 60.0;
    }
    let c = a.scene.camera;
    let pts = [
        (c.x + c.zoom * 40.0, c.y + c.zoom * 340.0),
        (c.x + c.zoom * 140.0, c.y + c.zoom * 336.0),
        (c.x + c.zoom * 240.0, c.y + c.zoom * 343.0),
    ];
    let mut send = |phase, p: (f32, f32), pressure: f32, t: &mut f64| {
        *t += 0.008;
        a.pointer(&Pointer { id: 1, kind: Kind::Pen, phase, x: p.0, y: p.1, pressure, time: *t });
    };
    send(Phase::Down, pts[0], 0.5, &mut t);
    for i in 1..=12 {
        let k = i as f32 / 12.0;
        let (p, q) = if k < 0.5 { (pts[0], pts[1]) } else { (pts[1], pts[2]) };
        let f = if k < 0.5 { k * 2.0 } else { (k - 0.5) * 2.0 };
        send(Phase::Move, (p.0 + (q.0 - p.0) * f, p.1 + (q.1 - p.1) * f), 0.5, &mut t);
    }
    send(Phase::Up, pts[2], 0.5, &mut t);
    for _ in 0..18 {
        t += 1.0 / 60.0;
        a.frame(t);
    }
    let note = a.note().unwrap().clone();
    let strong = |text: &str| Read::sure(text).with_min_prob(0.99);
    let mut reader = Fixture::for_lines(&note, 0, &[strong("2x+6=14"), strong("2x=4+4"), strong("x=4")]);
    a.read_due(&mut reader);
    if on {
        run(a, 2.0, 7.0);
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let out = args.next().unwrap_or_else(|| "target/snapshots".into());
    let only: Vec<String> = args.collect();
    std::fs::create_dir_all(&out).unwrap();
    // SIZE=400x800 for other screens.
    let size = std::env::var("SIZE").ok().and_then(|s| s.split_once('x').and_then(|(w, h)| Some((w.parse().ok()?, h.parse().ok()?))));
    let ((w, h), d) = (size.unwrap_or((1280.0f32, 800.0f32)), 2.0);
    if only.iter().any(|o| o == "film") {
        return film(Path::new(&out));
    }
    type Scene = (&'static str, f64, fn(&mut App));
    let scenes: &[Scene] = &[
        ("library", 2.0, |_| {}),
        ("list", 2.0, |a| a.tap(Hit::Look(View::List))),
        ("blocks", 2.0, |a| a.tap(Hit::Look(View::Blocks))),
        ("picking", 2.0, |a| {
            a.tap(Hit::Select(1));
            a.tap(Hit::Card(3));
        }),
        ("notemenu", 2.0, |a| {
            a.pointer(&Pointer { id: 1, kind: Kind::Pen, phase: Phase::Down, x: 600.0, y: 330.0, pressure: 0.5, time: 0.1 });
        }),
        ("search", 2.0, |a| {
            a.tap(Hit::Search);
            "quiz".chars().for_each(|c| a.key(c));
        }),
        ("trash", 2.0, |a| {
            a.tap(Hit::Trash(2));
            a.tap(Hit::Section(Section::Trash));
        }),
        ("folder", 2.0, |a| {
            a.tap(Hit::NewFolder);
            "Biology".chars().for_each(|c| a.key(c));
        }),
        ("maths", 2.0, maths_lines),
        ("equations", 2.0, |a| a.open(0)),
        ("wrong-ink", 2.0, |a| wrong_ink(a, 0)),
        ("wrong-ink-night", 2.0, |a| wrong_ink(a, 4)),
        ("worksheet-night", 2.0, |a| {
            a.open(6);
            a.tap(Hit::Tint(4));
        }),
        ("long-division", 2.0, |a| {
            let note = division_note();
            let mut reader = smartnotes::reader::Fixture::new();
            let (inputs, _) = smartnotes::reader::scaffold_batch(&note, 0).expect("scaffold inputs");
            let scaffold = note.questions[0].division.expect("scaffold");
            for (cell, text) in division_cells() {
                let idx = scaffold
                    .cells(note.questions[0].frame)
                    .iter()
                    .position(|(c, _)| *c == cell)
                    .expect("named cell");
                if let Some(input) = &inputs[idx] {
                    reader.set(
                        input.fingerprint,
                        smartnotes::reader::Read::sure(text).with_min_prob(0.99),
                    );
                }
            }
            a.notes.push(note);
            let idx = a.notes.len() - 1;
            a.reader_available();
            a.open(idx);
            a.frame(1.0);
            a.read_due(&mut reader);
        }),
        ("derivatives", 2.0, |a| a.open(1)),
        ("circle", 2.0, |a| a.open(2)),
        ("night", 2.0, |a| a.open(3)),
        ("week", 2.0, |a| a.open(4)),
        ("cell", 2.0, |a| a.open(5)),
        ("pens", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Menu(Menu::Pen));
        }),
        ("markers", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Tool(Tool::Marker));
            a.tap(Hit::Menu(Menu::Marker));
        }),
        ("eraser", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Tool(Tool::Eraser));
            a.tap(Hit::Menu(Menu::Eraser));
        }),
        ("shapes", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Tool(Tool::Shape));
            a.tap(Hit::Menu(Menu::Shape));
        }),
        ("words", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Tool(Tool::Words));
            a.tap(Hit::Menu(Menu::Words));
        }),
        ("with-marker", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Tool(Tool::Marker));
        }),
        ("with-eraser", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Tool(Tool::Eraser));
        }),
        ("with-lasso", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Tool(Tool::Lasso));
        }),
        ("with-shapes", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Tool(Tool::Shape));
        }),
        ("with-words", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Tool(Tool::Words));
        }),
        ("with-question", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Tool(Tool::Question));
        }),
        ("on-sheet", 2.0, |a| {
            a.open(6);
            a.tap(Hit::Tool(Tool::Question));
        }),
        ("with-dark", 2.0, |a| {
            a.can = ALL;
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
            a.open(1);
        }),
        ("with-fountain", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Nib(smartnotes::model::Nib::Fountain));
            a.tap(Hit::Color(4));
        }),
        ("with-brush", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Nib(smartnotes::model::Nib::Brush));
            a.tap(Hit::Color(6));
        }),
        ("with-pencil", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Nib(smartnotes::model::Nib::Pencil));
            a.tap(Hit::Color(10));
        }),
        ("sliding", 2.0, |a| {
            a.open(1);
            a.frame(0.5);
            let [x, y] = a.place(Hit::Weight).unwrap();
            a.pointer(&Pointer { id: 1, kind: Kind::Pen, phase: Phase::Down, x: x + 20.0, y, pressure: 0.5, time: 0.6 });
        }),
        ("tucked", 6.0, |a| {
            a.open(1);
            a.frame(0.5);
            pen(a, &wave(460.0, 700.0), true);
        }),
        ("insert", 2.0, |a| {
            a.can = ALL;
            a.open(1);
            a.tap(Hit::Menu(Menu::Insert));
        }),
        ("more", 2.0, |a| {
            a.can = ALL;
            a.open(1);
            a.tap(Hit::Menu(Menu::More));
        }),
        ("style", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Menu(Menu::Style));
        }),
        ("pages", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Panel);
        }),
        ("lasso", 2.5, lasso),
        ("graph-rough", 3.5, |a| {
            a.new_note();
            a.frame(0.5);
            graph(a, &|x| x * x - 2.0);
        }),
        ("graph-tidy", 5.5, |a| {
            a.new_note();
            a.frame(0.5);
            graph(a, &|x| x * x - 2.0);
        }),
        ("graph-typed", 8.5, |a| {
            tidied(a);
            say(a, "y = x^2 - 2");
        }),
        ("graph-checked", 14.0, checked),
        ("graph-lifted", 10.6, |a| {
            tidied(a);
            say(a, "y = x^2 - 2");
            a.tap(Hit::Tool(Tool::Pen));
            run(a, 8.1, 9.0);
            let p = |phase, x, y, time| Pointer { id: 1, kind: Kind::Finger, phase, x, y, pressure: 0.5, time };
            a.pointer(&p(Phase::Down, 860.0, 260.0, 9.0));
            run(a, 9.0, 10.5);
            a.pointer(&p(Phase::Move, 600.0, 420.0, 10.5));
        }),
        ("graph-plot", 6.0, |a| {
            plotted(a, "y = x^3 - 3x");
            let [x, y] = a.place(Hit::PlotIn).unwrap();
            a.pointer(&Pointer { id: 1, kind: Kind::Pen, phase: Phase::Down, x, y: y - 260.0, pressure: 0.5, time: 5.0 });
            a.pointer(&Pointer { id: 1, kind: Kind::Pen, phase: Phase::Up, x, y: y - 260.0, pressure: 0.5, time: 5.0 });
        }),
        ("graph-wave", 8.0, |a| {
            plotted(a, "y = 2sin(x)");
        }),
        ("graph-peek", 14.0, |a| {
            checked(a);
            run(a, 8.0, 10.0);
            let k = a.note().unwrap().items().len() - 1;
            let [x, y] = a.place(Hit::Peek(k)).unwrap();
            a.pointer(&Pointer { id: 1, kind: Kind::Finger, phase: Phase::Down, x, y, pressure: 0.5, time: 13.0 });
        }),
        ("graph-odd", 8.0, |a| plotted(a, "y = 1/(x - 1)")),
        ("graph-steep", 8.0, |a| plotted(a, "y = x^2 - 40")),
        ("graph-dark", 14.0, |a| {
            a.can = ALL;
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
            checked(a);
        }),
        ("graph-night", 8.0, |a| {
            a.can = ALL;
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
            plotted(a, "y = 2sin(x)");
        }),
        ("recolor", 2.5, |a| {
            lasso(a);
            a.menu_at = [760.0, 300.0];
            a.tap(Hit::Menu(Menu::Recolor));
        }),
        ("tidy-before", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            wobbly_row(a);
        }),
        ("tidy-after", 3.0, |a| {
            a.new_note();
            a.frame(0.5);
            wobbly_row(a);
            a.tool = Tool::Lasso;
            pen(a, &[[310.0, 270.0], [500.0, 270.0], [500.0, 360.0], [310.0, 360.0], [310.0, 280.0]], true);
            a.tap(Hit::Tidy);
        }),
        ("typed-hint", 3.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[300.0, 300.0]], true);
            "2x+6=14\n2x=8\nx=5".chars().for_each(|c| a.key(c));
            a.tap(Hit::Tool(Tool::Pen));
            a.tap(Hit::Word(0, 2));
        }),
        ("typing", 2.5, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[300.0, 300.0]], true);
            "Photosynthesis\nLight, water and air in. Sugar and oxygen out.".chars().for_each(|c| a.key(c));
        }),
        ("typedcheck", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "2x+6=14\n2x=8\nx=5\nx^2=2".chars().for_each(|c| a.key(c));
        }),
        ("typed-almost", 3.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "d/dx (x^2) = 2x^2/x\nint_1^2 1/x dx = 0.693\nint_1^2 1/x dx ≈ 0.693\nx^3-3x is increasing on (1, inf)\n(x^2-1)/(x-1)\nx+1".chars().for_each(|c| a.key(c));
            a.tap(Hit::Tool(Tool::Pen));
            a.tap(Hit::Word(0, 0));
        }),
        ("typednumbers", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "1/2 + 1/4 = 3/4\n3/4 = 0.75\n3/4 = 0.7\n0.75 = 75%".chars().for_each(|c| a.key(c));
        }),
        ("inverses", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "given f(x) = x^2, x >= 0\n\
             f(3) = 9\n\
             f^-1(9) = 3\n\
             f^-1(9) = -3\n\
             f(3) = 8"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("radicals", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "x^2 = 2\n\
             x = sqrt(2) or x = -sqrt(2)\n\
             x = 1.414"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("radicalbounds", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "x^2 <= 2\n\
             -sqrt(2) <= x <= sqrt(2)\n\
             -sqrt(2) < x < sqrt(2)"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("methods", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "by parts int x*e^x dx = x*e^x - int e^x dx\n\
             by parts int x*e^x dx = x^2*e^x - int e^x dx\n\
             partial fractions 1/(x^2-1) = 1/(2x-2) - 1/(2x+2)"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("vectors", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "[1, 2] + [3, 4] = [4, 6]\n\
             [1, 2] . [3, 4] = 11\n\
             [1, 2, 3] x [4, 5, 6] = [-3, 6, -3]\n\
             [1, 2, 3] x [4, 5, 6] = [3, 6, -3]\n\
             |[1, 2]| = 2"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("twovargiven", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "given f(x, y) = x^2 + y\n\
             f(2, 3) = 7\n\
             f(2, 3) = 8\n\
             (x+y)^2\n\
             x^2 + 2xy + y^2"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("twovar", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "partial dx of x^2*y = 2x*y\n\
             gradient of x^2*y at (2, 3) = (12, 4)\n\
             gradient of x^2*y at (2, 3) = (12, 3)\n\
             directional derivative of x^2*y at (2, 3) along (1, 0) = 12\n\
             double integral of x*y over x from 0 to 2 and y from 0 to 3 = 9"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("division", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "quotient of x^3 - 1 by x - 1 is x^2 + x + 1 remainder 0 for x != 1\n\
             quotient of x^2 + 1 by x + 1 is x - 1 remainder 2 for x != -1\n\
             quotient of x^3 - 1 by x - 1 is x^2 + 3x + 3 remainder 0 for x != 1"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("identities", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "(x+1)(x-1)\nx^2-1\n(x+1)^2".chars().for_each(|c| a.key(c));
        }),
        ("trigdomain", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "tan(x)cos(x) = sin(x)\n\
             tan(x+y) = (tan(x)+tan(y))/(1-tan(x)tan(y))\n\
             tan(x)cos(x) = cos(x)"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("limits", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "lim_{x->1} (x^2-1)/(x-1) = 2\n\
             lim_{x->2} 1/(x-2) = DNE\n\
             lim_{x->0} sin(x)/x = 1\n\
             lim_{x->1} (x^2-1)/(x-1) = 3\n\
             lim_{x->0} sin(2x)/x = 2"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("derivsteps", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "(x+1)(x-1)\n\
             x^2-1\n\
             d/dx (x^2+1) = 2x\n\
             lim_{x->1} (x^2-1)/(x-1) = 2\n\
             d/dx (x^2) = 3x\n\
             d/dx (1/x) = -1/x^2\n\
             d/dx (sin(x)) = cos(x)"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("trigderiv", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "d/dx (sin(x)) = cos(x)\n\
             d/dx (sin(2x)) = cos(2x)\n\
             d/dx (tan(x)) = sec(x)^2\n\
             d/dx (sin(x)) = -cos(x)\n\
             d/dx (sin(x)) = cos(x) + 0/sin(x)"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("expderiv", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "d/dx (2^x) = 2^x ln(2)\n\
             d/dx (e^(2x)) = 2e^(2x)\n\
             d/dx (ln(x)) = 1/x\n\
             d/dx (ln(x)) = 2/x\n\
             d/dx (log_10(x)) = 1/(x ln(10))"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("givens", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "given f(x) = x^2 + 1\n\
             given g(x) = x + 1\n\
             f(2) = 5\n\
             f(g(x)) = x^2 + 2x + 2\n\
             f(2) = 6\n\
             f(x) = x\n\
             f(h(2)) = 5"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("rational", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "1/(x-1) < 0\n\
             x < 1\n\
             Rational and absolute:\n\
             (x^2-1)/(x-1) > 0\n\
             -1 < x < 1 or x > 1\n\
             Absolute:\n\
             |x-1| = 2\n\
             x = 3\n\
             Quadratic absolute:\n\
             |x^2-1| = 3\n\
             x = 2\n\
             Interval absolute:\n\
             |x| = x\n\
             x >= 0\n\
             Negative branch:\n\
             |x| = -x\n\
             x < 0"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("units", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "100 cm = 1 m\n\
             1 m^2 = 10000 cm^2\n\
             1 L = 1000 cm^3\n\
             1 m = 1 s\n\
             1 m = 1 furlong"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("trig", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "sin(pi/6) = 1/2\n\
             sin(pi/6) = sqrt(3)/2\n\
             sin(x)^2 + cos(x)^2 = 1\n\
             sin(x)/cos(x) = 1\n\
             sin(pi/4) = 0.707\n\
             sin(x) = 1/2 for 0 <= x <= 2pi\n\
             x = pi/6\n\
             x = pi/6 or x = 5pi/6"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("trigsum", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "sin(x+y) = sin(x)cos(y) + cos(x)sin(y)\n\
             sin(x-y) = sin(x)cos(y) + cos(x)sin(y)\n\
             cos(x+y) = cos(x)cos(y) - sin(x)sin(y)\n\
             tan(x+y) = (sin(x)cos(y)+cos(x)sin(y))/(cos(x)cos(y)-sin(x)sin(y))\n\
             (sin(x+y)cos(y))/cos(y) = sin(x+y)\n\
             sin(x+2y) = sin(x)cos(2y) + cos(x)sin(2y)"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("applications", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "tangent of x^2 at x = 3 is y = 6x - 8\n\
             x^2 - 4x + 3 increases on x >= 2\n\
             x^3 has a minimum at x = 0\n\
             x^2 - 4x + 3 on [0, 2] has maximum 3 at x = 0"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("integrals", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "int x^2 dx = x^3/3 + C\n\
             int sin(x) dx = cos(x)\n\
             int_0^1 x^2 dx = 1/3\n\
             int_-1^1 1/x^2 dx = -2\n\
             area under x^2 from 0 to 1 = 1/3"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("improper", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "int_1^inf 1/x^2 dx = 1\n\
             int_1^inf 1/x dx = 5\n\
             int_0^1 1/x dx diverges\n\
             int_-1^1 1/x dx = 0\n\
             int_0^1 1/sqrt(x) dx = 2"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("series", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "sum_{n=1}^inf 1/2^n = 1\n\
             sum_{n=1}^inf 1/n converges\n\
             sum_{n=1}^inf (-1)^(n+1)/n converges conditionally\n\
             sum_{n=1}^inf 1/n^2 = 1\n\
             sum_{n=1}^5 n = 15\n\
             sequence 1/n converges to 0"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("taylor", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[240.0, 240.0]], true);
            "taylor x^2 at 1 degree 2 = 1 + 2(x-1) + (x-1)^2\n\
             maclaurin e^x degree 3 = 1 + x + x^2/2 + x^3/3\n\
             maclaurin ln(1+x) degree 3 = x - x^2/2 + x^3/3\n\
             power series for e^x has radius infinity\n\
             power series for ln(1+x) has radius 1\n\
             power series for ln(1+x) converges at x = 1"
                .chars()
                .for_each(|c| a.key(c));
        }),
        ("rename", 2.0, |a| {
            a.open(1);
            a.tap(Hit::Rename(1));
        }),
        ("writing", 1.5, |a| {
            a.open(1);
            a.frame(0.5);
            pen(a, &wave(160.0, 600.0), false);
        }),
        ("nibs", 3.0, |a| {
            a.new_note();
            a.frame(0.5);
            use smartnotes::model::Nib;
            for (i, n) in [Nib::Ball, Nib::Fountain, Nib::Brush, Nib::Pencil].into_iter().enumerate() {
                a.tap(Hit::Nib(n));
                for s in 0..5 {
                    a.tap(Hit::Size(s));
                    a.tap(Hit::Color((i * 5 + s as usize) as u8 % 17));
                    let w: Vec<_> = wave(0.0, 0.0).iter().map(|p| [140.0 + s as f32 * 200.0 + p[0] * 0.45, 140.0 + i as f32 * 110.0 + p[1]]).collect();
                    pen(a, &w, true);
                }
            }
            a.tap(Hit::Tool(Tool::Marker));
            for m in 0..6 {
                a.tap(Hit::Marker(m));
                pen(a, &[[140.0 + m as f32 * 180.0, 600.0], [290.0 + m as f32 * 180.0, 600.0]], true);
            }
            a.tap(Hit::Tool(Tool::Shape));
            use smartnotes::shapes::Shape;
            for (i, s) in [Shape::Line, Shape::Arrow, Shape::Box, Shape::Ellipse, Shape::Triangle].into_iter().enumerate() {
                a.tap(Hit::Shape(s));
                pen(a, &[[150.0 + i as f32 * 200.0, 660.0], [290.0 + i as f32 * 200.0, 750.0]], true);
            }
        }),
        ("reading", 2.0, |a| {
            a.open(2);
            a.tap(Hit::ReadMode);
        }),
        ("hint", 3.0, |a| {
            a.open(0);
            a.tap(Hit::Line(1, 1));
        }),
        ("solved", 13.0, |a| {
            a.open(0);
            a.replay();
        }),
        ("one", 3.0, |a| {
            a.open(0);
            a.look_at(Some(1));
        }),
        ("ai", 2.0, |a| {
            a.can = ALL;
            a.tap(Hit::Settings(Topic::Ai));
        }),
        ("progress", 2.0, |a| {
            seed_progress(a);
            a.tap(smartnotes::app::Hit::Progress);
        }),
        ("progress-empty", 2.0, |a| a.tap(smartnotes::app::Hit::Progress)),
        ("progress-dark", 2.0, |a| {
            a.can = ALL;
            a.tap(Hit::Settings(Topic::Look));
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
            seed_progress(a);
            a.tap(smartnotes::app::Hit::Progress);
        }),
        ("look", 2.0, |a| {
            a.can = ALL;
            a.tap(Hit::Settings(Topic::Look));
        }),
        ("dark", 2.0, |a| {
            a.can = ALL;
            a.tap(Hit::Settings(Topic::Look));
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
        }),
        ("pen", 2.0, |a| {
            a.can = ALL;
            a.tap(Hit::Settings(Topic::Writing));
        }),
        ("paper", 2.0, |a| a.tap(Hit::Settings(Topic::Notes))),
        ("lock", 2.0, |a| a.tap(Hit::Settings(Topic::Lock))),
        ("pin", 2.0, |a| {
            a.tap(Hit::Settings(Topic::Lock));
            a.tap(Hit::ChangePin);
            a.key('4');
            a.key('2');
        }),
        ("backup", 2.0, |a| {
            a.can = ALL;
            a.tap(Hit::Settings(Topic::Backup));
        }),
        ("about", 2.0, |a| a.tap(Hit::Settings(Topic::About))),
        ("helper", 2.0, |a| {
            a.open(0);
            a.tap(Hit::Menu(Menu::Ai));
        }),
        ("worksheet", 2.0, |a| a.open(6)),
        ("worksheet-progress", 3.0, |a| {
            // Every file action on, so the bar shows its full set.
            a.can = ALL;
            a.open(6);
            a.tap(Hit::Question(0));
            a.tap(Hit::QuestionDone(0));
        }),
        ("question-panel-hint", 2.0, |a| panel_note(a, &["2x + 6 = 14", "2x = 8", "x = 5"], 0)),
        ("question-panel-answer", 2.0, |a| {
            panel_note(a, &["2x + 6 = 14", "2x = 8", "x = 5"], 0);
            a.tap(Hit::QuestionPanelShow);
        }),
        ("question-panel-right", 2.0, |a| panel_note(a, &["2x + 6 = 14", "2x = 8", "x = 4"], 0)),
        ("question-panel-unsure", 2.0, |a| panel_note(a, &["2x + 6 = 14", "2x = 8", "the cat sat"], 0)),
        ("question-panel-dark", 2.0, |a| panel_note(a, &["2x + 6 = 14", "2x = 8", "x = 4"], 4)),
        ("question-front", 3.0, |a| {
            a.open(6);
            a.tap(Hit::Question(1));
        }),
        ("question-menu", 3.0, |a| {
            a.open(6);
            a.tap(Hit::Question(1));
            a.menu_at = [920.0, 30.0];
            a.tap(Hit::Question(1));
        }),
        ("full", 3.0, |a| {
            a.open(6);
            a.tap(Hit::Full);
        }),
        ("full-question", 3.0, |a| {
            a.open(6);
            a.tap(Hit::Question(1));
            a.tap(Hit::Full);
        }),
        ("full-marker", 3.0, |a| {
            a.open(6);
            a.tap(Hit::Tool(Tool::Marker));
            a.tap(Hit::Full);
        }),
        ("full-tools", 3.0, |a| {
            a.open(6);
            a.tap(Hit::Full);
            a.tap(Hit::Tools);
        }),
        ("library-progress", 3.0, |a| {
            a.open(6);
            a.tap(Hit::QuestionDone(0));
            a.go_home();
        }),
        ("sheet2", 2.0, |a| {
            a.open(6);
            a.tap(Hit::GoPage(1));
        }),
        ("sheet-helper", 2.0, |a| {
            a.open(6);
            a.tap(Hit::Menu(Menu::Ai));
        }),
        ("new", 2.0, |a| {
            a.can = ALL;
            a.tap(Hit::New);
        }),
        ("formatted", 2.0, |a| {
            a.notes.push(formatted_note());
            a.open(a.notes.len() - 1);
        }),
        ("explainer-settings", 2.0, |a| {
            a.apply_explainer_settings(smartnotes::explainer::ExplainerSettings {
                base_url: "https://api.example.com".into(),
                model: "demo-model".into(),
                key_saved: true,
                key_from_environment: false,
            });
            a.tap(Hit::Settings(Topic::Ai));
            a.frame(0.5);
            a.scroll(0.0, -4000.0);
        }),
        ("wrong-hint", 2.0, wrong_line),
        ("wrong-hint-dark", 2.0, |a| {
            a.can = ALL;
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
            wrong_line(a);
        }),
        ("wrong-evidence", 3.0, |a| {
            wrong_line(a);
            run(a, 0.0, 1.8);
            let line = a.note().unwrap().lines(0)[2];
            drag_from(a, scr(a, (line.left + line.right) / 2.0, (line.top + line.bottom) / 2.0), 120.0, 1.9, true);
        }),
        ("wrong-answer", 3.0, |a| {
            wrong_line(a);
            run(a, 0.0, 1.8);
            let line = a.note().unwrap().lines(0)[2];
            drag_from(a, scr(a, (line.left + line.right) / 2.0, (line.top + line.bottom) / 2.0), 120.0, 1.9, true);
        }),
        ("wrong-answer-dark", 3.0, |a| {
            a.can = ALL;
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
            wrong_line(a);
            a.notes.last_mut().unwrap().tint = 4;
            run(a, 0.0, 1.8);
            let line = a.note().unwrap().lines(0)[2];
            drag_from(a, scr(a, (line.left + line.right) / 2.0, (line.top + line.bottom) / 2.0), 120.0, 1.9, true);
        }),
        ("answer-fraction", 3.0, |a| {
            fraction_line(a);
            run(a, 0.0, 1.8);
            let line = a.note().unwrap().lines(0)[2];
            drag_from(a, scr(a, (line.left + line.right) / 2.0, (line.top + line.bottom) / 2.0), 120.0, 1.9, true);
        }),
        ("answer-long", 3.0, |a| {
            long_line(a);
            run(a, 0.0, 1.8);
            let line = a.note().unwrap().lines(0)[2];
            drag_from(a, scr(a, (line.left + line.right) / 2.0, (line.top + line.bottom) / 2.0), 120.0, 1.9, true);
        }),
        ("typed-answer", 3.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[300.0, 300.0]], true);
            "2x+6=14\n2x=8\nx=5".chars().for_each(|c| a.key(c));
            a.tap(Hit::Tool(Tool::Pen));
            a.tap(Hit::Word(0, 2));
            run(a, 0.0, 1.0);
            let at = a.place(Hit::Word(0, 2)).unwrap();
            drag_from(a, at, 120.0, 1.9, true);
        }),
        ("wrong-number", 2.0, |a| wrong_term(a, &["2x+6=14", "2x=8", "x=5"], &["2x+6=14", "2x=8", "x=5"])),
        ("wrong-number-dark", 2.0, |a| {
            wrong_term(a, &["2x+6=14", "2x=8", "x=5"], &["2x+6=14", "2x=8", "x=5"]);
            a.tap(Hit::Tint(4));
        }),
        ("wrong-number-tint", 2.0, |a| {
            wrong_term(a, &["2x+6=14", "2x=8", "x=5"], &["2x+6=14", "2x=8", "x=5"]);
            a.tap(Hit::Tint(3));
        }),
        ("wrong-sign", 2.0, |a| wrong_term(a, &["x+5=9", "x−5=9"], &["x+5=9", "x−5=9"])),
        ("wrong-sign-dark", 2.0, |a| {
            wrong_term(a, &["x+5=9", "x−5=9"], &["x+5=9", "x−5=9"]);
            a.tap(Hit::Tint(4));
        }),
        ("wrong-sign-tint", 2.0, |a| {
            wrong_term(a, &["x+5=9", "x−5=9"], &["x+5=9", "x−5=9"]);
            a.tap(Hit::Tint(3));
        }),
        ("wrong-exponent", 2.0, |a| wrong_exponent_scene(a)),
        ("wrong-exponent-dark", 2.0, |a| {
            wrong_exponent_scene(a);
            a.tap(Hit::Tint(4));
        }),
        ("wrong-exponent-tint", 2.0, |a| {
            wrong_exponent_scene(a);
            a.tap(Hit::Tint(3));
        }),
        ("wrong-chain", 4.0, |a| {
            wrong_chain_scene(a);
            run(a, 0.0, 1.8);
            let line = a.note().unwrap().lines(0)[0];
            drag_from(a, scr(a, (line.left + line.right) / 2.0, (line.top + line.bottom) / 2.0), 120.0, 1.9, true);
        }),
        ("wrong-chain-dark", 4.0, |a| {
            a.can = ALL;
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
            wrong_chain_scene(a);
            a.notes.last_mut().unwrap().tint = 4;
            run(a, 0.0, 1.8);
            let line = a.note().unwrap().lines(0)[0];
            drag_from(a, scr(a, (line.left + line.right) / 2.0, (line.top + line.bottom) / 2.0), 120.0, 1.9, true);
        }),
        ("wrong-integral", 4.0, |a| {
            wrong_integral_scene(a);
            run(a, 0.0, 1.8);
            let line = a.note().unwrap().lines(0)[0];
            drag_from(a, scr(a, (line.left + line.right) / 2.0, (line.top + line.bottom) / 2.0), 120.0, 1.9, true);
        }),
        ("wrong-integral-dark", 4.0, |a| {
            a.can = ALL;
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
            wrong_integral_scene(a);
            a.notes.last_mut().unwrap().tint = 4;
            run(a, 0.0, 1.8);
            let line = a.note().unwrap().lines(0)[0];
            drag_from(a, scr(a, (line.left + line.right) / 2.0, (line.top + line.bottom) / 2.0), 120.0, 1.9, true);
        }),
        ("wrong-numerator", 2.0, |a| wrong_fraction_scene(a)),
        ("wrong-numerator-dark", 2.0, |a| {
            wrong_fraction_scene(a);
            a.tap(Hit::Tint(4));
        }),
        ("wrong-numerator-tint", 2.0, |a| {
            wrong_fraction_scene(a);
            a.tap(Hit::Tint(3));
        }),
        ("wrong-fraction", 2.0, |a| fraction_rhs_scene(a)),
        ("wrong-fraction-dark", 2.0, |a| {
            fraction_rhs_scene(a);
            a.tap(Hit::Tint(4));
        }),
        ("wrong-fraction-tint", 2.0, |a| {
            fraction_rhs_scene(a);
            a.tap(Hit::Tint(3));
        }),
        ("between-steps", 4.0, between_steps),
        ("between-steps-dark", 4.0, |a| {
            a.can = ALL;
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
            between_steps(a);
        }),
        ("steps-some", 4.0, |a| steps_under(a, &["3(x-2)+4=13"], 0, 60.0)),
        ("steps-all", 4.0, |a| steps_under(a, &["3(x-2)+4=13"], 0, 220.0)),
        ("steps-all-dark", 4.0, |a| {
            a.can = ALL;
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
            wrong_term(a, &["3(x−2)+4=13"], &["3(x-2)+4=13"]);
            a.tap(Hit::Tint(4));
            run(a, 1.0, 1.8);
            let line = a.note().unwrap().lines(0)[0];
            spread_by(a, scr(a, line.left + 60.0, line.bottom), 220.0, 1.9);
        }),
        ("steps-first", 4.0, |a| steps_under(a, &["2x+6=14", "2x=8", "x=5"], 0, 220.0)),
        ("steps-wrong", 4.0, |a| steps_under(a, &["2x+6=14", "2x=20"], 1, 220.0)),
        ("steps-limit", 4.0, |a| steps_under(a, &["lim_{x->0} (sqrt(x+4)-2)/x"], 0, 220.0)),
        ("steps-implicit", 4.0, |a| steps_under(a, &["x^3+y^3=6xy", "dy/dx="], 1, 220.0)),
        ("steps-integral", 4.0, |a| steps_under(a, &["int_0^(pi/2) cos(x) dx"], 0, 220.0)),
        ("steps-derivative", 4.0, |a| steps_under(a, &["d/dx(x^2/(x+1))"], 0, 220.0)),
        ("steps-quadratic", 4.0, |a| steps_under(a, &["x^2-5x+6=0"], 0, 220.0)),
        ("steps-loose", 4.0, |a| {
            loose_marks(a);
            run(a, 1.0, 1.8);
            let line = a.auto_specs()[0].lines[2].clone();
            spread_by(a, scr(a, line.left + 60.0, line.bottom), 220.0, 1.9);
        }),
        ("typed-maths", 2.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[200.0, 160.0]], true);
            "Limits and slopes, week 3\nlim_{x->0} sin(3x)/x = 3\nd/dx (x^2/(x+1)) = (x^2+2x)/(x+1)^2\nint_0^2 (3x^2-2x+1) dx = 6\nint_1^e 1/x dx = 2\nsqrt(x^2+1) = 3/4\n\n2x + 6 = 14\nx = 4"
                .chars()
                .for_each(|c| a.key(c));
            a.tap(Hit::Tool(Tool::Pen));
        }),
        ("typed-calculus", 4.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[200.0, 160.0]], true);
            "x^3 + y^3 = 6xy\ndy/dx =".chars().for_each(|c| a.key(c));
            a.tap(Hit::Tool(Tool::Pen));
            run(a, 1.0, 1.8);
            let b = a.note().unwrap().items()[0].bounds;
            spread_by(a, scr(a, b.x + 60.0, b.bottom()), 220.0, 1.9);
        }),
        ("steps-typed", 4.0, |a| {
            a.new_note();
            a.frame(0.5);
            a.tool = Tool::Words;
            pen(a, &[[300.0, 300.0]], true);
            "2x+6=14\n2x=8".chars().for_each(|c| a.key(c));
            a.tap(Hit::Tool(Tool::Pen));
            run(a, 1.0, 1.8);
            let b = a.note().unwrap().items()[0].bounds;
            spread_by(a, scr(a, b.x + 60.0, b.bottom()), 220.0, 1.9);
        }),
        ("steps-left", 4.0, |a| {
            let lines = ["3(x−2)+4=13", "3x−2=13"];
            wrong_term(a, &lines, &["3(x-2)+4=13", "3x-2=13"]);
            run(a, 1.0, 1.8);
            a.look_at(Some(0));
        }),
        ("drag-half", 2.45, |a| dragged_out(a, &["2x+6=14", "2x=20"], 1, 55.0, false)),
        ("drag-wrong", 4.0, |a| dragged_out(a, &["2x+6=14", "2x=20"], 1, 120.0, true)),
        ("drag-right", 4.0, |a| dragged_out(a, &["2x+6=14", "2x=8"], 1, 120.0, true)),
        ("drag-given", 4.0, |a| dragged_out(a, &["x^2-5x+6=0"], 0, 120.0, true)),
        ("tidy-auto-before", 2.0, |a| tidy_auto(a, false)),
        ("tidy-auto-after", 8.0, |a| tidy_auto(a, true)),
        ("fix-reading-row", 2.0, fix_reading_row),
        ("fix-reading-typing", 2.0, fix_reading_typing),
        ("fix-reading-alt", 2.0, fix_reading_alt),
        ("fix-reading-unread", 2.0, fix_reading_unread),
        ("fix-reading-dark", 2.0, |a| {
            a.can = ALL;
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
            fix_reading_typing(a);
            let i = a.notes.len() - 1;
            a.notes[i].tint = 4;
        }),
        ("wrong-explain", 2.0, |a| {
            wrong_line(a);
            a.tap(Hit::ExplainOnline);
        }),
        ("wrong-explained", 3.0, |a| {
            wrong_line(a);
            a.tap(Hit::ExplainOnline);
            a.tap(Hit::ExplainSend);
            let sink = DoneSink(std::cell::RefCell::new(None));
            a.pump_explainer(&sink);
            let request = sink.0.borrow_mut().take().expect("one request");
            a.finish_explainer(
                request.id,
                smartnotes::explainer::ExplainerReply {
                    status: 200,
                    retry_after: None,
                    body: br#"{"choices":[{"message":{"content":"You divided wrongly: 2x=8 gives x=4, not 5."}}]}"#
                        .to_vec(),
                    transport: smartnotes::explainer::Transport::None,
                },
            );
        }),
        ("loose-marks", 3.0, loose_marks),
        ("loose-words", 3.0, loose_words),
        ("live-answer", 3.0, live_answer),
        ("loose-marks-night", 3.0, |a| {
            a.can = ALL;
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
            loose_marks(a);
        }),
        ("loose-words-night", 3.0, |a| {
            a.can = ALL;
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
            loose_words(a);
        }),
        ("live-answer-night", 3.0, |a| {
            a.can = ALL;
            a.tap(Hit::Set(Set::Theme(Theme::Dark)));
            live_answer(a);
        }),
    ];
    for (name, at, set) in scenes {
        if !only.is_empty() && !only.iter().any(|o| o == name) {
            continue;
        }
        let mut studio = Studio::open((w * d) as u32, (h * d) as u32);
        let mut app = App::new(w, h, d);
        app.frame(0.0);
        set(&mut app);
        run(&mut app, 0.0, *at);
        studio.shoot(&mut app, *at, &Path::new(&out).join(format!("{name}.png")));
    }
    if only.iter().any(|o| o == "clean-copy") {
        // Through the app itself: the copy is made off the drawing path and
        // lands in the folder over the next frames.
        let dir = Path::new(&out);
        let mut app = App::load(w, h, d, dir);
        app.notes.push(formatted_note());
        app.open(app.notes.len() - 1);
        let _ = std::fs::remove_file(dir.join("export-1.pdf"));
        let _ = std::fs::remove_file(dir.join("clean-copy.pdf"));
        app.tap(Hit::CleanCopy(0));
        let landed = |dir: &Path| {
            std::fs::read(dir.join("export-1.pdf")).is_ok_and(|b| b.starts_with(b"%PDF"))
        };
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(60);
        let mut step = 0;
        while !landed(dir) && std::time::Instant::now() < deadline {
            app.frame(step as f64 / 60.0);
            step += 1;
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        let path = dir.join("clean-copy.pdf");
        std::fs::rename(dir.join("export-1.pdf"), &path).expect("the clean copy landed");
        println!("{}", path.display());
    }
    // One cramped generated worksheet, imported as it was and laid out
    // with room. These need a folder behind the app, so they stand apart.
    for (name, room) in [("cramped-before", false), ("cramped-after", true)] {
        if !only.is_empty() && !only.iter().any(|o| o == name) {
            continue;
        }
        let dir = Path::new(&out).join(format!(".{name}-data"));
        let sheet = smartnotes::print::page(
            &[
                smartnotes::print::print(65., 150., 26., "1. Solve 3x + 5 = 20"),
                smartnotes::print::print(65., 205., 26., "2. Solve 2x - 4 = 10"),
                smartnotes::print::print(65., 260., 26., "3. Solve x/3 + 2 = 7"),
                smartnotes::print::print(65., 315., 26., "4. Solve 5x - 1 = 24"),
            ],
            &[],
        );
        std::fs::create_dir_all(&dir).expect("the sheet's folder");
        smartnotes::store::save_picture(&dir, 7000, &sheet).expect("the generated sheet");
        let mut studio = Studio::open((w * d) as u32, (h * d) as u32);
        let mut app = App::load(w, h, d, &dir);
        app.frame(0.0);
        app.new_note();
        if !room {
            app.tap(Hit::Set(Set::Room));
        }
        app.pages_ready(7000, 1, "Practice worksheet");
        run(&mut app, 0.0, 1.2);
        studio.shoot(&mut app, 1.2, &Path::new(&out).join(format!("{name}.png")));
        app.save();
    }
}
