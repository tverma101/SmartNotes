//! The notes you start with, and the replay that shows how checking will feel.
//! Everything here is made up: no real handwriting, and no real checker.
use crate::draw::rect;
use crate::hand::write;
use crate::draw::Rect;
use crate::model::{Body, Id, Item, Look, Nib, Note, Page, Point, Question, Reading, Script, Template, STRIDE};
use crate::print::{self, bold, print, Print};
use crate::shapes::{stretch, Shape};
use crate::store::{now, Bitmap, Folder, Shelf};
use crate::theme::*;

const SIZE: f32 = 37.0;
const STEP: f32 = 78.0;

pub enum Step {
    Wait(f64),
    Write(Item),
    OpenHint(usize, usize),
    EraseWrong(usize),
}

fn strokes(text: &str, x: f32, y: f32, line: usize, wrong_at: Option<usize>) -> Vec<Item> {
    let seed = (x * 3.0 + y * 7.0) as u32 + text.len() as u32;
    let mut out = Vec::new();
    for (i, (_, made)) in write(text, x, y, SIZE, seed).into_iter().enumerate() {
        for points in made {
            let reading = Some(Reading { line: line as u8, wrong: wrong_at == Some(i) });
            out.push(Item { reading, ..Item::ink(points, Nib::Ball, INK) });
        }
    }
    out
}

fn count(text: &str) -> usize {
    crate::hand::stroke_count(text)
}

struct Draft(Note);

impl Draft {
    fn new(id: Id, name: &str, color: Rgba, folder: Option<Id>) -> Self {
        let mut n = Note::blank(id, name, color);
        (n.folder, n.edited, n.made) = (folder, now() - id * 31_000, now() - id * 90_000);
        Draft(n)
    }
    fn paper(mut self, t: Template, tint: u8) -> Self {
        (self.0.template, self.0.tint) = (t, tint);
        self
    }
    /// A question whose finished form is `lines`, with the first `written` already on the page.
    fn ask(mut self, f: [f32; 4], lines: &[&str], written: usize) -> Self {
        let frame = rect(f[0], f[1], f[2], f[3]);
        let script = Script { lines: lines.iter().map(|l| count(l)).collect(), hint: String::new(), answer: String::new(), ignored: false };
        self.0.questions.push(Question { frame, alive: true, script: Some(script), completed: false, formatted: false, premise: None, division: None, auto: false });
        for (i, l) in lines.iter().take(written).enumerate() {
            self = self.put(strokes(l, f[0] + 84.0, f[1] + 92.0 + i as f32 * STEP, i, None));
        }
        self
    }
    fn put(mut self, s: Vec<Item>) -> Self {
        for s in s {
            self.0.place(s);
        }
        self
    }
    fn hand(self, text: &str, x: f32, y: f32, size: f32, color: Rgba) -> Self {
        let seed = (x * 5.0 + y * 3.0) as u32 + text.len() as u32;
        let thick = (size / SIZE).clamp(0.8, 1.6);
        let made = write(text, x, y, size, seed).into_iter().flat_map(|(_, m)| m);
        let items = made.map(|p| Item::ink(p.into_iter().map(|p| Point { r: p.r * thick, ..p }).collect(), Nib::Ball, color)).collect();
        self.put(items)
    }
    fn typed(mut self, text: &str, x: f32, y: f32, size: f32, color: Rgba, bold: bool) -> Self {
        let lines = text.split('\n').count() as f32;
        self.0.place(Item::new(Body::Words { text: text.into(), size, color, look: Look { bold, ..Default::default() }, ticks: 0 }, rect(x, y, 600.0, lines * size * 1.35)));
        self
    }
    fn shape(self, kind: Shape, a: [f32; 2], b: [f32; 2], r: f32, color: Rgba) -> Self {
        self.put(stretch(kind, a, b, r).into_iter().map(|p| Item::ink(p, Nib::Ball, color)).collect())
    }
    fn mark(self, x0: f32, x1: f32, y: f32, color: usize) -> Self {
        let p = |x| Point { x, y, r: 13.0 };
        self.put(vec![Item::ink(vec![p(x0), p((x0 + x1) / 2.0), p(x1)], Nib::Marker, MARKERS[color])])
    }
    /// A curve through y = f(x).
    fn curve(self, x0: f32, x1: f32, nib: Nib, r: f32, color: Rgba, f: impl Fn(f32) -> [f32; 2]) -> Self {
        let n = 80;
        let points = (0..=n).map(|i| f(x0 + (x1 - x0) * i as f32 / n as f32)).map(|[x, y]| Point { x, y, r }).collect();
        self.put(vec![Item::ink(points, nib, color)])
    }
}

const FIX: [f32; 4] = [524.0, 44.0, 556.0, 384.0];
const LINES: [&str; 4] = ["x+3−2(x+1)=0", "x+3−2x−2=0", "1−x=0", "x=1"];
const SLIP: &str = "x+3−2x+2=0";
const SLIP_AT: usize = 6;

pub fn equations() -> Note {
    let mut n = Draft::new(1, "Equations", VIOLET, Some(MATH))
        .ask([44.0, 44.0, 424.0, 306.0], &["2(x+3)=14", "x+3=7", "x=4"], 3)
        .ask(FIX, &LINES, 1)
        .ask([44.0, 394.0, 424.0, 228.0], &["x²−9=0", "x=3"], 1)
        .put(strokes(SLIP, FIX[0] + 84.0, FIX[1] + 92.0 + STEP, 1, Some(SLIP_AT)))
        .0;
    let s = n.questions[1].script.as_mut().unwrap();
    (s.hint, s.answer) = ("Look again at −2(x + 1).".into(), "It should be x + 3 − 2x − 2 = 0.".into());
    (n.demo, n.starred) = (true, true);
    n
}

/// Whether all there is on the demo is what came with it or what a replay
/// wrote, so that putting it back loses nothing.
pub fn untouched(n: &Note) -> bool {
    if !n.demo {
        return false;
    }
    let fresh = equations();
    let played: Vec<Item> = replay().into_iter().filter_map(|s| if let Step::Write(i) = s { Some(i) } else { None }).collect();
    let own = |i: &Item| fresh.items().iter().chain(&played).any(|o| o.body == i.body);
    n.demo && n.pages == fresh.pages && n.questions == fresh.questions && n.live_items().all(own)
}

/// Puts the demo back to where it started, keeping what you've named it.
pub fn reset(n: &mut Note) {
    let fresh = equations();
    *n.items_mut() = fresh.items().to_vec();
    (n.questions, n.pages) = (fresh.questions, fresh.pages);
    n.done.clear();
    n.undone.clear();
}

fn derivatives() -> Note {
    let (ox, oy, u) = (640.0, 800.0, 72.0);
    let at = move |x: f32, y: f32| [ox + x * u, oy - y * u];
    Draft::new(2, "Derivatives", COBALT, Some(MATH))
        .paper(Template::Grid, 0)
        .mark(70.0, 434.0, 122.0, 1)
        .hand("derivatives", 72.0, 138.0, 58.0, INK)
        .hand("f(x)=x²−4x+3", 72.0, 254.0, 42.0, INK)
        .hand("f'(x)=2x−4", 72.0, 346.0, 42.0, COBALT)
        .hand("slope is 0 when x=2", 72.0, 438.0, 38.0, INK)
        .mark(70.0, 504.0, 424.0, 2)
        .hand("so the low point", 72.0, 520.0, 38.0, INK)
        .hand("is (2,−1)", 72.0, 602.0, 38.0, INK)
        .shape(Shape::Arrow, at(-0.8, 0.0), at(5.6, 0.0), 1.8, INK)
        .shape(Shape::Arrow, at(0.0, -2.0), at(0.0, 4.6), 1.8, INK)
        .curve(-0.2, 4.2, Nib::Ball, 2.4, COBALT, move |x| at(x, x * x - 4.0 * x + 3.0))
        .shape(Shape::Line, at(0.8, -1.0), at(3.2, -1.0), 2.2, rgb(0xe5342b))
        .shape(Shape::Ellipse, [ox + 2.0 * u - 9.0, oy + u - 9.0], [ox + 2.0 * u + 9.0, oy + u + 9.0], 2.4, rgb(0xe5342b))
        .hand("slope 0", 806.0, 936.0, 32.0, rgb(0xe5342b))
        .hand("x", 1054.0, 838.0, 32.0, INK)
        .hand("y", 586.0, 500.0, 32.0, INK)
        .hand("try it at x=3", 72.0, 1090.0, 42.0, INK)
        .hand("f'(3)=2(3)−4=2", 72.0, 1176.0, 42.0, COBALT)
        .hand("going up, so the slope is more than 0", 72.0, 1268.0, 36.0, SOFT)
        .0
}

fn circle() -> Note {
    let (cx, cy, r) = (564.0, 560.0, 300.0);
    let (a, b) = (30f32.to_radians().cos() * r, 30f32.to_radians().sin() * r);
    Draft::new(3, "Unit circle", MINT, Some(MATH))
        .paper(Template::Dots, 0)
        .hand("unit circle", 72.0, 128.0, 58.0, INK)
        .shape(Shape::Ellipse, [cx - r, cy - r], [cx + r, cy + r], 2.4, INK)
        .shape(Shape::Arrow, [cx - 390.0, cy], [cx + 420.0, cy], 1.6, SOFT)
        .shape(Shape::Arrow, [cx, cy + 390.0], [cx, cy - 400.0], 1.6, SOFT)
        .shape(Shape::Line, [cx, cy], [cx + a, cy - b], 2.6, VIOLET)
        .shape(Shape::Line, [cx + a, cy - b], [cx + a, cy], 2.6, rgb(0xe5342b))
        .shape(Shape::Line, [cx, cy], [cx + a, cy], 2.6, COBALT)
        .curve(0.0, 0.52, Nib::Ball, 2.0, VIOLET, move |t| [cx + 90.0 * t.cos(), cy - 90.0 * t.sin()])
        .hand("θ=π/6", cx + 104.0, cy - 14.0, 30.0, VIOLET)
        .hand("sin θ", cx + r + 8.0, cy - 60.0, 34.0, rgb(0xe5342b))
        .hand("cos θ", cx + 90.0, cy + 52.0, 34.0, COBALT)
        .hand("(1,0)", cx + r + 10.0, cy + 54.0, 34.0, INK)
        .hand("(0,1)", cx + 18.0, cy - r - 22.0, 34.0, INK)
        .mark(70.0, 420.0, 1086.0, 3)
        .hand("cos²θ+sin²θ=1", 72.0, 1100.0, 46.0, INK)
        .hand("so every point sits 1 away from the middle", 72.0, 1190.0, 36.0, INK)
        .0
}

fn forces() -> Note {
    let white = PAPER;
    let (sky, hot, sun) = (SKY, rgb(0xff8a1f), AMBER);
    Draft::new(4, "Forces", AMBER, Some(PHYSICS))
        .paper(Template::Dots, 4)
        .hand("block on a ramp", 72.0, 132.0, 54.0, white)
        .shape(Shape::Line, [180.0, 760.0], [960.0, 760.0], 2.6, white)
        .shape(Shape::Line, [180.0, 760.0], [960.0, 370.0], 2.6, white)
        .shape(Shape::Line, [960.0, 370.0], [960.0, 760.0], 2.6, white)
        .curve(0.0, 1.0, Nib::Ball, 2.6, sun, |t| {
            let p = [[520.0, 590.0], [460.0, 470.0], [580.0, 410.0], [640.0, 530.0], [520.0, 590.0]];
            let k = (t * 4.0).min(3.999);
            let (i, f) = (k as usize, k.fract());
            [p[i][0] + (p[i + 1][0] - p[i][0]) * f, p[i][1] + (p[i + 1][1] - p[i][1]) * f]
        })
        .shape(Shape::Arrow, [550.0, 500.0], [550.0, 690.0], 2.6, hot)
        .shape(Shape::Arrow, [550.0, 500.0], [466.0, 332.0], 2.6, sky)
        .shape(Shape::Arrow, [550.0, 500.0], [700.0, 425.0], 2.6, PINK)
        .hand("mg", 570.0, 706.0, 36.0, hot)
        .hand("N", 426.0, 320.0, 38.0, sky)
        .hand("friction", 690.0, 396.0, 36.0, PINK)
        .hand("θ", 270.0, 748.0, 34.0, white)
        .hand("F=ma", 72.0, 900.0, 52.0, sun)
        .hand("N=mg cos θ", 72.0, 990.0, 42.0, sky)
        .hand("pull down the ramp is mg sin θ", 72.0, 1080.0, 38.0, hot)
        .0
}

fn week() -> Note {
    let mut d = Draft::new(5, "Week plan", PINK, Some(PERSONAL)).paper(Template::Lines, 1).typed("This week", 72.0, 54.0, 52.0, INK, true);
    let jobs = ["finish derivatives", "read physics pages", "water the plants", "email the school", "buy graph paper", "run on friday"];
    for (i, job) in jobs.iter().enumerate() {
        let y = 226.0 + i as f32 * 90.0;
        d = d.shape(Shape::Box, [76.0, y - 32.0], [112.0, y + 4.0], 1.8, INK).hand(job, 140.0, y, 42.0, if i < 2 { SOFT } else { INK });
        if i < 2 {
            d = d.put(vec![Item::ink([[80.0, -18.0], [92.0, -4.0], [118.0, -44.0]].map(|[x, dy]| Point { x, y: y + dy, r: 2.6 }).to_vec(), Nib::Ball, OK)]);
        }
    }
    d = d.mark(138.0, 530.0, 572.0, 0).typed("Quiz on Thursday\nUnit circle and derivatives", 640.0, 194.0, 26.0, PLUM, false);
    let mut n = d.shape(Shape::Box, [612.0, 170.0], [1060.0, 296.0], 2.0, PLUM).0;
    n.starred = true;
    n
}

fn cells() -> Note {
    let green = rgb(0x0f9d6b);
    Draft::new(6, "Plant cell", SKY, None)
        .paper(Template::Blank, 2)
        .hand("plant cell", 72.0, 132.0, 56.0, INK)
        .shape(Shape::Box, [250.0, 260.0], [850.0, 800.0], 5.0, green)
        .shape(Shape::Box, [272.0, 282.0], [828.0, 778.0], 2.0, rgb(0x7cc21a))
        .shape(Shape::Ellipse, [330.0, 330.0], [520.0, 500.0], 3.0, PLUM)
        .shape(Shape::Ellipse, [400.0, 390.0], [450.0, 440.0], 6.0, PLUM)
        .shape(Shape::Ellipse, [540.0, 400.0], [790.0, 720.0], 3.0, COBALT)
        .shape(Shape::Ellipse, [330.0, 560.0], [440.0, 620.0], 4.0, green)
        .shape(Shape::Ellipse, [380.0, 670.0], [490.0, 730.0], 4.0, green)
        .shape(Shape::Arrow, [180.0, 400.0], [322.0, 410.0], 1.8, INK)
        .hand("nucleus", 56.0, 384.0, 32.0, PLUM)
        .shape(Shape::Arrow, [930.0, 560.0], [800.0, 560.0], 1.8, INK)
        .hand("water", 944.0, 572.0, 32.0, COBALT)
        .shape(Shape::Arrow, [930.0, 300.0], [860.0, 300.0], 1.8, INK)
        .hand("wall", 944.0, 312.0, 32.0, green)
        .shape(Shape::Arrow, [180.0, 640.0], [326.0, 596.0], 1.8, INK)
        .hand("makes sugar", 40.0, 690.0, 28.0, green)
        .mark(70.0, 540.0, 930.0, 2)
        .hand("plants have a wall, animals do not", 72.0, 944.0, 38.0, INK)
        .0
}

/// Pictures made here, not kept in files: the sample worksheet's pages.
pub const BUILT_IN: Id = 1 << 40;

pub fn built_in(id: Id) -> Option<Bitmap> {
    let (lines, rules) = sheet(id.checked_sub(BUILT_IN)?)?;
    Some(print::page(&lines, &rules))
}

/// A made-up worksheet, as it would come from a PDF.
fn sheet(page: u64) -> Option<(Vec<Print<'static>>, Vec<Rect>)> {
    let ask = |out: &mut Vec<Print<'static>>, x: f32, y: f32, n: &'static str, text: &'static str| {
        out.push(bold(x, y, 28.0, n));
        out.push(print(x + 48.0, y, 28.0, text));
    };
    let mut l = Vec::new();
    let mut rules = Vec::new();
    match page {
        0 => {
            l.push(bold(72.0, 112.0, 42.0, "Linear equations"));
            l.push(print(72.0, 154.0, 21.0, "Practice sheet B. Show your working under each question."));
            l.push(print(716.0, 104.0, 20.0, "Name"));
            l.push(print(716.0, 148.0, 20.0, "Date"));
            rules.extend([rect(778.0, 106.0, 278.0, 2.0), rect(778.0, 150.0, 278.0, 2.0), rect(72.0, 186.0, 984.0, 3.0)]);
            ask(&mut l, 72.0, 262.0, "1.", "Solve for x:   3x + 5 = 20");
            ask(&mut l, 72.0, 562.0, "2.", "Solve for x:   7x − 4 = 2x + 11");
            ask(&mut l, 72.0, 862.0, "3.", "Solve for y:   y/4 + 3 = 9");
            ask(&mut l, 72.0, 1162.0, "4.", "A taxi costs $4 plus $2.50 for each mile. One ride");
            l.push(print(120.0, 1200.0, 28.0, "cost $19. How many miles long was the ride?"));
            l.push(print(512.0, 1462.0, 17.0, "Page 1 of 2"));
        }
        1 => {
            ask(&mut l, 72.0, 120.0, "5.", "5 − 2x = 17");
            ask(&mut l, 600.0, 120.0, "6.", "4(x + 1) = 2x − 6");
            ask(&mut l, 72.0, 480.0, "7.", "x/3 + 2 = 7");
            ask(&mut l, 600.0, 480.0, "8.", "9 − x = 3x + 1");
            ask(&mut l, 72.0, 840.0, "9.", "Write an equation for the line through (0, 2) and (3, 8).");
            l.push(print(120.0, 1330.0, 28.0, "y ="));
            rules.push(rect(176.0, 1332.0, 420.0, 2.0));
            l.push(print(512.0, 1462.0, 17.0, "Page 2 of 2"));
        }
        _ => return None,
    }
    Some((l, rules))
}

/// The questions on the sample worksheet, as page 1 then page 2 boxes.
const SHEET: [[f32; 5]; 9] = [
    [0.0, 59.0, 228.0, 1021.0, 290.0],
    [0.0, 59.0, 528.0, 1021.0, 289.0],
    [0.0, 59.0, 827.0, 1021.0, 288.0],
    [0.0, 59.0, 1125.0, 1021.0, 310.0],
    [1.0, 59.0, 86.0, 522.0, 349.0],
    [1.0, 587.0, 85.0, 493.0, 351.0],
    [1.0, 59.0, 445.0, 522.0, 350.0],
    [1.0, 587.0, 446.0, 493.0, 349.0],
    [1.0, 59.0, 805.0, 1021.0, 631.0],
];

pub fn worksheet() -> Note {
    let mut d = Draft::new(7, "Linear equations worksheet", COBALT, Some(MATH)).paper(Template::Blank, 0);
    d.0.pages = (0..2).map(|k| Page { back: Some(BUILT_IN + k), starred: false, text: None }).collect();
    for [p, x, y, w, h] in SHEET {
        d.0.questions.push(Question { frame: rect(x, y + p * STRIDE, w, h), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
    }
    let mut n = d.hand("3x = 15", 150.0, 350.0, 40.0, INK).hand("x = 5", 150.0, 430.0, 40.0, INK).0;
    (n.edited, n.starred) = (now(), true);
    n
}

const MATH: Id = 10;
const PHYSICS: Id = 11;
const PERSONAL: Id = 12;

pub fn samples() -> (Shelf, Vec<Note>) {
    let folder = |id, name: &str, color| Folder { id, name: name.into(), color, parent: None };
    let folders = vec![folder(MATH, "Math", COBALT), folder(PHYSICS, "Physics", AMBER), folder(PERSONAL, "Personal", PINK)];
    let mut notes = vec![equations(), derivatives(), circle(), forces(), week(), cells(), worksheet()];
    notes[1].pages.push(Page::default());
    (Shelf { folders, next: 20, ..Shelf::default() }, notes)
}

/// Opens the hint, fixes the sign, finishes the question.
pub fn replay() -> Vec<Step> {
    let mut steps = vec![Step::Wait(0.7), Step::OpenHint(1, 1), Step::Wait(1.9), Step::EraseWrong(1), Step::Wait(0.7)];
    let y = FIX[1] + 92.0;
    let fixed = write(LINES[1], FIX[0] + 84.0, y + STEP, SIZE, 0);
    // The minus goes where the plus was.
    let plus = strokes(SLIP, FIX[0] + 84.0, y + STEP, 1, Some(SLIP_AT)).into_iter().find(|s| s.reading.unwrap().wrong).unwrap();
    for (_, made) in fixed.into_iter().skip(SLIP_AT).take(1) {
        for points in made {
            let mut s = Item::ink(points, Nib::Ball, INK);
            let (from, to) = (s.middle(), plus.middle());
            s.shift(to[0] - from[0], to[1] - from[1]);
            s.reading = Some(Reading { line: 1, wrong: false });
            steps.push(Step::Write(s));
        }
    }
    steps.push(Step::Wait(1.0));
    for (i, l) in LINES.iter().enumerate().skip(2) {
        for s in strokes(l, FIX[0] + 84.0, y + i as f32 * STEP, i, None) {
            steps.push(Step::Write(s));
            steps.push(Step::Wait(0.09));
        }
        steps.push(Step::Wait(0.8));
    }
    steps
}
