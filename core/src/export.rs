//! Saves a note as a PDF. Ink stays sharp because it is drawn, not pictured.
use crate::draw::{Rect, Text};
use crate::graph::Drawn;
use crate::model::{page_rect, Body, Id, Nib, Note, Point, Template, PAGE_H, PAGE_W};
use crate::paper::{ruling, RULE};
use crate::store;
use crate::theme::*;
use crate::words::{self as set, Mark, LEAD};
use std::fmt::Write;
use std::io;
use std::path::Path;

const K: f32 = 612.0 / PAGE_W;

#[derive(Default)]
struct Pdf {
    bytes: Vec<u8>,
    offsets: Vec<usize>,
}

impl Pdf {
    /// Adds an object and returns its number.
    fn add(&mut self, head: &str, stream: Option<&[u8]>) -> usize {
        self.offsets.push(self.bytes.len());
        let n = self.offsets.len();
        match stream {
            None => self.bytes.extend(format!("{n} 0 obj\n{head}\nendobj\n").bytes()),
            Some(s) => {
                let s = miniz_oxide::deflate::compress_to_vec_zlib(s, 6);
                self.bytes.extend(format!("{n} 0 obj\n<<{head}/Filter/FlateDecode/Length {}>>\nstream\n", s.len()).bytes());
                self.bytes.extend(s);
                self.bytes.extend(b"\nendstream\nendobj\n");
            }
        }
        n
    }
}

fn rgb_of(c: Rgba) -> String {
    format!("{:.3} {:.3} {:.3}", c[0] as f32 / 255.0, c[1] as f32 / 255.0, c[2] as f32 / 255.0)
}

fn ink(out: &mut String, pts: &[Point], top: f32, c: Rgba) {
    let _ = writeln!(out, "{} RG", rgb_of(c));
    let y = |p: &Point| p.y - top;
    if let [p] = pts {
        let _ = writeln!(out, "{:.2} w {:.2} {:.2} m {:.2} {:.2} l S", p.r * 2.0, p.x, y(p), p.x + 0.01, y(p));
    }
    let mut from = pts.first().map_or((0.0, 0.0), |p| (p.x, y(p)));
    for i in 1..pts.len() {
        let b = &pts[i];
        let to = pts.get(i + 1).map_or((b.x, y(b)), |n| ((b.x + n.x) / 2.0, (y(b) + y(n)) / 2.0));
        // A quadratic bend written as a cubic.
        let c1 = (from.0 + (b.x - from.0) * 2.0 / 3.0, from.1 + (y(b) - from.1) * 2.0 / 3.0);
        let c2 = (to.0 + (b.x - to.0) * 2.0 / 3.0, to.1 + (y(b) - to.1) * 2.0 / 3.0);
        let _ = writeln!(out, "{:.2} w {:.2} {:.2} m {:.2} {:.2} {:.2} {:.2} {:.2} {:.2} c S", pts[i - 1].r + b.r, from.0, from.1, c1.0, c1.1, c2.0, c2.1, to.0, to.1);
        from = to;
    }
}

/// Characters the PDF Symbol font carries, as its own single-byte encoding.
fn symbol_code(ch: char) -> Option<u8> {
    Some(match ch {
        '√' => 0xd6,
        '≤' => 0xa3,
        '≥' => 0xb3,
        '≠' => 0xb9,
        '≈' => 0xbb,
        '∞' => 0xa5,
        '±' => 0xb1,
        '−' => 0x2d,
        'π' => 0x70,
        'θ' => 0x71,
        'α' => 0x61,
        'β' => 0x62,
        'χ' => 0x63,
        'δ' => 0x64,
        'ε' => 0x65,
        'φ' => 0x66,
        'γ' => 0x67,
        'η' => 0x68,
        'ι' => 0x69,
        'κ' => 0x6b,
        'λ' => 0x6c,
        'μ' => 0x6d,
        'ν' => 0x6e,
        'ο' => 0x6f,
        'ρ' => 0x72,
        'σ' => 0x73,
        'τ' => 0x74,
        'υ' => 0x75,
        'ω' => 0x77,
        'ξ' => 0x78,
        'ψ' => 0x79,
        'ζ' => 0x7a,
        '∑' => 0xe5,
        '∫' => 0xf2,
        '∂' => 0xb6,
        '∇' => 0xd1,
        '→' => 0xae,
        '←' => 0xac,
        '↔' => 0xab,
        '⇒' => 0xde,
        '⇔' => 0xdb,
        '∈' => 0xce,
        '∉' => 0xcf,
        '⊂' => 0xcc,
        '⊃' => 0xc9,
        '∪' => 0xc8,
        '∩' => 0xc7,
        '∧' => 0xd9,
        '∨' => 0xda,
        '¬' => 0xd8,
        '∀' => 0x22,
        '∃' => 0x24,
        '∅' => 0xc6,
        '∠' => 0xd0,
        '⊥' => 0x5e,
        _ => return None,
    })
}

fn words(out: &mut String, s: &str) {
    out.push('(');
    for ch in s.chars() {
        match ch {
            '(' | ')' | '\\' => {
                out.push('\\');
                out.push(ch);
            }
            ' '..='~' => out.push(ch),
            '\u{a0}'..='\u{ff}' => {
                let _ = write!(out, "\\{:03o}", ch as u32);
            }
            '−' | '–' => out.push('-'),
            '’' => out.push('\''),
            'π' => out.push_str("pi"),
            _ => out.push('?'),
        }
    }
    out.push(')');
}

fn symbols(out: &mut String, s: &str) {
    out.push('(');
    for ch in s.chars() {
        let _ = write!(out, "\\{:03o}", ch as u32);
    }
    out.push(')');
}

/// Splits one line into Symbol-font and ordinary runs.
fn segments(s: &str) -> Vec<(bool, String)> {
    let mut out = Vec::new();
    let mut run = String::new();
    let mut symbol = false;
    let mut started = false;
    for ch in s.chars() {
        let code = symbol_code(ch);
        let here = code.is_some();
        if started && here != symbol && !run.is_empty() {
            out.push((symbol, std::mem::take(&mut run)));
        }
        symbol = here;
        started = true;
        run.push(code.map_or(ch, char::from));
    }
    if !run.is_empty() {
        out.push((symbol, run));
    }
    out
}

fn rules(out: &mut String, t: Template, paper: Rgba) {
    let c = if dark(paper) { PAPER } else { rgb(0x35506a) };
    let _ = writeln!(out, "{} RG 1.2 w", rgb_of(mix(paper, c, 0.2)));
    let gap = match t {
        Template::Dots => RULE * 0.75,
        Template::Narrow => RULE * 0.7,
        _ => RULE,
    };
    for (a, b, heavy) in ruling(t) {
        let _ = writeln!(out, "{} w {:.2} {:.2} m {:.2} {:.2} l S", if heavy { 1.8 } else { 1.2 }, a[0], a[1], b[0], b[1]);
    }
    let steps = |len: f32| (0..(len / gap) as usize).map(move |i| (i as f32 + 0.5) * gap);
    if t == Template::Dots {
        let _ = writeln!(out, "2.2 w [0 {gap}] 0 d");
        for y in steps(PAGE_H) {
            let _ = writeln!(out, "{:.2} {y:.2} m {PAGE_W} {y:.2} l S", gap / 2.0);
        }
        out.push_str("[] 0 d\n");
    }
    if matches!(t, Template::Lines | Template::Grid | Template::Narrow) {
        for y in steps(PAGE_H) {
            let _ = writeln!(out, "0 {y:.2} m {PAGE_W} {y:.2} l S");
        }
    }
    if t == Template::Grid {
        for x in steps(PAGE_W) {
            let _ = writeln!(out, "{x:.2} 0 m {x:.2} {PAGE_H} l S");
        }
    }
}

pub fn pdf(n: &Note, text: &Text, sums: bool, dir: &Path) -> io::Result<Vec<u8>> {
    let mut p = Pdf { bytes: b"%PDF-1.7\n%\xe2\xe3\xcf\xd3\n".to_vec(), offsets: Vec::new() };
    // Objects 1 and 2 point forward to the rest.
    p.add("<</Type/Catalog/Pages 2 0 R>>", None);
    p.offsets.push(0);
    p.add("<</Type/Font/Subtype/Type1/BaseFont/Helvetica/Encoding/WinAnsiEncoding>>", None);
    p.add("<</Type/Font/Subtype/Type1/BaseFont/Helvetica-Bold/Encoding/WinAnsiEncoding>>", None);
    p.add(if dark(TINTS[n.tint as usize % TINTS.len()]) { "<</BM/Lighten/CA 0.4>>" } else { "<</BM/Multiply>>" }, None);
    // F3 carries radical, comparison and Greek glyphs that WinAnsi lacks.
    p.add("<</Type/Font/Subtype/Type1/BaseFont/Symbol>>", None);

    let mut images: Vec<(Id, usize)> = Vec::new();
    let mut image = |p: &mut Pdf, id: Id| -> io::Result<usize> {
        if let Some(i) = images.iter().find(|i| i.0 == id) {
            return Ok(i.1);
        }
        let b = store::picture(dir, id).ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, format!("missing picture {id}")))?;
        let flat: Vec<u8> = b.rgba.chunks(4).flat_map(|c| [0, 1, 2].map(|i| (c[i] as u32 * c[3] as u32 / 255 + 255 - c[3] as u32) as u8)).collect();
        let obj = p.add(&format!("/Type/XObject/Subtype/Image/Width {}/Height {}/ColorSpace/DeviceRGB/BitsPerComponent 8", b.w, b.h), Some(&flat));
        images.push((id, obj));
        Ok(obj)
    };

    let paper = TINTS[n.tint as usize % TINTS.len()];
    let mut pages = Vec::new();
    for (i, page) in n.pages.iter().enumerate() {
        let top = page_rect(i).y;
        let here = |b: &Rect| b.bottom() > top && b.y < top + PAGE_H;
        let mut out = format!("q {K:.5} 0 0 -{K:.5} 0 {:.3} cm 1 J 1 j\n", PAGE_H * K);
        let mut used = Vec::new();
        let mut picture = |out: &mut String, p: &mut Pdf, id: Id, r: Rect| -> io::Result<()> {
            let obj = image(p, id)?;
            let _ = writeln!(out, "q {:.2} 0 0 {:.2} {:.2} {:.2} cm /I{obj} Do Q", r.w, -r.h, r.x, r.y - top + r.h);
            used.push(obj);
            Ok(())
        };
        match page.back {
            Some(id) => picture(&mut out, &mut p, id, page_rect(i))?,
            None => {
                let _ = writeln!(out, "{} rg 0 0 {PAGE_W} {PAGE_H} re f", rgb_of(paper));
                rules(&mut out, n.template, paper);
            }
        }
        for s in n.live_items().filter(|s| here(&s.bounds)) {
            if let Body::Picture(id) = s.body {
                picture(&mut out, &mut p, id, s.bounds)?;
            }
        }
        // Ink goes on top of everything else.
        let ink_last = |want: bool| n.live_items().filter(move |s| matches!(s.body, Body::Ink { .. }) == want);
        for s in ink_last(false).chain(ink_last(true)).filter(|s| here(&s.bounds)) {
            match &s.body {
                Body::Words { text: t, size, color, look, ticks } => {
                    let font = if look.bold { "F2" } else { "F1" };
                    let c = seen(*color, paper);
                    let say = |out: &mut String, font: &str, x: f32, y: f32, c: Rgba, s: &str| {
                        let _ = write!(out, "{} rg BT 1 0 0 -1 {x:.2} {y:.2} Tm ", rgb_of(c));
                        for (symbol, run) in segments(s) {
                            let font = if symbol { "F3" } else { font };
                            let _ = write!(out, "/{font} {:.2} Tf ", size * 0.96);
                            if symbol { symbols(out, &run); } else { words(out, &run); }
                            out.push_str(" Tj ");
                        }
                        out.push_str("ET\n");
                    };
                    let mut ticked = false;
                    for (k, r) in set::runs(text, t, *size, look, *ticks, s.bounds.w, sums).iter().enumerate() {
                        let y = s.bounds.y - top + k as f32 * size * LEAD;
                        let (left, x) = (s.bounds.x, s.bounds.x + r.x);
                        if look.fill && r.w > 0.0 {
                            let f = if dark(paper) { mix(MARKERS[0], paper, 0.7) } else { MARKERS[0] };
                            let _ = writeln!(out, "{} rg {:.2} {:.2} {:.2} {:.2} re f", rgb_of(f), x - 4.0, y + size * 0.1, r.w + 8.0, size * 1.2);
                        }
                        match r.mark {
                            Mark::None => {}
                            Mark::Dot => {
                                let (x, y) = (left + size * 0.6, y + size * 0.66);
                                let _ = writeln!(out, "{} RG {:.2} w {x:.2} {y:.2} m {:.2} {y:.2} l S", rgb_of(c), size * 0.26, x + 0.01);
                            }
                            Mark::Number(n) => say(&mut out, font, left + size * 0.1, y + size, c, &format!("{n}.")),
                            Mark::Check(on) => {
                                ticked = on;
                                let (b, d) = (left + size * 0.08, size * 0.86);
                                let _ = writeln!(out, "{} RG {:.2} w {b:.2} {:.2} {d:.2} {d:.2} re S", rgb_of(c), size * 0.07, y + size * 0.24);
                                if on {
                                    let _ = writeln!(out, "{:.2} {:.2} m {:.2} {:.2} l {:.2} {:.2} l S", b + d * 0.2, y + size * 0.7, b + d * 0.42, y + size * 0.9, b + d * 0.8, y + size * 0.45);
                                }
                            }
                        }
                        let c = if ticked { mix(c, paper, 0.5) } else { c };
                        say(&mut out, font, x, y + size, c, &r.text);
                        for (on, at) in [(look.under, 1.12), (look.strike || ticked, 0.68)] {
                            if on && r.w > 0.0 {
                                let y = y + size * at;
                                let _ = writeln!(out, "{} RG {:.2} w {x:.2} {y:.2} m {:.2} {y:.2} l S", rgb_of(c), size * 0.06, x + r.w);
                            }
                        }
                        if let Some(sum) = &r.sum {
                            say(&mut out, "F2", x + r.w + size * 0.3, y + size, OK, sum);
                        }
                    }
                }
                Body::Ink { points, nib: Nib::Marker, color } => {
                    out.push_str("q /M gs\n");
                    ink(&mut out, points, top, *color);
                    out.push_str("Q\n");
                }
                Body::Ink { points, color, .. } => ink(&mut out, points, top, seen(*color, paper)),
                Body::Graph(g) => {
                    for m in g.marks(text, s.bounds, paper) {
                        match m {
                            Drawn::Box(r, c, e) => {
                                let _ = writeln!(out, "{} rg {} RG 1.5 w {:.2} {:.2} {:.2} {:.2} re B", rgb_of(c), rgb_of(e), r.x, r.y - top, r.w, r.h);
                            }
                            Drawn::Path(p, w, c) => {
                                let _ = write!(out, "{} RG {w:.2} w ", rgb_of(c));
                                for (i, q) in p.iter().enumerate() {
                                    let _ = write!(out, "{:.2} {:.2} {} ", q[0], q[1] - top, if i == 0 { "m" } else { "l" });
                                }
                                out.push_str("S\n");
                            }
                            Drawn::Dot(q, r, fill, c) => {
                                for (w, c) in [(2.0 * r, c), (r, fill)] {
                                    let _ = writeln!(out, "{} RG {w:.2} w {:.2} {:.2} m {:.2} {1:.2} l S", rgb_of(c), q[0], q[1] - top, q[0] + 0.01);
                                }
                            }
                            Drawn::Word(q, size, c, s) => {
                                let _ = write!(out, "{} rg BT /F1 {size:.2} Tf 1 0 0 -1 {:.2} {:.2} Tm ", rgb_of(c), q[0], q[1] - top);
                                words(&mut out, &s);
                                out.push_str(" Tj ET\n");
                            }
                        }
                    }
                }
                Body::Picture(_) | Body::Link { .. } => {}
            }
        }
        out.push_str("Q\n");
        let content = p.add("", Some(out.as_bytes()));
        let mut x = String::new();
        for o in used {
            let _ = write!(x, "/I{o} {o} 0 R");
        }
        pages.push(p.add(
            &format!(
                "<</Type/Page/Parent 2 0 R/MediaBox[0 0 612 {:.2}]/Contents {content} 0 R/Resources<</Font<</F1 3 0 R/F2 4 0 R/F3 6 0 R>>/ExtGState<</M 5 0 R>>/XObject<<{x}>>>>>>",
                PAGE_H * K
            ),
            None,
        ));
    }
    p.offsets[1] = p.bytes.len();
    let kids: String = pages.iter().map(|o| format!("{o} 0 R ")).collect();
    p.bytes.extend(format!("2 0 obj\n<</Type/Pages/Count {}/Kids[{kids}]>>\nendobj\n", pages.len()).bytes());

    let at = p.bytes.len();
    let mut tail = format!("xref\n0 {}\n0000000000 65535 f \n", p.offsets.len() + 1);
    for o in &p.offsets {
        let _ = writeln!(tail, "{o:010} 00000 n ");
    }
    let _ = write!(tail, "trailer\n<</Size {}/Root 1 0 R>>\nstartxref\n{at}\n%%EOF\n", p.offsets.len() + 1);
    p.bytes.extend(tail.bytes());
    Ok(p.bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::draw::{rect, Text};
    use crate::model::{Body, Item, Nib, Page, Point, Question};
    use crate::theme::INK;
    use std::path::PathBuf;

    fn folder(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("smartnotes-export-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// The decompressed streams of a PDF, including text content and images.
    fn streams(pdf: &[u8]) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        let mut at = 0;
        while let Some(i) = pdf[at..].windows(7).position(|w| w == b"stream\n") {
            let start = at + i + 7;
            let Some(j) = pdf[start..].windows(9).position(|w| w == b"endstream") else { break };
            if let Ok(bytes) = miniz_oxide::inflate::decompress_to_vec_zlib(&pdf[start..start + j]) {
                out.push(bytes);
            }
            at = start + j + 9;
        }
        out
    }

    fn text(pdf: &[u8]) -> String {
        streams(pdf).into_iter().filter_map(|b| String::from_utf8(b).ok()).collect::<Vec<_>>().join("\n")
    }

    fn note_with(text: &str) -> Note {
        let mut n = Note::blank(1, "export test", INK);
        n.items.push(Item::new(
            Body::Words { text: text.into(), size: 30.0, color: INK, look: Default::default(), ticks: 0 },
            rect(60.0, 100.0, 400.0, 120.0),
        ));
        n
    }

    #[test]
    fn math_symbols_use_the_pdf_symbol_font() {
        let dir = folder("math");
        let n = note_with("√x ≤ 2 ≥ 1 ≠ 3; 2² + π + θ");
        let bytes = pdf(&n, &Text::default(), false, &dir).unwrap();
        let content = text(&bytes);
        for (what, code) in [("radical", "\\326"), ("less-or-equal", "\\243"), ("greater-or-equal", "\\263"), ("not-equal", "\\271"), ("superscript", "\\262")] {
            assert!(content.contains(code), "{what} is missing from the content: {content}");
        }
        assert!(content.contains("/F3"), "symbol font is not selected: {content}");
        assert!(!content.contains('?'), "a math glyph became a question mark: {content}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn page_backgrounds_keep_their_order() {
        let dir = folder("background-order");
        let sheet = |r: u8, g: u8, b: u8| crate::store::Bitmap { w: 150, h: 200, rgba: [r, g, b, 255].repeat(150 * 200) };
        crate::store::save_picture(&dir, 1, &crate::store::on_page(&sheet(255, 0, 0))).unwrap();
        crate::store::save_picture(&dir, 2, &crate::store::on_page(&sheet(0, 0, 255))).unwrap();
        let mut n = Note::blank(3, "two pages", INK);
        n.pages = vec![Page { back: Some(1), starred: false }, Page { back: Some(2), starred: false }];
        let bytes = pdf(&n, &Text::default(), false, &dir).unwrap();
        let content = text(&bytes);
        assert_eq!(content.matches(" Do").count(), 2, "both background pages are drawn: {content}");
        assert!(content.contains("q 1128.00 0 0 -1500.00 0.00 1500.00 cm /I"), "the page background is not page-aligned: {content}");
        let ids: Vec<usize> = content.split("/I").skip(1).filter_map(|s| s.split(' ').next()?.parse().ok()).collect();
        assert_eq!(ids.len(), 2);
        assert!(ids[0] < ids[1], "page order is wrong: {ids:?}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn pen_ink_stays_vector_in_the_export() {
        let dir = folder("ink-vector");
        let mut n = note_with("");
        n.items.push(Item::ink(
            vec![Point { x: 80.0, y: 240.0, r: 2.0 }, Point { x: 140.0, y: 260.0, r: 2.0 }, Point { x: 200.0, y: 250.0, r: 2.0 }],
            Nib::Ball,
            INK,
        ));
        let bytes = pdf(&n, &Text::default(), false, &dir).unwrap();
        let content = text(&bytes);
        assert!(content.contains(" c S"), "pen ink was not written as a vector path: {content}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_missing_page_background_fails_the_export() {
        let dir = folder("missing-back");
        let mut n = Note::blank(2, "missing back", INK);
        n.pages[0].back = Some(9999);
        assert!(pdf(&n, &Text::default(), false, &dir).is_err());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn question_frames_are_not_drawn_in_the_default_pdf() {
        let dir = folder("frames");
        let mut n = note_with("answer");
        n.questions.push(Question { frame: rect(20.0, 20.0, 300.0, 100.0), alive: true, script: None, completed: false });
        let bytes = pdf(&n, &Text::default(), false, &dir).unwrap();
        let content = text(&bytes);
        assert!(!content.contains(" re S"), "a question frame reached the PDF: {content}");
        assert!(!content.contains("(1.) Tj"), "a question number reached the PDF: {content}");
        std::fs::remove_dir_all(dir).unwrap();
    }
}
