//! Saves a note as a PDF. Ink stays sharp because it is drawn, not pictured.
use crate::draw::{face_bytes, Face, Rect, Text};
use crate::graph::Drawn;
use crate::model::{page_rect, Body, Id, Nib, Note, Point, Template, PAGE_H, PAGE_W};
use crate::paper::{ruling, RULE};
use crate::store;
use crate::theme::*;
use crate::words::{self as set, Mark, LEAD};
use std::collections::{BTreeSet, HashMap};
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
    p.add("<</BM/Multiply>>", None);
    // F3 carries radical, comparison and Greek glyphs that WinAnsi lacks.
    p.add("<</Type/Font/Subtype/Type1/BaseFont/Symbol>>", None);
    // Highlighter on dark paper. A worksheet's page is light in any note.
    let glow = p.add("<</BM/Lighten/CA 0.4>>", None);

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

    let mut pages = Vec::new();
    for (i, page) in n.pages.iter().enumerate() {
        let top = page_rect(i).y;
        let paper = n.paper_at(top);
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
        let marker = if dark(paper) { glow } else { 5 };
        let mut x = String::new();
        for o in used {
            let _ = write!(x, "/I{o} {o} 0 R");
        }
        pages.push(p.add(
            &format!(
                "<</Type/Page/Parent 2 0 R/MediaBox[0 0 612 {:.2}]/Contents {content} 0 R/Resources<</Font<</F1 3 0 R/F2 4 0 R/F3 6 0 R>>/ExtGState<</M {marker} 0 R>>/XObject<<{x}>>>>>>",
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

/// A line's verdict mark on the clean copy, matching the screen exactly:
/// green means proven right only, red means wrong or carried by a wrong
/// line, a yellow diamond means true wherever both sides are defined but
/// the written domains differ, grey dashes an unsure line, and a premise
/// takes no mark at all.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CleanMark {
    Right,
    Wrong,
    DomainOnly,
    Grey,
}

fn clean_mark(state: &crate::check::LineState) -> Option<CleanMark> {
    use crate::check::LineState::*;
    Some(match state {
        Proven | Recovered | Given | Unit | Application | Probability | Stats | Discrete | LongDivision | Integral { .. } | Definite | Improper { .. } | Area | Series { .. } | Limit { .. } | Derivative { .. } | Trig { .. } => CleanMark::Right,
        Wrong { .. } | Carried { .. } => CleanMark::Wrong,
        TrigDomainOnly { .. } => CleanMark::DomainOnly,
        Unsupported(_) => CleanMark::Grey,
        Premise => return None,
    })
}

/// Big-endian reads from a font file, for the few tables a PDF font
/// descriptor needs.
fn be_u16(b: &[u8], at: usize) -> Option<u16> {
    Some(u16::from_be_bytes([*b.get(at)?, *b.get(at + 1)?]))
}

fn be_i16(b: &[u8], at: usize) -> Option<i16> {
    be_u16(b, at).map(|v| v as i16)
}

/// Where a table starts in a font file.
fn ttf_table(b: &[u8], tag: &[u8; 4]) -> Option<usize> {
    let n = be_u16(b, 4)? as usize;
    for i in 0..n {
        let rec = 12 + i * 16;
        if b.get(rec..rec + 4)? == tag {
            return be_u16(b, rec + 8).map(|v| v as usize);
        }
    }
    None
}

/// The PostScript name (nameID 6) a font calls itself, for its PDF
/// BaseFont.
fn ttf_postscript_name(b: &[u8]) -> Option<String> {
    let off = ttf_table(b, b"name")?;
    let count = be_u16(b, off + 2)? as usize;
    let strings = off + be_u16(b, off + 4)? as usize;
    let mut best: Option<(u8, String)> = None;
    for i in 0..count {
        let rec = off + 6 + i * 12;
        let (Some(platform), Some(name_id), Some(len), Some(soff)) = (
            be_u16(b, rec),
            be_u16(b, rec + 6),
            be_u16(b, rec + 8),
            be_u16(b, rec + 10),
        ) else {
            continue;
        };
        if name_id != 6 {
            continue;
        }
        let Some(slice) = b.get(strings + soff as usize..strings + soff as usize + len as usize) else {
            continue;
        };
        let text = if platform == 3 {
            let units: Vec<u16> = slice.chunks(2).filter_map(|c| <[u8; 2]>::try_from(c).ok()).map(u16::from_be_bytes).collect();
            match String::from_utf16(&units) {
                Ok(t) => t,
                Err(_) => continue,
            }
        } else if platform == 1 {
            slice.iter().map(|&c| c as char).collect()
        } else {
            continue;
        };
        let priority = if platform == 3 { 0 } else { 1 };
        if best.as_ref().is_none_or(|(p, _)| priority < *p) {
            best = Some((priority, text));
        }
    }
    best.map(|(_, t)| t)
}

/// Units per em, bounding box, ascent and descent, in font units.
fn ttf_metrics(b: &[u8]) -> Option<(f32, i32, i32, i32, i32, i32, i32)> {
    let head = ttf_table(b, b"head")?;
    let hhea = ttf_table(b, b"hhea")?;
    Some((
        be_u16(b, head + 18)? as f32,
        be_i16(b, head + 36)? as i32,
        be_i16(b, head + 38)? as i32,
        be_i16(b, head + 40)? as i32,
        be_i16(b, head + 42)? as i32,
        be_i16(b, hhea + 4)? as i32,
        be_i16(b, hhea + 6)? as i32,
    ))
}

/// The advance of one glyph, in font units.
fn ttf_advance(b: &[u8], gid: u16) -> Option<u16> {
    let hhea = ttf_table(b, b"hhea")?;
    let hmtx = ttf_table(b, b"hmtx")?;
    let n = be_u16(b, hhea + 34)? as usize;
    if n == 0 {
        return None;
    }
    be_u16(b, hmtx + (gid as usize).min(n - 1) * 4)
}

/// What a drawn glyph reads back as in extracted text: the dot
/// operator stands for the middle dot it was drawn for, and the not
/// overlay (a private-use glyph) reads as the combining slash that
/// completes a `≠`.
fn pdf_unicode(ch: char) -> u32 {
    match ch {
        '⋅' => 0xB7,
        '\u{E020}' => 0x338,
        _ => ch as u32,
    }
}

fn utf16_hex(cp: u32) -> String {
    if cp <= 0xFFFF {
        format!("{cp:04X}")
    } else {
        let v = cp - 0x10000;
        format!("{:04X}{:04X}", 0xD800 + (v >> 10), 0xDC00 + (v & 0x3FF))
    }
}

/// Embeds one face as a Type0 font keyed by glyph index (the codes in
/// the content stream are glyph ids), with a ToUnicode map so the text
/// stays selectable. Returns the font object and where each character
/// lives: resource `name` and glyph code.
/// Where each character of an embedded face lives in the PDF:
/// resource name and glyph code.
type FaceGlyphs = HashMap<(Face, char), (String, u16)>;

fn embed_face(p: &mut Pdf, text: &Text, face: Face, name: &str, glyphs: &BTreeSet<char>) -> (usize, FaceGlyphs) {
    let bytes = face_bytes(face);
    let fallback = match face {
        Face::Regular => "Geist-Regular",
        Face::SemiBold => "Geist-SemiBold",
        Face::Math => "KaTeX_Main-Regular",
        Face::MathItalic => "KaTeX_Math-Italic",
        Face::MathSize1 => "KaTeX_Size1-Regular",
        Face::MathSize2 => "KaTeX_Size2-Regular",
        Face::MathSize3 => "KaTeX_Size3-Regular",
        Face::MathSize4 => "KaTeX_Size4-Regular",
    };
    let ps: String = ttf_postscript_name(bytes)
        .unwrap_or_else(|| fallback.to_string())
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || "-_.+".contains(c) { c } else { '-' })
        .collect();
    let (upem, x0, y0, x1, y1, asc, desc) = ttf_metrics(bytes).unwrap_or((1000.0, 0, -200, 1000, 900, 800, -200));
    let scaled = |v: i32| (v as f32 * 1000.0 / upem).round() as i32;
    let file = p.add(&format!("/Length1 {}", bytes.len()), Some(bytes));
    let desc_obj = p.add(
        &format!(
            "<</Type/FontDescriptor/FontName/{ps}/Flags 32/FontBBox[{},{},{},{}]/Ascent {}/Descent {}/CapHeight {}/StemV 80/FontFile2 {file} 0 R>>",
            scaled(x0),
            scaled(y0),
            scaled(x1),
            scaled(y1),
            scaled(asc),
            scaled(desc),
            scaled(asc)
        ),
        None,
    );
    let mut ids: Vec<(u16, char)> = glyphs.iter().map(|&ch| (text.glyph_index(face, ch), ch)).filter(|(g, _)| *g != 0).collect();
    ids.sort();
    let mut widths = String::new();
    for &(gid, _) in &ids {
        let w = ttf_advance(bytes, gid).map(|a| scaled(a as i32)).unwrap_or(1000);
        let _ = write!(widths, "{gid} [{w}] ");
    }
    let cid = p.add(
        &format!("<</Type/Font/Subtype/CIDFontType2/BaseFont/{ps}/CIDSystemInfo<</Registry(Adobe)/Ordering(Identity)/Supplement 0>>/FontDescriptor {desc_obj} 0 R/DW 1000/W[{widths}]>>"),
        None,
    );
    let mut cmap = String::from("/CIDInit /ProcSet findresource begin\n12 dict begin\nbegincmap\n/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def\n/CMapName /Adobe-Identity-UCS def\n/CMapType 2 def\n1 begincodespacerange\n<0000> <FFFF>\nendcodespacerange\n");
    for chunk in ids.chunks(100) {
        let _ = writeln!(cmap, "{} beginbfchar", chunk.len());
        for &(gid, ch) in chunk {
            let _ = writeln!(cmap, "<{gid:04X}> <{}>", utf16_hex(pdf_unicode(ch)));
        }
        cmap.push_str("endbfchar\n");
    }
    cmap.push_str("endcmap\nCMapName currentdict /CMap defineresource pop\nend\nend\n");
    let tu = p.add("", Some(cmap.as_bytes()));
    let font = p.add(&format!("<</Type/Font/Subtype/Type0/BaseFont/{ps}/Encoding/Identity-H/DescendantFonts[{cid} 0 R]/ToUnicode {tu} 0 R>>"), None);
    (font, ids.into_iter().map(|(gid, ch)| ((face, ch), (name.to_string(), gid))).collect())
}

/// One typeset question as a clean PDF: the worksheet crop first when the
/// question sits on a printed page, then each readable line typeset as
/// vector text with its verdict mark. None when no line can be typeset.
pub fn clean_copy_question(n: &Note, q: usize, text: &Text, dir: &Path) -> Option<Vec<u8>> {
    use crate::model::page_at;
    let frame = n.questions.get(q)?.frame;
    let texts = n.line_texts.get(&q)?;
    let states = n.line_states().get(&q);
    let mut rows: Vec<(crate::mathtext::Layout, Option<CleanMark>)> = Vec::new();
    for (l, t) in texts.iter().enumerate() {
        let Some(lay) = crate::mathtext::layout(t, text) else { continue };
        let mark = states.and_then(|s| s.get(l)).and_then(clean_mark);
        rows.push((lay, mark));
    }
    if rows.is_empty() {
        return None;
    }
    let mut p = Pdf { bytes: b"%PDF-1.7\n%\xe2\xe3\xcf\xd3\n".to_vec(), offsets: Vec::new() };
    p.add("<</Type/Catalog/Pages 2 0 R>>", None);
    p.offsets.push(0);
    p.add("<</Type/Font/Subtype/Type1/BaseFont/Helvetica/Encoding/WinAnsiEncoding>>", None);
    p.add("<</Type/Font/Subtype/Type1/BaseFont/Helvetica-Bold/Encoding/WinAnsiEncoding>>", None);
    p.add("<</BM/Multiply>>", None);
    p.add("<</Type/Font/Subtype/Type1/BaseFont/Symbol>>", None);

    // The faces these lines actually use, embedded whole, so the copy
    // matches the screen glyph for glyph and its text stays selectable.
    let mut used_faces: HashMap<Face, BTreeSet<char>> = HashMap::new();
    for (lay, _) in &rows {
        for g in &lay.glyphs {
            used_faces.entry(g.face).or_default().insert(g.ch);
        }
    }
    let mut glyph_fonts: HashMap<(Face, char), (String, u16)> = HashMap::new();
    let mut font_res = String::from("/F1 3 0 R/F2 4 0 R");
    let mut next_font = 4;
    for face in [Face::Math, Face::MathItalic, Face::MathSize1, Face::MathSize2, Face::MathSize3, Face::MathSize4, Face::Regular, Face::SemiBold] {
        let Some(chars) = used_faces.get(&face) else { continue };
        let name = format!("F{next_font}");
        next_font += 1;
        let (obj, map) = embed_face(&mut p, text, face, &name, chars);
        let _ = write!(font_res, "/{name} {obj} 0 R");
        glyph_fonts.extend(map);
    }

    const W: f32 = 612.0;
    const H: f32 = 792.0;
    const MARGIN: f32 = 40.0;
    let mut pages: Vec<usize> = Vec::new();
    let mut used: Vec<usize> = Vec::new();
    let mut out = format!("q 1 0 0 -1 0 {H} cm 1 J 1 j\n");
    let mut cursor = MARGIN;
    let new_page = |p: &mut Pdf, out: &mut String, pages: &mut Vec<usize>, used: &mut Vec<usize>| {
        out.push_str("Q\n");
        let content = p.add("", Some(out.as_bytes()));
        let mut x = String::new();
        for o in used.drain(..) {
            let _ = write!(x, "/I{o} {o} 0 R");
        }
        pages.push(p.add(
            &format!("<</Type/Page/Parent 2 0 R/MediaBox[0 0 {W} {H}]/Contents {content} 0 R/Resources<</Font<<{font_res}>>/ExtGState<</M 5 0 R>>/XObject<<{x}>>>>>>"),
            None,
        ));
    };

    // The printed question itself, cropped to its box, above the typesetting.
    let k = page_at(frame.y + frame.h / 2.0);
    if let Some(back) = n.pages.get(k).and_then(|pg| pg.back) {
        if let Some(b) = store::picture(dir, back) {
            let flat: Vec<u8> = b.rgba.chunks(4).flat_map(|c| [0, 1, 2].map(|i| (c[i] as u32 * c[3] as u32 / 255 + 255 - c[3] as u32) as u8)).collect();
            let obj = p.add(&format!("/Type/XObject/Subtype/Image/Width {}/Height {}/ColorSpace/DeviceRGB/BitsPerComponent 8", b.w, b.h), Some(&flat));
            let s = ((W - 2.0 * MARGIN) / frame.w).min(300.0 / frame.h).max(0.05);
            let (iw, ih) = (PAGE_W * s, PAGE_H * s);
            let (ox, oy) = (MARGIN - frame.x * s, cursor - (frame.y - page_rect(k).y) * s);
            let _ = writeln!(out, "q {} {} {} {} re W n q {:.2} 0 0 {:.2} {:.2} {:.2} cm /I{obj} Do Q Q", MARGIN, cursor, frame.w * s, frame.h * s, iw, -ih, ox, oy + ih);
            used.push(obj);
            cursor += frame.h * s + 22.0;
        }
    }

    for (lay, mark) in &rows {
        // Fit the whole line across the page, however small that makes
        // it: a page cannot pan, and a clipped line would be a copy that
        // silently drops part of what was checked.
        let em = (26.0f32).min((W - 2.0 * MARGIN - 30.0) / lay.width.max(0.01));
        let row = (lay.ascent + lay.descent) * em + 16.0;
        if cursor + row > H - MARGIN && cursor > MARGIN {
            new_page(&mut p, &mut out, &mut pages, &mut used);
            out.push_str(&format!("q 1 0 0 -1 0 {H} cm 1 J 1 j\n"));
            cursor = MARGIN;
        }
        let baseline = cursor + lay.ascent * em;
        for r in &lay.rules {
            let _ = writeln!(out, "{} RG {:.2} w {:.2} {:.2} m {:.2} {:.2} l S", rgb_of(seen(INK, PAPER)), r.thick * em, MARGIN + r.x1 * em, baseline + r.y1 * em, MARGIN + r.x2 * em, baseline + r.y2 * em);
        }
        for g in &lay.glyphs {
            // Each glyph's face was embedded above from these very
            // rows, and the code shown is its glyph index in that face.
            let Some((font, gid)) = glyph_fonts.get(&(g.face, g.ch)) else { continue };
            let _ = writeln!(out, "{} rg BT 1 0 0 -1 {:.2} {:.2} Tm /{font} {:.2} Tf <{gid:04X}> Tj ET", rgb_of(seen(INK, PAPER)), MARGIN + g.x * em, baseline + g.y * em, em * g.scale);
        }
        if let Some(mark) = mark {
            let (mx, my) = (W - MARGIN - 16.0, baseline - (lay.ascent - lay.descent) / 2.0 * em);
            match mark {
                CleanMark::Right => {
                    let _ = write!(out, "{} RG 2.2 w", rgb_of(OK));
                    let _ = writeln!(out, " {:.2} {:.2} m {:.2} {:.2} l {:.2} {:.2} l S", mx, my + 2.0, mx + 4.0, my + 7.0, mx + 12.0, my - 4.0);
                }
                CleanMark::Wrong => {
                    let _ = write!(out, "{} RG 2.2 w", rgb_of(BAD));
                    let _ = writeln!(out, " {:.2} {:.2} m {:.2} {:.2} l S {:.2} {:.2} m {:.2} {:.2} l S", mx, my - 5.0, mx + 11.0, my + 6.0, mx, my + 6.0, mx + 11.0, my - 5.0);
                }
                CleanMark::DomainOnly => {
                    let _ = write!(out, "{} RG 2.2 w", rgb_of(YELLOW));
                    let _ = writeln!(
                        out,
                        " {:.2} {:.2} m {:.2} {:.2} l {:.2} {:.2} l {:.2} {:.2} l h S",
                        mx + 5.5, my - 5.0, mx + 11.0, my + 1.0, mx + 5.5, my + 7.0, mx, my + 1.0
                    );
                }
                CleanMark::Grey => {
                    let _ = writeln!(out, "{} RG 2.2 w {:.2} {:.2} m {:.2} {:.2} l S", rgb_of(seen(IDLE, PAPER)), mx, my + 1.0, mx + 11.0, my + 1.0);
                }
            }
        }
        cursor += row;
    }
    new_page(&mut p, &mut out, &mut pages, &mut used);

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
    Some(p.bytes)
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
        n.items_mut().push(Item::new(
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
        n.pages = vec![Page { back: Some(1), starred: false, text: None }, Page { back: Some(2), starred: false, text: None }];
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
        n.items_mut().push(Item::ink(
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
        n.questions.push(Question { frame: rect(20.0, 20.0, 300.0, 100.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
        let bytes = pdf(&n, &Text::default(), false, &dir).unwrap();
        let content = text(&bytes);
        assert!(!content.contains(" re S"), "a question frame reached the PDF: {content}");
        assert!(!content.contains("(1.) Tj"), "a question number reached the PDF: {content}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    fn clean_note() -> Note {
        use crate::check::LineState;
        use crate::math::{Counterexample, Rational};
        let mut n = Note::blank(4, "clean copy", INK);
        n.questions.push(Question { frame: rect(20.0, 20.0, 300.0, 100.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
        n.line_texts.insert(
            0,
            vec![
                "1/2".into(),
                "sqrt(x+1)=2".into(),
                "x+1".into(),
                "x=2".into(),
            ],
        );
        n.set_line_states(
            0,
            vec![
                LineState::Premise,
                LineState::Wrong { counterexample: Counterexample::x(Rational::from_int(1)) },
                LineState::Unsupported(crate::math::StepError::NoEquals),
                LineState::Proven,
            ],
        );
        n
    }

    #[test]
    fn clean_copy_typesets_lines_as_vector_text() {
        let dir = folder("clean-copy");
        let bytes = clean_copy_question(&clean_note(), 0, &Text::default(), &dir).expect("a clean copy");
        assert!(bytes.starts_with(b"%PDF"), "not a PDF: {bytes:?}");
        let content = text(&bytes);
        // The root is drawn from the embedded maths face, by glyph
        // index, not through the PDF Symbol font.
        let gid = Text::default().glyph_index(Face::Math, '√');
        assert!(content.contains(&format!("<{gid:04X}>")), "the root glyph reached the PDF: {content}");
        assert!(!content.contains("\\326"), "the Symbol-font root code is gone: {content}");
        assert!(content.contains(" l S"), "the fraction bar is a drawn rule: {content}");
        assert!(!content.contains("(?)"), "a glyph became a question mark: {content}");
        assert!(!content.contains("/I"), "no picture belongs in a plain clean copy: {content}");
        // The fraction bar, the root's vinculum, one cross, one grey dash
        // and one check. The premise line takes no mark, as on screen.
        assert_eq!(content.matches(" RG ").count(), 5, "bar, vinculum, cross, dash and check strokes: {content}");
        assert_eq!(content.matches(&format!("{} RG", rgb_of(OK))).count(), 1, "one green check: {content}");
        assert_eq!(content.matches(&format!("{} RG", rgb_of(BAD))).count(), 1, "one red cross: {content}");
        assert_eq!(content.matches(&format!("{} RG", rgb_of(seen(IDLE, PAPER)))).count(), 1, "one grey dash: {content}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// Every line state maps to the mark the screen shows for it: green
    /// only for proven lines, red for wrong and carried, grey for unsure,
    /// and nothing for a premise.
    #[test]
    fn clean_marks_match_the_screen_state_by_state() {
        use crate::check::LineState;
        use crate::math::{
            Continuity, Counterexample, DerivativeDomain, ImproperVerdict, LimitValue, Rational, SeriesResult, StepError, TrigProof,
        };
        let one = Rational::from_int(1);
        let wrong = Counterexample::x(one);
        let cases: Vec<(LineState, Option<CleanMark>)> = vec![
            (LineState::Premise, None),
            (LineState::Proven, Some(CleanMark::Right)),
            (LineState::Wrong { counterexample: wrong.clone() }, Some(CleanMark::Wrong)),
            (LineState::Carried { root: 0, counterexample: wrong }, Some(CleanMark::Wrong)),
            (LineState::Recovered, Some(CleanMark::Right)),
            (
                LineState::Limit { value: LimitValue::Finite(one), continuity: Continuity::ContinuousAt(Rational::ZERO) },
                Some(CleanMark::Right),
            ),
            (LineState::Derivative { domain: DerivativeDomain::AllReals }, Some(CleanMark::Right)),
            (LineState::Trig { proof: TrigProof::Identity { exclusions: false } }, Some(CleanMark::Right)),
            (LineState::Unit, Some(CleanMark::Right)),
            (LineState::Application, Some(CleanMark::Right)),
            (
                LineState::Integral { family: false, domain: DerivativeDomain::AllReals },
                Some(CleanMark::Right),
            ),
            (LineState::Definite, Some(CleanMark::Right)),
            (LineState::Improper { verdict: ImproperVerdict::Diverges }, Some(CleanMark::Right)),
            (LineState::Area, Some(CleanMark::Right)),
            (LineState::Series { result: SeriesResult::FiniteSum { value: one } }, Some(CleanMark::Right)),
            (LineState::Given, Some(CleanMark::Right)),
            (LineState::Probability, Some(CleanMark::Right)),
            (LineState::Stats, Some(CleanMark::Right)),
            (LineState::Discrete, Some(CleanMark::Right)),
            (LineState::Unsupported(StepError::NoEquals), Some(CleanMark::Grey)),
            (
                crate::check::check(&["tan(x)cos(x) = sin(x)"]).lines[0].clone(),
                Some(CleanMark::DomainOnly),
            ),
        ];
        for (state, want) in &cases {
            assert_eq!(clean_mark(state).as_ref(), want.as_ref(), "{state:?}");
        }
    }

    /// A page cannot pan, so a long line shrinks until all of it fits
    /// between the margins rather than running off the right edge.
    #[test]
    fn a_long_line_fits_across_the_clean_copy_page() {
        use crate::check::LineState;
        let dir = folder("clean-copy-long");
        let mut n = clean_note();
        n.line_texts.insert(0, vec![format!("{}=110", vec!["1"; 110].join("+"))]);
        n.set_line_states(0, vec![LineState::Premise]);
        let bytes = clean_copy_question(&n, 0, &Text::default(), &dir).expect("a clean copy");
        let content = text(&bytes);
        let xs: Vec<f32> = content
            .split(" Tm")
            .filter_map(|chunk| {
                let mut words = chunk.rsplit(' ');
                words.next()?;
                words.next()?.parse().ok()
            })
            .collect();
        assert!(xs.len() > 100, "every glyph is placed: {}", xs.len());
        assert!(xs.iter().all(|&x| (40.0..612.0 - 40.0).contains(&x)), "a glyph left the page: {xs:?}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// The clean copy embeds the maths faces its lines use (and no
    /// others), and its text layer reads back what was typeset.
    #[test]
    fn clean_copy_embeds_the_maths_faces_and_text_reads_back() {
        let dir = folder("clean-copy-embed");
        let mut n = clean_note();
        n.line_texts.insert(
            0,
            vec![
                "sqrt(θ)=π".into(),
                "∫_0^1 x^2 dx ≠ 0".into(),
                "a·b ≤ 2".into(),
            ],
        );
        use crate::check::LineState;
        n.set_line_states(0, vec![LineState::Premise, LineState::Premise, LineState::Premise]);
        let bytes = clean_copy_question(&n, 0, &Text::default(), &dir).expect("a clean copy");
        let raw = String::from_utf8_lossy(&bytes);
        assert!(raw.contains("/FontFile2"), "a font file is embedded: {raw:.200}");
        assert!(raw.contains("/Subtype/Type0"), "a Type0 font: {raw:.200}");
        assert!(raw.contains("/ToUnicode"), "a ToUnicode map: {raw:.200}");
        // Math (digits, root), Math-Italic (θ, x) and Size2 (∫) are
        // used here; the other faces stay out of the file.
        assert_eq!(raw.matches("/FontFile2").count(), 3, "only the used faces are embedded");
        // Every used glyph is shown by glyph index and reads back
        // through its face's ToUnicode map. (The app's worksheet
        // extractor refuses flipped text matrices outright; ordinary
        // readers extract these lines through the map.)
        let content = text(&bytes);
        let t = Text::default();
        let shown = |face: Face, ch: char, uni: u32| {
            let gid = t.glyph_index(face, ch);
            assert!(gid != 0, "{ch} has no glyph in {face:?}");
            assert!(content.contains(&format!("<{gid:04X}> <{uni:04X}>")), "{ch} maps to U+{uni:04X} in ToUnicode: {content:.400}");
            assert!(content.contains(&format!("<{gid:04X}> Tj")), "{ch} is shown by index: {content:.400}");
        };
        shown(Face::Math, '√', 0x221A);
        shown(Face::MathItalic, 'θ', 0x3B8);
        shown(Face::MathItalic, 'π', 0x3C0);
        shown(Face::MathSize2, '∫', 0x222B);
        // The dot operator reads back as the middle dot it stands
        // for, and the not overlay as the combining slash completing ≠.
        shown(Face::Math, '⋅', 0xB7);
        shown(Face::Math, '=', 0x3D);
        shown(Face::Math, '\u{E020}', 0x338);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn clean_copy_refuses_when_nothing_read() {
        let dir = folder("clean-copy-none");
        let mut n = clean_note();
        n.line_texts.clear();
        assert!(clean_copy_question(&n, 0, &Text::default(), &dir).is_none());
        n.line_texts.insert(0, vec!["(bad".into()]);
        assert!(clean_copy_question(&n, 0, &Text::default(), &dir).is_none(), "an unlayoutable line alone exports nothing");
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn clean_copy_puts_the_worksheet_crop_first() {
        let dir = folder("clean-copy-crop");
        let sheet = crate::store::Bitmap { w: 150, h: 200, rgba: [255, 255, 255, 255].repeat(150 * 200) };
        crate::store::save_picture(&dir, 7, &crate::store::on_page(&sheet)).unwrap();
        let mut n = clean_note();
        n.pages[0].back = Some(7);
        let bytes = clean_copy_question(&n, 0, &Text::default(), &dir).expect("a clean copy");
        let content = text(&bytes);
        let clip = content.find(" re W n").expect("the crop is clipped to the question");
        let text = content.find(" Tj").expect("typeset text follows");
        assert!(clip < text, "the crop comes before the typeset lines: {content}");
        assert!(content.contains("/I"), "the worksheet picture is drawn: {content}");
        std::fs::remove_dir_all(dir).unwrap();
    }
}
