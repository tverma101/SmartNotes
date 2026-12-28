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
        'Γ' => 0x47,
        'Δ' => 0x44,
        'Θ' => 0x51,
        'Λ' => 0x4c,
        'Ξ' => 0x58,
        'Π' => 0x50,
        'Σ' => 0x53,
        'Φ' => 0x46,
        'Ψ' => 0x59,
        'Ω' => 0x57,
        '∴' => 0x5c,
        _ => return None,
    })
}

/// A character's code in WinAnsi, the encoding of the PDF's own fonts.
/// Between ASCII and Latin-1 it holds typographer's marks, in this order.
fn winansi_code(ch: char) -> Option<u8> {
    const MARKS: &str = "€\u{81}‚ƒ„…†‡ˆ‰Š‹Œ\u{8d}Ž\u{8f}\u{90}‘’“”•–—˜™š›œ\u{9d}žŸ";
    match ch {
        ' '..='~' | '\u{a0}'..='\u{ff}' => Some(ch as u8),
        '\u{80}'..='\u{9f}' => None,
        _ => MARKS.chars().position(|m| m == ch).map(|at| 0x80 + at as u8),
    }
}

/// Joiners, direction marks and emoji selectors: pasted text brings them
/// along, and they have nothing to print.
fn invisible(ch: char) -> bool {
    matches!(ch, '\u{200b}'..='\u{200f}' | '\u{202a}'..='\u{202e}' | '\u{2060}'..='\u{206f}' | '\u{fe00}'..='\u{fe0f}' | '\u{feff}')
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
            '−' => out.push('-'),
            'π' => out.push_str("pi"),
            _ if ch.is_whitespace() => out.push(' '),
            _ => match winansi_code(ch) {
                Some(code) => {
                    let _ = write!(out, "\\{code:03o}");
                }
                None => out.push('?'),
            },
        }
    }
    out.push(')');
}

/// Splits one line into runs of one font, each as the font's resource name
/// and the text as it is shown there. `glyphs` holds what [`embed_typed`]
/// embedded for the characters the PDF's own fonts lack.
fn segments<'a>(s: &str, face: Face, glyphs: &'a FaceGlyphs) -> Vec<(&'a str, String)> {
    let plain = if face == Face::SemiBold { "F2" } else { "F1" };
    let mut runs: Vec<(&str, String)> = Vec::new();
    for ch in s.chars().filter(|ch| !invisible(*ch)) {
        let font = match glyphs.get(&(face, ch)) {
            _ if symbol_code(ch).is_some() => "F3",
            Some((name, _)) => name,
            None => plain,
        };
        match runs.last_mut() {
            Some((last, run)) if *last == font => run.push(ch),
            _ => runs.push((font, ch.to_string())),
        }
    }
    for (font, run) in &mut runs {
        let mut shown = String::new();
        if *font == plain {
            words(&mut shown, run);
        } else if *font == "F3" {
            let codes: String = run.chars().filter_map(symbol_code).map(|code| format!("\\{code:03o}")).collect();
            let _ = write!(shown, "({codes})");
        } else {
            let codes: String = run.chars().map(|ch| format!("{:04X}", glyphs[&(face, ch)].1)).collect();
            let _ = write!(shown, "<{codes}>");
        }
        *run = shown;
    }
    runs
}

/// Embeds the app's text faces for the typed characters the PDF's own fonts
/// lack, such as Cyrillic or `x⁴`, and returns them as font resources. A note
/// without any embeds nothing.
fn embed_typed(p: &mut Pdf, n: &Note, text: &Text) -> (String, FaceGlyphs) {
    let (mut fonts, mut glyphs) = (String::new(), FaceGlyphs::new());
    for (face, name) in [(Face::Regular, "F4"), (Face::SemiBold, "F5")] {
        let lacks = |ch: &char| symbol_code(*ch).is_none() && winansi_code(*ch).is_none() && text.has_glyph(face, *ch);
        let typed = n.live_items().filter_map(|item| match &item.body {
            Body::Words { text, look, .. } if set::face(look) == face => Some(text),
            _ => None,
        });
        let chars: BTreeSet<char> = typed.flat_map(|text| text.chars()).filter(lacks).collect();
        if chars.is_empty() {
            continue;
        }
        let (obj, map) = embed_face(p, text, face, name, &chars);
        let _ = write!(fonts, "/{name} {obj} 0 R");
        glyphs.extend(map);
    }
    (fonts, glyphs)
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

    let (typed_fonts, typed_glyphs) = embed_typed(&mut p, n, text);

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
            if !used.contains(&obj) {
                used.push(obj);
            }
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
                    let face = set::face(look);
                    let c = seen(*color, paper);
                    let say = |out: &mut String, face: Face, x: f32, y: f32, c: Rgba, s: &str| {
                        let _ = write!(out, "{} rg BT 1 0 0 -1 {x:.2} {y:.2} Tm ", rgb_of(c));
                        for (font, run) in segments(s, face, &typed_glyphs) {
                            let _ = write!(out, "/{font} {:.2} Tf {run} Tj ", size * 0.96);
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
                            Mark::Number(n) => say(&mut out, face, left + size * 0.1, y + size, c, &format!("{n}.")),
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
                        say(&mut out, face, x, y + size, c, &r.text);
                        for (on, at) in [(look.under, 1.12), (look.strike || ticked, 0.68)] {
                            if on && r.w > 0.0 {
                                let y = y + size * at;
                                let _ = writeln!(out, "{} RG {:.2} w {x:.2} {y:.2} m {:.2} {y:.2} l S", rgb_of(c), size * 0.06, x + r.w);
                            }
                        }
                        if let Some(sum) = &r.sum {
                            say(&mut out, Face::SemiBold, x + r.w + size * 0.3, y + size, OK, sum);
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
                                    let _ = writeln!(out, "{} RG {w:.2} w {:.2} {:.2} m {:.2} {2:.2} l S", rgb_of(c), q[0], q[1] - top, q[0] + 0.01);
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
                "<</Type/Page/Parent 2 0 R/MediaBox[0 0 612 {:.2}]/Contents {content} 0 R/Resources<</Font<</F1 3 0 R/F2 4 0 R/F3 6 0 R{typed_fonts}>>/ExtGState<</M 5 0 R>>/XObject<<{x}>>>>>>",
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
        TrigDomainOnly { .. } | ImplicitDomainOnly { .. } => CleanMark::DomainOnly,
        Unsupported(_) => CleanMark::Grey,
        Premise => return None,
    })
}

/// A font's box, ascent and descent in thousandths of an em, for its PDF
/// descriptor.
fn font_box(b: &[u8]) -> Option<[i32; 6]> {
    let word = |at: usize| Some(u16::from_be_bytes(b.get(at..at + 2)?.try_into().ok()?));
    let table = |tag: &[u8]| {
        let entry = (0..word(4)? as usize).map(|i| 12 + i * 16).find(|&at| b.get(at..at + 4) == Some(tag))?;
        Some(u32::from_be_bytes(b.get(entry + 8..entry + 12)?.try_into().ok()?) as usize)
    };
    let (head, hhea) = (table(b"head")?, table(b"hhea")?);
    let em = word(head + 18)? as i32;
    let mut out = [head + 36, head + 38, head + 40, head + 42, hhea + 4, hhea + 6].map(|at| at as i32);
    for v in &mut out {
        *v = word(*v as usize)? as i16 as i32 * 1000 / em.max(1);
    }
    Some(out)
}

/// What a drawn glyph reads back as in extracted text: the dot operator
/// stands for the middle dot it was drawn for.
fn pdf_unicode(ch: char) -> u32 {
    match ch {
        '⋅' => 0xB7,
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

/// Where each character of an embedded face lives in the PDF: the font's
/// resource name and the glyph's code.
type FaceGlyphs = HashMap<(Face, char), (String, u16)>;

/// Embeds one face as a Type0 font keyed by glyph index (the codes in the
/// content stream are glyph ids), with a ToUnicode map so the text stays
/// selectable. Returns the font object and where its glyphs are.
fn embed_face(p: &mut Pdf, text: &Text, face: Face, name: &str, glyphs: &BTreeSet<char>) -> (usize, FaceGlyphs) {
    let bytes = face_bytes(face);
    let ps = match face {
        Face::Regular => "Geist-Regular",
        Face::SemiBold => "Geist-SemiBold",
        Face::Math => "KaTeX_Main-Regular",
        Face::MathItalic => "KaTeX_Math-Italic",
    };
    let [x0, y0, x1, y1, up, down] = font_box(bytes).unwrap_or([0, -250, 1000, 1000, 1000, -250]);
    let file = p.add(&format!("/Length1 {}", bytes.len()), Some(bytes));
    let desc = p.add(
        &format!("<</Type/FontDescriptor/FontName/{ps}/Flags 4/ItalicAngle 0/FontBBox[{x0} {y0} {x1} {y1}]/Ascent {up}/Descent {down}/CapHeight {up}/StemV 80/FontFile2 {file} 0 R>>"),
        None,
    );
    let mut ids: Vec<(u16, char)> = glyphs.iter().map(|&ch| (text.glyph_index(face, ch), ch)).filter(|(g, _)| *g != 0).collect();
    ids.sort();
    ids.dedup_by_key(|(g, _)| *g);
    let mut widths = String::new();
    for &(gid, ch) in &ids {
        let w = text.glyph_em(face, ch).map_or(1000, |g| (g.0 * 1000.0).round() as i32);
        let _ = write!(widths, "{gid} [{w}] ");
    }
    let cid = p.add(
        &format!("<</Type/Font/Subtype/CIDFontType2/BaseFont/{ps}/CIDToGIDMap/Identity/CIDSystemInfo<</Registry(Adobe)/Ordering(Identity)/Supplement 0>>/FontDescriptor {desc} 0 R/DW 1000/W[{widths}]>>"),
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
    let map = glyphs.iter().filter_map(|&ch| {
        let gid = text.glyph_index(face, ch);
        (gid != 0).then(|| ((face, ch), (name.to_string(), gid)))
    });
    (font, map.collect())
}

/// Embeds the faces these lines use, so the page matches the screen glyph
/// for glyph and its text stays selectable. Returns them as font resources,
/// named from F4 on.
fn embed_maths<'a>(p: &mut Pdf, text: &Text, lays: impl Iterator<Item = &'a crate::mathtext::Layout>) -> (String, FaceGlyphs) {
    let mut used: HashMap<Face, BTreeSet<char>> = HashMap::new();
    for g in lays.flat_map(|lay| &lay.glyphs) {
        used.entry(crate::mathtext::math_face(text, g.ch, g.italic)).or_default().insert(g.ch);
    }
    let (mut fonts, mut glyphs, mut next) = (String::new(), FaceGlyphs::new(), 4);
    for face in [Face::Math, Face::MathItalic, Face::Regular] {
        let Some(chars) = used.get(&face) else { continue };
        let name = format!("F{next}");
        next += 1;
        let (obj, map) = embed_face(p, text, face, &name, chars);
        let _ = write!(fonts, "/{name} {obj} 0 R");
        glyphs.extend(map);
    }
    (fonts, glyphs)
}

/// Encodes `s` as a PDF UTF-16BE hex string with BOM for `/ActualText`.
fn actual_text_hex(s: &str) -> String {
    let mut hex = String::with_capacity(4 + s.len() * 4);
    hex.push_str("FEFF");
    for unit in s.encode_utf16() {
        let _ = write!(hex, "{unit:04X}");
    }
    hex
}

/// Writes one typeset line from its left end and baseline, each glyph in
/// the face the screen draws it in, wrapped in `/ActualText` so PDF text
/// extractors and copy-paste recover the original line text.
/// `at` is the line's left end, its baseline and its letter size.
fn draw_maths(out: &mut String, text: &Text, lay: &crate::mathtext::Layout, fonts: &FaceGlyphs, [x, y, em]: [f32; 3], c: Rgba, actual: &str) {
    let span = !actual.is_empty() && !lay.glyphs.is_empty();
    if span {
        let _ = writeln!(out, "/Span <</ActualText <{}>>> BDC", actual_text_hex(actual));
    }
    for r in &lay.rules {
        let _ = writeln!(out, "{} RG {:.2} w {:.2} {:.2} m {:.2} {:.2} l S", rgb_of(c), r.thick * em, x + r.x1 * em, y + r.y1 * em, x + r.x2 * em, y + r.y2 * em);
    }
    for g in &lay.glyphs {
        let face = crate::mathtext::math_face(text, g.ch, g.italic);
        let Some((font, gid)) = fonts.get(&(face, g.ch)) else { continue };
        let _ = writeln!(out, "{} rg BT 1 0 0 -1 {:.2} {:.2} Tm /{font} {:.2} Tf <{gid:04X}> Tj ET", rgb_of(c), x + g.x * em, y + g.y * em, em * g.scale);
    }
    if span {
        out.push_str("EMC\n");
    }
}

/// One typeset question as a clean PDF: the worksheet crop first when the
/// question sits on a printed page, then each readable line typeset as
/// vector text with its verdict mark. None when no line can be typeset.
pub fn clean_copy_question(n: &Note, q: usize, text: &Text, dir: &Path) -> Option<Vec<u8>> {
    use crate::model::page_at;
    let frame = n.questions.get(q)?.frame;
    let texts = n.line_texts.get(&q)?;
    let states = n.line_states().get(&q);
    let mut rows: Vec<(&str, crate::mathtext::Layout, Option<CleanMark>)> = Vec::new();
    for (l, t) in texts.iter().enumerate() {
        let Some(lay) = crate::mathtext::layout(t, text) else { continue };
        let mark = states.and_then(|s| s.get(l)).and_then(clean_mark);
        rows.push((t.as_str(), lay, mark));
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

    // The lines are set in the same faces as on screen, embedded.
    let (maths, glyph_fonts) = embed_maths(&mut p, text, rows.iter().map(|(_, lay, _)| lay));
    let font_res = format!("/F1 3 0 R/F2 4 0 R{maths}");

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
        out.clear();
        let mut x = String::new();
        for o in used.drain(..) {
            let _ = write!(x, "/I{o} {o} 0 R");
        }
        pages.push(p.add(
            &format!("<</Type/Page/Parent 2 0 R/MediaBox[0 0 {W} {H}]/Contents {content} 0 R/Resources<</Font<<{font_res}>>/ExtGState<</M 5 0 R>>/XObject<<{x}>>>>>>"),
            None,
        ));
    };

    // The printed question itself, physically cropped to its box, above the typesetting.
    let k = page_at(frame.y + frame.h / 2.0);
    if let Some(back) = n.pages.get(k).and_then(|pg| pg.back) {
        if let Some(b) = store::picture(dir, back) {
            let page_top = page_rect(k).y;
            let fx0 = frame.x.clamp(0.0, PAGE_W);
            let fy0 = (frame.y - page_top).clamp(0.0, PAGE_H);
            let fx1 = frame.right().clamp(0.0, PAGE_W);
            let fy1 = (frame.bottom() - page_top).clamp(0.0, PAGE_H);
            let px0 = ((fx0 / PAGE_W) * b.w as f32).floor().max(0.0) as u32;
            let py0 = ((fy0 / PAGE_H) * b.h as f32).floor().max(0.0) as u32;
            let px1 = ((fx1 / PAGE_W) * b.w as f32).ceil().min(b.w as f32) as u32;
            let py1 = ((fy1 / PAGE_H) * b.h as f32).ceil().min(b.h as f32) as u32;
            if px1 > px0 && py1 > py0 && b.w > 0 && b.h > 0 {
                let (cw, ch) = (px1 - px0, py1 - py0);
                let mut flat = Vec::with_capacity((cw * ch * 3) as usize);
                for py in py0..py1 {
                    let row_start = (py * b.w + px0) as usize * 4;
                    let row_end = (py * b.w + px1) as usize * 4;
                    for c in b.rgba[row_start..row_end].as_chunks::<4>().0 {
                        for i in 0..3 {
                            flat.push((c[i] as u32 * c[3] as u32 / 255 + 255 - c[3] as u32) as u8);
                        }
                    }
                }
                let obj = p.add(&format!("/Type/XObject/Subtype/Image/Width {cw}/Height {ch}/ColorSpace/DeviceRGB/BitsPerComponent 8"), Some(&flat));
                let s = ((W - 2.0 * MARGIN) / frame.w).min(300.0 / frame.h).max(0.05);
                let rx0 = px0 as f32 / b.w as f32 * PAGE_W;
                let ry0 = py0 as f32 / b.h as f32 * PAGE_H;
                let rw = cw as f32 / b.w as f32 * PAGE_W;
                let rh = ch as f32 / b.h as f32 * PAGE_H;
                let dx = MARGIN + (rx0 - frame.x) * s;
                let dy = cursor + (ry0 - (frame.y - page_top)) * s;
                let (dw, dh) = (rw * s, rh * s);
                let _ = writeln!(out, "q {} {} {} {} re W n q {:.2} 0 0 {:.2} {:.2} {:.2} cm /I{obj} Do Q Q", MARGIN, cursor, frame.w * s, frame.h * s, dw, -dh, dx, dy + dh);
                used.push(obj);
                cursor += frame.h * s + 22.0;
            }
        }
    }

    for (actual, lay, mark) in &rows {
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
        draw_maths(&mut out, text, lay, &glyph_fonts, [MARGIN, baseline, em], seen(INK, PAPER), actual);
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

    /// Typed characters the screen shows are in the PDF too, never as `?`:
    /// marks WinAnsi has in the PDF's own font, the rest in the app's face.
    /// Only a note that needs that face carries it.
    #[test]
    fn typed_characters_survive_the_export() {
        let dir = folder("typed-characters");
        let t = Text::default();
        let of = |typed: &str| pdf(&note_with(typed), &t, false, &dir).unwrap();
        let fonts = |bytes: &[u8]| String::from_utf8_lossy(bytes).matches("/FontFile2").count();

        let marks = of("a — “b” … €5 • c’s –\t™ Ω Δ ∴");
        let content = text(&marks);
        assert!(content.contains("(a \\227 \\223b\\224 \\205 \\2005 \\225 c\\222s \\226 \\231 ) Tj"), "{content}");
        assert!(content.contains("(\\127) Tj") && content.contains("(\\104) Tj") && content.contains("(\\134) Tj"), "{content}");
        assert!(!content.contains('?'), "{content}");
        assert_eq!((fonts(&marks), fonts(&of("2x + 6 = 14, naïve"))), (0, 0), "nothing is embedded for these");
        let pasted = text(&of("\u{feff}2x\u{200b} + 6\u{200d} = 14\u{fe0f} ☃"));
        assert!(pasted.contains("(2x + 6 = 14 ?) Tj"), "nothing stands for what can't be seen: {pasted}");

        let cyrillic = of("Привет, x⁴");
        let content = text(&cyrillic);
        assert_eq!(fonts(&cyrillic), 1, "one face, once");
        let gid = |ch: char| format!("{:04X}", t.glyph_index(Face::Regular, ch));
        let word: String = "Привет".chars().map(gid).collect();
        assert!(content.contains(&format!("<{word}> Tj")), "{content}");
        assert!(content.contains(&format!("<{}> <2074>", gid('⁴'))), "the text can be copied out: {content}");
        assert!(content.contains("(, x) Tj"), "plain characters keep the PDF's own font: {content}");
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
        n.questions.push(Question { frame: rect(20.0, 20.0, 300.0, 100.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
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
        n.questions.push(Question { frame: rect(20.0, 20.0, 300.0, 100.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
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
        // The root is drawn from the embedded maths face, by glyph index,
        // not through the PDF Symbol font.
        let gid = Text::default().glyph_index(Face::Math, '√');
        assert!(gid != 0, "KaTeX Main has a root");
        assert!(content.contains(&format!("<{gid:04X}> Tj")), "the root glyph reached the PDF: {content}");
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

    /// The clean copy embeds the maths faces its lines use, and its text
    /// layer reads back what was typeset.
    #[test]
    fn clean_copy_embeds_the_maths_faces_and_text_reads_back() {
        let dir = folder("clean-copy-embed");
        let bytes = clean_copy_question(&clean_note(), 0, &Text::default(), &dir).expect("a clean copy");
        let raw = String::from_utf8_lossy(&bytes);
        assert!(raw.contains("/FontFile2"), "a font file is embedded");
        assert!(raw.contains("/Subtype/Type0"), "a Type0 font");
        assert!(raw.contains("/ToUnicode"), "a ToUnicode map");
        assert!((2..=3).contains(&raw.matches("/FontFile2").count()), "only the faces in use are embedded");
        let content = text(&bytes);
        let t = Text::default();
        let shown = |face: Face, ch: char, uni: u32| {
            let gid = t.glyph_index(face, ch);
            assert!(gid != 0, "{ch} has no glyph");
            assert!(content.contains(&format!("<{gid:04X}> <{uni:04X}>")), "{ch} maps to U+{uni:04X} in ToUnicode");
            assert!(content.contains(&format!("<{gid:04X}> Tj")), "{ch} is shown by index");
        };
        shown(Face::Math, '√', 0x221A);
        shown(Face::Math, '=', 0x3D);
        shown(Face::Math, '2', 0x32);
        shown(Face::MathItalic, 'x', 0x78);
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
        // Verify the embedded XObject is physically cropped smaller than the full 1504x2000 page.
        let pdf_str = String::from_utf8_lossy(&bytes);
        assert!(!pdf_str.contains("/Width 1504/Height 2000"), "clean copy must crop worksheet bitmap instead of embedding full page");
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn multi_page_clean_copy_clears_each_page_and_has_no_dangling_xobjects() {
        use crate::check::LineState;
        let dir = folder("clean-copy-multipage");
        let sheet = crate::store::Bitmap { w: 150, h: 200, rgba: [255, 255, 255, 255].repeat(150 * 200) };
        crate::store::save_picture(&dir, 9, &crate::store::on_page(&sheet)).unwrap();
        let mut n = clean_note();
        n.pages[0].back = Some(9);
        let many: Vec<String> = (1..=30).map(|i| format!("x = {i}")).collect();
        n.line_texts.insert(0, many);
        n.set_line_states(0, vec![LineState::Proven; 30]);
        let bytes = clean_copy_question(&n, 0, &Text::default(), &dir).expect("multi-page clean copy");
        let page_streams: Vec<String> = streams(&bytes)
            .into_iter()
            .filter_map(|b| String::from_utf8(b).ok())
            // The embedded fonts' ToUnicode maps are streams too; only page
            // content counts here.
            .filter(|s| !s.contains("begincmap"))
            .collect();
        assert!(page_streams.len() >= 2, "expected multiple pages, got {}", page_streams.len());
        assert!(page_streams[0].contains(" Do "), "page 1 draws the cropped worksheet");
        for (idx, s) in page_streams.iter().enumerate().skip(1) {
            assert!(!s.contains(" Do "), "page {} must not repeat page 1's XObject", idx + 1);
            assert_eq!(s.matches("q 1 0 0 -1 ").count(), 1, "page {} must start a fresh stream", idx + 1);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn graph_dots_keep_y_coordinate_and_duplicate_pictures_dedup_xobjects() {
        let dir = folder("dots-and-xobjects");
        let sheet = crate::store::Bitmap { w: 16, h: 16, rgba: [200, 100, 50, 255].repeat(16 * 16) };
        crate::store::save_picture(&dir, 11, &sheet).unwrap();
        let mut n = Note::blank(5, "graph and dup pic", INK);
        let b = rect(100.0, 200.0, 420.0, 340.0);
        let g = crate::model::Graph::of("y = x^2 - 1", INK, b).unwrap();
        n.items_mut().push(Item::new(Body::Graph(g), b));
        // Duplicate the same picture asset twice on one page.
        n.items_mut().push(Item::new(Body::Picture(11), rect(50.0, 50.0, 40.0, 40.0)));
        n.items_mut().push(Item::new(Body::Picture(11), rect(120.0, 50.0, 40.0, 40.0)));
        let bytes = pdf(&n, &Text::default(), false, &dir).unwrap();
        let content = text(&bytes);
        // Every zero-length dot stroke `x y m x2 y2 l S` must have matching y and y2.
        let mut dots_checked = 0;
        for line in content.lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.len() == 13 && parts[8] == "m" && parts[11] == "l" && parts[12] == "S" {
                let x1: f32 = parts[6].parse().unwrap();
                let y1: f32 = parts[7].parse().unwrap();
                let x2: f32 = parts[9].parse().unwrap();
                let y2: f32 = parts[10].parse().unwrap();
                if (x2 - x1 - 0.01).abs() < 0.005 {
                    assert!((y2 - y1).abs() < 0.02, "graph dot drew vertical stripe: {line}");
                    dots_checked += 1;
                }
            }
        }
        assert!(dots_checked > 0, "expected graph dot strokes in export");
        // /XObject<<...>> must not repeat /I{obj}.
        let pdf_str = String::from_utf8_lossy(&bytes);
        let xobj = pdf_str.split("/XObject<<").nth(1).unwrap().split(">>").next().unwrap();
        assert_eq!(xobj.matches("/I").count(), 1, "duplicate XObject keys emitted: {xobj}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn clean_copy_maths_emits_actual_text_spans() {
        let dir = folder("actual-text");
        let lines = vec![
            "1/2 + x^2 = 3".to_string(),
            "√(x+1) = 2".to_string(),
            "lim_{x→0} sin(x)/x = 1".to_string(),
        ];
        let mut n = Note::blank(6, "actual-text", INK);
        n.questions.push(crate::model::Question {
            frame: rect(20.0, 20.0, 500.0, 200.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
            auto: false,
        });
        n.line_texts.insert(0, lines.clone());
        let bytes = clean_copy_question(&n, 0, &Text::default(), &dir).expect("clean copy pdf");
        let content = text(&bytes);
        for line in &lines {
            let expected = format!("/Span <</ActualText <{}>>> BDC", actual_text_hex(line));
            assert!(content.contains(&expected), "missing ActualText span for {line}: {content}");
        }
        assert!(content.contains("EMC\n"));
        // Verify with poppler's pdftotext when installed locally.
        if let Ok(output) = std::process::Command::new("pdftotext").arg("-").arg("-").stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).spawn().and_then(|mut child| {
            use std::io::Write as _;
            child.stdin.as_mut().unwrap().write_all(&bytes)?;
            child.wait_with_output()
        }) {
            if output.status.success() {
                let extracted = String::from_utf8_lossy(&output.stdout);
                for line in &lines {
                    assert!(extracted.contains(line.as_str()), "pdftotext missing {line:?} in {extracted:?}");
                }
            }
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
}
