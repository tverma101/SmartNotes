//! Exact text from a born-digital PDF's own text layer.
//!
//! A printed premise may only ever be built from this: glyphs the file
//! itself maps to Unicode, at positions the file itself states. Nothing
//! here OCRs, guesses a width it does not know, or reads invisible text.
//! A show (one `Tj`/`TJ` operation) is verified only when every glyph
//! decoded exactly, its width is known, the text is not rotated, mirrored
//! or invisibly rendered, and the page is not rotated. A row is kept only
//! when its verified shows do not overlap, hold no wide column-like gap,
//! and no unverified show sits on the same baseline inside it. Anything
//! else on the page simply yields no premise; the picture still imports.
//!
//! Supported subset, fail-closed outside it: classic and cross-reference
//! stream files (via `lopdf`, MIT, pure Rust), `FlateDecode` content
//! streams, simple fonts decoded through a complete `ToUnicode` CMap or an
//! explicit `WinAnsiEncoding`/`Differences` encoding, and CID fonts only
//! with a `ToUnicode` CMap. Rotated pages, non-unit `UserUnit`, vertical
//! writing, horizontal scaling other than 100%, and encrypted files yield
//! no verified rows.

use crate::draw::{rect, Rect};
use crate::model::{PAGE_H, PAGE_W};
use std::collections::HashMap;
use std::rc::Rc;

const MAX_BYTES: usize = 64 * 1024 * 1024;
const MAX_STREAM: usize = 16 * 1024 * 1024;
const MAX_SHOWS: usize = 20_000;
const MAX_SPANS: usize = 2_000;
const MAX_SHOW_CHARS: usize = 4_096;
const MAX_ARRAY_DEPTH: usize = 64;
/// A gap this wide between shows on one baseline reads as two columns:
/// the row's reading order cannot be proven, so the row is dropped.
const COLUMN_GAP: f32 = 120.0;

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

fn put(h: &mut u64, v: u64) {
    *h ^= v;
    *h = h.wrapping_mul(FNV_PRIME);
}

/// One verified printed row, in PDF points (origin at the page box's
/// bottom-left, y up). `region` covers the glyphs' advance width and a
/// generous ascent/descent band around the baseline.
#[derive(Clone, Debug, PartialEq)]
pub struct ExtractedSpan {
    pub text: String,
    pub region: Rect,
}

/// One PDF page's verified rows, plus a fingerprint of the whole text
/// layer as read (verified or not), so a changed layer is detectable.
#[derive(Clone, Debug, PartialEq)]
pub struct ExtractedPage {
    pub width: f32,
    pub height: f32,
    pub spans: Vec<ExtractedSpan>,
    pub fingerprint: u64,
}

impl ExtractedPage {
    fn empty(width: f32, height: f32, fingerprint: u64) -> Self {
        ExtractedPage {
            width,
            height,
            spans: Vec::new(),
            fingerprint,
        }
    }
}

/// Extracts every page in reading order. An unreadable or encrypted file
/// yields no pages at all; a page whose text cannot be proven yields an
/// entry with no spans. The caller aligns pages with rendered pictures by
/// index and treats a missing or short result as "no text layer".
pub fn extract(bytes: &[u8]) -> Vec<ExtractedPage> {
    if bytes.len() > MAX_BYTES {
        return Vec::new();
    }
    let opts = lopdf::LoadOptions {
        max_decompressed_size: Some(MAX_STREAM),
        ..Default::default()
    };
    let Ok(doc) = lopdf::Document::load_mem_with_options(bytes, opts) else {
        return Vec::new();
    };
    let pages = doc.get_pages();
    let mut font_cache: HashMap<lopdf::ObjectId, Rc<Font>> = HashMap::new();
    pages
        .values()
        .map(|&id| extract_page(&doc, id, &mut font_cache))
        .collect()
}

/// The fitted placement of a PDF page inside the 1504x2000 page picture:
/// both shells render the whole page at one scale, centred, never
/// stretched (desktop via `store::on_page`, Android via its render
/// matrix), so this one formula serves both.
fn fitted(width: f32, height: f32) -> (f32, f32, f32) {
    let (pw, ph) = (1504.0f32, 2000.0f32);
    if width <= 0.0 || height <= 0.0 {
        return (0.0, 0.0, 0.0);
    }
    let k = (pw / width).min(ph / height);
    ((pw - width * k) / 2.0, (ph - height * k) / 2.0, k)
}

/// A page's verified rows in page units (the note's own coordinates,
/// page-relative, y down from the page top), ready to store on the page.
pub fn to_page_text(page: &ExtractedPage) -> crate::model::PageText {
    let (ox, oy, k) = fitted(page.width, page.height);
    let sx = PAGE_W / 1504.0;
    let sy = PAGE_H / 2000.0;
    let spans = page
        .spans
        .iter()
        .map(|s| {
            // PDF y is up from the box bottom; page units are down from
            // the top. The fitted picture's PDF-page rect starts at
            // (ox, oy) in picture pixels.
            let top = oy + (page.height - s.region.bottom()) * k;
            let region = rect(
                (ox + s.region.x * k) * sx,
                top * sy,
                s.region.w * k * sx,
                s.region.h * k * sy,
            );
            crate::model::SpanText {
                text: s.text.clone(),
                region,
            }
        })
        .collect();
    crate::model::PageText {
        spans,
        fingerprint: page.fingerprint,
    }
}

// ---- page structure ----

type Obj<'a> = &'a lopdf::Object;

fn num(o: Obj) -> Option<f64> {
    match o {
        lopdf::Object::Integer(v) => Some(*v as f64),
        lopdf::Object::Real(v) => Some(*v),
        _ => o.as_f32().ok().map(|v| v as f64),
    }
}

fn deref<'a>(doc: &'a lopdf::Document, mut o: Obj<'a>) -> Option<Obj<'a>> {
    for _ in 0..8 {
        match o {
            lopdf::Object::Reference(id) => o = doc.get_object(*id).ok()?,
            _ => return Some(o),
        }
    }
    Some(o)
}

fn dict_of<'a>(doc: &'a lopdf::Document, o: Obj<'a>) -> Option<&'a lopdf::Dictionary> {
    match deref(doc, o)? {
        lopdf::Object::Dictionary(d) => Some(d),
        lopdf::Object::Stream(s) => Some(&s.dict),
        _ => None,
    }
}

/// Follows `/Parent` links (bounded) for an inherited page entry.
fn inherited<'a>(
    doc: &'a lopdf::Document,
    page: &'a lopdf::Dictionary,
    key: &[u8],
) -> Option<Obj<'a>> {
    let mut cur = page;
    for _ in 0..12 {
        if let Ok(o) = cur.get(key) {
            return Some(o);
        }
        let parent = cur.get(b"Parent").ok()?;
        cur = dict_of(doc, parent)?;
    }
    None
}

fn extract_page(
    doc: &lopdf::Document,
    page_id: lopdf::ObjectId,
    font_cache: &mut HashMap<lopdf::ObjectId, Rc<Font>>,
) -> ExtractedPage {
    let mut seed = FNV_OFFSET;
    let Some(page_dict) = doc
        .get_object(page_id)
        .ok()
        .and_then(|o| dict_of(doc, o).cloned())
    else {
        return ExtractedPage::empty(0.0, 0.0, seed);
    };
    let media = inherited(doc, &page_dict, b"MediaBox")
        .and_then(|o| deref(doc, o))
        .and_then(|o| o.as_array().ok())
        .and_then(|arr| {
            if arr.len() == 4 {
                Some([num(&arr[0])?, num(&arr[1])?, num(&arr[2])?, num(&arr[3])?])
            } else {
                None
            }
        })
        .unwrap_or([0.0; 4]);
    let crop = inherited(doc, &page_dict, b"CropBox").and_then(|o| {
        let arr = deref(doc, o)?.as_array().ok()?;
        if arr.len() == 4 {
            Some([num(&arr[0])?, num(&arr[1])?, num(&arr[2])?, num(&arr[3])?])
        } else {
            None
        }
    });
    let bx = crop.unwrap_or(media);
    let (x0, y0) = (bx[0].max(media[0]), bx[1].max(media[1]));
    let (x1, y1) = (bx[2].min(media[2]), bx[3].min(media[3]));
    let (w, h) = ((x1 - x0) as f32, (y1 - y0) as f32);
    put(&mut seed, w.to_bits() as u64);
    put(&mut seed, h.to_bits() as u64);
    if w <= 0.0 || h <= 0.0 {
        return ExtractedPage::empty(w.max(0.0), h.max(0.0), seed);
    }
    let rejected = |seed: u64| ExtractedPage::empty(w, h, seed);
    let rotate = inherited(doc, &page_dict, b"Rotate")
        .and_then(|o| deref(doc, o))
        .and_then(num)
        .unwrap_or(0.0)
        .rem_euclid(360.0);
    put(&mut seed, rotate as u64);
    if rotate != 0.0 {
        return rejected(seed);
    }
    if let Some(u) = inherited(doc, &page_dict, b"UserUnit")
        .and_then(|o| deref(doc, o))
        .and_then(num)
    {
        if (u - 1.0).abs() > 1e-9 {
            return rejected(seed);
        }
    }
    // Page contents, decoded, in order.
    let mut content: Vec<u8> = Vec::new();
    for id in doc.get_page_contents(page_id) {
        let Ok(obj) = doc.get_object(id) else {
            continue;
        };
        if let lopdf::Object::Stream(s) = obj {
            match s.decompressed_content_with_limit(MAX_STREAM) {
                Ok(bytes) => {
                    content.extend_from_slice(&bytes);
                    content.push(b'\n');
                }
                Err(_) => return rejected(seed),
            }
        }
        if content.len() > MAX_STREAM {
            return rejected(seed);
        }
    }
    let fonts = page_fonts(doc, &page_dict, page_id, font_cache);
    let mut walk = Walk::default();
    walk.run(&content, &fonts, (x0 as f32, y0 as f32));
    if walk.overflow {
        return rejected(fingerprint(&walk.shows, w, h, 0.0));
    }
    let spans = assemble(&walk.shows);
    if spans.len() > MAX_SPANS {
        return rejected(fingerprint(&walk.shows, w, h, 0.0));
    }
    ExtractedPage {
        width: w,
        height: h,
        spans,
        fingerprint: fingerprint(&walk.shows, w, h, rotate),
    }
}

fn fingerprint(shows: &[Show], w: f32, h: f32, rotate: f64) -> u64 {
    let mut fp = FNV_OFFSET;
    put(&mut fp, w.to_bits() as u64);
    put(&mut fp, h.to_bits() as u64);
    put(&mut fp, rotate as u64);
    for s in shows {
        put(&mut fp, (s.x * 64.0).round() as i64 as u64);
        put(&mut fp, (s.y * 64.0).round() as i64 as u64);
        put(&mut fp, (s.size * 64.0).round() as i64 as u64);
        put(&mut fp, s.verified as u64);
        for b in s.text.bytes() {
            put(&mut fp, b as u64);
        }
        put(&mut fp, 0xff);
    }
    fp
}

// ---- fonts ----

struct Font {
    /// Bytes per character code: 1 for simple fonts, from the ToUnicode
    /// codespace (default 2) for CID fonts.
    code_len: usize,
    to_unicode: HashMap<u32, String>,
    widths: HashMap<u32, f32>,
    default_width: Option<f32>,
    /// Simple-font fallback when there is no ToUnicode: code -> text from
    /// an explicit WinAnsiEncoding or Differences array. Empty for CID
    /// fonts, which cannot be proven without a ToUnicode CMap.
    encoding: HashMap<u32, String>,
}

impl Font {
    /// Decodes one show's bytes. None when any code or width is unproven.
    fn decode(&self, bytes: &[u8]) -> Option<(String, f32)> {
        if self.code_len == 0
            || self.code_len > 4
            || bytes.is_empty()
            || !bytes.len().is_multiple_of(self.code_len)
        {
            return None;
        }
        let mut text = String::new();
        let mut advance = 0.0f32;
        for chunk in bytes.chunks(self.code_len) {
            let mut code = 0u32;
            for &b in chunk {
                code = code.checked_mul(256)?.checked_add(b as u32)?;
            }
            let piece = self
                .to_unicode
                .get(&code)
                .or_else(|| self.encoding.get(&code))?;
            if piece.is_empty() || piece.chars().any(|c| c.is_control()) {
                return None;
            }
            text.push_str(piece);
            let w = self.widths.get(&code).or(self.default_width.as_ref())?;
            if !w.is_finite() || *w < 0.0 {
                return None;
            }
            advance += *w;
            if text.chars().count() > MAX_SHOW_CHARS {
                return None;
            }
        }
        Some((text, advance))
    }
}

fn stream_text(doc: &lopdf::Document, o: Obj) -> Option<Vec<u8>> {
    match deref(doc, o)? {
        lopdf::Object::Stream(s) => s.decompressed_content_with_limit(MAX_STREAM).ok(),
        _ => None,
    }
}

enum CMapTok {
    Hex(Vec<u8>),
    Array(Vec<Vec<u8>>),
}

fn decode_hex_bytes(inner: &str) -> Option<Vec<u8>> {
    let mut decoded = Vec::with_capacity(inner.len() / 2 + 1);
    let mut acc: Option<u8> = None;
    for b in inner.bytes() {
        if b.is_ascii_whitespace() {
            continue;
        }
        let v = hex_val(b)?;
        match acc.take() {
            Some(hi) => decoded.push(hi * 16 + v),
            None => acc = Some(v),
        }
    }
    if let Some(hi) = acc {
        decoded.push(hi * 16);
    }
    (!decoded.is_empty()).then_some(decoded)
}

/// Tokenizes one `bfchar`/`bfrange` section preserving `[<...> ...]` array
/// destinations so `bfrange` array forms can never shift out of phase.
fn cmap_tokens(seg: &str) -> Option<Vec<CMapTok>> {
    let bytes = seg.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'%' => {
                while i < bytes.len() && bytes[i] != b'\n' && bytes[i] != b'\r' {
                    i += 1;
                }
            }
            b'<' => {
                let rel = seg[i..].find('>')?;
                let decoded = decode_hex_bytes(&seg[i + 1..i + rel])?;
                out.push(CMapTok::Hex(decoded));
                i += rel + 1;
            }
            b'[' => {
                i += 1;
                let mut arr = Vec::new();
                let mut closed = false;
                while i < bytes.len() {
                    match bytes[i] {
                        b']' => {
                            i += 1;
                            closed = true;
                            break;
                        }
                        b'<' => {
                            let rel = seg[i..].find('>')?;
                            let decoded = decode_hex_bytes(&seg[i + 1..i + rel])?;
                            arr.push(decoded);
                            i += rel + 1;
                        }
                        b'%' => {
                            while i < bytes.len() && bytes[i] != b'\n' && bytes[i] != b'\r' {
                                i += 1;
                            }
                        }
                        b if b.is_ascii_whitespace() => i += 1,
                        _ => return None,
                    }
                }
                if !closed {
                    return None;
                }
                out.push(CMapTok::Array(arr));
            }
            _ => i += 1,
        }
    }
    Some(out)
}

/// Parses a ToUnicode CMap: `<src> <dst>` in bfchar, and both scalar and
/// array destinations in bfrange across all blocks. Returns the code length
/// from codespacerange and code -> text.
fn to_unicode(bytes: &[u8]) -> (usize, HashMap<u32, String>) {
    let text = String::from_utf8_lossy(bytes);
    let val = |b: &[u8]| -> Option<u32> {
        if b.is_empty() || b.len() > 4 {
            return None;
        }
        b.iter().try_fold(0u32, |a, &x| a.checked_mul(256)?.checked_add(x as u32))
    };
    let uni = |b: &[u8]| -> Option<String> {
        // Destination strings are UTF-16BE.
        if b.is_empty() || !b.len().is_multiple_of(2) {
            return None;
        }
        let units: Vec<u16> = b
            .chunks(2)
            .map(|p| ((p[0] as u16) << 8) | p[1] as u16)
            .collect();
        let s = String::from_utf16(&units).ok()?;
        if s.chars().any(|c| c.is_control()) {
            return None;
        }
        Some(s)
    };
    let mut map = HashMap::new();
    let mut code_len = 0usize;
    // codespacerange: the first hex pair inside it sets the code length.
    if let Some(at) = text.find("begincodespacerange") {
        let seg = &text[at..];
        if let Some(lt) = seg.find('<') {
            if let Some(gt) = seg[lt..].find('>') {
                if let Some(decoded) = decode_hex_bytes(&seg[lt + 1..lt + gt]) {
                    if decoded.len() <= 4 {
                        code_len = decoded.len();
                    }
                }
            }
        }
    }
    // Walk ALL bfchar and bfrange sections (PDF caps each block at 100 entries).
    for (start_word, end_word, is_char) in [
        ("beginbfchar", "endbfchar", true),
        ("beginbfrange", "endbfrange", false),
    ] {
        let mut cursor = 0;
        while let Some(rel_start) = text[cursor..].find(start_word) {
            let body_start = cursor + rel_start + start_word.len();
            let Some(rel_end) = text[body_start..].find(end_word) else {
                break;
            };
            let seg = &text[body_start..body_start + rel_end];
            cursor = body_start + rel_end + end_word.len();
            let Some(toks) = cmap_tokens(seg) else {
                continue;
            };
            if is_char {
                let mut k = 0;
                while k + 1 < toks.len() {
                    if let (CMapTok::Hex(src), CMapTok::Hex(dst)) = (&toks[k], &toks[k + 1]) {
                        if let (Some(code), Some(u)) = (val(src), uni(dst)) {
                            map.insert(code, u);
                            code_len = code_len.max(src.len());
                        }
                    }
                    k += 2;
                }
            } else {
                let mut k = 0;
                while k + 2 < toks.len() {
                    let (CMapTok::Hex(lo_b), CMapTok::Hex(hi_b)) = (&toks[k], &toks[k + 1]) else {
                        break;
                    };
                    let (Some(lo), Some(hi)) = (val(lo_b), val(hi_b)) else {
                        k += 3;
                        continue;
                    };
                    if hi < lo || hi - lo > 4096 {
                        k += 3;
                        continue;
                    }
                    match &toks[k + 2] {
                        CMapTok::Hex(dst) => {
                            if let Some(first) = uni(dst) {
                                // Range destinations advance the last code unit.
                                let base: Vec<u16> = first.encode_utf16().collect();
                                if let Some(last) = base.len().checked_sub(1) {
                                    for (offset, code) in (lo..=hi).enumerate() {
                                        let Some(v) = base[last].checked_add(offset as u16) else {
                                            break;
                                        };
                                        let mut units = base.clone();
                                        units[last] = v;
                                        if let Ok(s) = String::from_utf16(&units) {
                                            if !s.chars().any(|c| c.is_control()) {
                                                map.insert(code, s);
                                            }
                                        }
                                    }
                                }
                            }
                            code_len = code_len.max(lo_b.len());
                        }
                        CMapTok::Array(arr) => {
                            let expected = (hi as usize - lo as usize) + 1;
                            if arr.len() == expected {
                                for (offset, dst) in arr.iter().enumerate() {
                                    if let Some(u) = uni(dst) {
                                        map.insert(lo + offset as u32, u);
                                    }
                                }
                                code_len = code_len.max(lo_b.len());
                            }
                        }
                    }
                    k += 3;
                }
            }
        }
    }
    (if code_len == 0 || code_len > 4 { 2 } else { code_len }, map)
}

/// A glyph name's Unicode, for the names Differences arrays use. Covers
/// Latin letters, digits and the operators and Greek letters classroom
/// worksheets print; an unknown name proves nothing (the caller then
/// leaves that code undecoded, so shows using it stay unverified).
fn glyph_unicode(name: &str) -> Option<String> {
    let one = |c: char| Some(c.to_string());
    if name.len() == 1 {
        let c = name.chars().next()?;
        return one(c);
    }
    if let Some(rest) = name.strip_prefix("uni") {
        if rest.len() == 4 {
            if let Ok(v) = u32::from_str_radix(rest, 16) {
                return char::from_u32(v).map(|c| c.to_string());
            }
        }
    }
    let named: Option<char> = match name {
        "space" => Some(' '),
        "exclam" => Some('!'),
        "quotedbl" => Some('"'),
        "numbersign" => Some('#'),
        "dollar" => Some('$'),
        "percent" => Some('%'),
        "ampersand" => Some('&'),
        "quotesingle" | "quoteright" => Some('\''),
        "parenleft" => Some('('),
        "parenright" => Some(')'),
        "asterisk" => Some('*'),
        "plus" => Some('+'),
        "comma" => Some(','),
        "hyphen" | "minus" => Some('-'),
        "period" => Some('.'),
        "slash" => Some('/'),
        "zero" => Some('0'),
        "one" => Some('1'),
        "two" => Some('2'),
        "three" => Some('3'),
        "four" => Some('4'),
        "five" => Some('5'),
        "six" => Some('6'),
        "seven" => Some('7'),
        "eight" => Some('8'),
        "nine" => Some('9'),
        "colon" => Some(':'),
        "semicolon" => Some(';'),
        "less" => Some('<'),
        "equal" => Some('='),
        "greater" => Some('>'),
        "question" => Some('?'),
        "at" => Some('@'),
        "bracketleft" => Some('['),
        "backslash" => Some('\\'),
        "bracketright" => Some(']'),
        "asciicircum" => Some('^'),
        "underscore" => Some('_'),
        "grave" => Some('`'),
        "braceleft" => Some('{'),
        "bar" => Some('|'),
        "braceright" => Some('}'),
        "asciitilde" => Some('~'),
        "bullet" => Some('•'),
        "ellipsis" => Some('…'),
        "minus.alt" => Some('−'),
        "times" => Some('×'),
        "divide" => Some('÷'),
        "plusminus" => Some('±'),
        "lessequal" => Some('≤'),
        "greaterequal" => Some('≥'),
        "notequal" => Some('≠'),
        "infinity" => Some('∞'),
        "similar" => Some('∼'),
        "approxequal" => Some('≈'),
        "proportional" => Some('∝'),
        "element" => Some('∈'),
        "aleph" => Some('ℵ'),
        "Ifraktur" => Some('ℑ'),
        "Rfraktur" => Some('ℜ'),
        "real" => Some('ℝ'),
        "prime" => Some('′'),
        "degree" => Some('°'),
        "Alpha" => Some('Α'),
        "Beta" => Some('Β'),
        "Gamma" => Some('Γ'),
        "Delta" => Some('Δ'),
        "Epsilon" => Some('Ε'),
        "Zeta" => Some('Ζ'),
        "Eta" => Some('Η'),
        "Theta" => Some('Θ'),
        "Iota" => Some('Ι'),
        "Kappa" => Some('Κ'),
        "Lambda" => Some('Λ'),
        "Mu" => Some('Μ'),
        "Nu" => Some('Ν'),
        "Xi" => Some('Ξ'),
        "Omicron" => Some('Ο'),
        "Pi" => Some('Π'),
        "Rho" => Some('Ρ'),
        "Sigma" => Some('Σ'),
        "Tau" => Some('Τ'),
        "Upsilon" => Some('Υ'),
        "Phi" => Some('Φ'),
        "Chi" => Some('Χ'),
        "Psi" => Some('Ψ'),
        "Omega" => Some('Ω'),
        "alpha" => Some('α'),
        "beta" => Some('β'),
        "gamma" => Some('γ'),
        "delta" => Some('δ'),
        "epsilon" => Some('ε'),
        "zeta" => Some('ζ'),
        "eta" => Some('η'),
        "theta" => Some('θ'),
        "iota" => Some('ι'),
        "kappa" => Some('κ'),
        "lambda" => Some('λ'),
        "mu" => Some('μ'),
        "nu" => Some('ν'),
        "xi" => Some('ξ'),
        "omicron" => Some('ο'),
        "pi" => Some('π'),
        "rho" => Some('ρ'),
        "sigma" => Some('σ'),
        "tau" => Some('τ'),
        "upsilon" => Some('υ'),
        "phi" => Some('φ'),
        "chi" => Some('χ'),
        "psi" => Some('ψ'),
        "omega" => Some('ω'),
        "integral" => Some('∫'),
        "summation" => Some('∑'),
        "product" => Some('∏'),
        "radical" => Some('√'),
        "arrowright" => Some('→'),
        "arrowleft" => Some('←'),
        _ => None,
    };
    named.map(|c| c.to_string())
}

/// Windows-1252 (WinAnsiEncoding): ASCII identity, 160..=255 Latin-1,
/// and the printable specials in 128..=159.
fn winansi(code: u32) -> Option<String> {
    let c = match code {
        32..=126 | 160..=255 => char::from_u32(code)?,
        128 => '€',
        130 => '‚',
        131 => 'ƒ',
        132 => '„',
        133 => '…',
        134 => '†',
        135 => '‡',
        136 => 'ˆ',
        137 => '‰',
        138 => 'Š',
        139 => '‹',
        140 => 'Œ',
        142 => 'Ž',
        145 => '‘',
        146 => '’',
        147 => '“',
        148 => '”',
        149 => '•',
        150 => '–',
        151 => '—',
        152 => '˜',
        153 => '™',
        154 => 'š',
        155 => '›',
        156 => 'œ',
        158 => 'ž',
        159 => 'Ÿ',
        _ => return None,
    };
    Some(c.to_string())
}

fn name_of(doc: &lopdf::Document, o: Obj) -> Option<Vec<u8>> {
    deref(doc, o)
        .and_then(|o| o.as_name().ok())
        .map(|n| n.to_vec())
}

/// Widths of a CID font: `/W` holds `cfirst clast w` triples and
/// `c [w w ...]` runs; `/DW` is the default.
fn cid_widths(doc: &lopdf::Document, d: &lopdf::Dictionary) -> (HashMap<u32, f32>, Option<f32>) {
    let mut widths = HashMap::new();
    let default = d
        .get(b"DW")
        .ok()
        .and_then(|o| deref(doc, o))
        .and_then(num)
        .map(|v| v as f32);
    let Some(warr) = d
        .get(b"W")
        .ok()
        .and_then(|o| deref(doc, o))
        .and_then(|o| o.as_array().ok())
    else {
        return (widths, default);
    };
    let mut i = 0;
    while i < warr.len() {
        let Some(first) = deref(doc, &warr[i]).and_then(num) else {
            break;
        };
        if !first.is_finite() || first < 0.0 || first > u32::MAX as f64 {
            break;
        }
        let first_u = first as u32;
        if i + 1 >= warr.len() {
            break;
        }
        match deref(doc, &warr[i + 1]) {
            Some(lopdf::Object::Array(ws)) => {
                for (k, wo) in ws.iter().enumerate() {
                    if let (Some(code), Some(w)) = (
                        u32::try_from(k).ok().and_then(|o| first_u.checked_add(o)),
                        deref(doc, wo).and_then(num),
                    ) {
                        widths.insert(code, w as f32);
                    }
                }
                i += 2;
            }
            Some(other) => {
                let wobj = if i + 2 < warr.len() {
                    deref(doc, &warr[i + 2])
                } else {
                    None
                };
                let (Some(last), Some(w)) = (num(other), wobj.and_then(num)) else {
                    break;
                };
                if last.is_finite() && last >= 0.0 && last <= u32::MAX as f64 {
                    let (lo, hi) = (first_u, last as u32);
                    if hi >= lo && hi - lo <= 65_536 {
                        for c in lo..=hi {
                            widths.insert(c, w as f32);
                        }
                    }
                }
                i += 3;
            }
            None => break,
        }
    }
    (widths, default)
}

fn build_font(doc: &lopdf::Document, d: &lopdf::Dictionary) -> Font {
    let subtype = d
        .get(b"Subtype")
        .ok()
        .and_then(|o| name_of(doc, o))
        .unwrap_or_default();
    let tu = d
        .get(b"ToUnicode")
        .ok()
        .and_then(|o| stream_text(doc, o))
        .map(|b| to_unicode(&b));
    if subtype == b"Type0" {
        let mut widths = HashMap::new();
        let mut default = None;
        if let Some(desc) = d
            .get(b"DescendantFonts")
            .ok()
            .and_then(|o| deref(doc, o))
            .and_then(|o| o.as_array().ok())
            .and_then(|a| a.first())
            .and_then(|o| dict_of(doc, o).cloned())
        {
            let (w, dw) = cid_widths(doc, &desc);
            widths = w;
            default = dw;
        }
        let (code_len, map) = tu.unwrap_or((2, HashMap::new()));
        return Font {
            code_len: if code_len == 0 { 2 } else { code_len },
            to_unicode: map,
            widths,
            default_width: default,
            encoding: HashMap::new(),
        };
    }
    // Simple font: one-byte codes.
    let mut widths = HashMap::new();
    let first = d
        .get(b"FirstChar")
        .ok()
        .and_then(|o| deref(doc, o))
        .and_then(num)
        .filter(|v| v.is_finite() && *v >= 0.0 && *v <= u32::MAX as f64)
        .map_or(0u32, |v| v as u32);
    if let Some(ws) = d
        .get(b"Widths")
        .ok()
        .and_then(|o| deref(doc, o))
        .and_then(|o| o.as_array().ok())
    {
        for (k, wo) in ws.iter().enumerate() {
            if let (Some(code), Some(w)) = (
                u32::try_from(k).ok().and_then(|o| first.checked_add(o)),
                deref(doc, wo).and_then(num),
            ) {
                widths.insert(code, w as f32);
            }
        }
    }
    let fill_ascii = |enc: &mut HashMap<u32, String>| {
        for c in 32..=126u32 {
            if let Some(s) = char::from_u32(c).map(|ch| ch.to_string()) {
                enc.insert(c, s);
            }
        }
    };
    let fill_winansi = |enc: &mut HashMap<u32, String>| {
        for c in 32..=255u32 {
            if let Some(s) = winansi(c) {
                enc.insert(c, s);
            }
        }
    };
    let mut encoding: HashMap<u32, String> = HashMap::new();
    if tu.is_none() {
        let enc = d.get(b"Encoding").ok().and_then(|o| deref(doc, o).cloned());
        match &enc {
            Some(lopdf::Object::Name(n)) if n == b"WinAnsiEncoding" => fill_winansi(&mut encoding),
            Some(lopdf::Object::Name(n))
                if n == b"StandardEncoding"
                    || n == b"MacRomanEncoding"
                    || n == b"PDFDocEncoding" =>
            {
                fill_ascii(&mut encoding);
            }
            Some(lopdf::Object::Dictionary(ed)) => {
                // Populate proven base encoding BEFORE applying /Differences;
                // omitted /BaseEncoding (font built-in, e.g. TeX math fonts)
                // and non-ASCII encodings like MacExpertEncoding stay empty so
                // only explicitly proven /Differences entries can decode.
                match ed.get(b"BaseEncoding").ok().and_then(|o| name_of(doc, o)) {
                    Some(n) if n == b"WinAnsiEncoding" => fill_winansi(&mut encoding),
                    Some(n)
                        if n == b"StandardEncoding"
                            || n == b"MacRomanEncoding"
                            || n == b"PDFDocEncoding" =>
                    {
                        fill_ascii(&mut encoding);
                    }
                    _ => {}
                }
                if let Some(diffs) = ed
                    .get(b"Differences")
                    .ok()
                    .and_then(|o| deref(doc, o))
                    .and_then(|o| o.as_array().ok())
                {
                    let mut code: Option<u32> = None;
                    for item in diffs {
                        match deref(doc, item) {
                            Some(lopdf::Object::Integer(v)) if (0..=255).contains(v) => {
                                code = Some(*v as u32);
                            }
                            Some(lopdf::Object::Real(v))
                                if v.is_finite() && (0.0..=255.0).contains(v) =>
                            {
                                code = Some(*v as u32);
                            }
                            Some(lopdf::Object::Integer(_) | lopdf::Object::Real(_)) => {
                                code = None;
                            }
                            Some(lopdf::Object::Name(n)) => {
                                if let Some(c) = code {
                                    let gname = String::from_utf8_lossy(n).into_owned();
                                    match glyph_unicode(&gname) {
                                        Some(s) => {
                                            encoding.insert(c, s);
                                        }
                                        None => {
                                            encoding.remove(&c);
                                        }
                                    }
                                    code = c.checked_add(1).filter(|&next| next <= 255);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let (code_len, map) = tu.unwrap_or((1, HashMap::new()));
    Font {
        code_len: code_len.clamp(1, 4),
        to_unicode: map,
        widths,
        default_width: None,
        encoding,
    }
}

/// The page's fonts by resource name, from its own resources and the
/// inherited ones, reusing parsed `Font` objects by `ObjectId` across pages.
fn page_fonts(
    doc: &lopdf::Document,
    page: &lopdf::Dictionary,
    page_id: lopdf::ObjectId,
    cache: &mut HashMap<lopdf::ObjectId, Rc<Font>>,
) -> HashMap<Vec<u8>, Rc<Font>> {
    let mut fonts = HashMap::new();
    let mut dicts: Vec<lopdf::Dictionary> = Vec::new();
    if let Ok((Some(res), parents)) = doc.get_page_resources(page_id) {
        dicts.push(res.clone());
        for pid in parents {
            if let Ok(o) = doc.get_object(pid) {
                if let Some(p) = dict_of(doc, o) {
                    dicts.push(p.clone());
                }
            }
        }
    }
    if let Some(res) = page
        .get(b"Resources")
        .ok()
        .and_then(|o| dict_of(doc, o).cloned())
    {
        dicts.push(res);
    }
    for res in &dicts {
        let Some(font_dict) = res.get(b"Font").ok().and_then(|o| dict_of(doc, o).cloned()) else {
            continue;
        };
        for (name, obj) in font_dict.iter() {
            if fonts.contains_key(name.as_slice()) {
                continue;
            }
            let font = if let lopdf::Object::Reference(id) = obj {
                if let Some(hit) = cache.get(id) {
                    Rc::clone(hit)
                } else {
                    let Some(fd) = dict_of(doc, obj) else {
                        continue;
                    };
                    let built = Rc::new(build_font(doc, fd));
                    cache.insert(*id, Rc::clone(&built));
                    built
                }
            } else {
                let Some(fd) = dict_of(doc, obj) else {
                    continue;
                };
                Rc::new(build_font(doc, fd))
            };
            fonts.insert(name.to_vec(), font);
        }
    }
    fonts
}

// ---- content stream ----

#[derive(Clone, Copy, Debug)]
struct Mat {
    a: f32,
    b: f32,
    c: f32,
    d: f32,
    e: f32,
    f: f32,
}

impl Default for Mat {
    fn default() -> Self {
        Mat {
            a: 1.0,
            b: 0.0,
            c: 0.0,
            d: 1.0,
            e: 0.0,
            f: 0.0,
        }
    }
}

impl Mat {
    /// `self` then `o` (PDF row-vector convention: p * self * o promotes
    /// text space to user space when self is the text matrix and o the CTM).
    fn then(self, o: Mat) -> Mat {
        Mat {
            a: self.a * o.a + self.b * o.c,
            b: self.a * o.b + self.b * o.d,
            c: self.c * o.a + self.d * o.c,
            d: self.c * o.b + self.d * o.d,
            e: self.e * o.a + self.f * o.c + o.e,
            f: self.e * o.b + self.f * o.d + o.f,
        }
    }
}

fn moved(m: Mat, tx: f32, ty: f32) -> Mat {
    // Translation in m's own space, applied to the origin: tm = T * tm
    // in row-vector order is `then` with the translation first.
    Mat {
        e: tx,
        f: ty,
        ..Default::default()
    }
    .then(m)
}

#[derive(Clone, Debug)]
struct Show {
    text: String,
    x: f32,
    y: f32,
    x1: f32,
    size: f32,
    verified: bool,
}

#[derive(Clone, Debug)]
enum Operand {
    Num(f32),
    Name(Vec<u8>),
    Str(Vec<u8>),
    Array(Vec<Operand>),
    Dict,
}

#[derive(Default)]
struct Walk {
    shows: Vec<Show>,
    overflow: bool,
}

#[derive(Clone)]
struct TextState {
    tm: Mat,
    tlm: Mat,
    font: Option<Vec<u8>>,
    size: f32,
    leading: f32,
    char_space: f32,
    word_space: f32,
    scale_h: f32,
    render: i64,
    rise: f32,
}

impl Default for TextState {
    fn default() -> Self {
        TextState {
            tm: Mat::default(),
            tlm: Mat::default(),
            font: None,
            size: 0.0,
            leading: 0.0,
            char_space: 0.0,
            word_space: 0.0,
            scale_h: 100.0,
            render: 0,
            rise: 0.0,
        }
    }
}

enum Tok {
    Num(f32),
    Name(Vec<u8>),
    Str(Vec<u8>),
    Arr(Vec<Operand>),
    Dict,
    Op(String),
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Scans one token starting at `i` (whitespace and comments already
/// skipped by the caller). Returns the token and the next index.
fn scan(content: &[u8], mut i: usize, depth: usize) -> Option<(Tok, usize)> {
    let b = *content.get(i)?;
    match b {
        b'(' => {
            i += 1;
            let mut out = Vec::new();
            let mut depth = 1i32;
            while i < content.len() && depth > 0 {
                let c = content[i];
                i += 1;
                match c {
                    b'\\' => {
                        let e = *content.get(i)?;
                        i += 1;
                        match e {
                            b'n' => out.push(b'\n'),
                            b'r' => out.push(b'\r'),
                            b't' => out.push(b'\t'),
                            b'b' => out.push(8),
                            b'f' => out.push(12),
                            b'(' => out.push(b'('),
                            b')' => out.push(b')'),
                            b'\\' => out.push(b'\\'),
                            b'\n' => {}
                            b'\r' => {
                                if content.get(i) == Some(&b'\n') {
                                    i += 1;
                                }
                            }
                            b'0'..=b'7' => {
                                let mut v = (e - b'0') as u32;
                                for _ in 0..2 {
                                    match content.get(i) {
                                        Some(&d @ b'0'..=b'7') => {
                                            v = v * 8 + (d - b'0') as u32;
                                            i += 1;
                                        }
                                        _ => break,
                                    }
                                }
                                out.push(v.min(255) as u8);
                            }
                            _ => out.push(e),
                        }
                    }
                    b'(' => {
                        depth += 1;
                        out.push(c);
                    }
                    b')' => {
                        depth -= 1;
                        if depth > 0 {
                            out.push(c);
                        }
                    }
                    b'\r' => {
                        if content.get(i) == Some(&b'\n') {
                            i += 1;
                        }
                        out.push(b'\n');
                    }
                    _ => out.push(c),
                }
            }
            Some((Tok::Str(out), i))
        }
        b'<' => {
            if content.get(i + 1) == Some(&b'<') {
                // Inline dictionary: skip to the matching >>, counting nesting.
                let mut depth = 0i32;
                let mut j = i;
                while j + 1 < content.len() {
                    if content[j] == b'<' && content[j + 1] == b'<' {
                        depth += 1;
                        j += 2;
                    } else if content[j] == b'>' && content[j + 1] == b'>' {
                        depth -= 1;
                        j += 2;
                        if depth == 0 {
                            break;
                        }
                    } else if content[j] == b'(' {
                        // Skip a literal string so >> inside it does not count.
                        let mut d2 = 1i32;
                        j += 1;
                        while j < content.len() && d2 > 0 {
                            match content[j] {
                                b'\\' => j += 1,
                                b'(' => d2 += 1,
                                b')' => d2 -= 1,
                                _ => {}
                            }
                            j += 1;
                        }
                    } else {
                        j += 1;
                    }
                }
                Some((Tok::Dict, j))
            } else {
                let mut out = Vec::new();
                let mut nibble: Option<u8> = None;
                let mut j = i + 1;
                while j < content.len() && content[j] != b'>' {
                    if let Some(v) = hex_val(content[j]) {
                        match nibble.take() {
                            Some(hi) => out.push(hi * 16 + v),
                            None => nibble = Some(v),
                        }
                    }
                    j += 1;
                }
                if let Some(hi) = nibble {
                    out.push(hi * 16);
                }
                Some((Tok::Str(out), (j + 1).min(content.len())))
            }
        }
        b'[' => {
            if depth >= MAX_ARRAY_DEPTH {
                return None;
            }
            let mut items: Vec<Operand> = Vec::new();
            let mut j = i + 1;
            loop {
                j = skip_ws(content, j);
                let Some(c) = content.get(j) else {
                    return Some((Tok::Arr(items), j));
                };
                if *c == b']' {
                    return Some((Tok::Arr(items), j + 1));
                }
                let (tok, next) = scan(content, j, depth + 1)?;
                match tok {
                    Tok::Num(v) => items.push(Operand::Num(v)),
                    Tok::Name(n) => items.push(Operand::Name(n)),
                    Tok::Str(s) => items.push(Operand::Str(s)),
                    Tok::Arr(a) => items.push(Operand::Array(a)),
                    Tok::Dict => items.push(Operand::Dict),
                    Tok::Op(_) => return Some((Tok::Arr(items), next)),
                }
                j = next;
            }
        }
        b'/' => {
            let mut j = i + 1;
            let mut name = Vec::new();
            while j < content.len() {
                let c = content[j];
                if c.is_ascii_whitespace()
                    || matches!(
                        c,
                        b'(' | b')' | b'<' | b'>' | b'[' | b']' | b'{' | b'}' | b'/' | b'%'
                    )
                {
                    break;
                }
                if c == b'#' && j + 2 < content.len() {
                    if let (Some(h), Some(l)) = (hex_val(content[j + 1]), hex_val(content[j + 2])) {
                        name.push(h * 16 + l);
                        j += 3;
                        continue;
                    }
                }
                name.push(c);
                j += 1;
            }
            Some((Tok::Name(name), j))
        }
        b']' | b'>' => Some((Tok::Op(String::new()), i + 1)),
        _ => {
            let mut j = i;
            while j < content.len() {
                let c = content[j];
                if c.is_ascii_whitespace()
                    || matches!(
                        c,
                        b'(' | b')' | b'<' | b'>' | b'[' | b']' | b'{' | b'}' | b'/' | b'%'
                    )
                {
                    break;
                }
                j += 1;
            }
            if j == i {
                return Some((Tok::Op((b as char).to_string()), i + 1));
            }
            let word = std::str::from_utf8(&content[i..j]).unwrap_or("");
            if let Ok(v) = word.parse::<f32>() {
                Some((Tok::Num(v), j))
            } else {
                Some((Tok::Op(word.to_string()), j))
            }
        }
    }
}

fn skip_ws(content: &[u8], mut i: usize) -> usize {
    loop {
        match content.get(i) {
            Some(&c) if c.is_ascii_whitespace() => i += 1,
            Some(b'%') => {
                while let Some(&c) = content.get(i) {
                    if c == b'\n' || c == b'\r' {
                        break;
                    }
                    i += 1;
                }
            }
            _ => return i,
        }
    }
}

impl Walk {
    fn run(&mut self, content: &[u8], fonts: &HashMap<Vec<u8>, Rc<Font>>, origin: (f32, f32)) {
        let mut ts = TextState::default();
        let mut ctm = Mat::default();
        // (ctm, text params without tm/tlm) saved by q.
        let mut stack: Vec<(Mat, TextState)> = Vec::new();
        let mut ops: Vec<Operand> = Vec::new();
        let mut i = skip_ws(content, 0);
        while i < content.len() {
            let Some((tok, next)) = scan(content, i, 0) else {
                self.overflow = true;
                break;
            };
            i = skip_ws(content, next);
            match tok {
                Tok::Num(v) => ops.push(Operand::Num(v)),
                Tok::Name(n) => ops.push(Operand::Name(n)),
                Tok::Str(s) => ops.push(Operand::Str(s)),
                Tok::Arr(a) => ops.push(Operand::Array(a)),
                Tok::Dict => ops.push(Operand::Dict),
                Tok::Op(op) => {
                    if op == "BI" {
                        // Inline image: raw bytes until a whitespace-
                        // delimited EI. Never interpreted as text.
                        if let Some(end) = find_ei(content, i) {
                            i = skip_ws(content, end);
                        } else {
                            break;
                        }
                        ops.clear();
                        continue;
                    }
                    self.apply(&op, &ops, &mut ts, &mut ctm, &mut stack, fonts, origin);
                    ops.clear();
                    if self.shows.len() > MAX_SHOWS {
                        self.overflow = true;
                        break;
                    }
                }
            }
        }
    }

    fn num(ops: &[Operand], at: usize) -> f32 {
        match ops.get(ops.len().saturating_sub(at)) {
            Some(Operand::Num(v)) => *v,
            _ => 0.0,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn apply(
        &mut self,
        op: &str,
        ops: &[Operand],
        ts: &mut TextState,
        ctm: &mut Mat,
        stack: &mut Vec<(Mat, TextState)>,
        fonts: &HashMap<Vec<u8>, Rc<Font>>,
        origin: (f32, f32),
    ) {
        match op {
            "BT" => {
                ts.tm = Mat::default();
                ts.tlm = Mat::default();
            }
            "ET" => {}
            "q" => stack.push((*ctm, ts.clone())),
            "Q" => {
                if let Some((c, saved)) = stack.pop() {
                    *ctm = c;
                    let tm = ts.tm;
                    let tlm = ts.tlm;
                    *ts = saved;
                    ts.tm = tm;
                    ts.tlm = tlm;
                }
            }
            "cm" => {
                let m = Mat {
                    a: Self::num(ops, 6),
                    b: Self::num(ops, 5),
                    c: Self::num(ops, 4),
                    d: Self::num(ops, 3),
                    e: Self::num(ops, 2),
                    f: Self::num(ops, 1),
                };
                *ctm = m.then(*ctm);
            }
            "Tf" => {
                if let Some(Operand::Name(n)) = ops.get(ops.len().saturating_sub(2)) {
                    ts.font = Some(n.clone());
                }
                ts.size = Self::num(ops, 1);
            }
            "Tc" => ts.char_space = Self::num(ops, 1),
            "Tw" => ts.word_space = Self::num(ops, 1),
            "Tz" => ts.scale_h = Self::num(ops, 1),
            "TL" => ts.leading = Self::num(ops, 1),
            "Tr" => ts.render = Self::num(ops, 1) as i64,
            "Ts" => ts.rise = Self::num(ops, 1),
            "Td" | "TD" => {
                let (tx, ty) = (Self::num(ops, 2), Self::num(ops, 1));
                if op == "TD" {
                    ts.leading = -ty;
                }
                ts.tlm = moved(ts.tlm, tx, ty);
                ts.tm = ts.tlm;
            }
            "Tm" => {
                let m = Mat {
                    a: Self::num(ops, 6),
                    b: Self::num(ops, 5),
                    c: Self::num(ops, 4),
                    d: Self::num(ops, 3),
                    e: Self::num(ops, 2),
                    f: Self::num(ops, 1),
                };
                ts.tm = m;
                ts.tlm = m;
            }
            "T*" => {
                ts.tlm = moved(ts.tlm, 0.0, -ts.leading);
                ts.tm = ts.tlm;
            }
            "Tj" => {
                if let Some(Operand::Str(s)) = ops.last() {
                    let s = s.clone();
                    self.show(&s, ts, *ctm, fonts, origin);
                }
            }
            "TJ" => {
                if let Some(Operand::Array(items)) = ops.last() {
                    let items = items.clone();
                    self.show_array(&items, ts, *ctm, fonts, origin);
                }
            }
            "'" => {
                ts.tlm = moved(ts.tlm, 0.0, -ts.leading);
                ts.tm = ts.tlm;
                if let Some(Operand::Str(s)) = ops.last() {
                    let s = s.clone();
                    self.show(&s, ts, *ctm, fonts, origin);
                }
            }
            "\"" => {
                ts.word_space = Self::num(ops, 3);
                ts.char_space = Self::num(ops, 2);
                ts.tlm = moved(ts.tlm, 0.0, -ts.leading);
                ts.tm = ts.tlm;
                if let Some(Operand::Str(s)) = ops.last() {
                    let s = s.clone();
                    self.show(&s, ts, *ctm, fonts, origin);
                }
            }
            _ => {}
        }
    }

    /// Combined text-to-user matrix (without font size) and the show's
    /// user-space origin, size and horizontal scale factor.
    fn geometry(ts: &TextState, ctm: Mat) -> (Mat, f32, f32, f32) {
        let rise = Mat {
            f: ts.rise,
            ..Default::default()
        };
        let m = ts.tm.then(ctm);
        let origin_m = rise.then(m);
        (
            m,
            origin_m.e,
            origin_m.f,
            ts.size * (m.c * m.c + m.d * m.d).sqrt(),
        )
    }

    fn record(
        &mut self,
        text: String,
        ts: &TextState,
        ctm: Mat,
        advance: f32,
        decoded: bool,
        origin: (f32, f32),
    ) {
        let (m, ox, oy, size) = Self::geometry(ts, ctm);
        let scale = (m.a * m.a + m.c * m.c).sqrt();
        let rotated = m.a < 0.0
            || m.d < 0.0
            || m.b.abs() > 1e-4 * (m.a.abs() + m.d.abs() + 1e-9)
            || m.c.abs() > 1e-4 * (m.a.abs() + m.d.abs() + 1e-9);
        let verified = decoded
            && ts.render == 0
            && (ts.scale_h - 100.0).abs() < 0.01
            && ts.size > 0.0
            && ts.size.is_finite()
            && !rotated
            && size > 0.0
            && size < 1000.0
            && !text.is_empty();
        let x = ox - origin.0;
        let y = oy - origin.1;
        self.shows.push(Show {
            text,
            x,
            y,
            x1: x + advance * scale.max(0.0),
            size,
            verified,
        });
    }

    fn show(
        &mut self,
        bytes: &[u8],
        ts: &mut TextState,
        ctm: Mat,
        fonts: &HashMap<Vec<u8>, Rc<Font>>,
        origin: (f32, f32),
    ) {
        let font = ts.font.as_ref().and_then(|n| fonts.get(n)).map(Rc::as_ref);
        let decoded = font.and_then(|f| f.decode(bytes));
        let (text, advance) = match &decoded {
            Some((t, w1000)) => {
                let glyphs = (bytes.len() / font.map(|f| f.code_len.max(1)).unwrap_or(1)) as f32;
                let spaces = t.chars().filter(|&c| c == ' ').count() as f32;
                let adv =
                    (*w1000 / 1000.0 * ts.size + ts.char_space * glyphs + ts.word_space * spaces)
                        * ts.scale_h
                        / 100.0;
                (t.clone(), adv)
            }
            None => (unread(bytes.len(), font), 0.0),
        };
        self.record(text, ts, ctm, advance, decoded.is_some(), origin);
        if decoded.is_some() {
            ts.tm = moved(ts.tm, advance, 0.0);
        }
    }

    fn show_array(
        &mut self,
        items: &[Operand],
        ts: &mut TextState,
        ctm: Mat,
        fonts: &HashMap<Vec<u8>, Rc<Font>>,
        origin: (f32, f32),
    ) {
        let font = ts.font.as_ref().and_then(|n| fonts.get(n)).map(Rc::as_ref);
        let (m, _, _, _) = Self::geometry(ts, ctm);
        let scale = (m.a * m.a + m.c * m.c).sqrt();
        let mut text = String::new();
        let mut advance = 0.0f32;
        let mut ok = font.is_some();
        let mut gap = 0.0f32;
        for item in items {
            match item {
                Operand::Str(bytes) => {
                    let Some(f) = font else {
                        ok = false;
                        break;
                    };
                    let Some((t, w1000)) = f.decode(bytes) else {
                        ok = false;
                        break;
                    };
                    if !text.is_empty() {
                        let user_gap = gap * scale;
                        if !user_gap.is_finite() || user_gap > COLUMN_GAP || user_gap < -0.75 {
                            ok = false;
                            break;
                        }
                        if gap > 0.22 * ts.size
                            && !text.ends_with(' ')
                            && !t.starts_with(' ')
                        {
                            text.push(' ');
                        }
                    }
                    gap = 0.0;
                    let glyphs = (bytes.len() / f.code_len.max(1)) as f32;
                    let spaces = t.chars().filter(|&c| c == ' ').count() as f32;
                    advance += (w1000 / 1000.0 * ts.size
                        + ts.char_space * glyphs
                        + ts.word_space * spaces)
                        * ts.scale_h
                        / 100.0;
                    text.push_str(&t);
                    if text.chars().count() > MAX_SHOW_CHARS {
                        ok = false;
                        break;
                    }
                }
                Operand::Num(n) => {
                    let adj = -n / 1000.0 * ts.size * ts.scale_h / 100.0;
                    if !adj.is_finite() {
                        ok = false;
                        break;
                    }
                    advance += adj;
                    gap += adj;
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            let bytes = items.iter().map(|item| if let Operand::Str(bytes) = item { bytes.len() } else { 0 }).sum();
            self.record(unread(bytes, font), ts, ctm, 0.0, false, origin);
            return;
        }
        self.record(text, ts, ctm, advance, true, origin);
        ts.tm = moved(ts.tm, advance, 0.0);
    }
}

/// Stands for glyphs that cannot be read: how many there are, up to a few.
fn unread(bytes: usize, font: Option<&Font>) -> String {
    "\u{fffd}".repeat((bytes / font.map_or(1, |f| f.code_len.max(1))).min(MOST_SIGNS + 1))
}

/// How far above a row, in type sizes, a sign may start and still hang into
/// it: a root or a sum is set from its top. Ordinary lines are further apart.
const HANGING: f32 = 1.1;
/// The same for the tall signs of a displayed formula, an integral or a big
/// bracket. A line of text may stand this close, so only a sign on its own
/// ([`signs`]) counts.
const TALL: f32 = 1.5;
/// Glyphs in one group of signs, such as a triple integral.
const MOST_SIGNS: usize = 3;
/// How far right of a tall sign, in type sizes, what it governs may start:
/// its limits come in between.
const LIMITS: f32 = 3.5;

/// Whether a show holds only marks that mean the same small, raised or on the
/// line: blanks, bullets, sentence punctuation, primes and degrees.
fn is_mark(text: &str) -> bool {
    text.chars().all(|c| c.is_whitespace() || ".,;:?!'\"‘’“”′″‴°◦∘•▪●○\u{f0b7}".contains(c))
}

/// The one baseline a row's shows stand on, if they do. A raised or lowered
/// show is an exponent, an index or part of a fraction, which would read as
/// plain characters of the row: `2³ + x` as `23 + x`. What a root sign covers
/// is a drawn bar, so its row says less than was printed too.
fn baseline(parts: &[&Show]) -> Option<f32> {
    let text: Vec<&Show> = parts.iter().copied().filter(|s| !is_mark(&s.text)).collect();
    let y = text.first().or(parts.first())?.y;
    let small = text.iter().fold(f32::MAX, |m, s| m.min(s.size));
    text.iter()
        .all(|s| (s.y - y).abs() <= 0.1 * small && !s.text.contains(['√', '∛', '∜']))
        .then_some(y)
}

/// Whether show `p`, not of the row at `y`, is printed into it or right
/// beside it: a numerator, a limit, a hanging root sign. The row alone then
/// says less than the page does.
fn touches(p: &Show, y: f32, size: f32, x0: f32, x1: f32) -> bool {
    let above = p.y - y;
    // Ink reaches about 0.72 of the type size up and 0.22 down.
    let ink = if above >= 0.0 { above < 0.22 * p.size + 0.72 * size } else { -above < 0.72 * p.size + 0.22 * size };
    let hangs = !p.verified || p.text.contains(['√', '∑', '∏', '∫']);
    let near = ink
        || !p.verified && above.abs() <= 0.5 * size.max(p.size)
        || hangs && (0.0..=HANGING * size.max(p.size)).contains(&above);
    // An unverified show has no known width: a minus on the row, or a wide sum
    // hanging into it.
    let width = if above > 0.5 * size { 1.5 } else { 0.4 };
    let end = if p.verified { p.x1 } else { p.x1.max(p.x + width * p.size).max(p.x + 1.0) };
    near && p.x < x1 + 0.5 * size && end + 0.5 * size > x0
}

/// The shows that are a sign or two with nothing else on their baseline, as a
/// line of text or a bullet would have. `shows` runs from the top down.
fn signs<'a>(shows: &[&'a Show]) -> Vec<&'a Show> {
    let sign = |s: &Show| !s.verified || s.text.trim().chars().all(|c| "∑∏∫∬∭∮".contains(c));
    let alone = |p: &Show| {
        let start = shows.partition_point(|s| s.y > p.y + 0.1 * p.size);
        let beside = shows[start..].iter().take_while(|s| s.y >= p.y - 0.1 * p.size);
        let mut glyphs = 0;
        for s in beside.filter(|s| s.x < p.x + LIMITS * p.size && s.x1 > p.x - LIMITS * p.size) {
            glyphs += s.text.trim().chars().count();
            if !sign(s) || glyphs > MOST_SIGNS {
                return false;
            }
        }
        glyphs > 0
    };
    shows.iter().copied().filter(|p| sign(p) && alone(p)).collect()
}

/// Whether sign `p` hangs into the row of `parts` at `y`: it starts in the
/// open, before the row or in a gap in it, where a line of text above would
/// run over the row's own characters.
fn hangs_into(p: &Show, y: f32, size: f32, parts: &[&Show]) -> bool {
    let em = size.max(p.size);
    (0.5 * size..=TALL * em).contains(&(p.y - y))
        && parts.iter().all(|part| p.x < part.x - 0.3 * em || p.x >= part.x1 - 0.1 * em)
        && parts.iter().any(|part| p.x > part.x - LIMITS * em && p.x < part.x1 + 0.5 * em)
}

/// Groups verified shows into rows. A row is dropped when its shows
/// overlap, when a column-like gap splits it, or when it is not plain
/// running text ([`baseline`], [`touches`], [`hangs_into`]): in each case the
/// exact printed row cannot be proven.
fn assemble(shows: &[Show]) -> Vec<ExtractedSpan> {
    struct Line {
        y: f32,
        size: f32,
        x0: f32,
        x1: f32,
        frags: Vec<usize>,
    }
    let mut frags: Vec<&Show> = shows.iter().filter(|s| s.verified).collect();
    frags.sort_by(|a, b| {
        b.y.partial_cmp(&a.y)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then(a.x.partial_cmp(&b.x).unwrap_or(std::cmp::Ordering::Equal))
    });
    let mut lines: Vec<Line> = Vec::new();
    let mut max_line_size = 0.0f32;
    for (fi, f) in frags.iter().enumerate() {
        let mut best: Option<usize> = None;
        let mut best_d = f32::MAX;
        // `lines` is ordered by descending `y`; scan backward and stop once
        // no earlier line can possibly fall within vertical baseline tolerance.
        let max_tol = 0.5 * max_line_size.max(f.size);
        for li in (0..lines.len()).rev() {
            let line = &lines[li];
            let dy = line.y - f.y;
            if dy > max_tol {
                break;
            }
            let tol = 0.5 * line.size.max(f.size);
            let ady = dy.abs();
            let near_x = f.x <= line.x1 + 60.0 && f.x1 >= line.x0 - 60.0;
            if ady <= tol && near_x && ady < best_d {
                best = Some(li);
                best_d = ady;
            }
        }
        match best {
            Some(li) => {
                let line = &mut lines[li];
                line.frags.push(fi);
                line.size = line.size.max(f.size);
                line.x0 = line.x0.min(f.x);
                line.x1 = line.x1.max(f.x1);
                max_line_size = max_line_size.max(line.size);
            }
            None => {
                max_line_size = max_line_size.max(f.size);
                lines.push(Line {
                    y: f.y,
                    size: f.size,
                    x0: f.x,
                    x1: f.x1,
                    frags: vec![fi],
                });
            }
        }
    }
    let mut others: Vec<&Show> = shows.iter().filter(|s| !s.verified || !is_mark(&s.text)).collect();
    others.sort_by(|a, b| b.y.partial_cmp(&a.y).unwrap_or(std::cmp::Ordering::Equal));
    let max_size = others.iter().fold(0.0f32, |m, p| m.max(p.size));
    let signs = signs(&others);
    // Two rows on one baseline, far apart in x, are columns: neither
    // row's place in the reading order can be proven, so both drop.
    let mut column_bad = vec![false; lines.len()];
    for (i, a) in lines.iter().enumerate() {
        let max_tol = 0.5 * a.size.max(max_line_size);
        for (j, b) in lines.iter().enumerate().skip(i + 1) {
            if a.y - b.y > max_tol {
                break;
            }
            let tol = 0.5 * a.size.max(b.size);
            if (a.y - b.y).abs() > tol {
                continue;
            }
            let gap = if a.x1 < b.x0 {
                b.x0 - a.x1
            } else if b.x1 < a.x0 {
                a.x0 - b.x1
            } else {
                0.0
            };
            if gap > COLUMN_GAP {
                column_bad[i] = true;
                column_bad[j] = true;
            }
        }
    }
    let mut spans = Vec::new();
    for (li, line) in lines.iter().enumerate() {
        if column_bad[li] {
            continue;
        }
        let mut parts: Vec<&Show> = line.frags.iter().map(|&i| frags[i]).collect();
        parts.sort_by(|a, b| a.x.partial_cmp(&b.x).unwrap_or(std::cmp::Ordering::Equal));
        let mut bad = false;
        for w in parts.windows(2) {
            let (a, b) = (w[0], w[1]);
            if b.x < a.x1 - 0.75 {
                bad = true;
            }
            if b.x - a.x1 > COLUMN_GAP {
                bad = true;
            }
        }
        let Some(y) = baseline(&parts).filter(|_| !bad) else {
            continue;
        };
        let far = HANGING * line.size.max(max_size);
        let start = others.partition_point(|p| p.y > y + far);
        let crowded = others[start..].iter().take_while(|p| p.y >= y - far).any(|p| {
            touches(p, y, line.size, line.x0, line.x1) && !parts.iter().any(|part| std::ptr::eq(*part, *p))
        });
        if crowded || signs.iter().any(|p| hangs_into(p, y, line.size, &parts)) {
            continue;
        }
        let mut text = String::new();
        let mut region: Option<Rect> = None;
        let mut prev_end: Option<f32> = None;
        let mut prev_size = 0.0f32;
        for part in &parts {
            if let Some(end) = prev_end {
                let gap = part.x - end;
                if gap > 0.18 * prev_size.max(part.size)
                    && !text.ends_with(' ')
                    && !part.text.starts_with(' ')
                {
                    text.push(' ');
                }
            }
            text.push_str(&part.text);
            prev_end = Some(part.x1);
            prev_size = part.size;
            let b = rect(
                part.x,
                part.y - 0.3 * part.size,
                (part.x1 - part.x).max(0.0),
                1.2 * part.size,
            );
            region = Some(match region {
                Some(r) => r.union(&b),
                None => b,
            });
        }
        let text = text.trim().to_string();
        if text.is_empty() || spans.len() >= MAX_SPANS {
            continue;
        }
        spans.push(ExtractedSpan {
            text,
            region: region.expect("a line has fragments"),
        });
    }
    spans
}

fn find_ei(content: &[u8], from: usize) -> Option<usize> {
    let mut i = from;
    while i + 1 < content.len() {
        if content[i] == b'E' && content[i + 1] == b'I' {
            let before = i == 0 || content[i - 1].is_ascii_whitespace();
            let after = content.get(i + 2).is_none_or(|c| c.is_ascii_whitespace());
            if before && after {
                return Some(i + 2);
            }
        }
        i += 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn widths() -> String {
        vec!["600"; 95].join(" ")
    }

    /// A born-digital PDF whose pages show `content` in a WinAnsi font
    /// with known widths, like the desktop tests' generated files.
    fn pdf(contents: &[&str]) -> Vec<u8> {
        let mut objects = vec![
            "<< /Type /Catalog /Pages 2 0 R >>".to_string(),
            format!("<< /Type /Pages /Kids [{}] /Count {} >>", (0..contents.len()).map(|i| format!("{} 0 R", 4 + i)).collect::<Vec<_>>().join(" "), contents.len()),
            format!("<< /Type /Font /Subtype /TrueType /BaseFont /Synthetic /Encoding /WinAnsiEncoding /FirstChar 32 /LastChar 126 /Widths [{}] >>", widths()),
        ];
        for (i, _) in contents.iter().enumerate() {
            objects.push(format!("<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Contents {} 0 R /Resources << /Font << /F1 3 0 R >> >> >>", 4 + contents.len() + i));
        }
        for content in contents {
            objects.push(format!(
                "<< /Length {} >>\nstream\n{content}\nendstream",
                content.len()
            ));
        }
        assemble_pdf(&objects)
    }

    fn assemble_pdf(objects: &[String]) -> Vec<u8> {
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

    fn texts(bytes: &[u8]) -> Vec<String> {
        extract(bytes)[0]
            .spans
            .iter()
            .map(|s| s.text.clone())
            .collect()
    }

    #[test]
    fn visible_rows_extract_exactly_in_reading_order() {
        let bytes = pdf(&["BT /F1 12 Tf 14 TL 72 720 Td (2x = 4) Tj T* (x = 2) Tj ET"]);
        assert_eq!(texts(&bytes), ["2x = 4", "x = 2"]);
        let page = &extract(&bytes)[0];
        assert_eq!((page.width, page.height), (612.0, 792.0));
        // The first row sits high on the PDF page (y up from the bottom).
        assert!(page.spans[0].region.y > page.spans[1].region.y);
        let local = to_page_text(page);
        assert!(
            local.spans[0].region.y < local.spans[1].region.y,
            "page units run downward"
        );
        assert!(local.spans[0].region.bottom() <= PAGE_H);
    }

    /// The rows of a content stream alone, every glyph half its size wide.
    fn rows(content: &str) -> Vec<String> {
        let codes = 32..=126u32;
        let font = Font {
            code_len: 1,
            to_unicode: HashMap::new(),
            widths: codes.clone().map(|c| (c, 500.0)).collect(),
            default_width: None,
            encoding: codes.map(|c| (c, char::from(c as u8).to_string())).collect(),
        };
        let mut walk = Walk::default();
        walk.run(content.as_bytes(), &HashMap::from([(b"F1".to_vec(), Rc::new(font))]), (0.0, 0.0));
        assemble(&walk.shows).into_iter().map(|span| span.text).collect()
    }

    #[test]
    fn print_that_is_not_one_flat_row_offers_none_of_its_pieces() {
        for (what, content) in [
            ("1/2 stacked before x + 3 = 5", "/F1 10 Tf 74 706.8 Td (1) Tj 0 -13.7 Td (2) Tj 8 6.9 Td (x + 3 = 5) Tj"),
            ("x + 1/2 stacked = 5", "/F1 10 Tf 72 700 Td (x +) Tj 18 6.8 Td (1) Tj 0 -13.7 Td (2) Tj 8 6.9 Td (= 5) Tj"),
            ("a small inline 1/2 before x = 5", "/F1 7 Tf 72 703.9 Td (1) Tj 0 -7.4 Td (2) Tj /F1 10 Tf 5 3.5 Td (x = 5) Tj"),
            ("2 cubed + x = 10", "/F1 10 Tf 72 700 Td (2) Tj /F1 7 Tf 5 3.6 Td (3) Tj /F1 10 Tf 4 -3.6 Td ( + x = 10) Tj"),
            ("2 cubed, raised by Ts", "/F1 10 Tf 72 700 Td (2) Tj 3.6 Ts (3) Tj 0 Ts ( + x = 10) Tj"),
            ("x sub 1 + 2 = 5", "/F1 10 Tf 72 700 Td (x) Tj /F1 7 Tf 5 -1.5 Td (1) Tj /F1 10 Tf 4 1.5 Td ( + 2 = 5) Tj"),
            ("an unmapped root sign over x + 3", "/F1 10 Tf 72 708 Td <01> Tj 8 -8 Td (x + 3) Tj 27 0 Td (= 5) Tj"),
            ("an unmapped sum sign before n = 15", "/F1 10 Tf 72 709.5 Td <01> Tj 16 -9.5 Td (n = 15) Tj"),
            ("an unmapped minus before 2x = 4", "/F1 10 Tf 72 700 Td <01> Tj 7.8 0 Td (2x = 4) Tj"),
        ] {
            assert_eq!(rows(&format!("BT {content} ET")), Vec::<String>::new(), "{what}");
        }
    }

    #[test]
    fn plain_rows_survive_tight_lines_font_changes_and_marks() {
        for (content, want) in [
            ("/F1 10 Tf 10 TL 72 700 Td (x + y = 3) Tj T* (x - y = 1) Tj", &["x + y = 3", "x - y = 1"][..]),
            ("/F1 18 Tf 72 700 Td (Solve) Tj /F1 11 Tf 0 -18 Td (x + 3 = 5) Tj", &["Solve", "x + 3 = 5"]),
            ("/F1 14 Tf 72 700 Td (1.) Tj /F1 11 Tf 18 0 Td (x) Tj 8 0.3 Td (+ 3 = 5) Tj", &["1. x + 3 = 5"]),
            ("/F1 10 Tf 72 700 Td (f) Tj /F1 7 Tf 5 3.6 Td (') Tj /F1 10 Tf 3 -3.6 Td (= 5) Tj 15 1 Td (,) Tj", &["f'= 5,"]),
        ] {
            assert_eq!(rows(&format!("BT {content} ET")), want);
        }
    }

    /// The integral of a displayed formula starts further above its row than
    /// the next line of text would, and what it governs says less without it.
    #[test]
    fn a_tall_sign_belongs_to_the_row_it_stands_in() {
        for (what, content) in [
            ("0 to 2 of x dx = 2", "/F1 10 Tf 72 713.6 Td <01> Tj /F1 7 Tf 10 -2.5 Td (2) Tj -4.4 -20 Td (0) Tj /F1 10 Tf 10.5 8.9 Td (x dx = 2) Tj"),
            ("-1/2 to 1/2 of x dx = 0", "/F1 10 Tf 72 713.6 Td [<01>] TJ /F1 7 Tf 10 -2.5 Td (1/2) Tj -4.4 -20 Td (-1/2) Tj /F1 10 Tf 18 8.9 Td (x dx = 0) Tj"),
            ("double, in A = 2 of x dx dx", "/F1 10 Tf 72 700 Td (A = 2) Tj 28 13.6 Td [<01> 200 <01>] TJ 16 -13.6 Td (x dx dx) Tj"),
        ] {
            let rows = rows(&format!("BT {content} ET"));
            assert!(!rows.iter().any(|row| row.contains("dx") || row.contains('=')), "{what}: {rows:?}");
        }
        for (what, content) in [
            ("a line", "/F1 10 Tf 72 712 Td <010203040506> Tj 15 -12 Td (x = 5) Tj"),
            ("a line set glyph by glyph", "/F1 10 Tf 72 712 Td <01> Tj 5 0 Td <02> Tj 5 0 Td <03> Tj 5 0 Td <04> Tj 0 -12 Td (x = 5) Tj"),
            ("a sign over the row's own text", "/F1 10 Tf 82 712 Td <01> Tj -10 -12 Td (x = 5) Tj"),
            ("a bullet, beside its own text", "/F1 10 Tf 72 712 Td <01> Tj 10 0 Td (Solve) Tj 0 -12 Td (x = 5) Tj"),
        ] {
            assert!(rows(&format!("BT {content} ET")).contains(&"x = 5".to_string()), "{what}");
        }
    }

    #[test]
    fn invisible_text_is_never_a_row() {
        let bytes = pdf(&["BT /F1 12 Tf 14 TL 72 720 Td (2x = 4) Tj T* 3 Tr (hidden) Tj 0 Tr ET"]);
        assert_eq!(texts(&bytes), ["2x = 4"]);
    }

    #[test]
    fn rotated_text_is_never_a_row() {
        // 90-degree text matrix: glyphs run up the page.
        let bytes = pdf(&["BT /F1 12 Tf 0 1 -1 0 200 200 Tm (2x = 4) Tj ET"]);
        assert!(texts(&bytes).is_empty());
    }

    #[test]
    fn overlapping_shows_drop_the_row() {
        let bytes =
            pdf(&["BT /F1 12 Tf 1 0 0 1 72 720 Tm (2x = 4) Tj 1 0 0 1 72 720 Tm (x = 2) Tj ET"]);
        assert!(texts(&bytes).is_empty());
    }

    #[test]
    fn a_column_gap_drops_the_row() {
        let bytes =
            pdf(&["BT /F1 12 Tf 1 0 0 1 36 720 Tm (2x = 4) Tj 1 0 0 1 480 720 Tm (x = 2) Tj ET"]);
        assert!(texts(&bytes).is_empty());
    }

    #[test]
    fn a_scan_with_only_a_picture_has_no_rows() {
        let bytes = pdf(&["q 612 0 0 792 0 0 cm /Im1 Do Q"]);
        assert!(texts(&bytes).is_empty());
    }

    #[test]
    fn tj_gaps_become_spaces_only_when_wide() {
        let bytes = pdf(&["BT /F1 12 Tf 72 720 Td [(2x) -250 (=) 30 (4)] TJ ET"]);
        assert_eq!(texts(&bytes), ["2x =4"]);
    }

    #[test]
    fn to_unicode_cid_text_extracts_by_code() {
        // Type0 font, two-byte codes, ToUnicode maps 1->x, 2->=, 3->2.
        let cmap = "/CIDInit /ProcSet findresource begin\n12 dict begin\nbegincmap\n1 begincodespacerange\n<0000> <FFFF>\nendcodespacerange\n3 beginbfchar\n<0001> <0078>\n<0002> <003D>\n<0003> <0032>\nendbfchar\nendcmap\nCMapName currentdict /CMap defineresource pop\nend\nend";
        let mut objects = vec![
            "<< /Type /Catalog /Pages 2 0 R >>".to_string(),
            "<< /Type /Pages /Kids [4 0 R] /Count 1 >>".to_string(),
            "<< /Type /Font /Subtype /Type0 /BaseFont /Synthetic /Encoding /Identity-H /DescendantFonts [5 0 R] /ToUnicode 6 0 R >>".to_string(),
            "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Contents 7 0 R /Resources << /Font << /F1 3 0 R >> >> >>".to_string(),
            "<< /Type /Font /Subtype /CIDFontType2 /BaseFont /Synthetic /CIDSystemInfo << /Registry (Adobe) /Ordering (Identity) /Supplement 0 >> /DW 600 >>".to_string(),
            format!("<< /Length {} >>\nstream\n{cmap}\nendstream", cmap.len()),
            "<< /Length 44 >>\nstream\nBT /F1 12 Tf 72 720 Td <000100020003> Tj ET\nendstream".to_string(),
        ];
        objects[6] = format!(
            "<< /Length {} >>\nstream\nBT /F1 12 Tf 72 720 Td <000100020003> Tj ET\nendstream",
            "BT /F1 12 Tf 72 720 Td <000100020003> Tj ET".len()
        );
        let _ = &mut objects;
        let bytes = assemble_pdf(&objects);
        assert_eq!(texts(&bytes), ["x=2"]);
    }

    #[test]
    fn a_code_without_unicode_proves_nothing() {
        // Code 1 is shown but the CMap above does not cover it here: use a
        // WinAnsi font at a code outside 32..126 with no mapping.
        let bytes = pdf(&["BT /F1 12 Tf 72 720 Td <01> Tj ET"]);
        assert!(texts(&bytes).is_empty());
    }

    #[test]
    fn the_fingerprint_covers_the_layer() {
        let a = pdf(&["BT /F1 12 Tf 72 720 Td (2x = 4) Tj ET"]);
        let b = pdf(&["BT /F1 12 Tf 72 720 Td (2x = 5) Tj ET"]);
        assert_eq!(extract(&a)[0].fingerprint, extract(&a)[0].fingerprint);
        assert_ne!(extract(&a)[0].fingerprint, extract(&b)[0].fingerprint);
    }

    #[test]
    fn garbage_is_no_text_layer() {
        assert!(extract(b"not a pdf").is_empty());
        assert!(extract(&[]).is_empty());
    }

    #[test]
    fn deeply_nested_arrays_fail_closed_without_stack_overflow() {
        let deep = format!("BT /F1 12 Tf 72 720 Td {} (2x=4) {} TJ ET", "[".repeat(2000), "]".repeat(2000));
        let bytes = pdf(&[&deep]);
        assert!(texts(&bytes).is_empty(), "deeply nested array must fail closed");
    }

    #[test]
    fn to_unicode_handles_bfrange_arrays_and_multiple_blocks() {
        let cmap = concat!(
            "/CIDInit /ProcSet findresource begin 12 dict begin begincmap\n",
            "1 begincodespacerange\n<0000> <FFFF>\nendcodespacerange\n",
            "1 beginbfchar\n<0010> <0078>\nendbfchar\n",
            "1 beginbfchar\n<0011> <003D>\nendbfchar\n",
            "2 beginbfrange\n",
            "<0001> <0002> [<0032> <0035>]\n",
            "<0040> <0041> <0037>\n",
            "endbfrange\n",
            "1 beginbfrange\n<0050> <0051> <0031>\nendbfrange\n",
            "endcmap end end"
        );
        let (len, map) = to_unicode(cmap.as_bytes());
        assert_eq!(len, 2);
        assert_eq!(map.get(&0x0001).map(String::as_str), Some("2"));
        assert_eq!(map.get(&0x0002).map(String::as_str), Some("5"));
        assert_eq!(map.get(&0x0040).map(String::as_str), Some("7"));
        assert_eq!(map.get(&0x0041).map(String::as_str), Some("8"));
        assert_eq!(map.get(&0x0035), None, "no fabricated out-of-phase mapping");
        assert_eq!(map.get(&0x0010).map(String::as_str), Some("x"));
        assert_eq!(map.get(&0x0011).map(String::as_str), Some("="), "second bfchar block parsed");
        assert_eq!(map.get(&0x0051).map(String::as_str), Some("2"), "second bfrange block parsed");
    }

    #[test]
    fn tj_column_gap_and_overlap_and_encoding_edge_cases_fail_closed() {
        // Two-column TJ array must be rejected.
        let col = pdf(&["BT /F1 12 Tf 72 720 Td [(1. 2x=4) -20000 (2. 3x=9)] TJ ET"]);
        assert!(texts(&col).is_empty(), "two-column TJ must drop row");
        // Overprinted back-step TJ array must be rejected.
        let overlap = pdf(&["BT /F1 12 Tf 72 720 Td [(2x=4) 5000 (x=9)] TJ ET"]);
        assert!(texts(&overlap).is_empty(), "overlapping TJ must drop row");

        // StandardEncoding + Differences keeps ASCII base AND applies Differences.
        let content = "BT /F1 12 Tf 72 720 Td <32788034> Tj ET";
        let objects = vec![
            "<< /Type /Catalog /Pages 2 0 R >>".to_string(),
            "<< /Type /Pages /Kids [4 0 R] /Count 1 >>".to_string(),
            format!(
                "<< /Type /Font /Subtype /TrueType /BaseFont /Synthetic /Encoding << /BaseEncoding /StandardEncoding /Differences [128 /equal] >> /FirstChar 32 /LastChar 128 /Widths [{} 600 600] >>",
                widths()
            ),
            "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Contents 5 0 R /Resources << /Font << /F1 3 0 R >> >> >>".to_string(),
            format!("<< /Length {} >>\nstream\n{content}\nendstream", content.len()),
        ];
        assert_eq!(texts(&assemble_pdf(&objects)), ["2x=4"]);

        // MacExpertEncoding and omitted BaseEncoding with Differences must NOT assume ASCII.
        for enc in [
            "/Encoding /MacExpertEncoding",
            "/Encoding << /Differences [128 /equal] >>",
        ] {
            let content = "BT /F1 12 Tf 72 720 Td (2x=4) Tj ET";
            let objs = vec![
                "<< /Type /Catalog /Pages 2 0 R >>".to_string(),
                "<< /Type /Pages /Kids [4 0 R] /Count 1 >>".to_string(),
                format!(
                    "<< /Type /Font /Subtype /TrueType /BaseFont /Synthetic {enc} /FirstChar 32 /LastChar 126 /Widths [{}] >>",
                    widths()
                ),
                "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Contents 5 0 R /Resources << /Font << /F1 3 0 R >> >> >>".to_string(),
                format!("<< /Length {} >>\nstream\n{content}\nendstream", content.len()),
            ];
            assert!(texts(&assemble_pdf(&objs)).is_empty(), "{enc} must not fabricate ASCII");
        }
    }
}
