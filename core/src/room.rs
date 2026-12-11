//! Working room on a worksheet: room laid out under each question when a
//! page comes in, and room opened by hand under one question.
//!
//! A page picture is only ever cut in horizontal bands of blank paper
//! between questions, and the bands' pixels are copied row for row, never
//! rescaled. Each band lands on a blank page-sized canvas, so the note
//! format does not change and old notes open exactly as they did.
use crate::app::{App, Pointer, Screen};
use crate::draw::{rect, Rect};
use crate::find;
use crate::model::{page_at, page_rect, Body, Id, Page, PAGE_H, PAGE_W};
use std::path::Path;
use crate::store::{self, Bitmap};

/// Blank working space laid under a question's print when a worksheet
/// comes in, in page units: a few lines of handwriting.
pub const ROOM_UNDER: f32 = 220.0;
/// Space one "Add room" press opens under a question.
pub const ROOM_STEP: f32 = 180.0;
/// The most space one drag of a box's bottom edge opens.
pub const ROOM_MAX: f32 = 600.0;
/// Paper left under a page-filling band.
const MARGIN: f32 = 12.0;
/// Paper between one question's band and the next on the same page.
const BETWEEN: f32 = 24.0;

/// One horizontal band of a source page, and where it lands: rows
/// `src_top..src_bottom` of the source, pasted unchanged at `dst_top` on
/// output page `dst_page` (counted from the source page), with the
/// question's final box, already in that output page's units.
pub struct Band {
    pub src_top: f32,
    pub src_bottom: f32,
    pub dst_page: usize,
    pub dst_top: f32,
    pub frame: Rect,
}

/// How a page with its questions boxed would lay out with `room` units of
/// working space under each question's print. Returns None, leaving the
/// page exactly as it was, when the questions sit in columns, when no
/// full-width blank band separates two questions, or when one question's
/// band is taller than a page.
pub fn plan(page: &Bitmap, first: bool, room: f32) -> Option<Vec<Band>> {
    let (found, occ) = find::survey(page, first);
    plan_found(&found, &occ, room)
}

/// The layout for questions already found on a page and the page's
/// row-by-row print occupancy, both from one survey of the print. The
/// import path passes its survey straight through, so a page is scanned
/// once, when it comes in, and never again per frame.
pub fn plan_found(found: &[find::Found], occ: &[bool], room: f32) -> Option<Vec<Band>> {
    let mut qs: Vec<find::Found> = found.to_vec();
    if qs.is_empty() {
        return None;
    }
    qs.sort_by(|a, b| a.frame.y.total_cmp(&b.frame.y));
    for w in qs.windows(2) {
        if w[1].frame.y < w[0].frame.bottom() - 4.0 {
            return None;
        }
    }
    let mut cuts = Vec::new();
    for w in qs.windows(2) {
        cuts.push(find::blank_cut(occ, w[0].print.bottom(), w[1].print.y)?);
    }
    let mut bands = Vec::new();
    let (mut dst_page, mut cursor) = (0usize, 0.0f32);
    for (i, q) in qs.iter().enumerate() {
        let src_top = if i == 0 { 0.0 } else { cuts[i - 1] };
        let src_bottom = cuts.get(i).copied().unwrap_or(PAGE_H);
        if src_bottom <= src_top {
            return None;
        }
        let rel_top = q.frame.y - src_top;
        let box_bottom = q.print.bottom() - src_top + room;
        let chunk = (src_bottom - src_top).max(box_bottom);
        if chunk > PAGE_H - MARGIN {
            return None;
        }
        if cursor > 0.0 && cursor + chunk > PAGE_H - MARGIN {
            dst_page += 1;
            cursor = 0.0;
        }
        let frame = rect(q.frame.x, cursor + rel_top, q.frame.w, box_bottom - rel_top);
        if frame.h <= 0.0 || frame.bottom() > PAGE_H - 4.0 {
            return None;
        }
        bands.push(Band { src_top, src_bottom, dst_page, dst_top: cursor, frame });
        cursor += chunk + BETWEEN;
    }
    Some(bands)
}

/// A blank white picture the size of `src`, ready to receive whole rows.
fn canvas_like(src: &Bitmap) -> Bitmap {
    Bitmap { w: src.w, h: src.h, rgba: vec![255u8; (src.w * src.h * 4) as usize] }
}

fn px(page: &Bitmap, units: f32) -> u32 {
    ((units * page.h as f32 / PAGE_H).round() as i64).clamp(0, page.h as i64) as u32
}

/// Copies the rows of `src` between `src_top` and `src_bottom` (page
/// units) into `dst` at `dst_top`, unchanged, row for row. Both canvases
/// are the same size, so the row counts agree exactly.
fn paste(dst: &mut Bitmap, src: &Bitmap, src_top: f32, src_bottom: f32, dst_top: f32) {
    let (mut sy, mut dy) = (px(src, src_top), px(dst, dst_top));
    let mut left = px(src, src_bottom).saturating_sub(sy);
    let w = (dst.w as usize * 4).min(src.w as usize * 4);
    while left > 0 && sy < src.h && dy < dst.h {
        let (s, d) = ((sy * src.w) as usize * 4, (dy * dst.w) as usize * 4);
        dst.rgba[d..d + w].copy_from_slice(&src.rgba[s..s + w]);
        sy += 1;
        dy += 1;
        left -= 1;
    }
}

/// Splits a page picture at `cut` (page units) and opens `extra` units of
/// blank paper there: the rows below the cut move down by `extra`, and
/// the rows that fall off the bottom form a second picture. Returns the
/// picture for this page and the one for the next.
pub fn split(page: &Bitmap, cut: f32, extra: f32) -> (Bitmap, Bitmap) {
    let (cut_px, extra_px) = (px(page, cut), px(page, extra));
    let moved = page.h - cut_px;
    let (keep, over) = (moved.saturating_sub(extra_px), moved.min(extra_px));
    let mut here = canvas_like(page);
    paste(&mut here, page, 0.0, cut, 0.0);
    let keep_bottom = cut + keep as f32 * PAGE_H / page.h.max(1) as f32;
    paste(&mut here, page, cut, keep_bottom, cut + extra);
    let mut next = canvas_like(page);
    let over_top = PAGE_H - over as f32 * PAGE_H / page.h.max(1) as f32;
    paste(&mut next, page, over_top, PAGE_H, 0.0);
    (here, next)
}

/// What laying out one page with room produced: how many pages it became,
/// and how many questions were boxed.
pub(crate) struct Laid {
    pub pages: usize,
    pub boxes: usize,
}

impl App {
    /// Boxes the questions on one fresh printed page with working room,
    /// splitting its picture into bands on new pages as needed. Only for a
    /// page holding no ink and no boxes yet: moving print under existing
    /// ink is the by-hand operation's job, with its checks. Returns None
    /// to leave the page as it was.
    pub(crate) fn lay_out_room(&mut self, i: usize, page: usize, b: &Bitmap, found: &[find::Found], occ: &[bool]) -> Option<Laid> {
        let n = &self.notes[i];
        if n.live_items().any(|s| page_at(s.middle()[1]) == page) || n.alive().any(|q| page_at(n.questions[q].frame.y) == page) {
            return None;
        }
        let dir = self.store_dir()?;
        let bands = plan_found(found, occ, ROOM_UNDER)?;
        let dst_pages = bands.iter().map(|x| x.dst_page).max()? + 1;
        let mut canvases = Vec::new();
        for d in 0..dst_pages {
            let mut c = canvas_like(b);
            for band in bands.iter().filter(|x| x.dst_page == d) {
                paste(&mut c, b, band.src_top, band.src_bottom, band.dst_top);
            }
            let id = self.new_id();
            if store::save_picture(&dir, id, &c).is_err() {
                // Nothing was swapped in, so nothing may be left behind.
                canvases.iter().for_each(|&saved| store::discard_picture(&dir, saved));
                return None;
            }
            canvases.push(id);
        }
        let replaced = self.notes[i].pages[page].back;
        let n = &mut self.notes[i];
        n.pages[page].back = Some(canvases[0]);
        for (j, id) in canvases.iter().enumerate().skip(1) {
            n.pages.insert(page + j, Page { back: Some(*id), starred: false });
        }
        let mut boxes = 0;
        for band in &bands {
            boxes += n.box_found(page + band.dst_page, &[band.frame]);
        }
        if let Some(old) = replaced {
            self.discard_if_unused(&dir, old);
        }
        Some(Laid { pages: dst_pages, boxes })
    }

    /// Opens up to `want` units of space under question `q`, moving
    /// everything below its box down (and its printed bands with it) as
    /// one undo step. On a printed page the cut must sit in blank paper
    /// across the whole width, and the box itself must stay on its page.
    pub(crate) fn add_room(&mut self, q: usize, want: f32) -> bool {
        let Screen::Note(i) = self.screen else { return false };
        let Some(f) = self.notes[i].questions.get(q).filter(|x| x.alive).map(|x| x.frame) else { return false };
        let page = page_at(f.y);
        let pr = page_rect(page);
        let extra = want.min(ROOM_MAX).min(pr.bottom() - 8.0 - f.bottom());
        if extra < 24.0 {
            self.say("No room below this question on this page");
            return false;
        }
        let cut = f.bottom();
        let back = self.notes[i].pages.get(page).and_then(|p| p.back);
        let mut canvases = None;
        // A fresh page is owed only when something actually flows onto it:
        // print rows the split pushes off this page. A box clamped at the
        // page edge (its print and ink still inside it) needs none.
        let mut overflow_page = false;
        if let Some(back) = back {
            let Some(dir) = self.store_dir() else {
                self.say("That page won't save");
                return false;
            };
            let Some(b) = self.picture(back) else {
                self.say("That page won't open");
                return false;
            };
            if !find::blank_at(&b, cut - pr.y) {
                self.say("Another question is in the way there");
                return false;
            }
            // The split sends every row below PAGE_H - extra to the next
            // canvas. A question below the cut whose print crosses that
            // line would be torn in two: its box and ink stay here while
            // part of its print lands on the next page. Refuse, leaving
            // everything exactly as it was. (The model likewise refuses
            // when a clamped box would strand its ink.)
            let boundary = PAGE_H - extra;
            let torn = self.notes[i].alive().any(|o| {
                if o == q {
                    return false;
                }
                let g = self.notes[i].questions[o].frame;
                page_at(g.y) == page
                    && g.y >= cut
                    && find::print_bottom_in(&b, g.x, g.right(), g.y - pr.y, g.bottom() - pr.y)
                        .is_some_and(|bottom| bottom > boundary)
            });
            if torn {
                self.say("That space is taken by another question");
                return false;
            }
            overflow_page = find::print_bottom_in(&b, 0.0, PAGE_W, boundary, PAGE_H).is_some();
            let (here, next) = split(&b, cut - pr.y, extra);
            let (here_id, next_id) = (self.new_id(), self.new_id());
            if store::save_picture(&dir, here_id, &here).is_err() {
                self.say("That page won't save");
                return false;
            }
            if store::save_picture(&dir, next_id, &next).is_err() {
                store::discard_picture(&dir, here_id);
                self.say("That page won't save");
                return false;
            }
            canvases = Some((here_id, next_id));
        }
        let before = self.notes[i].keep();
        let Some(inserted) = self.notes[i].insert_space(page, cut, extra, Some(q), overflow_page) else {
            if let (Some((here_id, next_id)), Some(dir)) = (canvases, self.store_dir()) {
                store::discard_picture(&dir, here_id);
                store::discard_picture(&dir, next_id);
            }
            self.say("That space is taken by another question");
            return false;
        };
        let mut stray = None;
        if let Some((here_id, next_id)) = canvases {
            let n = &mut self.notes[i];
            n.pages[page].back = Some(here_id);
            match inserted.first() {
                Some(&p) => n.pages[p].back = Some(next_id),
                // No page was inserted, so the overflow canvas is a blank
                // strip nothing references: discard it rather than leave
                // it on disk (and never as a spurious exported page).
                None => stray = Some(next_id),
            }
        }
        if let Some(dir) = self.store_dir() {
            if let Some(id) = stray {
                store::discard_picture(&dir, id);
            }
            if let Some(old) = back {
                self.discard_if_unused(&dir, old);
            }
        }
        let n = &mut self.notes[i];
        n.changed_since(before);
        n.edited = store::now();
        self.touch(i);
        self.ink_changed();
        true
    }

    /// Whether any note's page or picture item still references `id`.
    /// A page may be shared (arrange copies a back id), so every note
    /// counts, not just the one being changed.
    fn picture_in_use(&self, id: Id) -> bool {
        self.notes.iter().any(|n| {
            n.pages.iter().any(|p| p.back == Some(id))
                || n.items.iter().any(|s| matches!(s.body, Body::Picture(p) if p == id))
        })
    }

    /// Deletes a replaced page picture once nothing references it, so
    /// swapped-out sheets do not accumulate on disk without bound. Built-in
    /// pages have no file and are never touched.
    fn discard_if_unused(&self, dir: &Path, id: Id) {
        if id < crate::demo::BUILT_IN && !self.picture_in_use(id) {
            store::discard_picture(dir, id);
        }
    }

    /// The question whose bottom edge the pointer is on, for growing its
    /// box by hand: on the edge line, within the box's width, on a
    /// printed page.
    pub(crate) fn edge_question(&self, p: &Pointer) -> Option<usize> {
        let n = self.note()?;
        let cam = self.scene.camera;
        let mut best: Option<(f32, usize)> = None;
        for (i, q) in n.questions.iter().enumerate() {
            if !q.alive {
                continue;
            }
            let f = q.frame;
            let page = page_at(f.y);
            if !n.pages.get(page).is_some_and(|x| x.back.is_some()) {
                continue;
            }
            let on = cam.to_screen(f);
            let y_edge = on.y + on.h;
            if (p.y - y_edge).abs() <= 16.0 && p.x >= on.x - 10.0 && p.x <= on.right() + 10.0 {
                let d = (p.y - y_edge).abs();
                if best.is_none_or(|(b, _)| d < b) {
                    best = Some((d, i));
                }
            }
        }
        best.map(|(_, i)| i)
    }
}

/// The room a box can still grow by before it would leave its page.
pub(crate) fn room_left(frame: Rect) -> f32 {
    (page_rect(page_at(frame.y)).bottom() - 8.0 - frame.bottom()).max(0.0)
}
