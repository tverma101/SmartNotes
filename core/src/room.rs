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
use crate::model::{page_at, page_rect, Content, Item, Note, Page, PAGE_H, PAGE_W};
use crate::store::{self, Bitmap};

/// Blank working space laid under a question's print when a worksheet
/// comes in, in page units: a few lines of handwriting.
pub const ROOM_UNDER: f32 = 220.0;
/// Space one "Add room" press opens under a question.
pub const ROOM_STEP: f32 = 180.0;
/// The most space one drag of a box's bottom edge opens.
pub const ROOM_MAX: f32 = 600.0;
/// The least space one opening of room is worth making.
pub(crate) const ROOM_MIN: f32 = 24.0;
/// Writing this close to the end of its question's space opens more: about
/// a line and a half, so the next line always has somewhere to go.
pub(crate) const ROOM_NEAR: f32 = 110.0;
/// The least space writing opens by itself: a few lines at a time, so a
/// long answer stops to make room only now and then.
pub(crate) const ROOM_AUTO: f32 = 260.0;
/// Print this close to the foot of a page, under the last question, is a
/// page number or the like: it stays where it is.
const FOOT: f32 = 110.0;
/// Paper left under a page-filling band.
const MARGIN: f32 = 12.0;
/// Paper between one question's band and the next on the same page.
const BETWEEN: f32 = 24.0;
/// The visible grip under a box's bottom edge that grows it by hand,
/// in page units: just below the edge, at the right margin, outside the
/// writing area. Only a drag starting on the grip grows the box; a pen
/// stroke anywhere else, on or near the edge included, is always ink.
pub const HANDLE_W: f32 = 48.0;
pub const HANDLE_H: f32 = 14.0;
const HANDLE_GAP: f32 = 4.0;

/// The grow handle for question `q`, or None when showing one would
/// cover something: the question must sit on a printed page, the grip
/// must lie inside that page, and it must not touch another question's
/// box at all, so a stroke in that box is always its ink. "Add room"
/// still works wherever no grip fits.
pub fn grow_handle(note: &Note, q: usize) -> Option<Rect> {
    let frame = note.questions.get(q).filter(|x| x.alive)?.frame;
    let page = page_at(frame.y);
    if !note.pages.get(page).is_some_and(|p| p.back.is_some()) {
        return None;
    }
    let pr = page_rect(page);
    let grip = rect(frame.right() - HANDLE_W, frame.bottom() + HANDLE_GAP, HANDLE_W, HANDLE_H);
    if grip.x < pr.x || grip.right() > pr.right() || grip.bottom() > pr.bottom() {
        return None;
    }
    let covered = note.alive().any(|o| o != q && note.questions[o].frame.overlaps(&grip));
    (!covered).then_some(grip)
}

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
        let n = &mut self.notes[i];
        n.pages[page].back = Some(canvases[0]);
        for (j, id) in canvases.iter().enumerate().skip(1) {
            n.pages.insert(
                page + j,
                Page { back: Some(*id), starred: false, text: None },
            );
        }
        // The proven text layer follows the bands its picture was pasted
        // into: a row wholly inside a band moves with it, a row torn by
        // a band edge or pasted nowhere is dropped. Premises can then
        // only bind to rows still pointing at their own print.
        if let Some(layer) = n.pages[page].text.take() {
            let mut per_page: Vec<Vec<crate::model::SpanText>> = vec![Vec::new(); dst_pages];
            for span in layer.spans {
                for band in &bands {
                    if span.region.y >= band.src_top && span.region.bottom() <= band.src_bottom {
                        per_page[band.dst_page].push(crate::model::SpanText { region: crate::draw::rect( span.region.x, span.region.y - band.src_top + band.dst_top, span.region.w, span.region.h, ), text: span.text.clone() });
                        break;
                    }
                }
            }
            for (d, spans) in per_page.iter().enumerate() {
                if !spans.is_empty() {
                    let fp = crate::model::remapped_layer_fingerprint(layer.fingerprint, spans);
                    n.pages[page + d].text = Some(crate::model::PageText { spans: spans.clone(), fingerprint: fp });
                }
            }
        }
        let mut boxes = 0;
        for band in &bands {
            boxes += n.box_found(page + band.dst_page, &[band.frame]);
        }
        // The replaced sheet picture stays on disk: an undo entry in this
        // session may still reference it. Orphaned pictures are collected
        // when the notes are next opened, once no history can name them.
        Some(Laid { pages: dst_pages, boxes })
    }

    /// Opens up to `want` units of space under question `q`, moving
    /// everything below its box down (and its printed bands with it) as
    /// one undo step. On a printed page the cut must sit in blank paper
    /// across the whole width, and the box itself must stay on its page.
    /// Whether up to `want` units of room can open under question `q`, and
    /// how much would open. On a printed page the cut at the box's bottom
    /// must sit in blank paper across the whole width, the box must stay
    /// on its page, and no lower question's print may be torn by the
    /// split. The refusal is the reason `add_room` shows; nothing is
    /// changed, so a caller deciding whether a gesture may be claimed
    /// can ask first and stay silent.
    pub(crate) fn room_check(&mut self, q: usize, want: f32) -> Result<f32, &'static str> {
        let Screen::Note(i) = self.screen else { return Err("That space is taken by another question") };
        let Some(f) = self.notes[i].questions.get(q).filter(|x| x.alive).map(|x| x.frame) else {
            return Err("That space is taken by another question");
        };
        let page = page_at(f.y);
        let pr = page_rect(page);
        let extra = want.min(ROOM_MAX).min(pr.bottom() - 8.0 - f.bottom());
        if extra < ROOM_MIN {
            return Err("No room below this question on this page");
        }
        if let Some(back) = self.notes[i].pages.get(page).and_then(|p| p.back) {
            if self.store_dir().is_none() {
                return Err("That page won't save");
            }
            let Some(b) = self.picture(back) else { return Err("That page won't open") };
            let cut = f.bottom();
            if !find::blank_at(&b, cut - pr.y) {
                return Err("Another question is in the way there");
            }
            // The split sends every row below PAGE_H - extra to the next
            // canvas. A question below the cut whose box stays on this
            // page while some of its print crosses that line would be
            // torn in two. Refuse, leaving everything exactly as it was.
            // A question whose whole box sits below the line flows whole
            // instead: `insert_space` lands it on the next page by exactly
            // the split's offset, box, print and ink together. (The model
            // likewise refuses when a clamped box would strand its ink.)
            let boundary = PAGE_H - extra;
            let torn = self.notes[i].alive().any(|o| {
                if o == q {
                    return false;
                }
                let g = self.notes[i].questions[o].frame;
                page_at(g.y) == page
                    && g.y >= cut
                    && g.y - pr.y < boundary
                    && find::print_bottom_in(&b, g.x, g.right(), g.y - pr.y, g.bottom() - pr.y)
                        .is_some_and(|bottom| bottom > boundary)
            });
            if torn {
                return Err("That space is taken by another question");
            }
        }
        Ok(extra)
    }

    pub(crate) fn add_room(&mut self, q: usize, want: f32) -> bool {
        let Screen::Note(i) = self.screen else { return false };
        let Some(f) = self.notes[i].questions.get(q).filter(|x| x.alive).map(|x| x.frame) else { return false };
        let before = self.notes[i].keep();
        // At the foot of its page there is only one way to go: on.
        let n = &mut self.notes[i];
        if n.printed(q) && room_left(f) < ROOM_MIN {
            let premises = n.bound_premises();
            let foot = page_rect(page_at(f.bottom())).bottom();
            let free = n.room_end(q, f);
            if free < foot || free - f.bottom() >= want {
                // Already on a blank page, with paper to spare.
                n.questions[q].frame.h = (f.bottom() + want).min(free) - f.y;
            } else {
                n.carry_over(q, want);
            }
            n.rebind_premises(&premises);
        } else {
            let opened = self.room_check(q, want).and_then(|extra| self.open_at(i, q, f.bottom(), extra, None));
            if let Err(why) = opened {
                self.say(why);
                return false;
            }
        }
        let n = &mut self.notes[i];
        n.changed_since(before);
        n.edited = store::now();
        self.touch(i);
        self.ink_changed();
        true
    }

    /// Opens `extra` units of paper at `cut`, at or below question `q`'s
    /// bottom edge, and grows its box into them. The print, boxes and ink
    /// below move together. Records no undo step; on an error nothing has
    /// changed. The caller has checked that the cut tears nothing.
    fn open_at(&mut self, i: usize, q: usize, cut: f32, extra: f32, cells: Option<&find::Cells>) -> Result<(), &'static str> {
        const WONT_SAVE: &str = "That page won't save";
        let f = self.notes[i].questions[q].frame;
        let page = page_at(f.y);
        let pr = page_rect(page);
        let back = self.notes[i].pages.get(page).and_then(|p| p.back);
        let mut canvases = None;
        // A fresh page is owed only when something actually flows onto it:
        // print rows the split pushes off this page. A box clamped at the
        // page edge (its print and ink still inside it) needs none.
        let mut overflow_page = false;
        if let Some(back) = back {
            let (Some(dir), Some(b)) = (self.store_dir(), self.picture(back)) else { return Err(WONT_SAVE) };
            let boundary = PAGE_H - extra;
            let over = |c: &find::Cells| c.bottom_in(0.0, PAGE_W, boundary, PAGE_H).is_some();
            overflow_page = cells.map_or_else(|| over(&find::Cells::of(&b)), over);
            let (here, next) = split(&b, cut - pr.y, extra);
            let (here_id, next_id) = (self.new_id(), self.new_id());
            if store::save_picture_now(&dir, here_id, &here).is_err() {
                return Err(WONT_SAVE);
            }
            if store::save_picture_now(&dir, next_id, &next).is_err() {
                store::discard_picture(&dir, here_id);
                return Err(WONT_SAVE);
            }
            canvases = Some((here_id, next_id));
        }
        let premises = self.notes[i].bound_premises();
        let Some(inserted) = self.notes[i].insert_space(page, cut, extra, None, overflow_page) else {
            if let (Some((here_id, next_id)), Some(dir)) = (canvases, self.store_dir()) {
                store::discard_picture(&dir, here_id);
                store::discard_picture(&dir, next_id);
            }
            return Err("That space is taken by another question");
        };
        let n = &mut self.notes[i];
        n.questions[q].frame.h = (cut + extra).min(pr.bottom() - 8.0).max(f.bottom()) - f.y;
        let mut stray = None;
        if let Some((here_id, next_id)) = canvases {
            n.pages[page].back = Some(here_id);
            match inserted.first() {
                Some(&p) => n.pages[p].back = Some(next_id),
                // No page was inserted, so the overflow canvas is a blank
                // strip nothing references: discard it rather than leave
                // it on disk (and never as a spurious exported page).
                None => stray = Some(next_id),
            }
        }
        n.rebind_premises(&premises);
        // Only the never-referenced overflow strip is discarded here. The
        // replaced page picture stays on disk while this session's undo
        // or redo entries can still name it; orphaned pictures are
        // collected when the notes are next opened.
        if let (Some(dir), Some(id)) = (self.store_dir(), stray) {
            store::discard_picture(&dir, id);
        }
        Ok(())
    }

    /// Adds a stroke the pen just drew. On a printed page its question
    /// always has somewhere to keep going: writing near the end of its
    /// space opens more under it, and writing near the foot of the page
    /// carries the box onto a blank one. The stroke and the room it made are
    /// one undo step, and nothing above or under the pen moves. Returns the
    /// item and whether the stroke could not be kept in its question.
    pub(crate) fn add_pen_ink(&mut self, i: usize, s: Item, start: [f32; 2]) -> (usize, bool) {
        let n = &self.notes[i];
        let Some(q) = n.worksheet_question(start).filter(|_| s.is_writing()) else { return self.notes[i].add_drawn_ink(s, start) };
        let b = s.bounds;
        if b.bottom() + ROOM_NEAR <= self.notes[i].room_end(q, b) && n.worksheet_room(q, b).is_some() {
            return self.notes[i].add_drawn_ink(s, start);
        }
        // A question whose paper can't open is asked about once, not on
        // every stroke that still fits, until its page or box changes.
        let asked = self.no_room.is_some() && self.no_room == self.room_key(i, q);
        let before = if asked && n.worksheet_room(q, b).is_some() { None } else { self.open_for(i, q, b) };
        let n = &mut self.notes[i];
        let Some(before) = before else { return n.add_drawn_ink(s, start) };
        let added = n.add_drawn_ink(s, start);
        // The stroke's own step is folded into the one that takes back both.
        n.done.pop();
        n.changed_since(before);
        added
    }

    fn room_key(&self, i: usize, q: usize) -> Option<(crate::model::Id, usize, Rect, Option<crate::model::Id>)> {
        let n = &self.notes[i];
        let f = n.questions.get(q)?.frame;
        Some((n.id, q, f, n.pages.get(page_at(f.y)).and_then(|p| p.back)))
    }

    /// Makes room for ink at `b` and a little more under question `q` and
    /// returns the note as it was, or changes nothing and returns None: when the ink is a mark on the
    /// print, when it leaves the box some other way than downwards, and
    /// when no cut can be made without tearing something.
    fn open_for(&mut self, i: usize, q: usize, b: Rect) -> Option<Content> {
        let n = &self.notes[i];
        let f = n.questions[q].frame;
        let first = page_rect(page_at(f.y));
        let wide = f.union(&rect(b.x, f.y, b.w, 1.0));
        if b.y < f.y || b.x < 0.0 || b.right() > PAGE_W || n.alive().any(|o| o != q && n.questions[o].frame.overlaps(&wide)) {
            return None;
        }
        let want = b.bottom() + ROOM_NEAR;
        let back = n.pages.get(page_at(f.y)).and_then(|p| p.back)?;
        let print = find::Cells::of(&self.picture(back)?);
        // Underlining the question, or an arrow to the next one, is about
        // the print it touches, so that print must not move away from it.
        if b.y < first.bottom() {
            let rel = |y: f32| (y - first.y).clamp(0.0, PAGE_H);
            let (x0, x1) = ((b.x - 12.0).max(0.0), (b.right() + 12.0).min(PAGE_W));
            let over = print.bottom_in(x0, x1, rel(f.y), rel(f.bottom()));
            let onto = b.bottom() > f.bottom() && print.bottom_in(x0, x1, rel(f.bottom()), rel(b.bottom() + 8.0)).is_some();
            if onto || over.is_some_and(|bottom| b.y < first.y + bottom + 16.0) {
                return None;
            }
        }
        let kept = self.notes[i].keep();
        if f.bottom() <= first.bottom() && !self.open_below(i, q, want, &print) {
            self.no_room = self.room_key(i, q);
            return None;
        }
        // Still short at the foot of the page: on to a blank one.
        let n = &mut self.notes[i];
        let foot = page_rect(page_at(n.questions[q].frame.bottom())).bottom();
        if want > foot {
            let premises = n.bound_premises();
            n.carry_over(q, (want - foot).max(0.0) + ROOM_AUTO);
            n.rebind_premises(&premises);
        }
        if n.worksheet_room(q, b).is_none() {
            // Pictures made on the way are orphans, collected at next open.
            n.put_back(kept);
            return None;
        }
        Some(kept)
    }

    /// Moves what is under question `q` on its printed page down until the
    /// box can reach `want` or the foot of the page. True when the box can
    /// grow as far as it needs to, or to the foot with nothing under it.
    fn open_below(&mut self, i: usize, q: usize, want: f32, print: &find::Cells) -> bool {
        let n = &self.notes[i];
        let f = n.questions[q].frame;
        let page = page_at(f.y);
        let pr = page_rect(page);
        let occ = print.rows();
        let boxed = |o: &usize| *o != q && page_at(n.questions[*o].frame.y) == page;
        let boxes: Vec<Rect> = n.alive().filter(boxed).map(|o| n.questions[o].frame).collect();
        // The end of everything a box really holds: its blank tail may be
        // cut short at the page's foot, its print and ink may not.
        let held: Vec<Rect> = n
            .alive()
            .filter(boxed)
            .map(|o| {
                let g = n.questions[o].frame;
                let print = print.bottom_in(g.x.max(0.0), g.right().min(PAGE_W), g.y - pr.y, (g.bottom() - pr.y).min(PAGE_H));
                let ink = n.in_question(o).map(|s| s.bounds.bottom() + 4.0).fold(g.y, f32::max);
                rect(g.x, g.y, g.w, (print.map_or(g.y, |b| b + pr.y).max(ink) - g.y).max(20.0))
            })
            .collect();
        let under = |y: f32| {
            boxes.iter().any(|g| g.bottom() > y)
                || print.bottom_in(0.0, PAGE_W, (y - pr.y).min(PAGE_H), PAGE_H - FOOT).is_some()
                || n.live_items().any(|s| s.question.is_none() && page_at(s.middle()[1]) == page && s.middle()[1] > y)
        };
        if !under(f.bottom()) {
            return true;
        }
        // The highest cut at or under the box through blank paper, clear of
        // every box beside it, before the next thing under it.
        let end = boxes.iter().filter(|g| g.y >= f.bottom() && g.x < f.right() && f.x < g.right()).map(|g| g.y).fold(pr.bottom() - 8.0, f32::min);
        let clear = |y: f32| find::blank_rows(&occ, y - pr.y - 6.0, y - pr.y + 6.0) && !boxes.iter().any(|g| g.y < y && y < g.bottom());
        let steps = ((end - f.bottom()) / 4.0).max(0.0) as usize;
        let Some(cut) = (0..=steps).map(|k| f.bottom() + k as f32 * 4.0).find(|&y| clear(y)) else { return false };
        // The least opening that is worth making and whose page break falls
        // between questions. Sending everything below to the next page, so
        // the break is the cut itself, always does.
        let all = pr.bottom() - cut;
        let least = ROOM_AUTO.max(want - cut + 12.0).min(all);
        let whole = |extra: f32| {
            let y = pr.bottom() - extra;
            find::blank_rows(&occ, y - pr.y - 6.0, (y - pr.y + 6.0).min(PAGE_H))
                && !held.iter().any(|g| g.y < y && y < g.bottom())
                && !n.live_items().any(|s| s.question.is_none() && s.bounds.y < y && y < s.bounds.bottom())
        };
        let steps = ((all - least) / 4.0).max(0.0) as usize;
        let sizes: Vec<f32> = (0..=steps).map(|k| least + k as f32 * 4.0).filter(|&x| whole(x)).take(3).chain([all]).collect();
        sizes.into_iter().any(|extra| self.open_at(i, q, cut, extra, Some(print)).is_ok())
    }

    /// The question whose visible grow handle the pointer is on. Only a
    /// drag starting on that grip grows a box; every other pen stroke,
    /// starting on, inside or just below a box's bottom edge included,
    /// is ink.
    pub(crate) fn handle_question(&self, p: &Pointer) -> Option<usize> {
        let n = self.note()?;
        let cam = self.scene.camera;
        // The touch slop around a grip never reaches into another box: a
        // stroke that starts inside a box is that box's ink.
        let in_a_box = n.alive().any(|o| cam.to_screen(n.questions[o].frame).has(p.x, p.y));
        if in_a_box {
            return None;
        }
        n.alive().find(|&q| grow_handle(n, q).is_some_and(|grip| cam.to_screen(grip).grow(4.0).has(p.x, p.y)))
    }
}

/// The room a box can still grow by before it would leave its page.
pub(crate) fn room_left(frame: Rect) -> f32 {
    (page_rect(page_at(frame.y)).bottom() - 8.0 - frame.bottom()).max(0.0)
}

/// How far the fingers must part before a two-finger gesture is decided,
/// in dp: inside this, the gesture is held undecided and does nothing.
pub(crate) const PINCH_SLOP: f32 = 8.0;
/// An undecided two-finger gesture is handed back after this long.
pub(crate) const PINCH_TIMEOUT: f64 = 0.160;
/// A spread at least this fast, in dp per second of finger separation,
/// settles the opening by its direction rather than by how far it got.
pub(crate) const PINCH_FLING: f32 = 500.0;

/// Who owns a two-finger gesture so far.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Pinch {
    Undecided,
    Claim,
    Reject,
}

/// Decides ownership from how the finger separation changed since the
/// second finger came down: a mostly vertical spread claims the gesture
/// for opening room under a worksheet question. A pinch shut, or a
/// mostly sideways change, is ordinary zoom and is rejected here; inside
/// the slop nothing is decided yet.
pub(crate) fn pinch_decide(span_dx: f32, span_dy: f32) -> Pinch {
    let (ax, ay) = (span_dx.abs(), span_dy.abs());
    if ay < PINCH_SLOP && ax < PINCH_SLOP {
        return Pinch::Undecided;
    }
    if span_dy >= PINCH_SLOP && ay >= ax * 1.5 {
        Pinch::Claim
    } else {
        Pinch::Reject
    }
}

/// Whether a released spread opens the room: a flick wins over position,
/// otherwise the spread must have got at least half of `travel` (the
/// space one press of Add room opens). Either way the room that opens is
/// the space spread so far, never more, so nothing jumps on release.
pub(crate) fn pinch_settles_open(extra: f32, travel: f32, velocity: f32) -> bool {
    if extra < ROOM_MIN {
        return false;
    }
    if velocity.abs() >= PINCH_FLING {
        return velocity > 0.0;
    }
    travel > 0.0 && extra >= travel * 0.5
}

/// The least finger travel, in dp, for a checked-step gesture to count.
pub(crate) const PINCH_STEP_MIN: f32 = 20.0;
/// Travel, in dp, at which a slow checked-step gesture settles on release.
pub(crate) const PINCH_STEP_TRAVEL: f32 = 44.0;

/// Decides ownership of a two-finger gesture over one checked step from
/// how the finger separation changed since the second finger came down:
/// a mostly vertical spread opens one level, a mostly vertical closing
/// backs out one level, and either is rejected to ordinary zoom when
/// that direction has no level to move to. Inside the slop nothing is
/// decided yet. A claimed gesture changes nothing until it settles on
/// release, when `pinch_settles_step` decides by travel or by fling.
pub(crate) fn pinch_decide_two_way(span_dx: f32, span_dy: f32, allow_open: bool, allow_close: bool) -> Pinch {
    let (ax, ay) = (span_dx.abs(), span_dy.abs());
    if ay < PINCH_SLOP && ax < PINCH_SLOP {
        return Pinch::Undecided;
    }
    if ay >= ax * 1.5 && span_dy >= PINCH_SLOP {
        if allow_open { Pinch::Claim } else { Pinch::Reject }
    } else if ay >= ax * 1.5 && span_dy <= -PINCH_SLOP {
        if allow_close { Pinch::Claim } else { Pinch::Reject }
    } else {
        Pinch::Reject
    }
}

/// Whether a released checked-step gesture moves its level: below the
/// least travel nothing settles, a flick settles in its direction, and
/// otherwise the fingers must have travelled `PINCH_STEP_TRAVEL`.
pub(crate) fn pinch_settles_step(span_change: f32, velocity: f32) -> bool {
    let travel = span_change.abs();
    if travel < PINCH_STEP_MIN {
        return false;
    }
    if velocity.abs() >= PINCH_FLING {
        return span_change.is_sign_positive() == velocity.is_sign_positive();
    }
    travel >= PINCH_STEP_TRAVEL
}

impl App {
    /// The question whose bottom edge two fingers at screen `a` and `b`
    /// straddle, or None for ordinary zoom: the page must be a printed
    /// worksheet page, no graph may be under the fingers, no pen stroke
    /// or text box may be in progress, both fingers must sit within the
    /// box's span (a finger's width past either side), one above the
    /// edge and one at or below it, and the full opening must be safe to
    /// make. The edge nearest the fingers' midpoint wins. While a question
    /// is in focus, only its own edge counts.
    pub(crate) fn pinch_target(&mut self, a: [f32; 2], b: [f32; 2]) -> Option<usize> {
        if self.reading
            || self.typing.is_some()
            || self.live.is_some()
            || self.pressed.is_some()
            || self.aid.holding()
            || self.aid.lifting()
        {
            return None;
        }
        let Screen::Note(i) = self.screen else { return None };
        let cam = self.camera;
        let (wa, wb) = (cam.to_world(a[0], a[1]), cam.to_world(b[0], b[1]));
        let margin = 24.0 / cam.zoom.max(0.05);
        let (lo, hi) = (wa[1].min(wb[1]), wa[1].max(wb[1]));
        let mid_y = (wa[1] + wb[1]) / 2.0;
        let questions: Vec<usize> = self.notes[i].alive().collect();
        let mut best: Option<(f32, usize)> = None;
        for q in questions {
            if self.focus.is_some_and(|f| f != q) {
                continue;
            }
            let f = self.notes[i].questions[q].frame;
            let page = page_at(f.y);
            if !self.notes[i].pages.get(page).is_some_and(|p| p.back.is_some()) {
                continue;
            }
            let inside = |x: f32| x >= f.x - margin && x <= f.right() + margin;
            if !inside(wa[0]) || !inside(wb[0]) || !(lo < f.bottom() && hi >= f.bottom()) {
                continue;
            }
            if self.room_check(q, ROOM_MAX).is_err() {
                continue;
            }
            let d = (mid_y - f.bottom()).abs();
            if best.is_none_or(|(bd, _)| d < bd) {
                best = Some((d, q));
            }
        }
        best.map(|(_, q)| q)
    }
}
