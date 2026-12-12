//! The long-division scaffold: a rectangle the user places inside a
//! boxed question, whose cells are the verified source of every role
//! in a structured division record (CHK-10).
//!
//! The reader contract returns one flat transcript per line, with no
//! roles, so a freehand bracket's divisor, dividend, quotient, work
//! rows and remainder cannot be bound without guessing. The scaffold
//! removes the guess: the user drags the scaffold (with the Question
//! tool, inside a question they already boxed), the app stores the
//! rectangle the user chose, and the cell rectangles are computed from
//! it by the fixed layout below. A stroke's cell is the cell holding
//! the stroke's middle — the same rule printed-worksheet adoption
//! already uses — and each cell's ink is read separately through the
//! existing reader seam. A cell's role is therefore where the user put
//! it, never what the ink looks like.
//!
//! The scaffold rectangle is stored relative to its question's frame,
//! so the moves that shift a frame (making room, inserting space,
//! rearranging) carry the scaffold with the ink it governs. Work rows
//! are fixed bands: [`MAX_STEPS`] bracket steps (or partial-quotients
//! chunks), far more than whole-number divisions in this slice need.
//! Place value is verified from the per-cell transcripts themselves:
//! the bracket checker consumes the dividend's digits place by place
//! and checks each quotient digit, product and brought-down remainder
//! against that exact arithmetic ([`crate::math::check_bracket`]).
use crate::draw::{rect, Rect};
use crate::math::DivKind;
use serde::{Deserialize, Serialize};

/// Work-row pairs a scaffold holds: bracket steps, or partial chunks.
pub const MAX_STEPS: usize = 8;

/// Gap between the divisor cell and the dividend cell, where the
/// bracket bar is drawn.
const BAR: f32 = 12.0;

/// The smallest band a placed scaffold may use, so digits can be
/// written one row per band and still group as separate lines.
const MIN_BAND: f32 = 28.0;

/// One scaffold cell: a verified role and its rectangle.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum DivCell {
    /// The divisor, left of the bracket bar.
    Divisor,
    /// The dividend, inside the bracket.
    Dividend,
    /// The claimed quotient, over the dividend.
    Quotient,
    /// The claimed final remainder (partial quotients only), under
    /// the last running remainder.
    FinalRemainder,
    /// Bracket step `i`: quotient digit times divisor.
    Product(usize),
    /// Bracket step `i`: remainder with the next digit brought down.
    Remainder(usize),
    /// Partial chunk `i`: the amount subtracted at this row.
    Chunk(usize),
    /// Partial chunk `i`: what remains after subtracting it.
    After(usize),
}

/// A long-division scaffold placed inside a question. `rel` is the
/// rectangle the user dragged, relative to the question frame's
/// top-left corner.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct DivScaffold {
    pub kind: DivKind,
    pub rel: Rect,
}

impl DivScaffold {
    /// Horizontal bands in this layout: quotient, dividend row, then
    /// a pair per work row (plus the final-remainder band).
    pub fn bands(&self) -> usize {
        match self.kind {
            DivKind::Bracket => 2 + 2 * MAX_STEPS,
            DivKind::Partial => 3 + 2 * MAX_STEPS,
        }
    }

    /// The smallest rectangle a user may place for this layout.
    pub fn min_size(kind: DivKind) -> (f32, f32) {
        let probe = DivScaffold { kind, rel: rect(0.0, 0.0, 1.0, 1.0) };
        (280.0, MIN_BAND * probe.bands() as f32)
    }

    /// The scaffold rectangle in note coordinates for a question frame.
    pub fn rect(&self, frame: Rect) -> Rect {
        rect(frame.x + self.rel.x, frame.y + self.rel.y, self.rel.w, self.rel.h)
    }

    /// A stable hash of kind and placement, mixed into line
    /// fingerprints so installing, replacing or removing a scaffold
    /// invalidates the question's stamp and schedules a re-read even
    /// though the ink did not move.
    pub fn hash(&self) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        let mut mix = |v: u64| {
            h ^= v;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        };
        mix(match self.kind {
            DivKind::Bracket => 1,
            DivKind::Partial => 2,
        });
        for v in [self.rel.x, self.rel.y, self.rel.w, self.rel.h] {
            mix(v.to_bits() as u64);
        }
        h
    }

    /// Every cell in read order, with its rectangle in note
    /// coordinates. Bracket order: divisor, dividend, quotient, then
    /// per step product and remainder. Partial order: divisor,
    /// dividend, quotient, final remainder, then per chunk subtracted
    /// amount and running remainder.
    pub fn cells(&self, frame: Rect) -> Vec<(DivCell, Rect)> {
        let r = self.rect(frame);
        let band = r.h / self.bands() as f32;
        let near = r.y;
        let dw = (r.w * 0.2).clamp(48.0, 120.0);
        let inner_x = r.x + dw + BAR;
        let inner_w = (r.right() - inner_x).max(0.0);
        let inner = |i: usize| rect(inner_x, near + i as f32 * band, inner_w, band);
        let mut out = vec![
            (DivCell::Divisor, rect(r.x, near + band, dw, band)),
            (DivCell::Dividend, inner(1)),
            (DivCell::Quotient, inner(0)),
        ];
        match self.kind {
            DivKind::Bracket => {
                for i in 0..MAX_STEPS {
                    out.push((DivCell::Product(i), inner(2 + 2 * i)));
                    out.push((DivCell::Remainder(i), inner(3 + 2 * i)));
                }
            }
            DivKind::Partial => {
                out.push((DivCell::FinalRemainder, inner(2 + 2 * MAX_STEPS)));
                for i in 0..MAX_STEPS {
                    out.push((DivCell::Chunk(i), inner(2 + 2 * i)));
                    out.push((DivCell::After(i), inner(3 + 2 * i)));
                }
            }
        }
        out
    }

    /// The index (in [`DivScaffold::cells`] order) of the cell holding
    /// a point, if any. Cells never overlap, so at most one matches.
    pub fn cell_at(&self, frame: Rect, x: f32, y: f32) -> Option<usize> {
        self.cells(frame).iter().position(|(_, r)| r.has(x, y))
    }

    /// Horizontal rules the scaffold drawing shows: under the quotient
    /// row and under each subtracted/product row, plus the bracket bar
    /// and top over the dividend in the bracket layout. Returned as
    /// `(from, to)` segments in note coordinates, recomputed from the
    /// same bands as the cells so the drawing and the reading agree.
    pub fn guides(&self, frame: Rect) -> Vec<([f32; 2], [f32; 2])> {
        let r = self.rect(frame);
        let band = r.h / self.bands() as f32;
        let dw = (r.w * 0.2).clamp(48.0, 120.0);
        let bar_x = r.x + dw + BAR / 2.0;
        let inner_x = r.x + dw + BAR;
        let mut segs = Vec::new();
        if self.kind == DivKind::Bracket {
            // The bracket: down between divisor and dividend, then
            // over the dividend beneath the quotient row.
            segs.push(([bar_x, r.y + band], [bar_x, r.bottom()]));
            segs.push(([bar_x, r.y + band], [r.right(), r.y + band]));
        }
        // A rule under the quotient row and under every work row that
        // is subtracted from (product rows in the bracket layout,
        // chunk rows in partial quotients).
        segs.push(([inner_x, r.y + band], [r.right(), r.y + band]));
        for i in 0..MAX_STEPS {
            let y = r.y + (3 + 2 * i) as f32 * band;
            segs.push(([inner_x, y], [r.right(), y]));
        }
        segs
    }
}
