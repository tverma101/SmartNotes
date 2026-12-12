//! Which pen strokes drew which characters of a line that was read.
//!
//! The reader says what a whole line reads, not where each character is.
//! A line written straight across has one clump of ink per character, so
//! when the clumps and the characters agree in number and in the shapes
//! that can't be mistaken, each character's strokes are known. Anything
//! less, such as a stacked fraction or two letters run together, is
//! refused: a mark on the wrong character is worse than none.
use crate::draw::Rect;
use std::ops::Range;

/// Characters a transcript holds that a pen never drew as such.
fn unwritten(c: char) -> bool {
    c.is_whitespace() || matches!(c, '^' | '*' | '·')
}

fn minus(c: char) -> bool {
    matches!(c, '-' | '−' | '–')
}

/// A level stroke, as in a minus or each half of an equals sign.
fn flat(b: &Rect) -> bool {
    b.w >= 2.5 * b.h.max(1.0)
}

/// For the characters of `text` in the byte range `span`, the strokes that
/// drew them, as indices into `strokes`, the bounds of every stroke of the
/// line. None unless every character of the line is accounted for.
pub fn strokes_of(text: &str, span: Range<usize>, strokes: &[Rect]) -> Option<Vec<usize>> {
    let written: Vec<(usize, char)> = text.char_indices().filter(|(_, c)| !unwritten(*c)).collect();
    if span.start >= span.end || written.is_empty() || written.iter().any(|(_, c)| matches!(c, '√' | '∫' | '∑' | '_' | '{' | '}' | '\\')) {
        return None;
    }
    let mut order: Vec<usize> = (0..strokes.len()).collect();
    order.sort_by(|&a, &b| strokes[a].x.total_cmp(&strokes[b].x));
    let mut clumps: Vec<(f32, f32, Vec<usize>)> = Vec::new();
    for k in order {
        let b = &strokes[k];
        if let Some((left, right, held)) = clumps.last_mut() {
            // Strokes of one character lie over each other; neighbours at
            // most touch. A stem has no width, so its middle decides.
            let over = right.min(b.right()) - left.max(b.x);
            let least = (*right - *left).min(b.w);
            let middle = b.x + b.w / 2.0;
            if over > 0.5 * least && over > 0.0 || least < 4.0 && *left < middle && middle < *right {
                *left = left.min(b.x);
                *right = right.max(b.right());
                held.push(k);
                continue;
            }
        }
        clumps.push((b.x, b.right(), vec![k]));
    }
    if clumps.len() != written.len() {
        return None;
    }
    // The signs check the count: a line in step has every equals and minus
    // sign exactly where its level strokes are, and nowhere else.
    for ((_, c), (_, _, held)) in written.iter().zip(&clumps) {
        let level = held.iter().all(|&k| flat(&strokes[k]));
        let fits = match held.len() {
            1 => level == minus(*c),
            2 if level => *c == '=',
            _ => !minus(*c) && *c != '=',
        };
        if !fits {
            return None;
        }
    }
    let mut out: Vec<usize> = written.iter().zip(&clumps).filter(|((at, _), _)| span.contains(at)).flat_map(|(_, clump)| clump.2.iter().copied()).collect();
    out.sort_unstable();
    (!out.is_empty()).then_some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::draw::rect;
    use crate::hand::write;

    fn bounds(points: &[crate::model::Point]) -> Rect {
        let (mut a, mut b) = ([f32::MAX; 2], [f32::MIN; 2]);
        for p in points {
            a = [a[0].min(p.x), a[1].min(p.y)];
            b = [b[0].max(p.x), b[1].max(p.y)];
        }
        rect(a[0], a[1], b[0] - a[0], b[1] - a[1])
    }

    /// A line's stroke bounds, and the character each stroke belongs to.
    fn line(s: &str, seed: u32) -> (Vec<Rect>, Vec<usize>) {
        let mut out = (Vec::new(), Vec::new());
        // The pen draws a true minus; the reader writes a hyphen.
        for (k, (_, made)) in write(&s.replace('-', "−"), 100.0, 300.0, 37.0, seed).into_iter().enumerate() {
            for points in made {
                out.0.push(bounds(&points));
                out.1.push(k);
            }
        }
        out
    }

    #[test]
    fn a_sure_match_is_always_the_right_strokes() {
        let mut sure = 0;
        let texts = ["2x+3=7", "x-4=10", "3x-5=7", "x=4", "5x+2=12", "x+3-2x-2=0", "7-x=3"];
        for text in texts {
            for seed in 0..40 {
                let (strokes, owner) = line(text, seed);
                for at in 0..text.len() {
                    let Some(got) = strokes_of(text, at..at + 1, &strokes) else { continue };
                    let want: Vec<usize> = (0..owner.len()).filter(|&k| owner[k] == at).collect();
                    assert_eq!(got, want, "{text:?} character {at}, seed {seed}");
                    sure += 1;
                }
            }
        }
        assert!(sure > 800, "plain lines are usually sure: {sure}");
    }

    #[test]
    fn a_line_read_otherwise_than_written_is_refused() {
        for seed in 0..40 {
            let (strokes, _) = line("2x+3=7", seed);
            for wrong in ["2x+3=17", "2x-3=7", "2x3=7", "x+3=7", "2x+37=", "", "√x+3=7"] {
                assert_eq!(strokes_of(wrong, 0..1, &strokes), None, "{wrong:?}, seed {seed}");
            }
            assert_eq!(strokes_of("2x+3=7", 2..2, &strokes), None, "a missing term has no strokes");
        }
        // A stacked fraction is one clump for three characters.
        let half = [rect(10.0, 0.0, 10.0, 20.0), rect(5.0, 25.0, 20.0, 1.0), rect(10.0, 30.0, 10.0, 20.0)];
        assert_eq!(strokes_of("1/2", 0..1, &half), None);
    }
}
