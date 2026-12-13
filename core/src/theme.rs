pub type Rgba = [u8; 4];

pub const fn rgb(h: u32) -> Rgba {
    [(h >> 16) as u8, (h >> 8) as u8, h as u8, 255]
}

pub const PAPER: Rgba = rgb(0xffffff);
/// Behind everything that isn't paper.
pub const BASE: Rgba = rgb(0xf6f6f5);
pub const DESK: Rgba = rgb(0xe9e9e7);
pub const INK: Rgba = rgb(0x0a0e0c);
/// The app's own ink and cards. A hair off INK and PAPER, so that `dim` can
/// tell them from what's written on a page.
pub const TEXT: Rgba = rgb(0x0a0e0d);
pub const CARD: Rgba = rgb(0xfefffe);
pub const LINE: Rgba = rgb(0xdededc);
pub const SOFT: Rgba = rgb(0x656565);
/// Whatever is chosen: black, or white in the dark. A hair off INK too.
pub const PICK: Rgba = rgb(0x0a0e0f);
pub const SKY: Rgba = rgb(0x3fb2ff);
pub const COBALT: Rgba = rgb(0x2f6fff);
pub const VIOLET: Rgba = rgb(0xa45bff);
pub const MINT: Rgba = rgb(0x17d69e);
pub const AMBER: Rgba = rgb(0xffc81f);
pub const PINK: Rgba = rgb(0xff5fa2);
pub const OK: Rgba = rgb(0x0b8f63);
pub const BAD: Rgba = rgb(0xc2261c);
/// The domain-only verdict: true wherever both sides are defined, with a
/// diamond mark that carries it without colour. A mid amber that reads on
/// white paper and on the dark theme alike.
pub const YELLOW: Rgba = rgb(0xa87600);
pub const PLUM: Rgba = rgb(0x8b3fa8);
pub const IDLE: Rgba = rgb(0xb0b0b0);
pub const NIGHT: Rgba = rgb(0x15191b);

/// Pen colours, six to a row.
pub const PALETTE: [Rgba; 18] = [
    INK, rgb(0x6b756f), rgb(0xb9c2bc), rgb(0x1b2a6b), COBALT, SKY,
    rgb(0xe5342b), rgb(0xff8a1f), AMBER, rgb(0x7cc21a), rgb(0x0f9d6b), rgb(0x12a9b5),
    PLUM, VIOLET, PINK, rgb(0x7a4a2b), rgb(0xc79a6b), rgb(0xffffff),
];
pub const MARKERS: [Rgba; 6] = [rgb(0xfff08a), rgb(0xd9f58f), rgb(0xaef0d8), rgb(0xb9deff), rgb(0xffc9e0), rgb(0xffdcae)];
pub const BLOCKS: [Rgba; 6] = [SKY, MINT, AMBER, COBALT, VIOLET, PINK];
/// Paper colours. The last one is dark.
pub const TINTS: [Rgba; 5] = [PAPER, rgb(0xfffaec), rgb(0xf0faf4), rgb(0xf0f5ff), NIGHT];

pub fn mix(a: Rgba, b: Rgba, t: f32) -> Rgba {
    let m = |i: usize| (a[i] as f32 + (b[i] as f32 - a[i] as f32) * t).round() as u8;
    [m(0), m(1), m(2), m(3)]
}

pub fn alpha(c: Rgba, a: f32) -> Rgba {
    [c[0], c[1], c[2], (c[3] as f32 * a) as u8]
}

/// How the app's own colours look in the dark.
pub fn dim(c: Rgba) -> Rgba {
    let d = match [c[0], c[1], c[2], 255] {
        BASE => rgb(0x171717),
        CARD => rgb(0x232323),
        TEXT | PICK => rgb(0xf1f5f2),
        LINE => rgb(0x3b3b3b),
        SOFT => rgb(0xa9a9a9),
        IDLE => rgb(0x777777),
        _ => return c,
    };
    [d[0], d[1], d[2], c[3]]
}

/// Hue, saturation and brightness, each 0 to 1.
pub fn hsv(c: Rgba) -> [f32; 3] {
    let [r, g, b] = [c[0], c[1], c[2]].map(|v| v as f32 / 255.0);
    let (most, least) = (r.max(g).max(b), r.min(g).min(b));
    let d = most - least;
    let h = match () {
        _ if d < 1e-4 => 0.6,
        _ if most == r => ((g - b) / d).rem_euclid(6.0) / 6.0,
        _ if most == g => ((b - r) / d + 2.0) / 6.0,
        _ => ((r - g) / d + 4.0) / 6.0,
    };
    [h, if most > 0.0 { d / most } else { 0.0 }, most]
}

pub fn from_hsv([h, s, v]: [f32; 3]) -> Rgba {
    let f = |n: f32| {
        let k = (n + h * 6.0) % 6.0;
        ((v - v * s * k.min(4.0 - k).clamp(0.0, 1.0)) * 255.0).round() as u8
    };
    [f(5.0), f(3.0), f(1.0), 255]
}

pub fn dark(c: Rgba) -> bool {
    (c[0] as u32 * 3 + c[1] as u32 * 6 + c[2] as u32) < 1000
}

/// Ink as seen on this paper: black ink turns white on dark paper.
pub fn seen(c: Rgba, paper: Rgba) -> Rgba {
    if dark(paper) && dark(c) { rgb(0xf3f6f4) } else { c }
}

/// How far apart two colours are in brightness, from 1 (the same) to 21
/// (black on white), as WCAG 2 measures it.
pub fn contrast(a: Rgba, b: Rgba) -> f32 {
    let light = |c: Rgba| {
        let [r, g, b] = [c[0], c[1], c[2]].map(|v| {
            let v = v as f32 / 255.0;
            if v <= 0.04045 { v / 12.92 } else { ((v + 0.055) / 1.055).powf(2.4) }
        });
        0.2126 * r + 0.7152 * g + 0.0722 * b
    };
    let (a, b) = (light(a), light(b));
    (a.max(b) + 0.05) / (a.min(b) + 0.05)
}

/// The least contrast for a colour that has to be read, not just noticed.
pub const READABLE: f32 = 4.5;

/// `c`, moved no further towards black or white than it takes to stand out
/// from everything it is drawn `on`. It keeps its hue, so red stays red.
pub fn stand_out(c: Rgba, on: &[Rgba], least: f32) -> Rgba {
    let worst = |c: Rgba| on.iter().map(|p| contrast(c, *p)).fold(f32::MAX, f32::min);
    let ends = [[0, 0, 0, c[3]], [255, 255, 255, c[3]]];
    (0..=20)
        .flat_map(|k| ends.map(|end| mix(c, end, k as f32 / 20.0)))
        .find(|c| worst(*c) >= least)
        .unwrap_or(if worst(ends[0]) >= worst(ends[1]) { ends[0] } else { ends[1] })
}

/// Highlighter as it ends up on this paper.
pub fn highlighted(marker: Rgba, paper: Rgba) -> Rgba {
    let mut out = paper;
    for k in 0..3 {
        out[k] = if dark(paper) { paper[k].max((marker[k] as f32 * 0.42) as u8) } else { paper[k].min(marker[k]) };
    }
    out
}

/// The colour for ink that a wrong step's help points at: readable on
/// everything under it, and unlike the pen that wrote it. Never the red or
/// green that mean wrong and right.
pub fn pointed(pen: Rgba, on: &[Rgba]) -> Rgba {
    let apart = |c: Rgba| (0..3).map(|k| (c[k] as i32 - pen[k] as i32).pow(2)).sum::<i32>();
    // Pen strokes are thick, so where both can't be had, such as white ink
    // under highlighter on dark paper, being told apart matters more.
    [READABLE, 3.0]
        .into_iter()
        .flat_map(|least| [PLUM, COBALT, AMBER, rgb(0x8a5a00)].map(|c| stand_out(c, on, least)))
        .find(|c| apart(*c) >= 90 * 90)
        .unwrap_or_else(|| stand_out(PLUM, on, READABLE))
}

/// The colour a wrong term's own strokes are redrawn in, standing there
/// with no help open: `base` (the error colour) moved towards black or
/// white only as far as it takes to read on everything under it and to
/// be told apart from the pen that wrote the stroke, so a red pen on
/// white paper gets a deep red, not the same red twice. Hue is kept, so
/// it stays the error colour.
pub fn wrong_ink(pen: Rgba, on: &[Rgba], base: Rgba) -> Rgba {
    let apart = |c: Rgba| (0..3).map(|k| (c[k] as i32 - pen[k] as i32).pow(2)).sum::<i32>();
    let worst = |c: Rgba| on.iter().map(|p| contrast(c, *p)).fold(f32::MAX, f32::min);
    let ends = [[0, 0, 0, base[3]], [255, 255, 255, base[3]]];
    let search = |least: f32, far: i32| {
        (0..=40)
            .flat_map(|k| ends.map(move |end| mix(base, end, k as f32 / 40.0)))
            .find(|c| worst(*c) >= least && apart(*c) >= far * far)
    };
    search(READABLE, 90)
        .or_else(|| search(3.0, 90))
        .or_else(|| search(READABLE, 50))
        .or_else(|| search(3.0, 50))
        .unwrap_or_else(|| stand_out(base, on, READABLE))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn marks_and_pointed_ink_read_on_every_paper_under_any_highlighter() {
        assert!((contrast(rgb(0), rgb(0xffffff)) - 21.0).abs() < 0.01);
        for paper in TINTS {
            for mark in [BAD, rgb(0xd86a00), OK, rgb(0x1769c9), PLUM] {
                let c = stand_out(mark, &[paper], READABLE);
                assert!(contrast(c, paper) >= READABLE, "{mark:?} on {paper:?}");
                let (was, now) = (hsv(mark)[0], hsv(c)[0]);
                let turn = (was - now).abs();
                assert!(turn.min(1.0 - turn) < 0.02, "{mark:?} keeps its hue: {c:?}");
            }
            for pen in PALETTE.into_iter().chain([INK]) {
                let pen = seen(pen, paper);
                for on in std::iter::once(vec![paper]).chain(MARKERS.map(|m| vec![paper, highlighted(m, paper)])) {
                    let c = pointed(pen, &on);
                    let least = if on.len() == 1 { READABLE } else { 3.0 };
                    assert!(on.iter().all(|p| contrast(c, *p) >= least), "{c:?} on {on:?}");
                    let apart = (0..3).map(|k| (c[k] as i32 - pen[k] as i32).pow(2)).sum::<i32>();
                    assert!(apart >= 90 * 90, "{c:?} can be told from the pen {pen:?} on {paper:?}");
                }
            }
        }
        // A colour that already reads is left exactly as it is.
        assert_eq!(stand_out(BAD, &[PAPER], READABLE), BAD);
    }

    #[test]
    fn wrong_ink_reads_and_differs_from_the_pen_on_every_paper() {
        let apart = |a: Rgba, b: Rgba| (0..3).map(|k| (a[k] as i32 - b[k] as i32).pow(2)).sum::<i32>();
        // Every pen on every paper, plain and under every highlighter
        // (and on the grey ruling lines). Patterned paper has the same
        // base colours as plain paper here.
        for paper in TINTS.into_iter().chain([LINE]) {
            for hl in MARKERS {
                for pen0 in PALETTE {
                    let pen = seen(pen0, paper);
                    let on = [paper, highlighted(hl, paper)];
                    for base in [BAD, rgb(0xd86a00)] {
                        let c = wrong_ink(pen, &on, base);
                        assert!(contrast(c, on[0]) >= 3.0 && contrast(c, on[1]) >= 3.0, "{c:?} base {base:?} pen {pen:?} on {on:?}");
                        assert!(apart(c, pen) >= 50 * 50, "{c:?} too close to pen {pen:?} on {on:?}");
                        let (was, now) = (hsv(base)[0], hsv(c)[0]);
                        let turn = (was - now).abs();
                        assert!(turn.min(1.0 - turn) < 0.03, "{c:?} keeps the error hue of {base:?}");
                    }
                }
            }
        }
        // The red pen on white, seen plainly: deep red, far from the pen.
        let red = rgb(0xe5342b);
        let c = wrong_ink(seen(red, PAPER), &[PAPER], BAD);
        assert!(apart(c, red) >= 90 * 90, "red pen gets a visibly different red: {c:?}");
        assert_eq!(wrong_ink(seen(INK, PAPER), &[PAPER], BAD), BAD, "black ink on white keeps the error colour itself");
    }
}
