//! Lays out a text box: lists, sides, sums, and typed math checks.
use crate::check::{check, LineState};
use crate::draw::{Face, Rect, Text};
use crate::math::{
    is_derivative, is_equation, is_identity, is_relation, is_trig_claim, Rational,
};
use crate::model::{List, Look, Side};

/// Line height, in letter sizes.
pub const LEAD: f32 = 1.35;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Mark {
    None,
    Dot,
    Number(usize),
    /// A box to tick.
    Check(bool),
}

/// One line of text as it will be drawn.
pub struct Run {
    pub text: String,
    /// How far in it starts, and how wide it is.
    pub x: f32,
    pub w: f32,
    pub mark: Mark,
    /// The answer, if it's a sum ending in "=".
    pub sum: Option<String>,
    /// The checked state of this typed paragraph, recomputed from the text.
    pub state: Option<LineState>,
    /// The paragraph this run belongs to, and its state on every wrapped run.
    pub para: usize,
    pub para_state: Option<LineState>,
}

pub fn face(look: &Look) -> Face {
    if look.bold { Face::SemiBold } else { Face::Regular }
}

/// How far list items are set in.
pub fn indent(look: &Look, size: f32) -> f32 {
    if look.list == List::None { 0.0 } else { size * 1.45 }
}

/// A line that can carry an equation hint: one complete `=`, not an
/// inequality. A sum ending in `=` is left alone.
fn equation(para: &str) -> bool {
    let line = para.trim();
    !line.is_empty() && is_equation(line)
}

/// A typed derivation line: a complete equation or inequality, with no empty
/// side, or one expression that can be rewritten as an identity. Sums ending
/// in `=` are still left alone.
fn relation(para: &str) -> bool {
    let line = para.trim();
    !line.is_empty() && (is_relation(line) || is_identity(line))
}

/// One paragraph of a typed box, trimmed.
pub fn paragraph(text: &str, para: usize) -> Option<&str> {
    text.split('\n').nth(para).map(str::trim)
}

/// A stable key for a paragraph the writer chose to ignore. It covers the
/// paragraph's own text and place, so editing that line retires the ignore
/// and moving other lines cannot slide it onto different work.
pub fn ignore_key(text: &str, para: usize) -> Option<u64> {
    let line = paragraph(text, para)?;
    if line.is_empty() {
        return None;
    }
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    let mut put = |part: &str| {
        for b in part.as_bytes() {
            h ^= *b as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        // One separator, so "ab" + "c" differs from "a" + "bc".
        h ^= 0xff;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    };
    put(line);
    put(&para.to_string());
    Some(h)
}

/// The proven context for a wrong typed paragraph, if there is one. Prose
/// breaks the chain, so only the consecutive equation run counts.
pub fn context(text: &str, para: usize) -> Option<(&str, &str)> {
    let paras: Vec<&str> = text.split('\n').collect();
    let current = paragraph(text, para)?;
    if !equation(current) {
        return None;
    }
    let states = checks(text);
    if !matches!(states.get(para), Some(Some(LineState::Wrong { .. } | LineState::Carried { .. }))) {
        return None;
    }
    let start = paras[..para].iter().rposition(|p| !equation(p)).map_or(0, |i| i + 1);
    let previous = (start..para).rev().find(|&i| {
        equation(paras[i])
            && matches!(states.get(i), Some(Some(LineState::Premise | LineState::Proven | LineState::Recovered)))
    })?;
    Some((paras[previous].trim(), current))
}

/// The checked state of each paragraph. Consecutive relation paragraphs form
/// a derivation; a prose or sum line breaks the chain.
pub fn checks(text: &str) -> Vec<Option<LineState>> {
    let paras: Vec<&str> = text.split('\n').collect();
    let mut out = vec![None; paras.len()];
    let mut at = 0;
    while at < paras.len() {
        if !relation(paras[at]) {
            at += 1;
            continue;
        }
        let end = (at..paras.len()).find(|&i| !relation(paras[i])).unwrap_or(paras.len());
        // One equation is a premise, not a step; leave it and lone graph
        // equations unmarked. A lone limit, derivative or trigonometric claim
        // is complete, so it is checked on its own.
        if end - at > 1
            || crate::math::is_limit(paras[at])
            || is_derivative(paras[at])
            || is_trig_claim(paras[at])
        {
            let lines: Vec<&str> = paras[at..end].iter().map(|s| s.trim()).collect();
            for (i, state) in check(&lines).lines.into_iter().enumerate() {
                out[at + i] = Some(state);
            }
        }
        at = end;
    }
    out
}

pub fn runs(t: &Text, text: &str, size: f32, look: &Look, ticks: u64, room: f32, sums: bool) -> Vec<Run> {
    let (face, from) = (face(look), indent(look, size));
    let room = (room - from).max(size);
    let states = checks(text);
    let mut out = Vec::new();
    for (k, para) in text.split('\n').enumerate() {
        let lines = t.wrap(face, size, para, room);
        let last = lines.len() - 1;
        for (i, line) in lines.into_iter().enumerate() {
            let w = t.width(face, size, line.trim_end());
            let x = from
                + match look.side {
                    Side::Left => 0.0,
                    Side::Middle => (room - w) / 2.0,
                    Side::Right => room - w,
                };
            let mark = match look.list {
                _ if i > 0 => Mark::None,
                List::None => Mark::None,
                List::Dots => Mark::Dot,
                List::Numbers => Mark::Number(k + 1),
                List::Checks => Mark::Check(k < 64 && ticks >> k & 1 == 1),
            };
            let sum = if sums && i == last { answer(para) } else { None };
            let para_state = states.get(k).cloned().flatten();
            let state = if i == last { para_state.clone() } else { None };
            out.push(Run { text: line, x, w, mark, sum, state, para: k, para_state });
        }
    }
    out
}

/// Where a caret at a character offset is drawn, in page units.
pub fn caret_spot(t: &Text, text: &str, size: f32, look: &Look, b: &Rect, caret: usize) -> (f32, f32) {
    let runs = runs(t, text, size, look, 0, b.w, false);
    if runs.is_empty() {
        return (b.x, b.y + size * 0.15);
    }
    let (mut rest, mut para, mut local) = (caret.min(text.chars().count()), 0, 0);
    for (i, p) in text.split('\n').enumerate() {
        let n = p.chars().count();
        if rest <= n {
            (para, local) = (i, rest);
            break;
        }
        rest -= n + 1;
        (para, local) = (i + 1, rest);
    }
    let face = face(look);
    let mut last = None;
    let mut remaining = local;
    for (n, r) in runs.iter().enumerate() {
        if r.para != para {
            continue;
        }
        last = Some(n);
        let len = r.text.chars().count();
        if remaining <= len {
            let prefix: String = r.text.chars().take(remaining).collect();
            return (b.x + r.x + t.width(face, size, &prefix), b.y + n as f32 * size * LEAD + size * 0.15);
        }
        remaining -= len;
    }
    if let Some(n) = last {
        let r = &runs[n];
        return (b.x + r.x + t.width(face, size, &r.text), b.y + n as f32 * size * LEAD + size * 0.15);
    }
    (b.x, b.y + size * 0.15)
}

/// Which checklist line has its box at (x, y).
pub fn check_at(t: &Text, text: &str, size: f32, look: &Look, b: &Rect, x: f32, y: f32) -> Option<usize> {
    if look.list != List::Checks || x < b.x - 12.0 || x > b.x + indent(look, size) {
        return None;
    }
    let at = ((y - b.y) / (size * LEAD)).floor();
    let runs = runs(t, text, size, look, 0, b.w, false);
    if at < 0.0 || !matches!(runs.get(at as usize)?.mark, Mark::Check(_)) {
        return None;
    }
    Some(runs[..at as usize].iter().filter(|r| r.mark != Mark::None).count()).filter(|k| *k < 64)
}

// ---- sums ----

/// Decimals when they come out even, otherwise the fraction.
fn show(v: Rational) -> String {
    let (n, d) = (v.numer(), v.denom());
    let mut scale = 1i128;
    for places in 0..=6usize {
        if scale % d == 0 {
            let Some(v) = n.checked_mul(scale / d) else { break };
            let s = format!("{:0>w$}", v.unsigned_abs(), w = places + 1);
            let (a, b) = s.split_at(s.len() - places);
            let dot = if places > 0 { "." } else { "" };
            return format!("{}{a}{dot}{b}", if v < 0 { "−" } else { "" });
        }
        scale *= 10;
    }
    format!("{}{}/{d}", if n < 0 { "−" } else { "" }, n.unsigned_abs())
}

struct Sum {
    s: Vec<char>,
    at: usize,
    deep: u8,
}

impl Sum {
    fn peek(&self) -> Option<char> {
        self.s.get(self.at).copied()
    }
    fn eat(&mut self, any: &str) -> Option<char> {
        let c = self.peek().filter(|c| any.contains(*c))?;
        self.at += 1;
        Some(c)
    }
    fn add(&mut self) -> Option<Rational> {
        self.deep += 1;
        if self.deep > 40 {
            return None;
        }
        let mut v = self.multiply()?;
        while let Some(c) = self.eat("+-−–") {
            let o = self.multiply()?;
            v = v.plus(if c == '+' { o } else { o.negated()? })?;
        }
        self.deep -= 1;
        Some(v)
    }
    fn multiply(&mut self) -> Option<Rational> {
        let mut v = self.sign()?;
        while let Some(c) = self.eat("*×·/÷") {
            let o = self.sign()?;
            v = if "/÷".contains(c) { v.over(o)? } else { v.times(o)? };
        }
        Some(v)
    }
    fn sign(&mut self) -> Option<Rational> {
        if self.eat("-−–").is_some() {
            let v = self.sign()?;
            return v.negated();
        }
        let v = self.one()?;
        if self.eat("^").is_some() {
            let by = self.sign()?;
            if by.denom() != 1 || by.numer().unsigned_abs() > 64 {
                return None;
            }
            return v.pow(i32::try_from(by.numer()).ok()?);
        }
        if let Some(c) = self.eat("²³") {
            return v.pow(if c == '²' { 2 } else { 3 });
        }
        Some(v)
    }
    fn one(&mut self) -> Option<Rational> {
        if self.eat("(").is_some() {
            let v = self.add()?;
            self.eat(")")?;
            return Some(v);
        }
        let (mut n, mut d, mut seen, mut dot) = (0i128, 1i128, false, false);
        while let Some(c) = self.peek() {
            match c {
                '0'..='9' => {
                    n = n.checked_mul(10)?.checked_add(c as i128 - '0' as i128)?;
                    if dot {
                        d = d.checked_mul(10)?;
                    }
                    seen = true;
                }
                '.' if !dot => dot = true,
                _ => break,
            }
            self.at += 1;
        }
        if seen { Rational::new(n, d) } else { None }
    }
}

/// What "12 × 4 =" comes to. None if it isn't all numbers.
pub fn answer(s: &str) -> Option<String> {
    let s = s.trim_end().strip_suffix('=')?;
    let s = s.rsplit('=').next()?;
    let s: Vec<char> = s.chars().filter(|c| !c.is_whitespace()).collect();
    if s.iter().all(|c| c.is_ascii_digit() || *c == '.') {
        return None;
    }
    let mut p = Sum { s, at: 0, deep: 0 };
    let v = p.add()?;
    (p.at == p.s.len()).then(|| show(v))
}

#[cfg(test)]
mod tests {
    use super::{answer, checks, context, equation, ignore_key};
    use crate::check::LineState;
    use crate::math::is_equation;

    #[test]
    fn consecutive_equations_get_per_line_states() {
        let states = checks("2x+6=14\n2x=8\nx=5");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
        assert!(matches!(states[2], Some(LineState::Wrong { .. })));
    }

    #[test]
    fn typed_inequalities_join_the_checked_chain() {
        let states = checks("2x+3<7\n2x<4\nx<2\nx<3");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
        assert_eq!(states[2], Some(LineState::Proven));
        assert!(matches!(states[3], Some(LineState::Wrong { .. })));
    }

    #[test]
    fn typed_numeric_rewrites_join_the_chain() {
        let states = checks("1/2 + 1/4 = 3/4\n3/4 = 0.75");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
        let states = checks("50% = 1/2\n1/2 = 0.5");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
        let states = checks("2:3 = 4:6\n4:6 = 6:9");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
    }

    #[test]
    fn lone_limit_claims_are_checked_without_editing_an_equation_chain() {
        let states = checks("lim_{x->1} (x^2-1)/(x-1) = 2");
        assert!(matches!(states[0], Some(LineState::Limit { .. })));
        let states = checks("2x+6=14\nlim_{x->1} (x+1) = 2\n2x=8");
        assert_eq!(states[0], Some(LineState::Premise));
        assert!(matches!(states[1], Some(LineState::Limit { .. })));
        assert_eq!(states[2], Some(LineState::Proven));
        let states = checks("lim_{x->0} sin(2x)/x = 2");
        assert!(matches!(states[0], Some(LineState::Unsupported(_))));
        assert_eq!(context("2x+6=14\nlim_{x->1} (x+1) = 3", 1), None);
        assert!(!is_equation("lim_{x->1} (x+1) = 2"));
    }

    #[test]
    fn typed_identity_rewrites_join_the_checked_chain() {
        let states = checks("(x+1)(x-1)\nx^2-1\nx^2+1");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
        assert!(matches!(states[2], Some(LineState::Wrong { .. })));
        let states = checks("(x^2-1)/(x-1)\nx+1");
        assert_eq!(states[0], Some(LineState::Premise));
        assert!(matches!(states[1], Some(LineState::Wrong { .. })));
    }

    #[test]
    fn identity_and_relation_lines_are_not_judged_by_two_lanes() {
        let states = checks("(x+1)(x-1)\nx^2-1=0");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Unsupported(crate::math::StepError::MixedForms)));
    }

    #[test]
    fn rounded_numeric_work_does_not_supply_exact_context() {
        let states = checks("1/3 ≈ 0.333\n333/1000 = 0.333");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Unsupported(crate::math::StepError::ApproximateContext)));
    }

    #[test]
    fn prose_and_sums_break_the_typed_chain() {
        let states = checks("2x+6=14\n2x=8\nthe working below\nx=4");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
        assert_eq!(states[2], None);
        assert_eq!(states[3], None);
        assert_eq!(checks("12 × 4 =\n2+2="), [None, None]);
        assert_eq!(checks("y = x^2"), [None]);
    }

    #[test]
    fn hints_only_follow_equations() {
        assert!(equation("x=1"));
        assert!(equation("x=1 or x=2"));
        assert!(!equation("x<=1"));
        assert!(!equation("x<1"));
        assert!(!equation("12 × 4 ="));
    }

    #[test]
    fn unsupported_typed_math_is_grey_and_breaks_the_chain() {
        let states = checks("x^0.5=2\nx=2");
        assert!(matches!(states[0], Some(LineState::Unsupported(_))));
        assert_eq!(states[1], Some(LineState::Unsupported(crate::math::StepError::NoContext)));
    }

    #[test]
    fn ignore_keys_follow_the_line_and_its_place() {
        let text = "2x+6=14\n2x=8\nx=5";
        let key = ignore_key(text, 2).unwrap();
        assert_eq!(ignore_key(text, 2), Some(key));
        assert_ne!(ignore_key(text, 1), Some(key));
        assert_ne!(ignore_key("2x+6=14\n2x=8\nx=4", 2), Some(key));
    }

    #[test]
    fn sums_stay_exact() {
        assert_eq!(answer("12 × 4 =").as_deref(), Some("48"));
        assert_eq!(answer("1 ÷ 3 + 1 ÷ 6 =").as_deref(), Some("0.5"));
        assert_eq!(answer("2^10 =").as_deref(), Some("1024"));
        assert_eq!(answer("2^-3 =").as_deref(), Some("0.125"));
        assert_eq!(answer("1 ÷ 0 ="), None);
    }
}
