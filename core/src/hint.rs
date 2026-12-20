//! Small repairs for a line the checker already proved wrong.
//!
//! Every candidate is tried against `math::check_step`; only an exact proof can
//! become a specific hint. No repair is invented, and an unsolved case falls
//! back to a generic "check this step".

use crate::math::{check_step, is_discrete_claim, Step};

const MAX_EDITS: usize = 512;

/// The kind of edit a hint points at.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Sign,
    Number,
    Operator,
}

/// One proven, minimal edit. `start..end` are character offsets in the line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Repair {
    pub kind: Kind,
    pub start: usize,
    pub end: usize,
    pub from: String,
    pub to: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Hint {
    Repair(Repair),
    Generic,
}

impl Repair {
    /// The corrected line: the proven replacement spliced back in.
    pub fn apply(&self, line: &str) -> Option<String> {
        let chars: Vec<char> = line.chars().collect();
        if self.start > self.end || self.end > chars.len() {
            return None;
        }
        let mut out = String::with_capacity(line.len() + self.to.len());
        out.extend(&chars[..self.start]);
        out.push_str(&self.to);
        out.extend(&chars[self.end..]);
        Some(out)
    }
}

impl Hint {
    /// Short, plain text for the card. Specific kinds never guess beyond the
    /// proven repair they point at.
    pub fn message(&self) -> &'static str {
        match self {
            Hint::Repair(Repair { kind: Kind::Sign, .. }) => "Check the sign here.",
            Hint::Repair(Repair { kind: Kind::Number, .. }) => "Check this number.",
            Hint::Repair(Repair { kind: Kind::Operator, .. }) => "Check this operation.",
            Hint::Generic => "Check this step.",
        }
    }
}

/// Every proven small repair of a wrong line, the best of them, and
/// whether exactly one repair proves: only then is its place certainly
/// the slip. `None` when the line is not proved wrong against
/// `previous`, as in `hint`.
pub struct Repairs {
    pub best: Option<Repair>,
    pub unique: bool,
}

/// Returns a hint only when `previous -> current` is proven wrong. Every
/// candidate is bounded and deterministic; a specific repair must be proven.
pub fn hint(previous: &str, current: &str) -> Option<Hint> {
    Some(repairs(previous, current)?.best.map_or(Hint::Generic, Hint::Repair))
}

pub fn repairs(previous: &str, current: &str) -> Option<Repairs> {
    // Discrete claims carry their own exact witness and take no repair
    // hint, exactly as the main card already suppresses them.
    if is_discrete_claim(previous) || is_discrete_claim(current) {
        return None;
    }
    if !matches!(check_step(previous, current), Step::Wrong { .. }) {
        return None;
    }
    let chars: Vec<char> = current.chars().collect();
    let previous_numbers = numbers(previous);
    // A claim wrong with nothing before it states its own question, so only
    // its answer may change. Changing the question would prove a line
    // nobody was asked for.
    let alone = matches!(check_step("", current), Step::Wrong { .. });
    let open = if alone { answer_span(&chars) } else { 0..chars.len() };
    let mut best: Option<(u8, Repair)> = None;
    let mut proven: std::collections::HashSet<(usize, usize, String)> = std::collections::HashSet::new();
    for edit in edits(&chars, &previous_numbers) {
        if edit.start < open.start || edit.end > open.end {
            continue;
        }
        let line = apply(&chars, &edit);
        if line == current || clumsy(&line) > clumsy(current) || check_step(previous, &line) != Step::Right {
            continue;
        }
        proven.insert((edit.start, edit.end, edit.replacement.clone()));
        let repair = Repair {
            kind: edit.kind,
            start: edit.start,
            end: edit.end,
            from: chars[edit.start..edit.end].iter().collect(),
            to: edit.replacement.clone(),
        };
        let key = (edit.rank, edit.start, edit.end, repair.to.clone());
        let better = best
            .as_ref()
            .is_none_or(|(rank, old)| key < (*rank, old.start, old.end, old.to.clone()));
        if better {
            best = Some((edit.rank, repair));
        }
    }
    Some(Repairs { best: best.map(|(_, repair)| repair), unique: proven.len() == 1 })
}

/// The characters of a claim that state its answer: after its last equals
/// sign and before any condition. Empty when there is no telling, as with
/// an answer written first.
fn answer_span(chars: &[char]) -> std::ops::Range<usize> {
    let none = chars.len()..chars.len();
    let lone = |i: usize| {
        chars[i] == '=' && !(i > 0 && matches!(chars[i - 1], '<' | '>' | '!')) && chars.get(i + 1) != Some(&'=')
    };
    let Some(at) = (0..chars.len()).rev().find(|&i| lone(i)) else { return none };
    let tail: String = chars[at + 1..].iter().collect();
    if ["int", "lim", "sum", "d/d", "∫", "∑"].iter().any(|word| tail.contains(word)) {
        return none;
    }
    // A comma ends the answer only outside brackets, so a point or a list
    // such as (1, 3) stays whole.
    let mut depth = 0i32;
    let top_comma = tail
        .char_indices()
        .find(|&(_, c)| {
            match c {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                _ => {}
            }
            c == ',' && depth <= 0
        })
        .map(|(byte, _)| byte);
    let end = [" for ", " where ", " when ", " if "]
        .iter()
        .filter_map(|word| tail.find(word))
        .chain(top_comma)
        .min()
        .map_or(chars.len(), |byte| at + 1 + tail[..byte].chars().count());
    at + 1..end
}

/// How many roots and powers of nought or one a line holds. A repair that
/// adds one may be true, but it is not how anybody writes the answer.
fn clumsy(line: &str) -> usize {
    ["sqrt(0)", "sqrt(1)", "^0", "^1", "^(0)", "^(1)"]
        .iter()
        .map(|form| {
            line.match_indices(form)
                .filter(|(at, _)| form.ends_with(')') || !line[at + form.len()..].starts_with(|c: char| c.is_ascii_digit() || c == '.'))
                .count()
        })
        .sum()
}

struct Edit {
    start: usize,
    end: usize,
    replacement: String,
    kind: Kind,
    /// Lower is a more plausible small repair.
    rank: u8,
}

impl Edit {
    fn new(start: usize, end: usize, replacement: impl Into<String>, kind: Kind, rank: u8) -> Self {
        Edit { start, end, replacement: replacement.into(), kind, rank }
    }
}

fn apply(chars: &[char], edit: &Edit) -> String {
    let mut out = String::with_capacity(chars.len() + edit.replacement.len());
    out.extend(&chars[..edit.start]);
    out.push_str(&edit.replacement);
    out.extend(&chars[edit.end..]);
    out
}

fn edits(chars: &[char], previous_numbers: &[i128]) -> Vec<Edit> {
    let mut out = Vec::new();
    for (i, c) in chars.iter().enumerate() {
        // A minus that opens an answer is unpaired: flipping it leaves
        // nothing there, never a stray `+` after the equals sign.
        let opens = chars[..i].iter().rev().find(|p| !p.is_whitespace()).is_none_or(|p| *p == '=');
        let replacement = match c {
            '+' => Some("-"),
            '-' | '−' | '–' => Some(if opens { "" } else { "+" }),
            '*' | '×' => Some("/"),
            '/' | '÷' => Some("*"),
            _ => None,
        };
        if let Some(r) = replacement {
            let kind = if "+-−–".contains(*c) { Kind::Sign } else { Kind::Operator };
            out.push(Edit::new(i, i + 1, r, kind, if kind == Kind::Sign { 0 } else { 1 }));
        }
    }
    for (start, end) in numbers_in(chars) {
        let text: String = chars[start..end].iter().collect();
        let Ok(n) = text.parse::<i128>() else { continue };
        let mut values = Vec::new();
        for (offset, c) in chars[start..end].iter().enumerate() {
            let old = c.to_digit(10).unwrap_or(0);
            for d in 0..=9 {
                if d != old {
                    values.push(replace_digit(&text, offset, d));
                }
            }
        }
        let half = (n % 2 == 0).then_some(n / 2);
        for (v, rank) in [
            (n.checked_mul(2), 2),
            (half, 2),
            (n.checked_sub(1), 3),
            (n.checked_add(1), 4),
            (n.checked_neg(), 5),
        ] {
            if let Some(v) = v.filter(|v| *v != n) {
                out.push(Edit::new(start, end, v.to_string(), Kind::Number, rank));
            }
        }
        for v in previous_numbers.iter().filter(|v| **v != n).take(32) {
            out.push(Edit::new(start, end, v.to_string(), Kind::Number, 5));
        }
        let mut seen = std::collections::HashSet::new();
        for value in values {
            if seen.insert(value.clone()) {
                out.push(Edit::new(start, end, value, Kind::Number, 6));
            }
        }
    }
    out.truncate(MAX_EDITS);
    out
}

/// Replaces one decimal digit in a number token.
fn replace_digit(text: &str, at: usize, digit: u32) -> String {
    let mut chars: Vec<char> = text.chars().collect();
    chars[at] = char::from_digit(digit, 10).unwrap_or('0');
    chars.into_iter().collect()
}

fn numbers(s: &str) -> Vec<i128> {
    let chars: Vec<char> = s.chars().collect();
    numbers_in(&chars)
        .into_iter()
        .filter_map(|(start, end)| chars[start..end].iter().collect::<String>().parse().ok())
        .collect()
}

fn numbers_in(chars: &[char]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        if chars[i].is_ascii_digit() {
            let start = i;
            while i < chars.len() && chars[i].is_ascii_digit() {
                i += 1;
            }
            out.push((start, i));
        } else {
            i += 1;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn repair(previous: &str, current: &str) -> Repair {
        match hint(previous, current) {
            Some(Hint::Repair(r)) => r,
            other => panic!("expected a repair, got {other:?}"),
        }
    }

    #[test]
    fn a_flipped_sign_is_pointed_at_exactly() {
        let r = repair("2x+6=14", "2x-6=14");
        assert_eq!(r.kind, Kind::Sign);
        assert_eq!((r.from.as_str(), r.to.as_str()), ("-", "+"));
        assert_eq!(Hint::Repair(r).message(), "Check the sign here.");
    }

    #[test]
    fn a_distribution_slip_is_found_by_the_proof() {
        let r = repair("2(x+3)=14", "2x+3=14");
        assert_eq!(r.kind, Kind::Number);
        assert_eq!((r.from.as_str(), r.to.as_str()), ("3", "6"));
    }

    #[test]
    fn a_wrong_operation_is_pointed_at() {
        let r = repair("2x*3=24", "2x/3=24");
        assert_eq!(r.kind, Kind::Operator);
        assert_eq!((r.from.as_str(), r.to.as_str()), ("/", "*"));
    }

    #[test]
    fn arithmetic_and_inverse_repairs_are_found() {
        let r = repair("2x+6=14", "2x+6=15");
        assert_eq!((r.from.as_str(), r.to.as_str()), ("15", "14"));
        let r = repair("2x=8", "x=8");
        assert_eq!((r.from.as_str(), r.to.as_str()), ("8", "4"));
    }

    #[test]
    fn discrete_claims_take_no_repair_hint() {
        assert_eq!(hint("2x+6=14", "C(5,2) = 12"), None);
        assert_eq!(hint("C(5,2) = 12", "C(5,2) = 10"), None);
    }

    #[test]
    fn a_claim_keeps_its_question() {
        for (previous, current, want) in [
            ("sin(pi/6) = 1/2", "sin(pi/6) = sqrt(3)/2", None),
            ("int_0^1 x^2 dx = 1/3", "int_0^1 x^3 dx = 1/3", Some("int_0^1 x^3 dx = 1/4")),
            ("lim_{x->2} x^2 = 4", "lim_{x->0} x^2 = 4", Some("lim_{x->0} x^2 = 0")),
            ("int_0^1 x dx = 1/2", "int_0^1 x^2 dx = 1/2", Some("int_0^1 x^2 dx = 1/3")),
            ("", "sum_{n=1}^10 n = 45", Some("sum_{n=1}^10 n = 55")),
            ("", "lim_{x->1} (x+1) = 3", Some("lim_{x->1} (x+1) = 2")),
        ] {
            let found = hint(previous, current).unwrap_or_else(|| panic!("{current} is wrong"));
            let fixed = match &found {
                Hint::Repair(r) => r.apply(current),
                Hint::Generic => None,
            };
            assert_eq!(fixed.as_deref(), want, "{current}");
        }
    }

    #[test]
    fn an_answer_written_first_is_left_alone() {
        let chars = |s: &str| s.chars().collect::<Vec<_>>();
        assert!(answer_span(&chars("1/3 = int_0^1 x^3 dx")).is_empty());
        assert!(answer_span(&chars("x^2 > 4")).is_empty());
        assert_eq!(answer_span(&chars("f(x) = 12 for 0 <= x <= 3")), 6..9);
    }

    #[test]
    fn no_single_proof_means_a_generic_hint() {
        assert_eq!(hint("2x+6=14", "2x+7=20"), Some(Hint::Generic));
        assert_eq!(hint("2x+6=14", "sin(x)=0"), None);
        assert_eq!(hint("2x+6=14", "2x=8"), None);
    }

    #[test]
    fn the_verdict_does_not_change() {
        let before = check_step("2x+6=14", "2x-6=14");
        let _ = hint("2x+6=14", "2x-6=14");
        assert_eq!(before, check_step("2x+6=14", "2x-6=14"));
        assert_eq!(hint("2x+6=14", "2x-6=14"), hint("2x+6=14", "2x-6=14"));
    }

    #[test]
    fn a_sign_flip_at_the_answer_start_deletes_the_minus() {
        // Flipping the leading sign of an answer would leave a stray
        // `+` after the equals sign; the repair drops the minus instead.
        let r = repairs("x=3", "x=-3").and_then(|x| x.best).expect("a repair");
        assert_eq!((r.from.as_str(), r.to.as_str()), ("-", ""));
        assert_eq!(r.apply("x=-3").as_deref(), Some("x=3"));
        let c = crate::insight::correction("x=3", "x=-3").expect("a correction");
        assert!(!c.line[c.right.start..].starts_with('+'), "leading plus: {}", c.line);
    }

    #[test]
    fn number_spans_and_application_are_stable() {
        let chars: Vec<char> = "2x+6=14".chars().collect();
        assert_eq!(numbers_in(&chars), [(0, 1), (3, 4), (5, 7)]);
        assert_eq!(apply(&chars, &Edit::new(3, 4, "8", Kind::Number, 6)), "2x+8=14");
    }
}
