//! Small repairs for a line the checker already proved wrong.
//!
//! Every candidate is tried against `math::check_step`; only an exact proof can
//! become a specific hint. No repair is invented, and an unsolved case falls
//! back to a generic "check this step".

use crate::math::{
    check_step, is_discrete_claim, is_self_contained, one_unknown, rewrite, rewrite_with_map, Step,
};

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
    // A box that writes one name, a letter or theta, is proved as `x`.
    // Normalize the pair here too, or a wrong written step gets no repair.
    // The map puts a repair back into the student's original spelling.
    // A claim such as an integral or limit is judged on its own. Its
    // question is fixed, so a repair may only change the answer side.
    let answer_only = is_self_contained(previous) || is_self_contained(current);
    let (original_previous, original_current) = (previous, current);
    let normalized = normalized_pair(previous, current);
    let (previous, current, map) = match &normalized {
        Some(pair) => (
            pair.previous.as_str(),
            pair.current.as_str(),
            Some(pair.map.as_slice()),
        ),
        None => (previous, current, None),
    };
    if !matches!(check_step(previous, current), Step::Wrong { .. }) {
        return None;
    }
    let chars: Vec<char> = current.chars().collect();
    let min_start = if answer_only {
        answer_start(current, &chars)
    } else {
        0
    };
    // A claim wrong with nothing before it states its own question, so only
    // its answer may change. Changing the question would prove a line
    // nobody was asked for.
    let alone = matches!(check_step("", current), Step::Wrong { .. });
    let open = if alone { answer_span(&chars) } else { 0..chars.len() };
    let previous_numbers = numbers(previous);
    let turned = turned_over(&chars, answer_span(&chars));
    let mut best: Option<((u8, bool, u8), Repair)> = None;
    // Plain repairs and clumsy ones are counted apart: a clumsy repair
    // beside a plain one does not make the plain one's place uncertain.
    let mut proven: [std::collections::HashSet<(usize, usize, String)>; 2] = Default::default();
    for edit in edits(&chars, &previous_numbers, min_start, !answer_only).iter().chain(&turned) {
        if edit.start < min_start || edit.start < open.start || edit.end > open.end {
            continue;
        }
        // Nobody answers a question with `2*3` where they wrote `2/3`.
        if alone && edit.replacement == "*" && turned.iter().any(|t| (t.start..t.end).contains(&edit.start)) {
            continue;
        }
        let line = apply(&chars, edit);
        if line == current || check_step(previous, &line) != Step::Right {
            continue;
        }
        // `a+0=8` proves under `a=8`, and tells nobody anything.
        if spare(&line, '0') > spare(current, '0') {
            continue;
        }
        // A true repair that writes the answer clumsily, or changes a sign
        // and a number at once, still counts, but any plainer one is shown
        // first.
        // Nought has no sign to change.
        let two_changes = edit.kind == Kind::Number && edit.replacement != "0" && !chars[edit.start].is_ascii_digit();
        let awkward = u8::from(two_changes || clumsy(&line) > clumsy(current));
        proven[usize::from(awkward)].insert((edit.start, edit.end, edit.replacement.clone()));
        let repair = Repair {
            kind: edit.kind,
            start: edit.start,
            end: edit.end,
            from: chars[edit.start..edit.end].iter().collect(),
            to: edit.replacement.clone(),
        };
        // A number copied from the line above is likelier right than a new one.
        let copied = repair.from.parse().is_ok_and(|n: i128| previous_numbers.contains(&n));
        let likely = (awkward, copied, edit.rank);
        let key = (likely, edit.start, edit.end, repair.to.clone());
        let better =
            best.as_ref().is_none_or(|(old_likely, old)| key < (*old_likely, old.start, old.end, old.to.clone()));
        if better {
            best = Some((likely, repair));
        }
    }
    let best = best.and_then(|(_, repair)| match map {
        Some(map) => written_repair(repair, original_previous, original_current, map),
        None => Some(repair),
    });
    let counted = if proven[0].is_empty() { &proven[1] } else { &proven[0] };
    Some(Repairs { best, unique: counted.len() == 1 })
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

/// Each fraction `n/m` of whole numbers in an answer turned over to `m/n`,
/// as a slope taken run over rise needs.
fn turned_over(chars: &[char], answer: std::ops::Range<usize>) -> Vec<Edit> {
    let text = |from: usize, to: usize| chars[from..to].iter().collect::<String>();
    numbers_in(chars)
        .windows(2)
        .filter(|pair| pair[0].0 >= answer.start && pair[1].1 <= answer.end && chars[pair[0].1..pair[1].0] == ['/'])
        .map(|pair| {
            let [(start, slash), (under, end)] = [pair[0], pair[1]];
            let over = text(start, slash);
            let turned = if over == "1" { text(under, end) } else { format!("{}/{over}", text(under, end)) };
            Edit::new(start, end, turned, Kind::Number, 1)
        })
        .collect()
}

/// How many roots and powers of nought or one, and factors of one, a line
/// holds. A repair that adds one may be true, but it is not how anybody writes
/// the answer.
fn clumsy(line: &str) -> usize {
    let compact: String = line.chars().filter(|c| !c.is_whitespace()).collect();
    let signs = ["+-", "-+", "--", "++"].iter().map(|run| compact.matches(run).count()).sum::<usize>();
    signs
        + spare(line, '1')
        + ["sqrt(0)", "sqrt(1)", "^0", "^1", "^(0)", "^(1)"]
            .iter()
            .map(|form| {
                line.match_indices(form)
                    .filter(|(at, _)| form.ends_with(')') || !line[at + form.len()..].starts_with(|c: char| c.is_ascii_digit() || c == '.'))
                    .count()
            })
            .sum::<usize>()
}

/// How many noughts are added or multiplied in (`n-0`, `0t`), or how many ones
/// multiplied in (`1t`, `1*3`).
fn spare(line: &str, digit: char) -> usize {
    let chars: Vec<char> = line.chars().collect();
    let sign: &[char] = if digit == '0' { &['+', '-', '−', '–'] } else { &['*', '×'] };
    numbers_in(&chars)
        .into_iter()
        .filter(|&(start, end)| {
            let before = chars[..start].iter().rev().find(|c| !c.is_whitespace());
            let after = chars[end..].iter().find(|c| !c.is_whitespace());
            chars[start..end] == [digit]
                && !matches!(before, Some('.' | '_' | '^'))
                && after != Some(&'.')
                && (chars.get(end).is_some_and(|c| c.is_alphabetic() || *c == '(')
                    || before.is_some_and(|c| sign.contains(c))
                    || digit == '1' && after.is_some_and(|c| sign.contains(c)))
        })
        .count()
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

/// Where the answer portion of a self-contained claim starts (in char indices).
/// Only top-level `=` (outside `{}`, `()`, `[]`) splits question from answer, so
/// `sum_{n=1}^inf ... diverges` never treats `n=1` as the answer boundary.
/// Verdict-word claims (`has radius`, `converges to`, `on`, `at`) restrict
/// repairs to their trailing clause; pure verdict claims (`diverges`/`converges`)
/// return `chars.len()` so repairs never rewrite the question.
fn answer_start(current: &str, chars: &[char]) -> usize {
    let mut depth = 0i32;
    let mut top_eq = None;
    for (i, &c) in chars.iter().enumerate() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = (depth - 1).max(0),
            '=' | '≈' | '<' | '>' | '≤' | '≥'
                if depth == 0 && (top_eq.is_none() || c == '=' || c == '≈') =>
            {
                top_eq = Some(i + 1);
            }
            _ => {}
        }
    }
    if let Some(at) = top_eq {
        // An inequality inside a verdict clause like `x^2 is increasing on x > 0`
        // should still allow repairing the answer clause starting after ` on `.
        if let Some(clause) = clause_start(current) {
            if clause < at {
                return clause;
            }
        }
        return at;
    }
    clause_start(current).unwrap_or(chars.len())
}

fn clause_start(current: &str) -> Option<usize> {
    let lower = current.to_ascii_lowercase();
    for needle in [" converges to ", " has radius ", " on ", " at "] {
        if let Some(byte_at) = lower.rfind(needle) {
            return Some(current[..byte_at + needle.len()].chars().count());
        }
    }
    None
}

fn edits(
    chars: &[char],
    previous_numbers: &[i128],
    min_start: usize,
    allow_leading_neg: bool,
) -> Vec<Edit> {
    let mut out = Vec::new();
    for (i, c) in chars.iter().enumerate() {
        if i < min_start {
            continue;
        }
        let replacement = match c {
            '+' => Some("-"),
            '-' | '−' | '–' => Some("+"),
            '*' | '×' => Some("/"),
            '/' | '÷' => Some("*"),
            '<' if allow_leading_neg => Some(">"),
            '>' if allow_leading_neg => Some("<"),
            '≤' if allow_leading_neg => Some("≥"),
            '≥' if allow_leading_neg => Some("≤"),
            _ => None,
        };
        if let Some(r) = replacement {
            let kind = if "+-−–".contains(*c) { Kind::Sign } else { Kind::Operator };
            out.push(Edit::new(i, i + 1, r, kind, if kind == Kind::Sign { 0 } else { 1 }));
        }
        // Strict vs non-strict inequality flips (`<` <-> `<=`, `>` <-> `>=`) on algebra steps.
        if allow_leading_neg {
            if *c == '<' {
                out.push(Edit::new(i, i + 1, "≤", Kind::Operator, 1));
            } else if *c == '>' {
                out.push(Edit::new(i, i + 1, "≥", Kind::Operator, 1));
            } else if *c == '≤' {
                out.push(Edit::new(i, i + 1, "<", Kind::Operator, 1));
            } else if *c == '≥' {
                out.push(Edit::new(i, i + 1, ">", Kind::Operator, 1));
            }
        }
        // A missing leading minus sign before a letter or `(` (e.g. `-x` written `x`).
        // Restricted to algebra step lines so self-contained interval clauses
        // like `on x > 0` are never rewritten to `on -x > 0`.
        if allow_leading_neg {
            let at_term_start = i == min_start
                || (i > min_start
                    && chars[..i]
                        .iter()
                        .rev()
                        .find(|ch| !ch.is_whitespace())
                        .is_some_and(|ch| matches!(ch, '=' | '(' | '[' | '+' | '*' | '×' | '/' | '÷')));
            if at_term_start && (c.is_ascii_alphabetic() || *c == '(') {
                out.push(Edit::new(i, i + 1, format!("-{c}"), Kind::Sign, 1));
            }
        }
        // A unary sign may just be in the way: prefer `cos(x)` over `+cos(x)`
        // when dropping it is proved. A binary sign keeps its replacement,
        // because the line without it is not a relation.
        if "+-−–".contains(*c) {
            out.push(Edit::new(i, i + 1, "", Kind::Sign, 0));
        }
    }
    // A slip often lands on a value made from two numbers above, as in
    // `2x+6=14` to `2x=20`: 14 - 6 = 8 is the right side. Compute pairwise
    // sums and differences once per hint call rather than per number token.
    let mut pairs = Vec::new();
    for (i, a) in previous_numbers.iter().enumerate() {
        for b in previous_numbers.iter().skip(i + 1) {
            if let Some(v) = a.checked_sub(*b) {
                pairs.push(v);
            }
            if let Some(v) = a.checked_add(*b) {
                pairs.push(v);
            }
        }
    }
    pairs.sort_unstable();
    pairs.dedup();
    for (start, end) in numbers_in(chars) {
        if start < min_start {
            continue;
        }
        let text: String = chars[start..end].iter().collect();
        let Ok(n) = text.parse::<i128>() else { continue };
        let decimals = start > 0 && chars[start - 1] == '.';
        let mut values = Vec::new();
        for (offset, c) in chars[start..end].iter().enumerate() {
            let old = c.to_digit(10).unwrap_or(0);
            for d in 0..=9 {
                if d != old {
                    let value = replace_digit(&text, offset, d);
                    // A first digit of 0 goes (`14` to `4`, not `04`), but
                    // not after a point, where `.04` is its own number.
                    values.push(match value.trim_start_matches('0') {
                        _ if decimals => value,
                        "" => "0".into(),
                        plain => plain.into(),
                    });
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
                out.extend(number_edit(chars, start, end, v, rank));
            }
        }
        for v in previous_numbers.iter().filter(|v| **v != n).take(32) {
            out.extend(number_edit(chars, start, end, *v, 5));
        }
        for &v in pairs.iter().filter(|&&v| v != n).take(32) {
            out.extend(number_edit(chars, start, end, v, 5));
        }
        // `3(k+7)` to `3k+7`: the 7 is 21.
        if previous_numbers.contains(&n) {
            for v in previous_numbers.iter().take(32).filter_map(|by| n.checked_mul(*by)).filter(|v| *v != n) {
                out.extend(number_edit(chars, start, end, v, 5));
            }
        }
        let mut seen = std::collections::HashSet::new();
        for value in values {
            if seen.insert(value.clone()) {
                if value == "0" {
                    out.extend(number_edit(chars, start, end, 0, 6));
                    continue;
                }
                out.push(Edit::new(start, end, value, Kind::Number, 6));
            }
        }
    }
    out.truncate(MAX_EDITS);
    out
}

/// The number at `start..end` changed to `value`. A negative one takes the
/// sign before it along, since nobody writes `--12`, `+-12` or `=-0`.
fn number_edit(chars: &[char], start: usize, end: usize, value: i128, rank: u8) -> Option<Edit> {
    let before = |at: usize| (0..at).rev().find(|&i| !chars[i].is_whitespace());
    let plain = Edit::new(start, end, value.to_string(), Kind::Number, rank);
    let Some(sign) = before(start).filter(|&i| matches!(chars[i], '+' | '-' | '−' | '–' | '±')) else {
        return Some(plain);
    };
    let head: String = chars[..sign].iter().collect();
    let head = head.trim_end();
    // After a term the sign adds or subtracts; elsewhere it is the number's own.
    let joins = head.ends_with(|c: char| c.is_alphanumeric() || ")]|%²³".contains(c))
        && ![" or", " and", " on", " at", " to"].iter().any(|word| head.ends_with(word));
    let minus = matches!(chars[sign], '-' | '−' | '–');
    if value > 0 || (value == 0 && (joins || !minus || chars.get(end) == Some(&'.'))) {
        return Some(plain);
    }
    let gap: String = chars[sign + 1..start].iter().collect();
    let size = value.unsigned_abs();
    let to = match chars[sign] {
        '±' => return None,
        '+' => format!("-{gap}{size}"),
        _ if joins => format!("+{gap}{size}"),
        _ => size.to_string(),
    };
    Some(Edit::new(sign, end, to, Kind::Number, rank))
}

/// Replaces one decimal digit in a number token.
fn replace_digit(text: &str, at: usize, digit: u32) -> String {
    let mut chars: Vec<char> = text.chars().collect();
    chars[at] = char::from_digit(digit, 10).unwrap_or('0');
    chars.into_iter().collect()
}

struct NormalizedPair {
    previous: String,
    current: String,
    map: Vec<usize>,
}

fn normalized_pair(previous: &str, current: &str) -> Option<NormalizedPair> {
    let unknown = one_unknown(&[previous, current])?;
    let previous = rewrite(previous, unknown);
    let (current, map) = rewrite_with_map(current, unknown);
    Some(NormalizedPair { previous, current, map })
}

/// Maps a repair found on the normalized line back to the written line, in
/// the letter written there, and proves the line it gives.
fn written_repair(repair: Repair, previous: &str, current: &str, map: &[usize]) -> Option<Repair> {
    let chars: Vec<char> = current.chars().collect();
    let start = *map.get(repair.start)?;
    let end = map.get(repair.end).copied().unwrap_or(chars.len());
    if start >= end || end > chars.len() {
        return None;
    }
    let from: String = chars[start..end].iter().collect();
    // Only a missing minus puts a letter back (`-x`), and the letter is
    // all it replaces.
    let to = if repair.from == "x" { repair.to.replace('x', &from) } else { repair.to };
    let written = Repair { start, end, from, to, ..repair };
    let line = written.apply(current)?;
    let pair = normalized_pair(previous, &line)?;
    (check_step(&pair.previous, &pair.current) == Step::Right).then_some(written)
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
    fn a_written_letter_is_normalized_for_a_repair() {
        let r = repair("2a+6=14", "2a-6=14");
        assert_eq!(r.kind, Kind::Sign);
        assert_eq!((r.from.as_str(), r.to.as_str()), ("-", "+"));
        let r = repair("2n+3=11", "n=5");
        assert_eq!(r.kind, Kind::Number);
        assert_eq!((r.from.as_str(), r.to.as_str()), ("5", "4"));
    }

    #[test]
    fn a_written_theta_is_normalized_for_a_repair() {
        let r = repair("2theta+6=14", "2theta-6=14");
        assert_eq!(r.kind, Kind::Sign);
        assert_eq!((r.from.as_str(), r.to.as_str()), ("-", "+"));
        let r = repair("2theta+3=11", "theta=5");
        assert_eq!((r.from.as_str(), r.to.as_str()), ("5", "4"));
        assert_eq!(r.apply("theta=5").as_deref(), Some("theta=4"));
        let r = repair("2θ+3=11", "θ=5");
        assert_eq!(r.apply("θ=5").as_deref(), Some("θ=4"));
    }

    #[test]
    fn a_missing_minus_goes_back_before_the_letter_written() {
        for (previous, current, fixed) in [
            ("-n=5", "n=5", "-n=5"),
            ("n^2+7n+12=0", "n=3 or n=-4", "-n=3 or n=-4"),
            ("-theta=5", "theta=5", "-theta=5"),
            ("-θ=5", "θ=5", "-θ=5"),
            ("-x=5", "x=5", "-x=5"),
        ] {
            assert_eq!(repair(previous, current).apply(current).as_deref(), Some(fixed));
        }
    }

    #[test]
    fn a_changed_number_is_written_as_a_person_would() {
        for (previous, current, fixed) in [
            // No leading zero, unless it is a decimal place.
            ("3x=12", "x=14", "x=4"),
            ("5a-12=28", "a=88", "a=8"),
            ("6(x+1)=48", "x+1=48", "x+1=8"),
            ("100x=4", "x=0.14", "x=0.04"),
            // No sign beside a sign.
            ("3x+4=16", "3x=-20", "3x=12"),
            ("x+5=5", "x=-5", "x=0"),
            // One change beats two: not `x-2=6`.
            ("sqrt(x+1)=3", "x+1=6", "x+1=9"),
            // To nought is one change: not `t-8=-2`.
            ("(t-6)/4=0", "t-6=-2", "t-6=0"),
            ("(w-2)/3=0", "w-2=-2", "w-2=0"),
            // No nought to take away and no `1t`.
            ("(n-2)/7=-7", "n-2=-47", "n-2=-49"),
            ("5(t+1)=0", "5t+1=0", "5t+5=0"),
            ("3(k+7)=0", "3k+7=0", "3k+21=0"),
            ("8(x-4)=-16", "8x-4=-16", "8x-32=-16"),
        ] {
            assert_eq!(repair(previous, current).apply(current).as_deref(), Some(fixed));
        }
        // No small change makes this right but taking away nought.
        assert_eq!(hint("8(k-4)=-88", "k-4=-7"), Some(Hint::Generic));
    }

    #[test]
    fn a_fraction_answer_upside_down_is_turned_over() {
        for (wrong, fixed) in [
            ("slope((1,2),(3,8)) = 1/3", "slope((1,2),(3,8)) = 3"),
            ("slope((1,2),(4,4)) = 3/2", "slope((1,2),(4,4)) = 2/3"),
        ] {
            assert_eq!(repair("", wrong).apply(wrong).as_deref(), Some(fixed));
        }
        // Under a line of its own it is turned over where that proves it.
        for (previous, wrong, fixed) in [("2w=4", "w=1/2", "w=2"), ("3w=2", "w=3/2", "w=2/3"), ("w/2=3", "w=3/2", "w=3*2")] {
            assert_eq!(repair(previous, wrong).apply(wrong).as_deref(), Some(fixed));
        }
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
    fn a_claim_repair_keeps_its_question() {
        for (previous, current, question) in [
            ("int_0^1 x^2 dx = 1/3", "int_0^1 x^3 dx = 1/3", "int_0^1 x^3 dx"),
            ("lim_{x->2} x^2 = 4", "lim_{x->0} x^2 = 4", "lim_{x->0} x^2"),
            ("sin(pi/6) = 1/2", "sin(pi/6) = sqrt(3)/2", "sin(pi/6)"),
            ("sum_{n=1}^10 n = 55", "sum_{n=1}^10 n = 45", "sum_{n=1}^10 n"),
        ] {
            assert!(is_self_contained(current), "{current} is a claim");
            match hint(previous, current) {
                Some(Hint::Repair(r)) => {
                    let fixed = r.apply(current).expect("the repair splices");
                    assert!(fixed.starts_with(question), "{current} -> {fixed} kept {question}");
                    assert_eq!(check_step(previous, &fixed), Step::Right, "{fixed} is proved");
                }
                other => panic!("{current} got {other:?}, not a proved answer repair"),
            }
        }
    }

    #[test]
    fn discrete_claims_take_no_repair_hint() {
        assert_eq!(hint("2x+6=14", "C(5,2) = 12"), None);
        assert_eq!(hint("C(5,2) = 12", "C(5,2) = 10"), None);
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
    fn a_value_made_from_two_numbers_above_is_a_repair() {
        let r = repair("2x+6=14", "2x=20");
        assert_eq!(r.apply("2x=20").as_deref(), Some("2x=8"));
    }

    #[test]
    fn a_unary_sign_is_dropped_rather_than_shown_as_a_plus() {
        let wrong = "d/dx (sin(x)) = -cos(x)";
        let r = repair("d/dx (sin(x)) = cos(x)", wrong);
        assert_eq!(r.apply(wrong).as_deref(), Some("d/dx (sin(x)) = cos(x)"));
    }

    #[test]
    fn number_spans_and_application_are_stable() {
        let chars: Vec<char> = "2x+6=14".chars().collect();
        assert_eq!(numbers_in(&chars), [(0, 1), (3, 4), (5, 7)]);
        assert_eq!(apply(&chars, &Edit::new(3, 4, "8", Kind::Number, 6)), "2x+8=14");
    }

    #[test]
    fn inequality_flip_and_missing_minus_repairs_are_proved() {
        let r = repair("-2x < 6", "x < -3");
        assert_eq!(r.kind, Kind::Operator);
        assert_eq!((r.from.as_str(), r.to.as_str()), ("<", ">"));
        assert_eq!(r.apply("x < -3").as_deref(), Some("x > -3"));

        let r = repair("-(x+1) = 2", "x+1 = 2");
        let fixed = r.apply("x+1 = 2").expect("applies");
        assert_eq!(check_step("-(x+1) = 2", &fixed), Step::Right);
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

}
