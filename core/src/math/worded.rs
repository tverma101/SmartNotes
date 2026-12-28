use super::*;

/// One function definition as the pages state it, handed to the worded
/// judge: the name a claim may carry, the body as written, its variable,
/// and the closed interval it was defined on, when the page states one.
#[derive(Clone, Debug)]
pub(in crate::math) struct WordedDef {
    pub name: char,
    pub body: String,
    pub var: char,
    pub domain: Option<(Rational, Rational)>,
}

/// Renders an exact number for a normalised long-form line.
fn fmt_rat(value: Rational) -> String {
    if value.denom() == 1 {
        value.numer().to_string()
    } else {
        format!("{}/{}", value.numer(), value.denom())
    }
}

/// An exact rational constant written as plain maths, or `None` when the
/// text is not one number. A variable letter never yields one, because a
/// variable has no constant value.
fn rat_of(text: &str) -> Option<Rational> {
    let expr = parse(text.trim()).ok()?;
    expr.constant()
}

/// Splits at depth-zero occurrences of any of `words` (whole words such
/// as `" and "`). Brackets keep their commas and joins inside one part.
fn split_on_words(text: &str, words: &[&str]) -> Vec<String> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    let bytes = text.as_bytes();
    let mut at = 0usize;
    while at < bytes.len() {
        match bytes[at] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            _ => {
                if depth == 0 {
                    let rest = &bytes[at..];
                    if let Some(word) = words.iter().find(|word| rest.starts_with(word.as_bytes())) {
                        parts.push(text[start..at].trim().to_string());
                        at += word.len();
                        start = at;
                        continue;
                    }
                }
            }
        }
        at += 1;
    }
    parts.push(text[start..].trim().to_string());
    parts
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BoundText {
    Finite(Rational),
    PosInf,
    NegInf,
}

/// One interval bound as written: an exact number, or an infinity in any
/// of the spellings students use.
fn bound_of(text: &str) -> Option<BoundText> {
    let lowered = text.trim().to_ascii_lowercase().replace('∞', "inf").replace('−', "-");
    match lowered.as_str() {
        "inf" | "+inf" | "infinity" | "+infinity" => Some(BoundText::PosInf),
        "-inf" | "-infinity" => Some(BoundText::NegInf),
        _ => rat_of(text).map(BoundText::Finite),
    }
}

#[derive(Clone, Copy, Debug)]
struct SpanText {
    lo: Option<BoundText>,
    lo_closed: bool,
    hi: Option<BoundText>,
    hi_closed: bool,
}

impl SpanText {
    fn whole() -> Self {
        SpanText {
            lo: None,
            lo_closed: false,
            hi: None,
            hi_closed: false,
        }
    }

    fn render(&self) -> Option<String> {
        let lo = match self.lo {
            None | Some(BoundText::NegInf) => "-inf".to_string(),
            Some(BoundText::PosInf) => return None,
            Some(BoundText::Finite(value)) => fmt_rat(value),
        };
        let hi = match self.hi {
            None | Some(BoundText::PosInf) => "inf".to_string(),
            Some(BoundText::NegInf) => return None,
            Some(BoundText::Finite(value)) => fmt_rat(value),
        };
        Some(format!(
            "{}{}, {}{}",
            if self.lo_closed { '[' } else { '(' },
            lo,
            hi,
            if self.hi_closed { ']' } else { ')' }
        ))
    }

    /// The tighter of two bounds that must both hold (`and` joining two
    /// inequalities): the larger lower bound, the smaller upper bound,
    /// closed only when the winning side is closed on a tie too.
    fn intersect(&self, other: &SpanText) -> SpanText {
        fn order(bound: Option<BoundText>, lower: bool) -> (i32, Rational) {
            match bound {
                None => (if lower { -2 } else { 2 }, Rational::ZERO),
                Some(BoundText::NegInf) => (if lower { -2 } else { 2 }, Rational::ZERO),
                Some(BoundText::PosInf) => (if lower { 2 } else { -2 }, Rational::ZERO),
                Some(BoundText::Finite(value)) => (0, value),
            }
        }
        fn cmp_rat(a: Rational, b: Rational) -> std::cmp::Ordering {
            use std::cmp::Ordering;
            match a.minus(b) {
                Some(diff) if diff.numer() < 0 => Ordering::Less,
                Some(diff) if diff.numer() > 0 => Ordering::Greater,
                _ => Ordering::Equal,
            }
        }
        let take_other_lo = {
            let (a_rank, a_value) = order(self.lo, true);
            let (b_rank, b_value) = order(other.lo, true);
            b_rank > a_rank
                || (b_rank == a_rank && cmp_rat(b_value, a_value) == std::cmp::Ordering::Greater)
        };
        let tie_lo = {
            let (a_rank, a_value) = order(self.lo, true);
            let (b_rank, b_value) = order(other.lo, true);
            a_rank == b_rank && cmp_rat(a_value, b_value) == std::cmp::Ordering::Equal
        };
        // The upper ranking runs the other way: a finite bound (0)
        // beats no bound (2), and an infinite one (-2) beats neither.
        let take_other_hi = {
            let (a_rank, a_value) = order(self.hi, false);
            let (b_rank, b_value) = order(other.hi, false);
            b_rank < a_rank
                || (b_rank == a_rank && cmp_rat(b_value, a_value) == std::cmp::Ordering::Less)
        };
        let tie_hi = {
            let (a_rank, a_value) = order(self.hi, false);
            let (b_rank, b_value) = order(other.hi, false);
            a_rank == b_rank && cmp_rat(a_value, b_value) == std::cmp::Ordering::Equal
        };
        SpanText {
            lo: if take_other_lo { other.lo } else { self.lo },
            lo_closed: if tie_lo {
                self.lo_closed && other.lo_closed
            } else if take_other_lo {
                other.lo_closed
            } else {
                self.lo_closed
            },
            hi: if take_other_hi { other.hi } else { self.hi },
            hi_closed: if tie_hi {
                self.hi_closed && other.hi_closed
            } else if take_other_hi {
                other.hi_closed
            } else {
                self.hi_closed
            },
        }
    }
}

/// Splits a comparison into its operator-separated sides, longest
/// operators first (`<=`, `≤` before `<`).
fn split_comparison(text: &str) -> Option<(Vec<String>, Vec<&'static str>)> {
    const OPS: [&str; 6] = ["<=", ">=", "≤", "≥", "<", ">"];
    let mut sides: Vec<String> = Vec::new();
    let mut ops: Vec<&'static str> = Vec::new();
    let mut rest = text.trim();
    loop {
        let mut found: Option<(usize, &'static str)> = None;
        for op in OPS {
            if let Some(at) = rest.find(op) {
                if found.is_none_or(|(held, _)| at < held) {
                    found = Some((at, op));
                }
            }
        }
        let (at, op) = found?;
        sides.push(rest[..at].trim().to_string());
        ops.push(op);
        rest = rest[at + op.len()..].trim();
        if rest.is_empty() {
            return None;
        }
        if !OPS.iter().any(|next| rest.find(next).is_some()) {
            sides.push(rest.to_string());
            return Some((sides, ops));
        }
    }
}

fn is_var_word(text: &str) -> Option<char> {
    let trimmed = text.trim();
    let mut chars = trimmed.chars();
    match (chars.next(), chars.next()) {
        (Some(c), None) if c.is_ascii_alphabetic() => Some(c),
        _ => None,
    }
}

/// One inequality conjunct (`x > 0`, `-1 < x`, `0 <= x < 5`) as a span,
/// with the variable letter it used.
fn inequality_span(text: &str) -> Option<(SpanText, char)> {
    let (sides, ops) = split_comparison(text)?;
    let mut span = SpanText::whole();
    let mut var: Option<char> = None;
    let mut assign = |found: Option<char>| -> Option<()> {
        match (var, found) {
            (None, Some(c)) => var = Some(c),
            (Some(held), Some(c)) if held == c => {}
            (Some(_), Some(_)) => return None,
            _ => {}
        }
        Some(())
    };
    match (sides.as_slice(), ops.as_slice()) {
        ([only], []) => {
            let _ = only;
            None
        }
        ([a, b], [op]) => {
            let (num_text, var_text, flipped) = match (rat_of(a), is_var_word(b)) {
                (Some(_), Some(v)) => (a, v, true),
                _ => match (rat_of(b), is_var_word(a)) {
                    (Some(_), Some(v)) => (b, v, false),
                    _ => return None,
                },
            };
            let _ = &mut assign(Some(var_text));
            let value = BoundText::Finite(rat_of(num_text)?);
            let effective = if flipped {
                match *op {
                    "<" => ">",
                    "<=" => ">=",
                    ">" => "<",
                    ">=" => "<=",
                    "≤" => "≥",
                    "≥" => "≤",
                    _ => return None,
                }
            } else {
                *op
            };
            match effective {
                ">" => span.lo = Some(value),
                ">=" => {
                    span.lo = Some(value);
                    span.lo_closed = true;
                }
                "<" => span.hi = Some(value),
                "<=" | "≤" => {
                    span.hi = Some(value);
                    span.hi_closed = true;
                }
                "≥" => {
                    span.lo = Some(value);
                    span.lo_closed = true;
                }
                _ => return None,
            }
            Some((span, var?))
        }
        ([a, b, c], [op1, op2]) => {
            let v = is_var_word(b)?;
            let lo_value = rat_of(a)?;
            let hi_value = rat_of(c)?;
            let _ = &mut assign(Some(v));
            match (*op1, *op2) {
                ("<" | "≤" | "<=", "<" | "≤" | "<=") => {
                    span.lo = Some(BoundText::Finite(lo_value));
                    span.lo_closed = matches!(*op1, "≤" | "<=");
                    span.hi = Some(BoundText::Finite(hi_value));
                    span.hi_closed = matches!(*op2, "≤" | "<=");
                }
                (">" | "≥" | ">=", ">" | "≥" | ">=") => {
                    span.lo = Some(BoundText::Finite(hi_value));
                    span.lo_closed = matches!(*op2, "≥" | ">=");
                    span.hi = Some(BoundText::Finite(lo_value));
                    span.hi_closed = matches!(*op1, "≥" | ">=");
                }
                _ => return None,
            }
            Some((span, var?))
        }
        _ => None,
    }
}

/// Parses a whole interval suffix — bracketed spans joined by commas,
/// `and`, `or`, `U` or `∪`, or inequalities joined by `and` and `or` —
/// into the comma-joined span text the application lane reads. The
/// variable letter inequalities used is reported beside it. Anything
/// that is not wholly one of these shapes fails, so prose tails do.
fn parse_interval_suffix(text: &str) -> Option<(String, Option<char>)> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return None;
    }
    if trimmed.starts_with('(') || trimmed.starts_with('[') {
        return parse_bracket_spans(trimmed);
    }
    let mut rendered: Vec<String> = Vec::new();
    let mut var: Option<char> = None;
    for disjunct in split_on_words(trimmed, &[" or ", " ∪ ", " U "]) {
        let mut span = SpanText::whole();
        for conjunct in split_on_words(&disjunct, &[" and "]) {
            let (part, found) = inequality_span(&conjunct)?;
            match var {
                None => var = Some(found),
                Some(held) if held == found => {}
                Some(_) => return None,
            }
            span = span.intersect(&part);
        }
        rendered.push(span.render()?);
    }
    if rendered.is_empty() || rendered.len() > 8 {
        return None;
    }
    Some((rendered.join(", "), var))
}

fn parse_bracket_spans(text: &str) -> Option<(String, Option<char>)> {
    let mut spans: Vec<String> = Vec::new();
    let mut rest = text.trim();
    loop {
        let open = rest.chars().next()?;
        if open != '(' && open != '[' {
            return None;
        }
        let close = if open == '(' { ')' } else { ']' };
        let mut depth = 0i32;
        let mut end: Option<usize> = None;
        for (at, c) in rest.char_indices() {
            match c {
                '(' | '[' => depth += 1,
                ')' | ']' => {
                    depth -= 1;
                    if depth == 0 {
                        if c != close {
                            return None;
                        }
                        end = Some(at + c.len_utf8());
                        break;
                    }
                }
                _ => {}
            }
        }
        let end = end?;
        let inner = &rest[1..end - 1];
        let (lo_text, hi_text) = inner.split_once(',')?;
        if hi_text.contains(',') {
            return None;
        }
        let span = SpanText {
            lo: Some(bound_of(lo_text)?),
            lo_closed: open == '[',
            hi: Some(bound_of(hi_text)?),
            hi_closed: close == ']',
        };
        spans.push(span.render()?);
        rest = rest[end..].trim_start();
        if rest.is_empty() {
            break;
        }
        // One separator between bracketed spans: punctuation, the
        // union signs, or the joining words. A capital `U` must not
        // be the head of a longer word.
        let after = rest
            .strip_prefix(',')
            .or_else(|| rest.strip_prefix('∪'))
            .or_else(|| rest.strip_prefix("and "))
            .or_else(|| rest.strip_prefix("or "))
            .or_else(|| {
                rest.strip_prefix('U').filter(|after| {
                    !after
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_alphabetic())
                })
            })?;
        rest = after.trim_start();
        if rest.is_empty() || spans.len() >= 8 {
            return None;
        }
    }
    Some((spans.join(", "), None))
}

/// Strips one leading `x =` (any single letter variable) from a segment.
fn strip_var_eq(text: &str) -> &str {
    let trimmed = text.trim();
    let mut chars = trimmed.char_indices();
    let Some((_, first)) = chars.next() else {
        return trimmed;
    };
    if !first.is_ascii_alphabetic() {
        return trimmed;
    }
    let rest = trimmed[first.len_utf8()..].trim_start();
    rest.strip_prefix('=').map_or(trimmed, str::trim)
}

/// A list of exact points: numbers joined by commas, `and` or `or`, an
/// optional leading `x =`, and a leading `±` naming both signs.
fn parse_point_list(text: &str) -> Option<Vec<Rational>> {
    let trimmed = strip_var_eq(text.trim());
    if trimmed.is_empty() {
        return None;
    }
    if let Some(after) = trimmed.strip_prefix('±') {
        let value = rat_of(after.trim())?;
        let negated = value.negated()?;
        return Some(vec![value, negated]);
    }
    if let Some(after) = trimmed.strip_prefix("+/-") {
        let value = rat_of(after.trim())?;
        return Some(vec![value, value.negated()?]);
    }
    let mut points = Vec::new();
    for comma_part in trimmed.split(',') {
        for part in split_on_words(comma_part, &[" and ", " or "]) {
            points.push(rat_of(strip_var_eq(&part))?);
        }
    }
    if points.is_empty() || points.len() > 16 {
        return None;
    }
    Some(points)
}

enum AtPoint {
    XValue(Rational),
    Pair(Rational, Rational),
}

/// The point after `at`: an `x =` value, a bare value, or a `(x, y)` pair
/// when pairs are allowed. The whole remainder must be the point.
fn parse_at_point(text: &str, allow_pair: bool) -> Option<AtPoint> {
    let trimmed = text.trim();
    if trimmed.starts_with('(') {
        if !allow_pair {
            return None;
        }
        let close = trimmed.rfind(')')?;
        if !trimmed[close + 1..].trim().is_empty() {
            return None;
        }
        let inner = &trimmed[1..close];
        let (a, b) = inner.split_once(',')?;
        if b.contains(',') {
            return None;
        }
        return Some(AtPoint::Pair(rat_of(a)?, rat_of(b)?));
    }
    Some(AtPoint::XValue(rat_of(strip_var_eq(trimmed))?))
}

/// How a claimed extremum value was written beside its point: after
/// `of`, inside a point pair, or in a call `f(a) = v`. A pair or call
/// value is checked against the point itself; an `of` value against the
/// extremum value there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ValueForm {
    OfValue,
    AtPoint,
}

#[derive(Clone, Debug)]
enum WordedKind {
    Critical(Vec<Rational>),
    Local {
        kind: ExtremumKind,
        at: Rational,
        value: Option<(Rational, ValueForm)>,
    },
    Inflection {
        points: Vec<Rational>,
        value: Option<Rational>,
    },
    Monotonic {
        increases: bool,
        spans: String,
        var: Option<char>,
    },
    Concave {
        up: bool,
        spans: String,
        var: Option<char>,
    },
    Sign {
        order: u8,
        positive: bool,
        spans: String,
        var: Option<char>,
    },
    Continuity {
        differentiable: bool,
        negated: bool,
        at: Rational,
    },
    Absolute {
        kind: ExtremumKind,
        value: Rational,
        at: Option<Rational>,
    },
}

#[derive(Clone, Debug)]
struct ParsedWorded {
    subject: Option<char>,
    kind: WordedKind,
}

/// Whether this syllable starts a worded continuation after a subject
/// name. The check is on the lowercased head, so the capitalisation a
/// student opens a line with does not matter.
fn subject_continues(rest: &str) -> bool {
    let lower = rest.to_ascii_lowercase();
    const HEADS: [&str; 22] = [
        "is ", "has ", "increasing", "decreasing", "increases", "decreases", "concave",
        "critical", "local", "relative", "inflection", "point of inflection", "absolute",
        "abs ", "maximum", "minimum", "max ", "min ", "continuous", "differentiable", "not ",
        "is\t",
    ];
    HEADS.iter().any(|head| lower.starts_with(head))
}

fn strip_subject(text: &str) -> (Option<char>, &str) {
    let mut chars = text.chars();
    let Some(name) = chars.next() else {
        return (None, text);
    };
    if !name.is_ascii_alphabetic() {
        return (None, text);
    }
    let after = &text[name.len_utf8()..];
    if !after.chars().next().is_some_and(|c| c.is_whitespace()) {
        return (None, text);
    }
    let rest = after.trim_start();
    if subject_continues(rest) {
        (Some(name), rest)
    } else {
        (None, text)
    }
}

/// Strips the auxiliary words students put before the keyword (`has a`,
/// `is a`, `has`, `is`), returning the keyword head of the remainder.
fn strip_aux(text: &str) -> &str {
    let lower = text.to_ascii_lowercase();
    for aux in ["has a ", "has an ", "is a ", "is an ", "has ", "is "] {
        if lower.starts_with(aux) {
            return strip_aux(text[aux.len()..].trim_start());
        }
    }
    text
}

/// The remainder after a keyword, requiring a word boundary so that
/// `maximize` is not `max` and `increasingly` is not `increasing`.
fn after_keyword<'a>(lower: &str, text: &'a str, keyword: &str) -> Option<&'a str> {
    let rest = lower.strip_prefix(keyword)?;
    match rest.chars().next() {
        None => Some(&text[keyword.len()..]),
        Some(c) if c.is_whitespace() || c == ':' || c == '(' => Some(&text[keyword.len()..]),
        _ => None,
    }
}

/// Strips an optional `on`/`for`/`when` before an interval suffix. A
/// following alphabetic word that is none of those is prose, not a
/// preposition, and fails; a bracketed suffix may follow directly.
fn after_preposition(text: &str) -> Option<&str> {
    let trimmed = text.trim_start();
    if trimmed.starts_with('(') || trimmed.starts_with('[') {
        return Some(trimmed);
    }
    let lower = trimmed.to_ascii_lowercase();
    for prep in ["on ", "for ", "when "] {
        if lower.starts_with(prep) {
            return Some(trimmed[prep.len()..].trim_start());
        }
    }
    None
}

fn parse_extremum_word(lower: &str) -> Option<(ExtremumKind, usize)> {
    for (word, kind) in [
        ("maximum", ExtremumKind::Maximum),
        ("minimum", ExtremumKind::Minimum),
        ("max", ExtremumKind::Maximum),
        ("min", ExtremumKind::Minimum),
    ] {
        if let Some(rest) = lower.strip_prefix(word) {
            match rest.chars().next() {
                None => return Some((kind, word.len())),
                Some(c) if c.is_whitespace() || c == ':' => return Some((kind, word.len())),
                _ => {}
            }
        }
    }
    None
}

/// `f(-1) = 2 is a local max`: the point inside the call, the value
/// after the equals sign, and the kind in words.
fn parse_call_local(text: &str) -> Option<ParsedWorded> {
    let chars: Vec<char> = text.chars().collect();
    let name = *chars.first()?;
    if !name.is_ascii_alphabetic() || chars.get(1) != Some(&'(') {
        return None;
    }
    let close = chars.iter().position(|c| *c == ')')?;
    let inside: String = chars[2..close].iter().collect();
    let at = rat_of(&inside)?;
    let mut index = close + 1;
    let skip_space = |index: &mut usize| {
        while chars.get(*index).is_some_and(|c| c.is_whitespace()) {
            *index += 1;
        }
    };
    skip_space(&mut index);
    if chars.get(index) != Some(&'=') {
        return None;
    }
    index += 1;
    skip_space(&mut index);
    let start = index;
    while chars.get(index).is_some_and(|c| !c.is_whitespace()) {
        index += 1;
    }
    let value_text: String = chars[start..index].iter().collect();
    let value = rat_of(&value_text)?;
    let tail: String = chars[index..].iter().collect();
    let tail = strip_aux(tail.trim());
    let lower = tail.to_ascii_lowercase();
    let mut rest = lower.as_str();
    if let Some(after) = rest.strip_prefix("local ") {
        rest = after;
    } else if let Some(after) = rest.strip_prefix("relative ") {
        rest = after;
    }
    let (kind, used) = parse_extremum_word(rest)?;
    if !rest[used..].trim().is_empty() {
        return None;
    }
    Some(ParsedWorded {
        subject: Some(name),
        kind: WordedKind::Local {
            kind,
            at,
            value: Some((value, ValueForm::AtPoint)),
        },
    })
}

/// `f'(x) < 0 on (...)`, `f'' > 0 for x > 1`: a signed derivative said
/// on a set. The subject is the letter before the primes.
fn parse_sign(text: &str) -> Option<ParsedWorded> {
    let chars: Vec<char> = text.chars().collect();
    let name = *chars.first()?;
    if !name.is_ascii_alphabetic() {
        return None;
    }
    let mut index = 1usize;
    let mut primes = 0u8;
    while matches!(chars.get(index), Some('\'') | Some('′')) {
        index += 1;
        primes += 1;
    }
    if primes == 0 || primes > 2 {
        return None;
    }
    let mut paren_var: Option<char> = None;
    if chars.get(index) == Some(&'(') {
        let v = *chars.get(index + 1)?;
        if !v.is_ascii_alphabetic() || chars.get(index + 2) != Some(&')') {
            return None;
        }
        paren_var = Some(v);
        index += 3;
    }
    while chars.get(index).is_some_and(|c| c.is_whitespace()) {
        index += 1;
    }
    let rest: String = chars[index..].iter().collect();
    let (op, op_len, positive) = if rest.strip_prefix("<=").is_some() {
        ("<=", 2, false)
    } else if rest.strip_prefix(">=").is_some() {
        (">=", 2, true)
    } else if rest.starts_with('≤') {
        ("≤", '≤'.len_utf8(), false)
    } else if rest.starts_with('≥') {
        ("≥", '≥'.len_utf8(), true)
    } else if rest.starts_with('<') {
        ("<", 1, false)
    } else if rest.starts_with('>') {
        (">", 1, true)
    } else {
        return None;
    };
    let _ = op;
    let after_op = rest[op_len..].trim_start();
    let after_zero = after_op.strip_prefix('0')?;
    match after_zero.chars().next() {
        None => return None,
        Some(c) if c.is_whitespace() => {}
        _ => return None,
    }
    let suffix = after_preposition(after_zero)?;
    let (spans, var) = parse_interval_suffix(suffix)?;
    if let (Some(written), Some(found)) = (paren_var, var) {
        if written != found {
            return None;
        }
    }
    Some(ParsedWorded {
        subject: Some(name),
        kind: WordedKind::Sign {
            order: primes,
            positive,
            spans,
            var: var.or(paren_var),
        },
    })
}

/// Strips the separator between a keyword and its points: a colon, the
/// word `at`, the word `are`, or bare whitespace.
fn after_point_separator(text: &str) -> &str {
    let mut rest = text.trim_start();
    if let Some(after) = rest.strip_prefix(':') {
        rest = after.trim_start();
    }
    let lower = rest.to_ascii_lowercase();
    for word in ["at ", "are "] {
        if lower.starts_with(word) {
            return rest[word.len()..].trim_start();
        }
    }
    rest
}

/// The local-extremum tail after its subject and auxiliaries: an
/// optional `local`/`relative`, the kind word, an optional `of` value,
/// and the point.
fn parse_local_tail(subject: Option<char>, work: &str) -> Option<ParsedWorded> {
    let lower = work.to_ascii_lowercase();
    let mut head = lower.as_str();
    let mut offset = 0usize;
    for qualifier in ["local ", "relative "] {
        if let Some(after) = head.strip_prefix(qualifier) {
            head = after;
            offset += qualifier.len();
            break;
        }
    }
    let (kind, used) = parse_extremum_word(head)?;
    let mut rest = work[offset + used..].trim_start();
    let mut value: Option<(Rational, ValueForm)> = None;
    let rest_lower = rest.to_ascii_lowercase();
    if let Some(after) = rest_lower.strip_prefix("of ") {
        let after = after.trim_start();
        let token_end = after.find(char::is_whitespace).unwrap_or(after.len());
        let claimed = rat_of(&after[..token_end])?;
        value = Some((claimed, ValueForm::OfValue));
        rest = rest[rest.len() - after.len() + token_end..].trim_start();
    }
    let rest_lower = rest.to_ascii_lowercase();
    let point_text = rest_lower.strip_prefix("at")?;
    if !point_text.starts_with(char::is_whitespace) {
        return None;
    }
    let (at, pair_value) = match parse_at_point(point_text.trim(), true)? {
        AtPoint::XValue(x) => (x, None),
        AtPoint::Pair(x, y) => (x, Some(y)),
    };
    let value = match (value, pair_value) {
        (None, Some(y)) => Some((y, ValueForm::AtPoint)),
        (Some((of_value, _)), Some(y)) => {
            if of_value != y {
                return None;
            }
            Some((y, ValueForm::AtPoint))
        }
        (held, None) => held,
    };
    Some(ParsedWorded {
        subject,
        kind: WordedKind::Local { kind, at, value },
    })
}

fn parse_rest(subject: Option<char>, rest: &str) -> Option<ParsedWorded> {
    let work = strip_aux(rest.trim());
    let lower = work.to_ascii_lowercase();
    // Critical points and numbers.
    for keyword in ["critical points", "critical point", "critical numbers", "critical number"] {
        if let Some(after) = after_keyword(&lower, work, keyword) {
            let points = parse_point_list(after_point_separator(after))?;
            return Some(ParsedWorded {
                subject,
                kind: WordedKind::Critical(points),
            });
        }
    }
    // Inflection points, in either word order.
    for keyword in [
        "point of inflection",
        "points of inflection",
        "inflection point",
        "inflection points",
    ] {
        if let Some(after) = after_keyword(&lower, work, keyword) {
            let tail = after_point_separator(after);
            if tail.trim_start().starts_with('(') {
                return match parse_at_point(tail, true)? {
                    AtPoint::Pair(x, y) => Some(ParsedWorded {
                        subject,
                        kind: WordedKind::Inflection {
                            points: vec![x],
                            value: Some(y),
                        },
                    }),
                    AtPoint::XValue(_) => None,
                };
            }
            let points = parse_point_list(tail)?;
            return Some(ParsedWorded {
                subject,
                kind: WordedKind::Inflection {
                    points,
                    value: None,
                },
            });
        }
    }
    // Concave up or down.
    for (keyword, up) in [("concave up", true), ("concave down", false)] {
        if let Some(after) = after_keyword(&lower, work, keyword) {
            let suffix = after_preposition(after)?;
            let (spans, var) = parse_interval_suffix(suffix)?;
            return Some(ParsedWorded {
                subject,
                kind: WordedKind::Concave { up, spans, var },
            });
        }
    }
    // Increasing and decreasing, in either verb form.
    for (keyword, increases) in [
        ("increasing", true),
        ("increases", true),
        ("decreasing", false),
        ("decreases", false),
    ] {
        if let Some(after) = after_keyword(&lower, work, keyword) {
            let suffix = after_preposition(after)?;
            let (spans, var) = parse_interval_suffix(suffix)?;
            return Some(ParsedWorded {
                subject,
                kind: WordedKind::Monotonic {
                    increases,
                    spans,
                    var,
                },
            });
        }
    }
    // Absolute extrema: kind word, value, optional point.
    for (keyword, kind) in [
        ("absolute maximum", ExtremumKind::Maximum),
        ("absolute minimum", ExtremumKind::Minimum),
        ("absolute max", ExtremumKind::Maximum),
        ("absolute min", ExtremumKind::Minimum),
        ("abs maximum", ExtremumKind::Maximum),
        ("abs minimum", ExtremumKind::Minimum),
        ("abs max", ExtremumKind::Maximum),
        ("abs min", ExtremumKind::Minimum),
    ] {
        if let Some(after) = after_keyword(&lower, work, keyword) {
            let mut tail = after.trim_start();
            if let Some(stripped) = tail.strip_prefix('=') {
                tail = stripped.trim_start();
            }
            let tail_lower = tail.to_ascii_lowercase();
            if let Some(stripped) = tail_lower.strip_prefix("is ") {
                tail = tail[tail.len() - stripped.len()..].trim_start();
            }
            let token_end = tail.find(char::is_whitespace).unwrap_or(tail.len());
            let value = rat_of(&tail[..token_end])?;
            let rest = tail[token_end..].trim_start();
            let at = if rest.is_empty() {
                None
            } else {
                let rest_lower = rest.to_ascii_lowercase();
                let point_text = rest_lower.strip_prefix("at")?;
                if !point_text.starts_with(char::is_whitespace) {
                    return None;
                }
                match parse_at_point(point_text.trim(), false)? {
                    AtPoint::XValue(x) => Some(x),
                    AtPoint::Pair(_, _) => return None,
                }
            };
            return Some(ParsedWorded {
                subject,
                kind: WordedKind::Absolute { kind, value, at },
            });
        }
    }
    // Continuity and differentiability, said or denied.
    {
        let mut tail = work;
        let mut negated = false;
        let tail_lower = tail.to_ascii_lowercase();
        if let Some(after) = tail_lower.strip_prefix("not ") {
            negated = true;
            tail = tail[tail.len() - after.len()..].trim_start();
        }
        let tail_lower = tail.to_ascii_lowercase();
        for (keyword, differentiable) in [("continuous", false), ("differentiable", true)] {
            if let Some(after) = after_keyword(&tail_lower, tail, keyword) {
                let after_lower = after.trim_start().to_ascii_lowercase();
                let point_text = after_lower.strip_prefix("at")?;
                if !point_text.starts_with(char::is_whitespace) {
                    return None;
                }
                let at = match parse_at_point(point_text.trim(), false)? {
                    AtPoint::XValue(x) => x,
                    AtPoint::Pair(_, _) => return None,
                };
                return Some(ParsedWorded {
                    subject,
                    kind: WordedKind::Continuity {
                        differentiable,
                        negated,
                        at,
                    },
                });
            }
        }
    }
    // A local extremum, with or without its qualifier.
    if parse_local_tail(subject, work).is_some() {
        return parse_local_tail(subject, work);
    }
    None
}

/// The strict worded shape of one line: the subject may be a leading
/// function name or left out entirely, and the whole line must be
/// consumed by one of the recognised wordings. Ordinary prose fails
/// because its tail is never a point, a list of points, or intervals.
fn parse_worded(input: &str) -> Option<ParsedWorded> {
    let trimmed = input.trim();
    let text = trimmed.strip_suffix('.').unwrap_or(trimmed);
    if text.is_empty() {
        return None;
    }
    if let Some(sign) = parse_sign(text) {
        return Some(sign);
    }
    if let Some(call) = parse_call_local(text) {
        return Some(call);
    }
    let (subject, rest) = strip_subject(text);
    parse_rest(subject, rest)
}

/// Whether a line is a worded calculus claim in shape, before any
/// function on the page is consulted.
pub(in crate::math) fn is_worded_claim(input: &str) -> bool {
    parse_worded(input).is_some()
}

/// The rational function of a written body, when it is one: no special
/// or transcendental head, exactly as the application lane requires.
fn rational_of(expr: &Expr) -> Option<RationalFunction> {
    if expr.has_special() || expr.contains_trig() || expr.has_exp_log() {
        return None;
    }
    RationalFunction::from_expr(expr).ok()
}

/// Whether a rational function is defined at `at`, written exclusions
/// included. A rational function is continuous wherever it is defined.
fn defined_rational(function: &RationalFunction, at: Rational) -> bool {
    function
        .exclusions
        .iter()
        .all(|pole| pole.evaluate(at).is_none_or(|value| !value.is_zero()))
        && super::derivative::exact_value(function, at).is_some()
}

/// The exact value of a definition at a point, when that value is
/// rational and proved: the rational lane when the body is rational,
/// otherwise one exact constant evaluation.
fn actual_value(def: &WordedDef, at: Rational) -> Option<Rational> {
    let expr = parse_var(&def.body, def.var).ok()?;
    if let Some(function) = rational_of(&expr) {
        if !defined_rational(&function, at) {
            return None;
        }
        return super::derivative::exact_value(&function, at);
    }
    super::derivative::subst_x(&expr, &Expr::Number(at)).constant()
}

/// The exact derivative value of a definition at a point, when proved
/// the same two ways as `actual_value`.
fn actual_slope(def: &WordedDef, at: Rational) -> Option<Rational> {
    let expr = parse_var(&def.body, def.var).ok()?;
    if let Some(function) = rational_of(&expr) {
        let derivative = function.derivative().ok()?;
        if !defined_rational(&function, at) || !defined_rational(&derivative, at) {
            return None;
        }
        return super::derivative::exact_value(&derivative, at);
    }
    let derived = super::derivative::diff_expr(&expr)?;
    match eval3(&super::derivative::subst_x(&derived, &Expr::Number(at))) {
        Eval3::Value(value) => Some(value),
        _ => None,
    }
}

/// Three-valued exact evaluation at an already-substituted point: a
/// proved rational value, a defined value whose exact form is not
/// rational, a proved undefined, or not proved either way. Only the
/// proved states are ever turned into verdicts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Eval3 {
    Value(Rational),
    Defined,
    Undefined,
    Unknown,
}

fn eval3(expr: &Expr) -> Eval3 {
    use Eval3::{Defined, Undefined, Unknown, Value};
    if let Some(value) = expr.constant() {
        return Value(value);
    }
    match expr {
        Expr::Number(value) => Value(*value),
        Expr::Pi | Expr::E => Defined,
        Expr::X => Unknown,
        Expr::Neg(inner) => match eval3(inner) {
            Value(value) => value.negated().map_or(Unknown, Value),
            other => other,
        },
        Expr::Abs(inner) => match eval3(inner) {
            Value(value) => value.abs_value().map_or(Unknown, Value),
            other => other,
        },
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => {
            let (x, y) = (eval3(a), eval3(b));
            if x == Undefined || y == Undefined {
                return Undefined;
            }
            if x == Unknown || y == Unknown {
                return Unknown;
            }
            match (x, y) {
                (Value(u), Value(v)) => {
                    let computed = match expr {
                        Expr::Add(_, _) => u.plus(v),
                        Expr::Sub(_, _) => u.minus(v),
                        _ => u.times(v),
                    };
                    computed.map_or(Unknown, Value)
                }
                _ => Defined,
            }
        }
        Expr::Div(a, b) => {
            let (x, y) = (eval3(a), eval3(b));
            if x == Undefined || y == Undefined || y == Value(Rational::ZERO) {
                return Undefined;
            }
            if x == Unknown || y == Unknown {
                return Unknown;
            }
            match (x, y) {
                (Value(u), Value(v)) => u.over(v).map_or(Undefined, Value),
                (Defined, Value(_)) => Defined,
                // An irrational denominator might still be zero; only a
                // proved nonzero exact denominator passes through.
                _ => Unknown,
            }
        }
        Expr::Pow(base, by) => {
            let x = eval3(base);
            if x == Undefined {
                return Undefined;
            }
            if x == Unknown {
                return Unknown;
            }
            if *by == 0 {
                return Value(Rational::ONE);
            }
            match x {
                Value(v) => match v.pow(*by) {
                    Some(value) => Value(value),
                    None => {
                        if v.is_zero() && *by < 0 {
                            Undefined
                        } else {
                            Unknown
                        }
                    }
                },
                Defined => {
                    if *by > 0 {
                        Defined
                    } else {
                        Unknown
                    }
                }
                _ => Unknown,
            }
        }
        Expr::Sqrt(inner) => match eval3(inner) {
            Value(v) => {
                if v.numer() < 0 {
                    Undefined
                } else {
                    v.exact_sqrt().map_or(Defined, Value)
                }
            }
            Defined => Unknown,
            other => other,
        },
        Expr::Exp(base, by) => {
            let (x, y) = (eval3(base), eval3(by));
            if x == Undefined || y == Undefined {
                return Undefined;
            }
            if x == Unknown || y == Unknown {
                return Unknown;
            }
            if matches!(**base, Expr::E) {
                return match y {
                    Value(v) if v.is_zero() => Value(Rational::ONE),
                    Value(_) | Defined => Defined,
                    _ => Unknown,
                };
            }
            match (x, y) {
                (Value(b), Value(e)) => {
                    if (b.is_zero() && e.numer() < 0)
                        || (b.numer() < 0 && e.denom() % 2 == 0)
                    {
                        Undefined
                    } else if b.is_zero() && e.is_zero() {
                        Unknown
                    } else {
                        match super::exact::rational_power(b, e) {
                            Some(value) => Value(value),
                            None => Defined,
                        }
                    }
                }
                _ => Unknown,
            }
        }
        Expr::Log { base, arg } => {
            let (b, a) = (eval3(base), eval3(arg));
            if a == Undefined || b == Undefined {
                return Undefined;
            }
            if a == Unknown || b == Unknown {
                return Unknown;
            }
            match a {
                Value(v) if v.numer() <= 0 => Undefined,
                Value(_) => match b {
                    Value(one) if one == Rational::ONE => Undefined,
                    Value(v) if v.numer() <= 0 => Undefined,
                    Value(_) => Defined,
                    _ => Unknown,
                },
                _ => Unknown,
            }
        }
        Expr::Sin(arg) => match eval3(arg) {
            Value(v) if v.is_zero() => Value(Rational::ZERO),
            Value(_) | Defined => Defined,
            other => other,
        },
        Expr::Cos(arg) => match eval3(arg) {
            Value(v) if v.is_zero() => Value(Rational::ONE),
            Value(_) | Defined => Defined,
            other => other,
        },
        Expr::Tan(arg) => match eval3(arg) {
            Value(v) if v.is_zero() => Value(Rational::ZERO),
            _ => Unknown,
        },
        Expr::Sec(arg) => match eval3(arg) {
            Value(v) if v.is_zero() => Value(Rational::ONE),
            _ => Unknown,
        },
        Expr::Csc(arg) | Expr::Cot(arg) => match eval3(arg) {
            Value(v) if v.is_zero() => Undefined,
            _ => Unknown,
        },
        Expr::Asin(arg) | Expr::Acos(arg) => match eval3(arg) {
            Value(v) => {
                if v.minus(Rational::ONE).is_some_and(|d| d.numer() > 0)
                    || v.plus(Rational::ONE).is_some_and(|d| d.numer() < 0)
                {
                    Undefined
                } else {
                    Defined
                }
            }
            other => other,
        },
        Expr::Atan(arg) => match eval3(arg) {
            Value(v) if v.is_zero() => Value(Rational::ZERO),
            Value(_) | Defined => Defined,
            other => other,
        },
        Expr::Angle(inner, _) => eval3(inner),
    }
}

/// Continuity at a point: for a rational body exactly its definedness;
/// otherwise the limit lane's own continuity verdict at that point,
/// which is proved there and independent of the value claimed beside it.
/// That verdict also says "not continuous" where it never looked at the value,
/// so a break needs a missing limit, or a value that is not the limit.
fn continuous_at(def: &WordedDef, at: Rational) -> Option<bool> {
    let expr = parse_var(&def.body, def.var).ok()?;
    if let Some(function) = rational_of(&expr) {
        return Some(defined_rational(&function, at));
    }
    let text = format!("lim_{{{}->{}}} ({}) = 0", def.var, fmt_rat(at), def.body);
    match limit_claim(&text) {
        Ok(claim) => match claim.continuity {
            Continuity::ContinuousAt(_) => Some(true),
            Continuity::NotContinuousAt(_) => {
                let here = eval3(&super::derivative::subst_x(&expr, &Expr::Number(at)));
                match (claim.actual, here) {
                    (_, Eval3::Undefined) => Some(false),
                    (LimitValue::DoesNotExist | LimitValue::PositiveInfinity | LimitValue::NegativeInfinity, _) => Some(false),
                    (LimitValue::Finite(limit), Eval3::Value(value)) => Some(limit == value),
                    _ => None,
                }
            }
            Continuity::AtInfinity => None,
        },
        Err(_) => None,
    }
}

/// Differentiability at a point: for a rational body, the function and
/// its derivative both defined there. Otherwise the function must be
/// defined at the point, the formal derivative must be decided there,
/// and known discontinuity settles it the other way. Where the formal
/// derivative has no value the slope itself is asked for: `x|x|` has one at
/// `0`, and `|x|` has not. Anything undecided stays grey.
fn differentiable_at(def: &WordedDef, at: Rational) -> Option<bool> {
    let expr = parse_var(&def.body, def.var).ok()?;
    if let Some(function) = rational_of(&expr) {
        if !defined_rational(&function, at) {
            return Some(false);
        }
        let derivative = function.derivative().ok()?;
        return Some(defined_rational(&derivative, at));
    }
    if continuous_at(def, at) == Some(false) {
        return Some(false);
    }
    let at_expr = super::derivative::subst_x(&expr, &Expr::Number(at));
    let f_at = eval3(&at_expr);
    if f_at == Eval3::Undefined {
        return Some(false);
    }
    let derived = super::derivative::diff_expr(&expr)?;
    let d_at = eval3(&super::derivative::subst_x(&derived, &Expr::Number(at)));
    match (f_at, d_at) {
        (Eval3::Value(value), Eval3::Undefined) => slope_exists(&expr, at, value),
        (Eval3::Value(_) | Eval3::Defined, Eval3::Value(_) | Eval3::Defined) => {
            Some(true)
        }
        _ => None,
    }
}

/// Whether the difference quotient at a point has a finite limit. A slope
/// that runs off to infinity on one side settles it for any function; a
/// finite one, or two that differ, only for absolute values of rational ones.
fn slope_exists(expr: &Expr, at: Rational, value: Rational) -> Option<bool> {
    // `|u|` where `u` is zero has a slope only if `u` is flat there.
    let inside = match expr {
        Expr::Abs(inner) => Some(inner),
        Expr::Sqrt(square) => match square.as_ref() {
            Expr::Pow(inner, 2) => Some(inner),
            _ => None,
        },
        _ => None,
    };
    if let Some(inner) = inside.filter(|_| value.is_zero()) {
        let slope = super::derivative::diff_expr(inner)?;
        if let Eval3::Value(slope) = eval3(&super::derivative::subst_x(&slope, &Expr::Number(at))) {
            return Some(slope.is_zero());
        }
    }
    let moved = Expr::Add(Box::new(Expr::X), Box::new(Expr::Number(at)));
    let shifted = super::derivative::subst_x(expr, &moved);
    let rise = if value.is_zero() {
        shifted
    } else {
        Expr::Sub(Box::new(shifted), Box::new(Expr::Number(value)))
    };
    let quotient = crate::insight::render_nice(&Expr::Div(Box::new(rise), Box::new(Expr::X)))?;
    let slope = |side: &str| {
        limit_claim(&format!("lim_{{x->0{side}}} ({quotient}) = 0")).ok().map(|claim| claim.actual)
    };
    let endless = |side: &str| {
        matches!(slope(side), Some(LimitValue::PositiveInfinity | LimitValue::NegativeInfinity))
    };
    if endless("^+") || endless("^-") {
        return Some(false);
    }
    if !only_absolute_values(expr) {
        return None;
    }
    match slope("")? {
        LimitValue::Finite(_) => Some(true),
        LimitValue::DoesNotExist => Some(false),
        _ => None,
    }
}

/// Whether a function is put together from `x`, numbers and absolute values
/// by arithmetic and whole powers alone.
fn only_absolute_values(expr: &Expr) -> bool {
    match expr {
        Expr::X | Expr::Number(_) => true,
        Expr::Neg(a) | Expr::Abs(a) | Expr::Pow(a, _) => only_absolute_values(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
            only_absolute_values(a) && only_absolute_values(b)
        }
        _ => false,
    }
}

fn resolve_def(subject: Option<char>, defs: &[WordedDef]) -> Option<&WordedDef> {
    match subject {
        Some(name) => defs.iter().find(|def| def.name == name),
        // With no subject named, the claim is about the page's function
        // only when there is exactly one; two or more stay grey.
        None => {
            if defs.len() == 1 {
                defs.first()
            } else {
                None
            }
        }
    }
}

fn kind_word(kind: ExtremumKind) -> &'static str {
    match kind {
        ExtremumKind::Maximum => "maximum",
        ExtremumKind::Minimum => "minimum",
    }
}

/// Judges an absolute-extremum wording against the definition's stated
/// interval, through the long form the application lane already reads.
fn judge_absolute(
    def: &WordedDef,
    kind: ExtremumKind,
    value: Rational,
    at: Option<Rational>,
) -> Result<ApplicationCheck, StepError> {
    let Some((lo, hi)) = def.domain else {
        return Err(StepError::ApplicationForm);
    };
    let long = |point: Rational| {
        format!(
            "({}) on [{}, {}] has {} {} at x = {}",
            def.body,
            fmt_rat(lo),
            fmt_rat(hi),
            kind_word(kind),
            fmt_rat(value),
            fmt_rat(point)
        )
    };
    if let Some(point) = at {
        return application_claim(&long(point));
    }
    // No point claimed: the value alone is judged. Every candidate that
    // could attain it (the ends and the rational critical points) is
    // tried before any point-mismatch evidence is believed, and a pure
    // value mismatch is decisive at the first candidate.
    let expr = parse_var(&def.body, def.var).map_err(|_| StepError::UnsupportedApplication)?;
    let function = rational_of(&expr).ok_or(StepError::UnsupportedApplication)?;
    let derivative = function
        .derivative()
        .map_err(|_| StepError::UnsupportedApplication)?;
    let mut candidates = vec![lo, hi];
    if !derivative.numerator.is_zero() {
        if let Ok(squarefree) = derivative.numerator.squarefree() {
            if let Ok(roots) = super::algebra::rational_roots(&squarefree) {
                candidates.extend(
                    roots
                        .into_iter()
                        .filter(|root| {
                            compare(*root, lo).ok() == Some(std::cmp::Ordering::Greater)
                                && compare(*root, hi).ok() == Some(std::cmp::Ordering::Less)
                        }),
                );
            }
        }
    }
    // An ordering the exact compare cannot settle leaves the
    // candidates unsorted but still complete to try.
    let _ = sort_rationals(&mut candidates);
    candidates.dedup();
    let mut first_wrong: Option<ApplicationEvidence> = None;
    let mut first_error: Option<StepError> = None;
    for point in candidates {
        match application_claim(&long(point)) {
            Ok(ApplicationCheck::Right) => return Ok(ApplicationCheck::Right),
            Ok(ApplicationCheck::Wrong { evidence }) => {
                if matches!(evidence, ApplicationEvidence::ExtremumValue { .. }) {
                    return Ok(ApplicationCheck::Wrong { evidence });
                }
                if first_wrong.is_none() {
                    first_wrong = Some(evidence);
                }
            }
            Err(error) => {
                if first_error.is_none() {
                    first_error = Some(error);
                }
            }
        }
    }
    match first_wrong {
        Some(evidence) => Ok(ApplicationCheck::Wrong { evidence }),
        None => Err(first_error.unwrap_or(StepError::UnsupportedApplication)),
    }
}

/// Judges one worded claim against the page's definitions, by
/// normalising it into the long form the existing lanes read. `None`
/// means the shape or its subject could not be resolved (no such
/// function, or several with none named), which callers leave grey.
pub(in crate::math) fn worded_application(
    input: &str,
    defs: &[WordedDef],
) -> Option<Result<ApplicationCheck, StepError>> {
    let parsed = parse_worded(input)?;
    let def = resolve_def(parsed.subject, defs)?;
    let body = format!("({})", def.body);
    let judged = |long: String| application_claim(&long);
    let result = match &parsed.kind {
        WordedKind::Critical(points) => {
            let list = points.iter().map(|p| fmt_rat(*p)).collect::<Vec<_>>().join(", ");
            judged(format!("{body} has critical points at x = {list}"))
        }
        WordedKind::Local { kind, at, value } => {
            if let Some((claimed, form)) = value {
                match actual_value(def, *at) {
                    Some(actual) if actual != *claimed => {
                        return Some(Ok(ApplicationCheck::Wrong {
                            evidence: match form {
                                ValueForm::AtPoint => {
                                    ApplicationEvidence::ExtremumPoint {
                                        at: *at,
                                        value: actual,
                                    }
                                }
                                ValueForm::OfValue => {
                                    ApplicationEvidence::ExtremumValue {
                                        kind: *kind,
                                        value: actual,
                                    }
                                }
                            },
                        }));
                    }
                    Some(_) => {}
                    None => return Some(Err(StepError::UnsupportedApplication)),
                }
            }
            judged(format!(
                "{body} has a local {} at x = {}",
                kind_word(*kind),
                fmt_rat(*at)
            ))
        }
        WordedKind::Inflection { points, value } => {
            if let (Some(claimed), [only]) = (value, points.as_slice()) {
                match actual_value(def, *only) {
                    Some(actual) if actual != *claimed => {
                        return Some(Ok(ApplicationCheck::Wrong {
                            evidence: ApplicationEvidence::ExtremumPoint {
                                at: *only,
                                value: actual,
                            },
                        }));
                    }
                    Some(_) => {}
                    None => return Some(Err(StepError::UnsupportedApplication)),
                }
            }
            let list = points.iter().map(|p| fmt_rat(*p)).collect::<Vec<_>>().join(", ");
            if points.len() == 1 {
                judged(format!("{body} has an inflection point at x = {list}"))
            } else {
                judged(format!("{body} has inflection points at x = {list}"))
            }
        }
        WordedKind::Monotonic { increases, spans, var } => {
            // The variable letter in an inequality is the page's own
            // dummy name for the same axis; the spans are numbers
            // either way, so no letter check is applied here.
            let _ = var;
            judged(format!(
                "{body} is {} on {spans}",
                if *increases { "increasing" } else { "decreasing" }
            ))
        }
        WordedKind::Concave { up, spans, var } => {
            // The variable letter in an inequality is the page's own
            // dummy name for the same axis; the spans are numbers
            // either way, so no letter check is applied here.
            let _ = var;
            judged(format!(
                "{body} is concave {} on {spans}",
                if *up { "up" } else { "down" }
            ))
        }
        WordedKind::Sign {
            order,
            positive,
            spans,
            var,
        } => {
            // The variable letter in an inequality is the page's own
            // dummy name for the same axis; the spans are numbers
            // either way, so no letter check is applied here.
            let _ = var;
            // A signed derivative on a set is the monotonicity or
            // concavity claim for that set, judged by the same lane;
            // a true part of the full region stays grey there.
            judged(desc_sign_long(&body, *order, *positive, spans))
        }
        WordedKind::Continuity {
            differentiable,
            negated,
            at,
        } => {
            let truth = if *differentiable {
                differentiable_at(def, *at)
            } else {
                continuous_at(def, *at)
            };
            Ok(match truth {
                None => return Some(Err(StepError::UnsupportedApplication)),
                Some(truth) => {
                    if truth != *negated {
                        ApplicationCheck::Right
                    } else {
                        ApplicationCheck::Wrong {
                            evidence: if *differentiable {
                                ApplicationEvidence::Differentiability {
                                    at: *at,
                                    differentiable: truth,
                                }
                            } else {
                                ApplicationEvidence::Continuity {
                                    at: *at,
                                    continuous: truth,
                                }
                            },
                        }
                    }
                }
            })
        }
        WordedKind::Absolute { kind, value, at } => judge_absolute(def, *kind, *value, *at),
    };
    Some(result)
}

fn desc_sign_long(body: &str, order: u8, positive: bool, spans: &str) -> String {
    match (order, positive) {
        (1, true) => format!("{body} is increasing on {spans}"),
        (1, false) => format!("{body} is decreasing on {spans}"),
        (2, true) => format!("{body} is concave up on {spans}"),
        _ => format!("{body} is concave down on {spans}"),
    }
}

/// A numeric linearisation line: `L(x) = <affine body> at x = <point>`.
#[derive(Clone, Debug)]
pub(in crate::math) struct NumericLinearisation {
    pub var: char,
    pub point: Rational,
    pub body: String,
}

/// Parses that shape strictly: one letter called with one letter, an
/// equals sign, a body, and a trailing `at` point naming the same
/// variable. The body itself is judged by the caller.
pub(in crate::math) fn parse_numeric_linearisation(text: &str) -> Option<NumericLinearisation> {
    let trimmed = text.trim();
    let (lhs, rhs) = trimmed.split_once('=')?;
    let lhs: Vec<char> = lhs.trim().chars().collect();
    if lhs.len() != 4 || !lhs[0].is_ascii_alphabetic() || lhs[1] != '(' || lhs[3] != ')' {
        return None;
    }
    let var = lhs[2];
    if !var.is_ascii_alphabetic() {
        return None;
    }
    let (body, tail) = rhs.rsplit_once(" at ")?;
    let point = rat_of(strip_var_eq(tail.trim()))?;
    let body = body.trim();
    if body.is_empty() || parse_var(body, var).is_err() {
        return None;
    }
    Some(NumericLinearisation {
        var,
        point,
        body: body.to_string(),
    })
}

/// Judges a numeric linearisation against the page's one other
/// function: its value and slope at the point must be the function's
/// exact value and derivative there.
pub(in crate::math) fn judge_numeric_linearisation(
    shape: &NumericLinearisation,
    defs: &[WordedDef],
) -> Option<Result<ApplicationCheck, StepError>> {
    if defs.len() != 1 {
        return None;
    }
    let def = &defs[0];
    let claimed_expr = parse_var(&shape.body, shape.var).ok()?;
    let claimed = rational_of(&claimed_expr)?;
    if !claimed.exclusions.is_empty()
        || claimed.numerator.degree().is_none_or(|d| d > 1)
        || claimed.denominator.degree() != Some(0)
    {
        return Some(Err(StepError::UnsupportedApplication));
    }
    let divisor = claimed.denominator.coeff(0);
    let claimed_slope = claimed.numerator.coeff(1).over(divisor)?;
    let claimed_value = super::derivative::exact_value(&claimed, shape.point)?;
    let (Some(true_value), Some(true_slope)) = (actual_value(def, shape.point), actual_slope(def, shape.point)) else {
        return Some(Err(StepError::Undefined));
    };
    if claimed_value == true_value && claimed_slope == true_slope {
        Some(Ok(ApplicationCheck::Right))
    } else {
        let intercept = true_value.minus(true_slope.times(shape.point)?)?;
        Some(Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::Tangent {
                at: shape.point,
                slope: true_slope,
                intercept,
            },
        }))
    }
}

/// Splits a trailing ` on [a, b]` domain off a definition body, giving
/// the body without it and the closed interval it names.
pub(in crate::math) fn split_domain_suffix(body: &str) -> (&str, Option<(Rational, Rational)>) {
    let Some(at) = body.rfind(" on [") else {
        return (body, None);
    };
    let tail = &body[at + 5..];
    if !tail.ends_with(']') {
        return (body, None);
    }
    let inner = &tail[..tail.len() - 1];
    let Some((lo, hi)) = inner.split_once(',') else {
        return (body, None);
    };
    match (rat_of(lo), rat_of(hi)) {
        (Some(lo), Some(hi)) => (body[..at].trim_end(), Some((lo, hi))),
        _ => (body, None),
    }
}

/// The closed interval of a whole line that is only `on [a, b]`.
pub(in crate::math) fn domain_line_value(text: &str) -> Option<(Rational, Rational)> {
    let trimmed = text.trim().strip_suffix('.').unwrap_or(text.trim());
    let rest = trimmed.strip_prefix("on")?;
    if !rest.chars().next().is_some_and(|c| c.is_whitespace()) {
        return None;
    }
    let rest = rest.trim_start();
    let inner = rest.strip_prefix('[')?.strip_suffix(']')?;
    let (lo, hi) = inner.split_once(',')?;
    if hi.contains(',') {
        return None;
    }
    Some((rat_of(lo)?, rat_of(hi)?))
}

/// The integral text a worded `area`/`A`/`average value` chain line
/// stands for, when the line has that exact shape: the prefix, then an
/// integral equality with its value.
fn worded_integral_text(input: &str) -> Option<String> {
    let text = input.trim();
    let lower = text.to_ascii_lowercase();
    let mut rest: Option<&str> = None;
    for prefix in ["area", "average value", "a"] {
        if let Some(after) = lower.strip_prefix(prefix) {
            let after = after.trim_start();
            if !after.starts_with('=') {
                continue;
            }
            // The prefix must not be the head of a longer word.
            if prefix == "a" && lower[1..].chars().next().is_some_and(|c| c.is_ascii_alphabetic()) {
                continue;
            }
            rest = Some(text[text.len() - after.len() + 1..].trim_start());
            break;
        }
    }
    let rest = rest?;
    if !(rest.starts_with("int") || rest.chars().next().is_some_and(|c| c.is_ascii_digit())) {
        return None;
    }
    split_exact_equality(rest)?;
    Some(rest.to_string())
}

/// Whether a line is a worded integral chain (`area = int ... = v`).
pub fn is_worded_integral_claim(input: &str) -> bool {
    worded_integral_text(input).is_some()
}

/// Judges a worded integral chain by the integral lane on the text
/// after its prefix.
pub fn worded_integral_claim(input: &str) -> Result<IntegralCheck, StepError> {
    let text = worded_integral_text(input).ok_or(StepError::IntegralForm)?;
    integral_claim(&text)
}
