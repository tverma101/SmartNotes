//! Integrals: antiderivatives and definite integrals.
//!
//! A candidate antiderivative is built term by term where that helps the
//! teaching, and every plan is then checked whole against the page: only a
//! plan whose every step comes back plainly right is returned, so a form
//! the checker cannot prove is simply not shown.

use super::limit::{const_text, diff_expr,
    mk_add, mk_div, mk_mul, mk_neg, mk_pow, mk_sub, node_count, num, poly_of_expr,
    poly_to_expr, render_expr, split_top_eq,
};
use super::{plainly_right, Step};
use crate::check::check;
use crate::insight::{norm, rat_text};
use crate::math::{
    antiderivative_candidate, const_value, definite_antiderivative, definite_expr, flatten_mul,
    improper_claim, integral_claim, parse, parse_var, rebuild_mul, subst_x, substitute_var, Expr,
    ImproperCheck, ImproperEvidence, ImproperVerdict, IntegralEvidence, Polynomial, Rational,
    RationalFunction,
};

/// One substitution definition written on the page: `u = g(x)`, with its
/// `du = h dx` coefficient text when there is one.
#[derive(Clone)]
struct Def {
    var: char,
    body: String,
}

/// An integral as written: an optional constant factor before it, written
/// bounds, the integrand text and its differential letter.
#[derive(Clone)]
struct ParsedInt {
    prefix: Option<String>,
    bounds: Option<(String, String)>,
    integrand_text: String,
    dummy: char,
}

/// The value the last line of the working currently stands for.
#[derive(Clone)]
enum Current {
    Integral(ParsedInt),
    Eval { inner: String, lo: String, hi: String },
    Expr(String),
}

/// Everything the walk over the page has settled.
struct Walk {
    question: ParsedInt,
    question_line: String,
    trailing: bool,
    current: Current,
    defs: Vec<Def>,
    question_is_last: bool,
}

/// The longest run of bound characters at the start of `rest`, as the
/// checker reads attached bounds such as `0^1` in `∫0^1x dx`.
fn bound_run(rest: &str) -> &str {
    let end = rest
        .char_indices()
        .find(|(_, ch)| {
            !(ch.is_ascii_digit()
                || matches!(ch, '.' | '+' | '-' | '−' | '/' | '^' | '(' | ')'))
        })
        .map(|(index, _)| index)
        .unwrap_or(rest.len());
    &rest[..end]
}

/// One written bound with a single pair of braces taken off, when they
/// wrap the whole bound.
fn unbrace(text: &str) -> String {
    let trimmed = text.trim();
    if let Some(inner) = trimmed.strip_prefix('{').and_then(|s| s.strip_suffix('}')) {
        // Only when the brace pair really wraps the whole bound.
        let mut depth = 0i32;
        let mut wraps = true;
        for (index, c) in trimmed.char_indices() {
            match c {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 && index + 1 != trimmed.len() {
                        wraps = false;
                    }
                }
                _ => {}
            }
        }
        if wraps && depth == 0 {
            return inner.trim().to_string();
        }
    }
    trimmed.to_string()
}

/// `lo^hi` with braced or bare bounds, split at the top-level `^`.
fn bounds_pair(text: &str) -> Option<(String, String)> {
    let mut depth = 0i32;
    let mut split = None;
    for (index, c) in text.char_indices() {
        match c {
            '{' | '(' | '[' => depth += 1,
            '}' | ')' | ']' => depth -= 1,
            '^' if depth == 0 => {
                split = Some(index);
                break;
            }
            _ => {}
        }
    }
    let at = split?;
    let lo = unbrace(&text[..at]);
    let hi = unbrace(&text[at + 1..]);
    if lo.is_empty() || hi.is_empty() || lo.len() > 32 || hi.len() > 32 {
        return None;
    }
    Some((lo, hi))
}

/// The factor text in front of an integral keyword, when it is a constant
/// the checker would read as one: `1/(2-0)` in an average value, `(1/2)`
/// in a scaled integral. A malformed or letter-carrying prefix refuses
/// this occurrence of the keyword.
fn const_prefix(text: &str) -> Option<Option<String>> {
    let prefix = text.trim();
    if prefix.is_empty() {
        return Some(None);
    }
    let expr = parse(prefix).ok()?;
    if expr.constant().is_some() || const_value(&expr).is_some() {
        Some(Some(prefix.to_string()))
    } else {
        None
    }
}

/// Finds the integral keyword in `text`: the continuation form `= int ...
/// du` and the average form `(1/2) int ...` both reach here with the
/// keyword at a word boundary, as the checker reads it.
fn split_keyword(text: &str) -> Option<(Option<String>, &str)> {
    let bytes = text.as_bytes();
    let mut at = 0usize;
    while at < bytes.len() {
        let rest = &text[at..];
        let boundary = at == 0
            || matches!(bytes.get(at.wrapping_sub(1)), Some(b) if b.is_ascii_whitespace() || *b == b'(' || *b == b')');
        if boundary && rest.starts_with('∫') {
            return const_prefix(&text[..at]).map(|prefix| (prefix, &rest['∫'.len_utf8()..]));
        }
        if boundary && rest.starts_with("int") {
            let after = &rest[3..];
            let ok_next = after
                .chars()
                .next()
                .is_none_or(|c| c.is_whitespace() || c == '_' || bound_run(after).contains('^'));
            if ok_next {
                return const_prefix(&text[..at]).map(|prefix| (prefix, after));
            }
        }
        at += text[at..].chars().next().map_or(1, |c| c.len_utf8());
    }
    None
}

/// Parses one integral segment, in every spelling the checker reads:
/// `int f dx`, `int_a^b f dx`, `∫ f dx`, attached bounds `∫0^1 f dx`,
/// and a constant factor in front. The differential letter is whatever
/// letter the trailing `d<letter>` carries.
fn parse_int(text: &str) -> Option<ParsedInt> {
    let (prefix, rest) = split_keyword(text.trim())?;
    let (bounds, body) = if let Some(after) = rest.strip_prefix('_') {
        let token_end = after.find(char::is_whitespace)?;
        let bounds = bounds_pair(&after[..token_end])?;
        (Some(bounds), after[token_end..].trim_start())
    } else {
        let run = bound_run(rest);
        if run.contains('^') {
            if run.matches('^').count() != 1 {
                return None;
            }
            let pair = bounds_pair(run)?;
            let after = &rest[run.len()..];
            if !after.starts_with(char::is_whitespace) {
                return None;
            }
            (Some(pair), after.trim_start())
        } else {
            (None, rest)
        }
    };
    let body = body.trim_end();
    let dummy = body.chars().last()?;
    if !dummy.is_ascii_alphabetic() {
        return None;
    }
    let without_dummy = body[..body.len() - dummy.len_utf8()].trim_end();
    let integrand = without_dummy.strip_suffix('d')?.trim_end();
    if integrand.is_empty() || integrand.len() > 160 {
        return None;
    }
    // The integrand must be one-variable writing in its own letter.
    parse_var(integrand, dummy).ok()?;
    Some(ParsedInt {
        prefix,
        bounds,
        integrand_text: integrand.to_string(),
        dummy,
    })
}

/// The bracket matching the `[` at `open`, when it closes.
fn matching_close(text: &str, open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (index, c) in text.char_indices().skip_while(|(index, _)| *index < open) {
        match c {
            '[' => depth += 1,
            ']' => {
                depth -= 1;
                if depth == 0 {
                    return Some(index);
                }
            }
            _ => {}
        }
    }
    None
}

/// Whether a written bound is one the checker reads: a parseable
/// expression, or a written infinity.
fn bound_ok(text: &str) -> bool {
    let text = text.trim();
    if text.is_empty() {
        return false;
    }
    if parse(text).is_ok() {
        return true;
    }
    matches!(
        text.to_ascii_lowercase().replace('∞', "inf").as_str(),
        "inf" | "+inf" | "-inf" | "infinity" | "+infinity" | "-infinity"
    )
}

/// `[inner]_lo^hi` or `inner|_lo^hi`, as the reader and typed boxes write
/// them. Returns the inner form and the two written bounds.
fn parse_eval(text: &str) -> Option<(String, String, String)> {
    let trimmed = text.trim();
    let bounds_after = |rest: &str| -> Option<(String, String)> {
        let rest = rest.trim().strip_prefix('_')?.trim_start();
        let (lo, hi) = bounds_pair(rest)?;
        if bound_ok(&lo) && bound_ok(&hi) {
            Some((lo, hi))
        } else {
            None
        }
    };
    if trimmed.starts_with('[') {
        let close = matching_close(trimmed, 0)?;
        let (lo, hi) = bounds_after(&trimmed[close + 1..])?;
        let inner = trimmed[1..close].trim().to_string();
        if inner.is_empty() || inner.len() > 160 {
            return None;
        }
        return Some((inner, lo, hi));
    }
    let mut depth = 0i32;
    for (index, c) in trimmed.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '|' if depth == 0 => {
                if let Some((lo, hi)) = bounds_after(&trimmed[index + 1..]) {
                    let inner = trimmed[..index].trim().to_string();
                    if !inner.is_empty() && inner.len() <= 160 {
                        return Some((inner, lo, hi));
                    }
                }
            }
            _ => {}
        }
    }
    None
}

/// What one chain segment stands for: a fresh integral, an evaluation
/// bracket, or a plain written value.
fn classify(segment: &str) -> Option<Current> {
    let segment = segment.trim();
    if segment.is_empty() {
        return None;
    }
    if let Some(parsed) = parse_int(segment) {
        return Some(Current::Integral(parsed));
    }
    if let Some((inner, lo, hi)) = parse_eval(segment) {
        return Some(Current::Eval { inner, lo, hi });
    }
    Some(Current::Expr(segment.to_string()))
}

/// A substitution line as the checker reads one: `u = g` for one letter
/// other than `x`, or `du = h dx`. Returns the letter, whether it is the
/// `du` line, and the body or coefficient.
fn def_shape(line: &str) -> Option<(char, bool, String)> {
    let segs = split_top_eq(line.trim());
    if segs.len() != 2 {
        return None;
    }
    let (lhs, rhs) = (segs[0].trim(), segs[1].trim());
    if lhs.len() == 1 {
        let var = lhs.chars().next()?;
        if !var.is_ascii_alphabetic() || var == 'x' || parse(rhs).is_err() {
            return None;
        }
        return Some((var, false, rhs.to_string()));
    }
    let mut chars = lhs.chars();
    if chars.next() != Some('d') {
        return None;
    }
    let var = chars.next()?;
    if chars.next().is_some() || !var.is_ascii_alphabetic() || var == 'x' {
        return None;
    }
    let coeff = rhs.strip_suffix("dx")?.trim_end();
    if coeff.is_empty() || parse(coeff).is_err() {
        return None;
    }
    Some((var, true, coeff.to_string()))
}

/// Walks the page keeping the integral working: the question, where the
/// writing has reached, and any substitution definitions. A fresh
/// question after working has moved on starts a new walk; anything else
/// that is not part of the working ends it, and the walk then counts only
/// when it reaches the last line.
fn reconstruct(page: &[&str]) -> Option<Walk> {
    let mut walk: Option<(ParsedInt, String, bool, Current, Vec<Def>)> = None;
    let mut pending: Vec<Def> = Vec::new();
    let mut working_until: Option<usize> = None;
    let mut question_line_index: Option<usize> = None;
    for (index, raw) in page.iter().enumerate() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        // Substitution definitions are context for the working; those
        // before the question belong to it.
        if let Some((var, is_du, body)) = def_shape(line) {
            if !is_du {
                let def = Def { var, body };
                match &mut walk {
                    Some((_, _, _, _, defs)) => {
                        if !defs.iter().any(|d| d.var == var) {
                            defs.push(def);
                        }
                    }
                    None => {
                        if !pending.iter().any(|d| d.var == var) {
                            pending.push(def);
                        }
                    }
                }
            }
            if walk.is_some() || !pending.is_empty() {
                working_until = Some(index.max(working_until.unwrap_or(index)));
            }
            continue;
        }
        if let Some(content) = line.strip_prefix('=') {
            let content = content.trim();
            if content.is_empty() {
                // A trailing `=` on the question line.
                if let Some((_, _, trailing, current, _)) = &mut walk {
                    if matches!(current, Current::Integral(_)) {
                        *trailing = true;
                    }
                    working_until = Some(index);
                }
                continue;
            }
            let segs = split_top_eq(content);
            if let (Some(w), Some(cur)) = (&mut walk, classify(segs[segs.len() - 1])) {
                w.3 = cur;
                w.2 = false;
                working_until = Some(index);
            }
            continue;
        }
        // A line that opens with an integral question.
        let segs = split_top_eq(line);
        if let Some(question) = parse_int(segs[0]).or_else(|| parse_words_question(segs[0])) {
            let advanced = walk.as_ref().is_some_and(|(_, _, _, current, _)| {
                !matches!(current, Current::Integral(_))
            });
            let mut defs = if advanced {
                Vec::new()
            } else {
                walk.take().map_or_else(Vec::new, |(_, _, _, _, defs)| defs)
            };
            defs.extend(std::mem::take(&mut pending));
            let (current, trailing) = if segs.len() == 1 {
                (Current::Integral(question.clone()), false)
            } else if segs[segs.len() - 1].is_empty() {
                (Current::Integral(question.clone()), true)
            } else {
                match classify(segs[segs.len() - 1]) {
                    Some(cur) => (cur, false),
                    None => (Current::Integral(question.clone()), false),
                }
            };
            walk = Some((question, segs[0].to_string(), trailing, current, defs));
            question_line_index = Some(index);
            working_until = Some(index);
            continue;
        }
        // Any other line is not this working.
    }
    let (question, question_line, trailing, current, defs) = walk?;
    if working_until != Some(page.len() - 1) {
        return None;
    }
    let mut all_defs = defs;
    all_defs.extend(pending);
    Some(Walk {
        question,
        question_line,
        trailing,
        current,
        defs: all_defs,
        question_is_last: question_line_index == Some(page.len() - 1),
    })
}

/// What a words question asks, as the checker words it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum WordsKind {
    Average,
    AreaUnder,
    AreaBetween,
}

/// A words question taken apart: the integrand as an integral body,
/// and for a between-areas the two curves as written.
struct WordsQ {
    kind: WordsKind,
    body: String,
    first: String,
    second: String,
    lo: String,
    hi: String,
}

/// `average value of f on [a, b]`, `area under f from a to b`, or
/// `area between f and g from a to b`, with readable bounds.
fn parse_words(line: &str) -> Option<WordsQ> {
    let line = line.trim();
    if let Some(rest) = line.strip_prefix("average value of ") {
        let (body, lo, hi) = if let Some((body, ends)) = rest.split_once(" on [") {
            let (lo, hi) = ends.strip_suffix(']')?.split_once(',')?;
            (body, lo, hi)
        } else {
            let (body, ends) = rest.split_once(" from ")?;
            let (lo, hi) = ends.split_once(" to ")?;
            (body, lo, hi)
        };
        let (body, lo, hi) = (body.trim(), lo.trim(), hi.trim());
        if body.is_empty() || !bound_ok(lo) || !bound_ok(hi) {
            return None;
        }
        return Some(WordsQ {
            kind: WordsKind::Average,
            body: body.to_string(),
            first: String::new(),
            second: String::new(),
            lo: lo.to_string(),
            hi: hi.to_string(),
        });
    }
    if let Some(rest) = line.strip_prefix("area under ") {
        let (body, ends) = rest.split_once(" from ")?;
        let (lo, hi) = ends.split_once(" to ")?;
        let body = body.trim();
        if body.is_empty() || !bound_ok(lo.trim()) || !bound_ok(hi.trim()) {
            return None;
        }
        return Some(WordsQ {
            kind: WordsKind::AreaUnder,
            body: body.to_string(),
            first: String::new(),
            second: String::new(),
            lo: lo.trim().to_string(),
            hi: hi.trim().to_string(),
        });
    }
    let rest = line.strip_prefix("area between ")?;
    let (body, ends) = rest.split_once(" from ")?;
    let (lo, hi) = ends.split_once(" to ")?;
    let (first, second) = body.split_once(" and ")?;
    let (first, second) = (first.trim(), second.trim());
    if first.is_empty() || second.is_empty() || !bound_ok(lo.trim()) || !bound_ok(hi.trim()) {
        return None;
    }
    Some(WordsQ {
        kind: WordsKind::AreaBetween,
        body: format!("({first}) - ({second})"),
        first: first.to_string(),
        second: second.to_string(),
        lo: lo.trim().to_string(),
        hi: hi.trim().to_string(),
    })
}

/// The letter a words body and its bounds are written in: `x` first.
fn words_dummy(body: &str, lo: &str, hi: &str) -> Option<char> {
    [
        'x', 't', 'u', 'v', 'w', 'y', 'z', 's', 'a', 'b', 'c', 'd', 'f', 'g', 'h', 'k', 'l', 'm',
        'n', 'p', 'q', 'r',
    ]
    .into_iter()
    .find(|cand| {
        parse_var(body, *cand).is_ok()
            && bound_expr(lo, *cand).is_some()
            && bound_expr(hi, *cand).is_some()
    })
}

/// A words question as the integral question it stands for, with the
/// average's `1/(hi-lo)` carried as the factor in front.
fn parse_words_question(line: &str) -> Option<ParsedInt> {
    let words = parse_words(line)?;
    let dummy = words_dummy(&words.body, &words.lo, &words.hi)?;
    let prefix = (words.kind == WordsKind::Average)
        .then(|| format!("1/(({})-({}))", words.hi, words.lo));
    Some(ParsedInt {
        prefix,
        bounds: Some((words.lo, words.hi)),
        integrand_text: words.body,
        dummy,
    })
}

/// Splits a product into its number coefficient and the factors that are
/// left, folding simple quotients of numbers into the coefficient.
fn split_coeff(expr: &Expr) -> (Rational, Vec<Expr>) {
    // A quotient over a non-number is a product with a negative power.
    if let Expr::Div(top, bottom) = expr {
        if bottom.constant().is_none() {
            let as_product = mk_mul(
                (**top).clone(),
                Expr::Exp(Box::new((**bottom).clone()), Box::new(num(Rational::from_int(-1)))),
            );
            return split_coeff(&as_product);
        }
    }
    let mut factors: Vec<&Expr> = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut coeff = Rational::ONE;
    let mut rest: Vec<Expr> = Vec::new();
    for factor in factors {
        match factor {
            Expr::Number(value) => {
                coeff = coeff.times(*value).unwrap_or(coeff);
            }
            Expr::Neg(inner) => {
                coeff = coeff.times(Rational::from_int(-1)).unwrap_or(coeff);
                rest.push((**inner).clone());
            }
            Expr::Div(top, bottom) => match (top.constant(), bottom.constant()) {
                (Some(n), Some(d)) if !d.is_zero() => {
                    if let Some(q) = n.over(d) {
                        coeff = coeff.times(q).unwrap_or(coeff);
                    } else {
                        rest.push((*factor).clone());
                    }
                }
                (Some(n), None) => {
                    coeff = coeff.times(n).unwrap_or(coeff);
                    rest.push(Expr::Exp(Box::new((**bottom).clone()), Box::new(num(Rational::from_int(-1)))));
                }
                (None, Some(d)) if !d.is_zero() => {
                    if let Some(inv) = Rational::ONE.over(d) {
                        coeff = coeff.times(inv).unwrap_or(coeff);
                    }
                    rest.push((**top).clone());
                }
                _ => rest.push((*factor).clone()),
            },
            other => rest.push(other.clone()),
        }
    }
    (coeff, rest)
}

/// The number `c` times `expr`, folded.
fn with_number(c: Rational, expr: Expr) -> Expr {
    if c.is_zero() {
        num(Rational::ZERO)
    } else if c == Rational::ONE {
        expr
    } else if c == Rational::from_int(-1) {
        mk_neg(expr)
    } else {
        mk_mul(num(c), expr)
    }
}

/// Replaces every copy of `target` in `expr` with `replacement`.
fn replace_expr(expr: &Expr, target: &Expr, replacement: &Expr, depth: usize) -> Expr {
    if depth > 90 || expr == target {
        return replacement.clone();
    }
    let r = |e: &Expr| Box::new(replace_expr(e, target, replacement, depth + 1));
    match expr {
        Expr::Neg(a) => Expr::Neg(r(a)),
        Expr::Add(a, b) => Expr::Add(r(a), r(b)),
        Expr::Sub(a, b) => Expr::Sub(r(a), r(b)),
        Expr::Mul(a, b) => Expr::Mul(r(a), r(b)),
        Expr::Div(a, b) => Expr::Div(r(a), r(b)),
        Expr::Pow(a, k) => Expr::Pow(r(a), *k),
        Expr::Exp(a, b) => Expr::Exp(r(a), r(b)),
        Expr::Sqrt(a) => Expr::Sqrt(r(a)),
        Expr::Abs(a) => Expr::Abs(r(a)),
        Expr::Log { base, arg } => Expr::Log { base: r(base), arg: r(arg) },
        Expr::Sin(a) => Expr::Sin(r(a)),
        Expr::Cos(a) => Expr::Cos(r(a)),
        Expr::Tan(a) => Expr::Tan(r(a)),
        Expr::Sec(a) => Expr::Sec(r(a)),
        Expr::Csc(a) => Expr::Csc(r(a)),
        Expr::Cot(a) => Expr::Cot(r(a)),
        Expr::Asin(a) => Expr::Asin(r(a)),
        Expr::Acos(a) => Expr::Acos(r(a)),
        Expr::Atan(a) => Expr::Atan(r(a)),
        Expr::Angle(a, unit) => Expr::Angle(r(a), *unit),
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => expr.clone(),
    }
}

/// One outer shape `h(g)` with its inner polynomial part: how the factor
/// is read, and what its antiderivative in `g` is.
enum Outer {
    Sin,
    Cos,
    Tan,
    Cot,
    Sec2,
    Csc2,
    ExpE,
    ExpBase(Expr),
    PowFrac(Rational),
    LogE,
    Asin,
}

/// Reads one factor as `h(g)` for a polynomial `g`.
fn outer_of(factor: &Expr) -> Option<(Outer, Expr)> {
    let some = |o: Outer, g: &Expr| Some((o, g.clone()));
    match factor {
        Expr::Sin(g) => some(Outer::Sin, g),
        Expr::Cos(g) => some(Outer::Cos, g),
        Expr::Tan(g) => some(Outer::Tan, g),
        Expr::Cot(g) => some(Outer::Cot, g),
        Expr::Asin(g) => some(Outer::Asin, g),
        Expr::Pow(inner, 2) => match inner.as_ref() {
            Expr::Sec(g) => some(Outer::Sec2, g),
            Expr::Csc(g) => some(Outer::Csc2, g),
            _ => None,
        },
        Expr::Exp(base, g) if matches!(base.as_ref(), Expr::E) => some(Outer::ExpE, g),
        Expr::Exp(base, exp) if matches!(base.as_ref(), Expr::X) => {
            exp.constant().map(|e| (Outer::PowFrac(e), Expr::X))
        }
        Expr::Exp(base, exp) if exp.constant().is_some() && base.constant().is_none() => {
            Some((Outer::PowFrac(exp.constant()?), (**base).clone()))
        }
        Expr::Exp(base, g) => match base.constant() {
            Some(c) if c.numer() > 0 && c != Rational::ONE => {
                Some((Outer::ExpBase((**base).clone()), (**g).clone()))
            }
            _ => None,
        },
        Expr::Pow(base, k) => Some((
            Outer::PowFrac(Rational::from_int(i128::from(*k))),
            (**base).clone(),
        )),
        Expr::Sqrt(g) => Some((Outer::PowFrac(Rational::new(1, 2)?), (**g).clone())),
        Expr::Log { base, arg } if matches!(base.as_ref(), Expr::E) => {
            Some((Outer::LogE, (**arg).clone()))
        }
        Expr::X => Some((Outer::PowFrac(Rational::ONE), Expr::X)),
        _ => None,
    }
}

/// `H(g)`: the antiderivative of the outer shape, still in `g`.
fn outer_integral(outer: &Outer, g: &Expr) -> Option<Expr> {
    let log_e = |a: Expr| Expr::Log {
        base: Box::new(Expr::E),
        arg: Box::new(a),
    };
    let abs = |a: Expr| Expr::Abs(Box::new(a));
    Some(match outer {
        Outer::Sin => mk_neg(Expr::Cos(Box::new(g.clone()))),
        Outer::Cos => Expr::Sin(Box::new(g.clone())),
        Outer::Tan => mk_neg(log_e(abs(Expr::Cos(Box::new(g.clone()))))),
        Outer::Cot => log_e(abs(Expr::Sin(Box::new(g.clone())))),
        Outer::Sec2 => Expr::Tan(Box::new(g.clone())),
        Outer::Csc2 => mk_neg(Expr::Cot(Box::new(g.clone()))),
        Outer::ExpE => Expr::Exp(Box::new(Expr::E), Box::new(g.clone())),
        Outer::ExpBase(base) => mk_div(
            Expr::Exp(Box::new(base.clone()), Box::new(g.clone())),
            log_e(base.clone()),
        ),
        Outer::PowFrac(k) => {
            if *k == Rational::from_int(-1) {
                log_e(abs(g.clone()))
            } else {
                let next = k.plus(Rational::ONE)?;
                if next.denom() == 1 {
                    let e = i32::try_from(next.numer()).ok()?;
                    let power = if e == 1 {
                        g.clone()
                    } else {
                        Expr::Pow(Box::new(g.clone()), e)
                    };
                    Expr::Div(Box::new(power), Box::new(num(next)))
                } else {
                    let inv = Rational::ONE.over(next)?;
                    with_number(
                        inv,
                        Expr::Exp(Box::new(g.clone()), Box::new(num(next))),
                    )
                }
            }
        }
        Outer::LogE => mk_sub(
            mk_mul(g.clone(), log_e(abs(g.clone()))),
            g.clone(),
        ),
        Outer::Asin => mk_add(
            mk_mul(g.clone(), Expr::Asin(Box::new(g.clone()))),
            Expr::Sqrt(Box::new(mk_sub(
                num(Rational::ONE),
                mk_pow(g.clone(), 2),
            ))),
        ),
    })
}

/// Where an antiderivative came from, for its `why` line.
#[derive(Clone, PartialEq)]
enum CandKind {
    /// Term by term with the power rule and its kin.
    Termwise,
    /// A substitution: the rest is a constant times `g'` times `h(g)`.
    Chain { g_text: String, coeff: Rational, factor: Expr, g: Expr },
    /// Integration by parts.
    Parts,
}

/// An antiderivative expression and how it was reached.
struct Cand {
    f: Expr,
    kind: CandKind,
}

/// `rest / g'` when that quotient is one nonzero constant, as in the
/// chain pattern `c * g' * h(g)`.
fn chain_constant(rest: &Polynomial, g_prime: &Polynomial) -> Option<Rational> {
    if g_prime.is_zero() {
        return None;
    }
    let (quotient, remainder) = rest.div_rem(g_prime).ok()?;
    if !remainder.is_zero() || quotient.degree().unwrap_or(0) > 0 {
        return None;
    }
    let c = quotient.coeff(0);
    (!c.is_zero()).then_some(c)
}

/// The chain candidate: one factor read as `h(g)` over a polynomial `g`,
/// the remaining factors together a constant times `g'`.
fn chain_candidate(expr: &Expr) -> Option<Cand> {
    let (coeff, rest) = split_coeff(expr);
    if rest.is_empty() {
        return None;
    }
    for (at, factor) in rest.iter().enumerate() {
        let Some((outer, g)) = outer_of(factor) else {
            continue;
        };
        let Some(g_poly) = poly_of_expr(&g) else {
            continue;
        };
        let Ok(g_prime) = g_poly.derivative() else {
            continue;
        };
        let others: Vec<Expr> = rest
            .iter()
            .enumerate()
            .filter(|(index, _)| *index != at)
            .map(|(_, f)| f.clone())
            .collect();
        let Some(rest_poly) = poly_of_expr(&rebuild_mul(&others))
            .and_then(|p| p.mul(&Polynomial::constant(coeff)).ok())
            .or_else(|| coeff.is_zero().then_some(Polynomial::constant(coeff)))
        else {
            continue;
        };
        let Some(c) = chain_constant(&rest_poly, &g_prime) else {
            continue;
        };
        let h = outer_integral(&outer, &g)?;
        return Some(Cand {
            f: with_number(c, h),
            kind: CandKind::Chain {
                g_text: render_expr(&g)?,
                coeff: c,
                factor: factor.clone(),
                g,
            },
        });
    }
    None
}

/// `a - b` with a negated `b` folded into an addition.
fn sub_expr(a: Expr, b: Expr) -> Expr {
    match &b {
        Expr::Neg(inner) => mk_add(a, (**inner).clone()),
        Expr::Sub(x, y) => mk_add(sub_expr(a, (**x).clone()), (**y).clone()),
        Expr::Add(x, y) => sub_expr(sub_expr(a, (**x).clone()), (**y).clone()),
        _ => {
            let (coeff, rest) = split_coeff(&b);
            if coeff.numer() < 0 {
                let positive = coeff.negated().unwrap_or(coeff);
                mk_add(a, with_number(positive, rebuild_mul(&rest)))
            } else {
                mk_sub(a, b)
            }
        }
    }
}

/// The antiderivative of `P(x) * w(x)` by parts, with `P` a polynomial:
/// `P` times an antiderivative of `w`, minus the antiderivative of
/// `P'` times that same antiderivative, until `P` is a number.
fn parts_poly_w(poly: &Polynomial, w: &Expr, depth: usize) -> Option<Expr> {
    if depth > 5 {
        return None;
    }
    let v = antiderivative_candidate(w)?;
    if poly.degree().unwrap_or(0) == 0 {
        return Some(with_number(poly.coeff(0), v));
    }
    let inner = parts_poly_w(&poly.derivative().ok()?, &v, depth + 1)?;
    Some(sub_expr(mk_mul(poly_to_expr(poly), v), inner))
}

/// The by-parts candidate, for a polynomial times one trig, exponential
/// or logarithm factor, and for the bare inverse-trig forms.
fn parts_candidate(expr: &Expr) -> Option<Cand> {
    let (coeff, rest) = split_coeff(expr);
    if rest.is_empty() {
        return None;
    }
    // Bare inverse trig and bare logarithm go first: `u` is the special
    // factor and `dv` is `dx`.
    if rest.len() == 1 {
        if let Expr::Log { base, arg } = &rest[0] {
            if matches!(base.as_ref(), Expr::E) {
                if let Some(g_poly) = poly_of_expr(arg) {
                    if g_poly.degree() == Some(1) {
                        let slope = g_poly.coeff(1);
                        if !slope.is_zero() {
                            let g = (**arg).clone();
                            let h = mk_sub(
                                mk_mul(g.clone(), Expr::Log {
                                    base: Box::new(Expr::E),
                                    arg: Box::new(Expr::Abs(Box::new(g.clone()))),
                                }),
                                g,
                            );
                            return Some(Cand {
                                f: with_number(coeff, mk_div(h, num(slope))),
                                kind: CandKind::Parts,
                            });
                        }
                    }
                }
            }
        }
        match &rest[0] {
            Expr::Asin(_) | Expr::Acos(_) | Expr::Atan(_) => {
                let w = rest[0].clone();
                let xw = mk_mul(Expr::X, w.clone());
                let derivative = match &w {
                    Expr::Asin(_) => Expr::Div(
                        Box::new(num(Rational::ONE)),
                        Box::new(Expr::Sqrt(Box::new(mk_sub(
                            num(Rational::ONE),
                            mk_pow(Expr::X, 2),
                        )))),
                    ),
                    Expr::Acos(_) => mk_neg(Expr::Div(
                        Box::new(num(Rational::ONE)),
                        Box::new(Expr::Sqrt(Box::new(mk_sub(
                            num(Rational::ONE),
                            mk_pow(Expr::X, 2),
                        )))),
                    )),
                    _ => Expr::Div(
                        Box::new(num(Rational::ONE)),
                        Box::new(mk_add(num(Rational::ONE), mk_pow(Expr::X, 2))),
                    ),
                };
                let rest_antideriv =
                    chain_candidate(&mk_mul(Expr::X, derivative.clone())).map(|c| c.f)
                        .or_else(|| antiderivative_candidate(&mk_mul(Expr::X, derivative)))?;
                return Some(Cand {
                    f: with_number(coeff, sub_expr(xw, rest_antideriv)),
                    kind: CandKind::Parts,
                });
            }
            _ => {}
        }
    }
    // A polynomial times one other factor.
    let mut poly_factor: Option<Polynomial> = None;
    let mut others: Vec<Expr> = Vec::new();
    for factor in &rest {
        match poly_of_expr(factor) {
            Some(p) if poly_factor.is_none() => {
                poly_factor = Some(match poly_factor.take() {
                    None => p,
                    Some(acc) => acc.mul(&p).ok()?,
                });
            }
            Some(p) => {
                let acc = poly_factor.take()?;
                poly_factor = Some(acc.mul(&p).ok()?);
            }
            None => others.push(factor.clone()),
        }
    }
    // The cyclic pair: `e^x` beside `sin(x)` or `cos(x)`, where parts
    // applied twice lands back on the start.
    if poly_factor.is_none() && others.len() == 2 {
        let is_exp_x = |e: &Expr| matches!(e, Expr::Exp(base, exp) if **base == Expr::E && **exp == Expr::X);
        let (a, b) = (&others[0], &others[1]);
        let exp_x = Expr::Exp(Box::new(Expr::E), Box::new(Expr::X));
        let sin_x = Expr::Sin(Box::new(Expr::X));
        let cos_x = Expr::Cos(Box::new(Expr::X));
        let halve = |e: Expr| mk_div(e, num(Rational::from_int(2)));
        if (is_exp_x(a) && matches!(b, Expr::Sin(i) if **i == Expr::X))
            || (is_exp_x(b) && matches!(a, Expr::Sin(i) if **i == Expr::X))
        {
            let f = halve(mk_mul(exp_x, mk_sub(sin_x, cos_x)));
            return Some(Cand { f: with_number(coeff, f), kind: CandKind::Parts });
        }
        if (is_exp_x(a) && matches!(b, Expr::Cos(i) if **i == Expr::X))
            || (is_exp_x(b) && matches!(a, Expr::Cos(i) if **i == Expr::X))
        {
            let f = halve(mk_mul(exp_x, mk_add(sin_x, cos_x)));
            return Some(Cand { f: with_number(coeff, f), kind: CandKind::Parts });
        }
    }
    let poly = poly_factor?;
    if others.len() != 1 || poly.degree().unwrap_or(0) == 0 {
        return None;
    }
    let w = &others[0];
    // `P * ln(g)`: `u` is the logarithm, `dv` is `P dx`.
    if let Expr::Log { base, arg } = w {
        if matches!(base.as_ref(), Expr::E) {
            let g_poly = poly_of_expr(arg)?;
            let v_poly_expr = antiderivative_candidate(&poly_to_expr(&poly))?;
            let v_poly = poly_of_expr(&v_poly_expr)?;
            let numerator = v_poly.mul(&g_poly.derivative().ok()?).ok()?;
            let (quotient, remainder) = numerator.div_rem(&g_poly).ok()?;
            if remainder.is_zero() {
                let q_antideriv = antiderivative_candidate(&poly_to_expr(&quotient))?;
                let f = sub_expr(mk_mul(v_poly_expr, w.clone()), q_antideriv);
                return Some(Cand {
                    f: with_number(coeff, f),
                    kind: CandKind::Parts,
                });
            }
            return None;
        }
    }
    let scaled = poly.mul(&Polynomial::constant(coeff)).ok()?;
    let f = parts_poly_w(&scaled, w, 0)?;
    Some(Cand { f, kind: CandKind::Parts })
}

/// The signed terms of a sum, in written order.
fn sum_terms(expr: &Expr, negated: bool, out: &mut Vec<(bool, Expr)>, depth: usize) {
    if depth > 90 {
        return;
    }
    match expr {
        Expr::Add(a, b) => {
            sum_terms(a, negated, out, depth + 1);
            sum_terms(b, negated, out, depth + 1);
        }
        Expr::Sub(a, b) => {
            sum_terms(a, negated, out, depth + 1);
            sum_terms(b, !negated, out, depth + 1);
        }
        Expr::Neg(a) => sum_terms(a, !negated, out, depth + 1),
        other => out.push((negated, other.clone())),
    }
}

/// Whether an expression is outside the power rule's plain reach is not
/// asked here; this is only whether it is built from powers and numbers.
fn power_like(expr: &Expr, depth: usize) -> bool {
    if depth > 90 {
        return false;
    }
    match expr {
        Expr::Number(_) | Expr::X => true,
        Expr::Neg(a) | Expr::Abs(a) => power_like(a, depth + 1),
        Expr::Mul(a, b) => power_like(a, depth + 1) && power_like(b, depth + 1),
        Expr::Div(a, b) => power_like(a, depth + 1) && power_like(b, depth + 1),
        Expr::Pow(a, _) => power_like(a, depth + 1),
        Expr::Exp(a, b) => power_like(a, depth + 1) && b.constant().is_some(),
        Expr::Sqrt(a) => power_like(a, depth + 1),
        _ => false,
    }
}

/// Roots and reciprocals rewritten as powers, all the way down:
/// `sqrt(g)` becomes `g^(1/2)`, `1/g` becomes `g^(-1)`.
fn rewrite_powers(expr: &Expr, depth: usize) -> Expr {
    if depth > 90 {
        return expr.clone();
    }
    let r = |e: &Expr| rewrite_powers(e, depth + 1);
    match expr {
        Expr::Sqrt(a) => Expr::Exp(Box::new(r(a)), Box::new(num(Rational::new(1, 2).unwrap_or(Rational::ONE)))),
        Expr::Div(a, b) => {
            if a.constant() == Some(Rational::ONE) {
                match &**b {
                    Expr::Pow(g, k) => Expr::Exp(
                        Box::new(r(g)),
                        Box::new(num(Rational::from_int(-i128::from(*k)))),
                    ),
                    Expr::Sqrt(g) => Expr::Exp(
                        Box::new(r(g)),
                        Box::new(num(Rational::new(-1, 2).unwrap_or(Rational::ONE))),
                    ),
                    _ => Expr::Exp(Box::new(r(b)), Box::new(num(Rational::from_int(-1)))),
                }
            } else {
                Expr::Div(Box::new(r(a)), Box::new(r(b)))
            }
        }
        Expr::Neg(a) => Expr::Neg(Box::new(r(a))),
        Expr::Add(a, b) => Expr::Add(Box::new(r(a)), Box::new(r(b))),
        Expr::Sub(a, b) => Expr::Sub(Box::new(r(a)), Box::new(r(b))),
        Expr::Mul(a, b) => Expr::Mul(Box::new(r(a)), Box::new(r(b))),
        Expr::Pow(a, k) => Expr::Pow(Box::new(r(a)), *k),
        Expr::Exp(a, b) => Expr::Exp(Box::new(r(a)), Box::new(r(b))),
        Expr::Abs(a) => Expr::Abs(Box::new(r(a))),
        Expr::Log { base, arg } => Expr::Log { base: Box::new(r(base)), arg: Box::new(r(arg)) },
        Expr::Sin(a) => Expr::Sin(Box::new(r(a))),
        Expr::Cos(a) => Expr::Cos(Box::new(r(a))),
        Expr::Tan(a) => Expr::Tan(Box::new(r(a))),
        Expr::Sec(a) => Expr::Sec(Box::new(r(a))),
        Expr::Csc(a) => Expr::Csc(Box::new(r(a))),
        Expr::Cot(a) => Expr::Cot(Box::new(r(a))),
        Expr::Asin(a) => Expr::Asin(Box::new(r(a))),
        Expr::Acos(a) => Expr::Acos(Box::new(r(a))),
        Expr::Atan(a) => Expr::Atan(Box::new(r(a))),
        Expr::Angle(a, unit) => Expr::Angle(Box::new(r(a)), *unit),
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => expr.clone(),
    }
}

/// Whether the integrand carries a root or a reciprocal worth rewriting.
fn has_rewritable(expr: &Expr, depth: usize) -> bool {
    if depth > 90 {
        return false;
    }
    match expr {
        Expr::Sqrt(_) => true,
        Expr::Div(a, b) => {
            a.constant() == Some(Rational::ONE)
                || matches!(&**b, Expr::Pow(_, _) | Expr::Sqrt(_))
                || has_rewritable(a, depth + 1)
                || has_rewritable(b, depth + 1)
        }
        Expr::Neg(a) | Expr::Abs(a) | Expr::Sin(a) | Expr::Cos(a) | Expr::Tan(a)
        | Expr::Sec(a) | Expr::Csc(a) | Expr::Cot(a) | Expr::Asin(a) | Expr::Acos(a)
        | Expr::Atan(a) | Expr::Angle(a, _) => has_rewritable(a, depth + 1),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Exp(a, b) => {
            has_rewritable(a, depth + 1) || has_rewritable(b, depth + 1)
        }
        Expr::Pow(a, _) => has_rewritable(a, depth + 1),
        Expr::Log { base, arg } => {
            has_rewritable(base, depth + 1) || has_rewritable(arg, depth + 1)
        }
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
    }
}

/// The best antiderivative for one integrand, trying the chain pattern,
/// then the checker's own termwise candidate, then parts.
fn best_candidate(expr: &Expr) -> Option<Cand> {
    if expr.constant() == Some(Rational::ZERO) {
        return Some(Cand { f: num(Rational::ZERO), kind: CandKind::Termwise });
    }
    if let Some(cand) = chain_candidate(expr) {
        return Some(cand);
    }
    if let Some(f) = antiderivative_candidate(expr) {
        return Some(Cand { f, kind: CandKind::Termwise });
    }
    synthetic_candidate(expr).or_else(|| parts_candidate(expr))
}

/// The whole square root of a nonnegative integer, when it is one.
fn isqrt(value: i128) -> Option<i128> {
    if value < 0 {
        return None;
    }
    let mut root = (value as f64).sqrt() as i128;
    while (root + 1) * (root + 1) <= value {
        root += 1;
    }
    while root * root > value {
        root -= 1;
    }
    (root * root == value).then_some(root)
}

/// The square root of a rational that has one, when it does.
fn rat_sqrt(value: Rational) -> Option<Rational> {
    Rational::new(isqrt(value.numer())?, isqrt(value.denom())?)
}

/// The two roots of a quadratic with distinct rational roots.
fn quadratic_roots(poly: &Polynomial) -> Option<(Rational, Rational)> {
    if poly.degree() != Some(2) {
        return None;
    }
    let a = poly.coeff(2);
    let b = poly.coeff(1);
    let c = poly.coeff(0);
    let disc = b.times(b)?.minus(a.times(Rational::from_int(4))?.times(c)?)?;
    let root = rat_sqrt(disc)?;
    if root.is_zero() {
        return None;
    }
    let two_a = a.times(Rational::from_int(2))?;
    let neg_b = b.negated()?;
    Some((neg_b.plus(root)?.over(two_a)?, neg_b.minus(root)?.over(two_a)?))
}

/// A polynomial at a rational point, by Horner.
fn poly_eval_at(poly: &Polynomial, at: Rational) -> Option<Rational> {
    let mut acc = Rational::ZERO;
    for power in (0..=poly.degree().unwrap_or(0)).rev() {
        acc = acc.times(at)?.plus(poly.coeff(power))?;
    }
    Some(acc)
}

/// Antiderivatives for four taught shapes the general patterns miss,
/// each named by its substitution: `ln(x)/x`, `sin(x)cos(x)`,
/// `1/(x^2 + a^2)`, and a linear numerator over a quadratic root.
fn synthetic_candidate(expr: &Expr) -> Option<Cand> {
    let ln_x = || Expr::Log { base: Box::new(Expr::E), arg: Box::new(Expr::X) };
    let (coeff, rest) = split_coeff(expr);
    if rest.len() == 2 {
        let at = |pred: &dyn Fn(&Expr) -> bool| rest.iter().position(pred);
        let is_ln = |f: &Expr| matches!(f, Expr::Log { base, arg } if **base == Expr::E && **arg == Expr::X);
        let is_inv_x = |f: &Expr| {
            matches!(f, Expr::Exp(a, b) if **a == Expr::X && **b == num(Rational::from_int(-1)))
                || matches!(f, Expr::Pow(a, -1) if **a == Expr::X)
                || matches!(f, Expr::Div(a, b) if **a == num(Rational::ONE) && **b == Expr::X)
        };
        if let (Some(_), Some(_)) = (at(&is_ln), at(&is_inv_x)) {
            if at(&is_ln) != at(&is_inv_x) {
                let g = ln_x();
                let f = with_number(coeff, mk_div(mk_pow(g.clone(), 2), num(Rational::from_int(2))));
                return Some(Cand {
                    f,
                    kind: CandKind::Chain { g_text: "ln(x)".to_string(), coeff: Rational::ONE, factor: g.clone(), g },
                });
            }
        }
        let sin_at = at(&|f: &Expr| matches!(f, Expr::Sin(a) if **a == Expr::X));
        let cos_at = at(&|f: &Expr| matches!(f, Expr::Cos(a) if **a == Expr::X));
        if let (Some(s), Some(c)) = (sin_at, cos_at) {
            if s != c {
                let g = Expr::Sin(Box::new(Expr::X));
                let f = with_number(coeff, mk_div(mk_pow(g.clone(), 2), num(Rational::from_int(2))));
                return Some(Cand {
                    f,
                    kind: CandKind::Chain { g_text: "sin(x)".to_string(), coeff: Rational::ONE, factor: g.clone(), g },
                });
            }
        }
    }
    // `1/(x ln(x))`: substitute `u = ln(x)`.
    if rest.len() == 1 {
        if let Expr::Exp(base, power) = &rest[0] {
            if **power == num(Rational::from_int(-1)) {
                let mut base_factors: Vec<&Expr> = Vec::new();
                flatten_mul(base, &mut base_factors);
                let is_ln = |f: &&Expr| {
                    matches!(*f, Expr::Log { base, arg } if **base == Expr::E && **arg == Expr::X)
                };
                if base_factors.len() == 2
                    && base_factors.iter().any(|f| **f == Expr::X)
                    && base_factors.iter().any(is_ln)
                {
                    let g = ln_x();
                    let f = with_number(
                        coeff,
                        Expr::Log {
                            base: Box::new(Expr::E),
                            arg: Box::new(Expr::Abs(Box::new(g.clone()))),
                        },
                    );
                    return Some(Cand {
                        f,
                        kind: CandKind::Chain {
                            g_text: "ln(x)".to_string(),
                            coeff: Rational::ONE,
                            factor: rest[0].clone(),
                            g,
                        },
                    });
                }
            }
        }
    }
    // `1/(x^2 + a^2)`, with any constant factor in front of it.
    let (atom, scale) = if rest.len() == 1 {
        (rest[0].clone(), coeff)
    } else {
        (expr.clone(), Rational::ONE)
    };
    if let Expr::Exp(den, power) = &atom {
        if **power == num(Rational::from_int(-1)) {
            if let Some(den_poly) = poly_of_expr(den) {
                let a_sq = den_poly.coeff(0);
                if den_poly.degree() == Some(2)
                    && den_poly.coeff(2) == Rational::ONE
                    && den_poly.coeff(1).is_zero()
                    && a_sq.numer() > 0
                {
                    if let Some(a) = rat_sqrt(a_sq) {
                        let g = mk_div(Expr::X, num(a));
                        let g_text = render_expr(&g)?;
                        let f = with_number(scale, mk_div(Expr::Atan(Box::new(g.clone())), num(a)));
                        return Some(Cand {
                            f,
                            kind: CandKind::Chain { g_text, coeff: scale, factor: atom.clone(), g },
                        });
                    }
                }
            }
        }
    }
    // `P(x)/sqrt(Q(x))` with `P` a constant times `Q'`: the root earns
    // a factor of two for every step `Q` takes.
    if let Expr::Div(top, bottom) = expr {
        if let Expr::Sqrt(radicand) = &**bottom {
            if let (Some(p_poly), Some(q_poly)) = (poly_of_expr(top), poly_of_expr(radicand)) {
                if let Ok(q_prime) = q_poly.derivative() {
                    if q_prime.degree() == Some(1) && p_poly.degree() == Some(1) {
                        let slope = q_prime.coeff(1);
                        if !slope.is_zero() {
                            if let Some(lambda) = p_poly.coeff(1).over(slope) {
                                let expect = q_prime.mul(&Polynomial::constant(lambda)).ok()?;
                                if expect == p_poly {
                                    if let Some(two_lambda) = lambda.times(Rational::from_int(2)) {
                                        let f = with_number(two_lambda, Expr::Sqrt(Box::new((**radicand).clone())));
                                        let g_text = render_expr(radicand)?;
                                        return Some(Cand {
                                            f,
                                            kind: CandKind::Chain {
                                                g_text,
                                                coeff: two_lambda,
                                                factor: expr.clone(),
                                                g: (**radicand).clone(),
                                            },
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

/// The antiderivative this planner would show, for the checker to prove.
pub(crate) fn antiderivative(expr: &Expr) -> Option<Expr> {
    best_candidate(expr).map(|found| found.f)
}

/// Whether an expression carries a named function beyond powers.
fn has_named_fn(expr: &Expr, depth: usize) -> bool {
    if depth > 90 {
        return false;
    }
    match expr {
        Expr::Sin(_) | Expr::Cos(_) | Expr::Tan(_) | Expr::Sec(_) | Expr::Csc(_)
        | Expr::Cot(_) | Expr::Asin(_) | Expr::Acos(_) | Expr::Atan(_) => true,
        Expr::Neg(a) | Expr::Abs(a) | Expr::Sqrt(a) | Expr::Angle(a, _) => {
            has_named_fn(a, depth + 1)
        }
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b)
        | Expr::Exp(a, b) => has_named_fn(a, depth + 1) || has_named_fn(b, depth + 1),
        Expr::Pow(a, _) => has_named_fn(a, depth + 1),
        Expr::Log { base, arg } => {
            has_named_fn(base, depth + 1) || has_named_fn(arg, depth + 1)
        }
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
    }
}

/// Whether an expression carries a logarithm.
fn has_log(expr: &Expr, depth: usize) -> bool {
    if depth > 90 {
        return false;
    }
    match expr {
        Expr::Log { .. } => true,
        Expr::Neg(a) | Expr::Abs(a) | Expr::Sqrt(a) | Expr::Angle(a, _) => {
            has_log(a, depth + 1)
        }
        Expr::Sin(a) | Expr::Cos(a) | Expr::Tan(a) | Expr::Sec(a) | Expr::Csc(a)
        | Expr::Cot(a) | Expr::Asin(a) | Expr::Acos(a) | Expr::Atan(a) => {
            has_log(a, depth + 1)
        }
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b)
        | Expr::Exp(a, b) => has_log(a, depth + 1) || has_log(b, depth + 1),
        Expr::Pow(a, _) => has_log(a, depth + 1),
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
    }
}

/// Whether an integrand is a polynomial times a named function, the
/// shape integration by parts is taught on, or a bare logarithm.
fn looks_like_parts(expr: &Expr) -> bool {
    let mut terms = Vec::new();
    sum_terms(expr, false, &mut terms, 0);
    if terms.len() != 1 {
        return false;
    }
    let term = &terms[0].1;
    if matches!(term, Expr::Log { .. }) {
        return true;
    }
    let (_, rest) = split_coeff(term);
    let has_poly = rest.iter().any(|f| poly_of_expr(f).is_some_and(|p| p.degree().unwrap_or(0) >= 1));
    let has_named = rest.iter().any(|f| has_named_fn(f, 0) || matches!(f, Expr::Exp(_, _)));
    has_poly && has_named
}

/// Whether the integrand is one named function of the variable itself,
/// with any constant factor aside: the forms learnt by heart.
fn is_bare_named(integrand: &Expr) -> bool {
    let (_, rest) = split_coeff(integrand);
    if rest.len() != 1 {
        return false;
    }
    let factor = &rest[0];
    let inner = if let Expr::Pow(base, _) = factor {
        &**base
    } else {
        factor
    };
    match inner {
        Expr::Sin(a) | Expr::Cos(a) | Expr::Tan(a) | Expr::Sec(a) | Expr::Csc(a)
        | Expr::Cot(a) | Expr::Asin(a) | Expr::Acos(a) | Expr::Atan(a) => **a == Expr::X,
        Expr::Exp(a, b) => **a == Expr::X || **b == Expr::X,
        _ => false,
    }
}

/// `Let u = g, du = h dx.` for a substitution `g`, in the page's letter.
fn substitution_why(g: &Expr, g_text: &str, dummy: char) -> String {
    let g_shown = in_dummy(g_text, dummy);
    match diff_expr(g, 0).and_then(|d| render_expr(&d)) {
        Some(d_text) if d_text != "1" => {
            format!("Let u = {g_shown}, du = {} d{dummy}.", in_dummy(&d_text, dummy))
        }
        _ => format!("Let u = {g_shown}, du = d{dummy}."),
    }
}

/// The words by parts: the two parts named, as they are taught.
fn parts_why(integrand: &Expr, dummy: char) -> String {
    let (_, rest) = split_coeff(integrand);
    let shown = |e: &Expr| render_expr(e).map(|t| in_dummy(&t, dummy)).unwrap_or_default();
    // A bare logarithm: `u` is the logarithm and `dv` is `dx`.
    if rest.len() == 1 {
        if let Expr::Log { .. } = &rest[0] {
            return format!("Let u = {}, dv = dx.", shown(&rest[0]));
        }
    }
    // A logarithm with a polynomial beside it: the logarithm is `u`.
    if let Some(at) = rest.iter().position(|f| matches!(f, Expr::Log { base, .. } if matches!(base.as_ref(), Expr::E))) {
        let others: Vec<Expr> = rest.iter().enumerate().filter(|(i, _)| *i != at).map(|(_, f)| (*f).clone()).collect();
        if !others.is_empty() {
            return format!("Let u = {}, dv = {} dx.", shown(&rest[at]), shown(&rebuild_mul(&others)));
        }
    }
    // A polynomial beside one other factor: the polynomial is `u`.
    let polys: Vec<&Expr> = rest.iter().filter(|f| poly_of_expr(f).is_some()).collect();
    if polys.len() == 1 && rest.len() >= 2 {
        let others: Vec<Expr> = rest.iter().filter(|f| !std::ptr::eq(*f, polys[0])).cloned().collect();
        if !others.is_empty() {
            return format!("Let u = {}, dv = {} dx.", shown(polys[0]), shown(&rebuild_mul(&others)));
        }
    }
    // No polynomial: the first factor is `u`, as in the cyclic
    // `e^x sin(x)` where parts is applied twice.
    if rest.len() >= 2 {
        return format!("Let u = {}, dv = {} dx.", shown(&rest[0]), shown(&rebuild_mul(&rest[1..])));
    }
    "Integrate by parts.".to_string()
}

/// The words for a finished antiderivative step, by how it was reached.
fn final_why(integrand: &Expr, cand: &Cand, dummy: char) -> String {
    match &cand.kind {
        // A quotient of powers can come out of this candidate too, and
        // nobody would call that parts.
        CandKind::Parts if RationalFunction::from_expr(&cand.f).is_ok() => "Power rule on each term.".to_string(),
        CandKind::Parts => parts_why(integrand, dummy),
        CandKind::Chain { g_text, g, .. } => {
            if power_like(integrand, 0) {
                if has_log(&cand.f, 0) && !has_named_fn(&cand.f, 0) {
                    if in_dummy(g_text, dummy) == dummy.to_string() {
                        "The antiderivative of 1/x is ln(|x|).".to_string()
                    } else {
                        substitution_why(g, g_text, dummy)
                    }
                } else {
                    "Power rule.".to_string()
                }
            } else if is_bare_named(integrand)
                || (in_dummy(g_text, dummy) == dummy.to_string() && has_named_fn(&cand.f, 0))
            {
                "Standard antiderivative.".to_string()
            } else {
                substitution_why(g, g_text, dummy)
            }
        }
        CandKind::Termwise => {
            if looks_like_parts(integrand) {
                return parts_why(integrand, dummy);
            }
            let mut terms = Vec::new();
            sum_terms(integrand, false, &mut terms, 0);
            if terms.len() >= 2 {
                if terms.iter().all(|(_, t)| power_like(t, 0)) {
                    "Power rule on each term.".to_string()
                } else {
                    "Integrate term by term.".to_string()
                }
            } else if has_log(&cand.f, 0) && !has_named_fn(&cand.f, 0) && !has_log(integrand, 0) {
                "The antiderivative of 1/x is ln(|x|).".to_string()
            } else if has_named_fn(&cand.f, 0) {
                "Standard antiderivative.".to_string()
            } else {
                "Power rule.".to_string()
            }
        }
    }
}

/// Prints an `x`-written line in the page's own dummy letter.
fn in_dummy(text: &str, dummy: char) -> String {
    if dummy == 'x' {
        text.to_string()
    } else {
        substitute_var(text, 'x', &dummy.to_string())
    }
}

/// A continuation step `= content`, with its words.
fn cont(content: String, why: impl Into<String>) -> Step {
    Step { line: format!("= {content}"), why: why.into() }
}

/// A written bound as an expression in the dummy letter.
fn bound_expr(text: &str, dummy: char) -> Option<Expr> {
    parse_var(text, dummy).ok()
}

/// `-0` alone reads `0`, never the start of `-0.5` or `-05`, and
/// never the `-` of a spaced subtraction: `3 - 0` keeps its minus.
fn strip_lone_neg_zero(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    let mut index = 0;
    while index < chars.len() {
        if chars[index] == '-'
            && index + 1 < chars.len()
            && chars[index + 1] == '0'
            && (index == 0 || matches!(chars[index - 1], '(' | '+' | '*' | '/' | '^' | ' '))
            && chars.get(index + 2).is_none_or(|c| !c.is_ascii_digit() && *c != '.')
        {
            out.push('0');
            index += 2;
            continue;
        }
        out.push(chars[index]);
        index += 1;
    }
    out
}

/// Whether a term carries its sign on its head: `-cos(x)^3/3`,
/// `-(x + 1)/2`, `-2x`. Sums assembled term by term can put a
/// negative term under a subtraction; folding the sign into the
/// join keeps the written line clean.
fn term_is_negative(expr: &Expr) -> bool {
    match expr {
        Expr::Neg(_) => true,
        Expr::Number(value) => value.numer() < 0,
        Expr::Mul(a, _) => a.constant().is_some_and(|c| c.numer() < 0) || term_is_negative(a),
        Expr::Div(a, _) => term_is_negative(a),
        _ => false,
    }
}

/// The term with its head sign removed.
fn unsigned_term(expr: Expr) -> Expr {
    match expr {
        Expr::Neg(inner) => *inner,
        Expr::Number(value) => match value.negated() {
            Some(n) if value.numer() < 0 => num(n),
            _ => num(value),
        },
        Expr::Mul(a, b) => {
            if term_is_negative(&a) {
                Expr::Mul(Box::new(unsigned_term(*a)), b)
            } else if term_is_negative(&b) {
                Expr::Mul(a, Box::new(unsigned_term(*b)))
            } else {
                Expr::Mul(a, b)
            }
        }
        Expr::Div(a, b) => {
            if term_is_negative(&a) {
                Expr::Div(Box::new(unsigned_term(*a)), b)
            } else {
                Expr::Div(a, b)
            }
        }
        other => other,
    }
}

/// A sum with every signed term joined on its own sign:
/// `-cos(x) - -cos(x)^3/3` reads `-cos(x) + cos(x)^3/3`.
fn normalize_sum(expr: &Expr) -> Expr {
    let mut terms: Vec<(bool, Expr)> = Vec::new();
    sum_terms(expr, false, &mut terms, 0);
    if terms.len() < 2 {
        return expr.clone();
    }
    let mut acc: Option<Expr> = None;
    for (negated, term) in terms {
        let was_negative = term_is_negative(&term);
        let bare = if was_negative { unsigned_term(term) } else { term };
        let subtract = negated ^ was_negative;
        acc = Some(match acc {
            None => {
                if subtract {
                    mk_neg(bare)
                } else {
                    bare
                }
            }
            Some(a) => {
                if subtract {
                    mk_sub(a, bare)
                } else {
                    mk_add(a, bare)
                }
            }
        });
    }
    acc.unwrap_or_else(|| expr.clone())
}

/// The antiderivative of an opened odd-wave sum, term by term
/// through the definite lane: each `wave * twin^(2k)` piece is a
/// substitution the definite search knows, even when the whole
/// sum defeats the termwise candidate mirror.
fn odd_wave_f(search: &Expr) -> Option<Expr> {
    let mut terms: Vec<(bool, Expr)> = Vec::new();
    sum_terms(search, false, &mut terms, 0);
    let mut acc: Option<Expr> = None;
    for (negated, term) in &terms {
        let f = definite_antiderivative(term).or_else(|| antiderivative_candidate(term))?;
        let piece = if *negated { mk_neg(f) } else { f };
        acc = Some(match acc {
            None => piece,
            Some(a) => mk_add(a, piece),
        });
    }
    acc
}

/// An odd power of sine or cosine opened through the twin identity:
/// the separated sum and the factored rewrite, with the wave and
/// its twin for the why line.
fn odd_wave_plan(integrand: &Expr) -> Option<(Expr, Expr, Expr, Expr)> {
    let (coeff, rest) = split_coeff(integrand);
    if rest.len() != 1 {
        return None;
    }
    let Expr::Pow(base, n) = &rest[0] else {
        return None;
    };
    if !(3..=7).contains(n) || n % 2 == 0 {
        return None;
    }
    let (wave, twin) = match base.as_ref() {
        Expr::Sin(a) if **a == Expr::X => {
            (Expr::Sin(Box::new(Expr::X)), Expr::Cos(Box::new(Expr::X)))
        }
        Expr::Cos(a) if **a == Expr::X => {
            (Expr::Cos(Box::new(Expr::X)), Expr::Sin(Box::new(Expr::X)))
        }
        _ => return None,
    };
    let half = (n - 1) / 2;
    let body = mk_mul(
        wave.clone(),
        mk_pow(
            mk_sub(num(Rational::ONE), mk_pow(twin.clone(), 2)),
            half,
        ),
    );
    let rewritten = with_number(coeff, body);
    let mut search: Option<Expr> = None;
    let mut binom = Rational::ONE;
    for k in 0..=half {
        let scaled = coeff.times(binom).unwrap_or(coeff);
        let signed = if k % 2 == 0 {
            scaled
        } else {
            scaled.negated().unwrap_or(scaled)
        };
        let term = if k == 0 {
            wave.clone()
        } else {
            mk_mul(wave.clone(), mk_pow(twin.clone(), 2 * k))
        };
        let piece = with_number(signed, term);
        search = Some(match search {
            None => piece,
            Some(acc) => mk_add(acc, piece),
        });
        binom = Rational::new((half - k) as i128, (k + 1) as i128)
            .and_then(|ratio| binom.times(ratio))
            .unwrap_or(binom);
    }
    Some((search?, rewritten, wave, twin))
}

/// One side of the limits difference: the antiderivative put in the
/// bound. A side that folds to numbers there is summed (`6`, not
/// `8 - 4 + 2`), and terms that fold to zero are not written at all.
fn side_text(f: &Expr, bound: &Expr) -> Option<String> {
    let mut terms: Vec<(bool, Expr)> = Vec::new();
    sum_terms(f, false, &mut terms, 0);
    if terms.len() > 1 {
        let mut sum = Rational::ZERO;
        let mut all_numbers = true;
        for (negated, term) in &terms {
            match subst_x(term, bound).constant() {
                Some(r) => {
                    let piece = if *negated { r.negated()? } else { r };
                    sum = sum.plus(piece)?;
                }
                None => {
                    all_numbers = false;
                    break;
                }
            }
        }
        if all_numbers {
            return Some(rat_text(sum));
        }
    }
    let value = subst_x(f, bound);
    if let Some(r) = value.constant() {
        return Some(rat_text(r));
    }
    let mut parts: Vec<(bool, Expr)> = Vec::new();
    sum_terms(&value, false, &mut parts, 0);
    let kept: Vec<&(bool, Expr)> = parts
        .iter()
        .filter(|(_, term)| term.constant() != Some(Rational::ZERO))
        .collect();
    if kept.len() != parts.len() {
        if kept.is_empty() {
            return Some("0".to_string());
        }
        let mut rebuilt: Option<Expr> = None;
        for (negated, term) in kept {
            let piece = if *negated { mk_neg(term.clone()) } else { term.clone() };
            rebuilt = Some(match rebuilt {
                None => piece,
                Some(acc) => mk_add(acc, piece),
            });
        }
        if let Some(expr) = rebuilt {
            return render_expr(&expr).map(|text| strip_lone_neg_zero(&text));
        }
    }
    render_expr(&value).map(|text| strip_lone_neg_zero(&text))
}

/// `top - bottom` as one written difference, parenthesised where a
/// reader would parenthesise it.
fn join_minus(top: &str, bottom: &str) -> String {
    if bottom.starts_with('-') || bottom.contains(" - ") || bottom.contains(" + ") {
        format!("{top} - ({bottom})")
    } else {
        format!("{top} - {bottom}")
    }
}

/// `F(hi) - F(lo)` as one written difference, parenthesised where a
/// reader would parenthesise it.
fn diff_text(f: &Expr, lo: &Expr, hi: &Expr) -> Option<String> {
    let hi_text = side_text(f, hi)?;
    let lo_text = side_text(f, lo)?;
    Some(join_minus(&hi_text, &lo_text))
}

/// The exact value of the definite integral from `f`, with any constant
/// factor in front of the question folded in.
fn definite_value(
    f: &Expr,
    lo: &Expr,
    hi: &Expr,
    prefix: &Option<String>,
    dummy: char,
) -> Option<String> {
    let diff = mk_sub(subst_x(f, hi), subst_x(f, lo));
    let scaled = match prefix {
        None => diff,
        Some(text) => mk_mul(bound_expr(text, dummy)?, diff),
    };
    const_value(&scaled).map(|c| const_text(&c))
}

/// The scaled factor in front of a bracket line, when the question
/// carries one: `(1/2)` from `1/(2-0)`.
fn scaled_prefix(src: &ParsedInt) -> Option<String> {
    let text = src.prefix.as_ref()?;
    if let Ok(expr) = parse(text) {
        if let Some(r) = expr.constant() {
            if r == Rational::ONE {
                return None;
            }
            return Some(format!("({})", rat_text(r)));
        }
        if let Some(c) = const_value(&expr) {
            let t = c.text();
            if t != "1" {
                return Some(format!("({t})"));
            }
            return None;
        }
    }
    Some(format!("({})", text.trim()))
}

/// `f` with the bars taken out of its logarithms, for a bracket line
/// over an interval where the inside is positive.
fn naked_log(expr: &Expr, depth: usize) -> Expr {
    if depth > 90 {
        return expr.clone();
    }
    let r = |e: &Expr| Box::new(naked_log(e, depth + 1));
    match expr {
        Expr::Log { base, arg } if matches!(base.as_ref(), Expr::E) => {
            let inner = match &**arg {
                Expr::Abs(a) => (**a).clone(),
                other => other.clone(),
            };
            Expr::Log { base: Box::new(Expr::E), arg: Box::new(naked_log(&inner, depth + 1)) }
        }
        Expr::Neg(a) => Expr::Neg(r(a)),
        Expr::Add(a, b) => Expr::Add(r(a), r(b)),
        Expr::Sub(a, b) => Expr::Sub(r(a), r(b)),
        Expr::Mul(a, b) => Expr::Mul(r(a), r(b)),
        Expr::Div(a, b) => Expr::Div(r(a), r(b)),
        Expr::Pow(a, k) => Expr::Pow(r(a), *k),
        Expr::Exp(a, b) => Expr::Exp(r(a), r(b)),
        Expr::Sqrt(a) => Expr::Sqrt(r(a)),
        Expr::Abs(a) => Expr::Abs(r(a)),
        Expr::Log { base, arg } => Expr::Log { base: r(base), arg: r(arg) },
        Expr::Sin(a) => Expr::Sin(r(a)),
        Expr::Cos(a) => Expr::Cos(r(a)),
        Expr::Tan(a) => Expr::Tan(r(a)),
        Expr::Sec(a) => Expr::Sec(r(a)),
        Expr::Csc(a) => Expr::Csc(r(a)),
        Expr::Cot(a) => Expr::Cot(r(a)),
        Expr::Asin(a) => Expr::Asin(r(a)),
        Expr::Acos(a) => Expr::Acos(r(a)),
        Expr::Atan(a) => Expr::Atan(r(a)),
        Expr::Angle(a, unit) => Expr::Angle(r(a), *unit),
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => expr.clone(),
    }
}

/// The definite steps for one antiderivative: the bracket line, the
/// limits put in, and the value — with the plainer endings after, for
/// the forms the checker proves only some of.
fn definite_variants(
    f: &Expr,
    src: &ParsedInt,
    lo: &Expr,
    hi: &Expr,
) -> Vec<Vec<Step>> {
    let Some((lo_text, hi_text)) = &src.bounds else {
        return Vec::new();
    };
    let Some(value) = definite_value(f, lo, hi, &src.prefix, src.dummy) else {
        return Vec::new();
    };
    let prefix = scaled_prefix(src).unwrap_or_default();
    let mut out: Vec<Vec<Step>> = Vec::new();
    let mut inners: Vec<Expr> = vec![f.clone()];
    let stripped = naked_log(f, 0);
    if render_expr(&stripped) != render_expr(f) {
        // The checker only takes `ln(x)` where `x` stays above zero.
        inners.insert(0, stripped);
    }
    for inner_expr in &inners {
        let Some(inner) = render_expr(inner_expr).map(|t| in_dummy(&t, src.dummy)) else {
            continue;
        };
        let bracket = cont(
            format!("{prefix}[{inner}]_{}^{}", bound_text(lo_text), bound_text(hi_text)),
            "Find the antiderivative.",
        );
        let Some(diff) = diff_text(inner_expr, lo, hi) else {
            continue;
        };
        let diff_line = if prefix.is_empty() {
            cont(in_dummy(&diff, src.dummy), "Put in the limits.")
        } else {
            cont(
                format!("{prefix}({})", in_dummy(&diff, src.dummy)),
                "Put in the limits.",
            )
        };
        let final_step = cont(value.clone(), "Subtract.");
        if diff != value && !(prefix.is_empty() && diff == value) {
            out.push(vec![bracket.clone(), diff_line, final_step.clone()]);
        }
        out.push(vec![bracket, final_step]);
    }
    out.push(vec![cont(value, "Put in the limits and subtract.")]);
    out
}

/// Quarter and half discs, named as geometry: `sqrt(r^2-x^2)` over
/// the range its disc fills.
fn disc_why(integrand: &Expr, lo: &Expr, hi: &Expr) -> Option<String> {
    let (coeff, rest) = split_coeff(integrand);
    if coeff != Rational::ONE || rest.len() != 1 {
        return None;
    }
    let radicand = match &rest[0] {
        Expr::Sqrt(inner) => (**inner).clone(),
        Expr::Exp(inner, power) if power.constant() == Rational::new(1, 2) => (**inner).clone(),
        _ => return None,
    };
    let poly = poly_of_expr(&radicand)?;
    if poly.degree() != Some(2) || poly.coeff(2) != Rational::from_int(-1) || !poly.coeff(1).is_zero() {
        return None;
    }
    let radius = rat_sqrt(poly.coeff(0))?;
    if radius.numer() <= 0 {
        return None;
    }
    let (lo_c, hi_c) = (lo.constant()?, hi.constant()?);
    let neg_r = radius.negated()?;
    let name = format!("radius {}", rat_text(radius));
    if lo_c == neg_r && hi_c == radius {
        Some(format!("Half a disc of {name}."))
    } else if (lo_c == Rational::ZERO && hi_c == radius) || (lo_c == neg_r && hi_c == Rational::ZERO) {
        Some(format!("A quarter of a disc of {name}."))
    } else {
        None
    }
}

/// A limit as it is written by the bracket: braces only where it has
/// more than one mark, as in `_{-1}^{pi/4}`.
fn bound_text(text: &str) -> String {
    let text = text.trim();
    let text = text.strip_prefix('(').and_then(|t| t.strip_suffix(')')).filter(|t| !t.contains('(')).unwrap_or(text);
    if text.chars().all(|c| c.is_ascii_digit()) || text.chars().count() == 1 { text.to_string() } else { format!("{{{text}}}") }
}

/// Whether a polynomial already stands as a sum of unlike powers, in
/// whatever order its writer chose.
fn laid_out(expr: &Expr) -> bool {
    let mut terms = Vec::new();
    sum_terms(expr, false, &mut terms, 0);
    let mut powers: Vec<usize> = Vec::new();
    terms.iter().all(|(_, term)| {
        let Some(poly) = poly_of_expr(term) else { return false };
        let Some(top) = poly.degree() else { return false };
        let alone = (0..top).all(|p| poly.coeff(p).is_zero()) && !powers.contains(&top);
        powers.push(top);
        alone
    })
}

/// A polynomial as a plain sum, highest power first.
fn plain(f: Expr) -> Expr {
    if laid_out(&f) {
        return f;
    }
    poly_of_expr(&f).map_or(f, |poly| poly_to_expr(&poly))
}

/// A product or a quotient of sums as a plain sum: `x^2 + 2x + 1` for
/// `(x + 1)^2`, `x + 1/x` for `(x^2 + 1)/x`.
fn opened(expr: &Expr) -> Option<(Expr, String)> {
    if laid_out(expr) {
        return None;
    }
    if let Some(poly) = poly_of_expr(expr) {
        let terms = (0..=poly.degree()?).filter(|p| !poly.coeff(*p).is_zero()).count();
        return (poly.degree()? <= 4 && terms > 1).then(|| (poly_to_expr(&poly), "Multiply out.".to_string()));
    }
    let Expr::Div(top, bottom) = expr else { return None };
    let (top, below) = (poly_of_expr(top)?, poly_of_expr(bottom)?);
    let k = below.degree()?;
    if (0..k).any(|p| !below.coeff(p).is_zero()) {
        return None;
    }
    let mut out = num(Rational::ZERO);
    for power in (0..=top.degree()?).rev() {
        let coeff = top.coeff(power).over(below.coeff(k))?;
        if !coeff.is_zero() {
            let term = match power.checked_sub(k) {
                Some(up) => with_number(coeff, mk_pow(Expr::X, up as i32)),
                None => mk_div(num(coeff), mk_pow(Expr::X, (k - power) as i32)),
            };
            out = mk_add(out, term);
        }
    }
    matches!(out, Expr::Add(..) | Expr::Sub(..)).then(|| (out, format!("Divide each term by {}.", render_expr(bottom).unwrap_or_default())))
}

/// The finished indefinite step for one candidate: `F + C`.
fn finished_step(integrand: &Expr, cand: &Cand, dummy: char) -> Option<Step> {
    let f_text = render_expr(&normalize_sum(&cand.f))?;
    Some(cont(
        in_dummy(&format!("{f_text} + C"), dummy),
        final_why(integrand, cand, dummy),
    ))
}

/// The signed pieces of one term-by-term line: `int t1 dx - 2 int t2 dx`.
fn split_pieces(terms: &[(bool, Expr)], dummy: char, take_coeff: bool) -> Option<String> {
    let mut line = String::new();
    for (index, (negated, term)) in terms.iter().enumerate() {
        let piece = if take_coeff {
            let (coeff, rest) = split_coeff(term);
            if coeff == Rational::ONE {
                format!("int {} d{}", in_dummy(&render_expr(term)?, dummy), dummy)
            } else {
                let head = if coeff.denom() == 1 && coeff.numer() > 0 {
                    rat_text(coeff)
                } else {
                    format!("({})", rat_text(coeff))
                };
                format!(
                    "{head} int {} d{}",
                    in_dummy(&render_expr(&rebuild_mul(&rest))?, dummy),
                    dummy
                )
            }
        } else {
            format!("int {} d{}", in_dummy(&render_expr(term)?, dummy), dummy)
        };
        if index == 0 {
            if *negated {
                line.push_str(&format!("- {piece}"));
            } else {
                line.push_str(&piece);
            }
        } else if *negated {
            line.push_str(&format!(" - {piece}"));
        } else {
            line.push_str(&format!(" + {piece}"));
        }
    }
    Some(line)
}

/// The indefinite plans for one integrand, plainest teaching first:
/// term by term, a constant taken out, roots and reciprocals as powers,
/// then the one-line answers by substitution, termwise, or parts.
fn indefinite_variants(src: &ParsedInt, integrand: &Expr) -> Vec<Vec<Step>> {
    let mut out: Vec<Vec<Step>> = Vec::new();
    let dummy = src.dummy;
    let by_substitution = chain_candidate(integrand).is_some() && poly_of_expr(integrand).and_then(|p| p.degree()).is_some_and(|n| n > 2);
    if let Some((sum, why)) = opened(integrand).filter(|_| !by_substitution) {
        if let Some(text) = render_expr(&sum).filter(|text| render_expr(integrand).as_ref() != Some(text)) {
            let text = in_dummy(&text, dummy);
            if let (Some(cand), true) = (antiderivative_candidate(&sum), parse_var(&text, dummy).is_ok()) {
                if let Some(finished) = finished_step(&sum, &Cand { f: cand, kind: CandKind::Termwise }, dummy) {
                    out.push(vec![cont(format!("int ({text}) d{dummy}"), why.clone()), finished.clone()]);
                    // The opened line itself may be one the checker
                    // cannot prove (a term that was never defined);
                    // the finished line alone still can.
                    out.push(vec![Step { why: why.clone(), ..finished }]);
                }
            }
        }
    }
    let mut terms: Vec<(bool, Expr)> = Vec::new();
    sum_terms(integrand, false, &mut terms, 0);
    // Term by term, with each term's own antiderivative.
    if (2..=8).contains(&terms.len()) {
        let mut term_cands: Vec<Option<Cand>> = Vec::new();
        for (_, term) in &terms {
            term_cands.push(best_candidate(term));
        }
        if term_cands.iter().all(Option::is_some) {
            let mut f: Option<Expr> = None;
            for ((negated, _), cand) in terms.iter().zip(&term_cands) {
                let part = cand.as_ref().map(|c| c.f.clone());
                f = match (f, part) {
                    (None, Some(p)) => Some(if *negated { mk_neg(p) } else { p }),
                    (Some(acc), Some(p)) => {
                        Some(if *negated { mk_sub(acc, p) } else { mk_add(acc, p) })
                    }
                    _ => None,
                };
            }
            if let Some(f) = f {
                let cand = Cand { f, kind: CandKind::Termwise };
                let why = if terms.iter().all(|(_, t)| power_like(t, 0)) {
                    "Power rule on each term."
                } else {
                    "Integrate term by term."
                };
                if let Some(finished) = finished_step(integrand, &cand, dummy) {
                    let finished = Step { why: why.to_string(), ..finished };
                    if let Some(pieces) = split_pieces(&terms, dummy, false) {
                        out.push(vec![cont(pieces, "Integrate term by term."), finished.clone()]);
                    }
                    if let Some(pieces) = split_pieces(&terms, dummy, true) {
                        out.push(vec![cont(pieces, "Take each constant out."), finished]);
                    }
                }
            }
        }
    }
    // One term with a constant factor: take the constant out.
    if terms.len() == 1 {
        let term = &terms[0].1;
        let (coeff, rest) = split_coeff(term);
        if coeff != Rational::ONE && !rest.is_empty() {
            // `2x cos(x^2)` is already `cos(u) du`, so nothing comes out.
            let fits = chain_candidate(integrand)
                .and_then(|cand| u_integrand(&cand))
                .is_some_and(|(left, _)| left == Rational::ONE);
            if let Some(rest_cand) = best_candidate(&rebuild_mul(&rest)).filter(|_| !fits) {
                let f = with_number(coeff, rest_cand.f.clone());
                let cand = Cand { f, kind: rest_cand.kind };
                if let Some(finished) = finished_step(integrand, &cand, dummy) {
                    let head = if coeff.denom() == 1 && coeff.numer() > 0 {
                        rat_text(coeff)
                    } else {
                        format!("({})", rat_text(coeff))
                    };
                    // A constant taken out should leave a plain
                    // integrand, not negative powers.
                    if let Some(rest_text) = render_expr(&rebuild_mul(&rest)).filter(|text| !text.contains("^(")) {
                        out.push(vec![
                            cont(
                                format!("{head} int {} d{}", in_dummy(&rest_text, dummy), dummy),
                                "Take the constant out.",
                            ),
                            finished,
                        ]);
                    }
                }
            }
        }
    }
    // Roots and reciprocals as powers.
    // `1/x` is known as it stands; no power rule reaches it.
    let one_over_x = matches!(integrand, Expr::Div(a, b) if matches!(&**a, Expr::Number(_)) && matches!(&**b, Expr::X));
    if has_rewritable(integrand, 0) && !one_over_x {
        let rewritten = rewrite_powers(integrand, 0);
        if render_expr(&rewritten) != render_expr(integrand) {
            if let Some(cand) = best_candidate(&rewritten) {
                if let Some(mut finished) = finished_step(&rewritten, &cand, dummy) {
                    if src.integrand_text.contains("sqrt") {
                        finished.line = finished.line.replace(&format!("2{dummy}^(1/2)"), &format!("2 sqrt({dummy})"));
                    }
                    // When a substitution reached the answer, or the
                    // answer is a logarithm, the powers line says
                    // nothing the question did not.
                    let log_answer = has_log(&cand.f, 0) && !has_named_fn(&cand.f, 0);
                    let substitution_answer = log_answer
                        || matches!(&cand.kind, CandKind::Chain { g, .. }
                            if has_named_fn(&cand.f, 0) || (*g != Expr::X && g.constant().is_none()));
                    if substitution_answer {
                        out.push(vec![finished]);
                    } else if let Some(text) = render_expr(&rewritten) {
                        out.push(vec![
                            cont(
                                format!("int {} d{}", in_dummy(&text, dummy), dummy),
                                "Write roots and reciprocals as powers.",
                            ),
                            finished,
                        ]);
                    }
                }
            }
        }
    }
    // A squared sine, cosine or tangent first rewritten by its
    // identity, where the checker proves that line.
    {
        let (coeff, rest) = split_coeff(integrand);
        if rest.len() == 1 {
            let two_x = mk_mul(num(Rational::from_int(2)), Expr::X);
            let one = num(Rational::ONE);
            let pattern: Option<(Expr, String)> = match &rest[0] {
                Expr::Pow(base, 2) if matches!(base.as_ref(), Expr::Sin(a) if **a == Expr::X) => Some((
                    mk_div(mk_sub(one.clone(), Expr::Cos(Box::new(two_x))), num(Rational::from_int(2))),
                    "Use sin(x)^2 = (1-cos(2x))/2.".to_string(),
                )),
                Expr::Pow(base, 2) if matches!(base.as_ref(), Expr::Cos(a) if **a == Expr::X) => Some((
                    mk_div(mk_add(one.clone(), Expr::Cos(Box::new(two_x))), num(Rational::from_int(2))),
                    "Use cos(x)^2 = (1+cos(2x))/2.".to_string(),
                )),
                Expr::Pow(base, 2) if matches!(base.as_ref(), Expr::Tan(a) if **a == Expr::X) => Some((
                    mk_sub(Expr::Pow(Box::new(Expr::Sec(Box::new(Expr::X))), 2), one.clone()),
                    "Use tan(x)^2 = sec(x)^2 - 1.".to_string(),
                )),
                _ => None,
            };
            if let Some((body, why_first)) = pattern {
                let rewritten = with_number(coeff, body.clone());
                // The candidate search wants the terms separated; the
                // line shown keeps the factored identity.
                let (bcoeff, brest) = split_coeff(&body);
                let (scale, inner) = if brest.len() == 1 {
                    (coeff.times(bcoeff).unwrap_or(coeff), brest[0].clone())
                } else {
                    (coeff, body.clone())
                };
                let mut terms: Vec<(bool, Expr)> = Vec::new();
                sum_terms(&inner, false, &mut terms, 0);
                let mut distributed: Option<Expr> = None;
                for (negated, term) in &terms {
                    let piece = with_number(scale, term.clone());
                    let piece = if *negated { mk_neg(piece) } else { piece };
                    distributed = Some(match distributed {
                        None => piece,
                        Some(acc) => mk_add(acc, piece),
                    });
                }
                let search = distributed.unwrap_or_else(|| rewritten.clone());
                if let (Some(cand), Some(text)) = (best_candidate(&search), render_expr(&rewritten)) {
                    if let Some(mut finished) = finished_step(&search, &cand, dummy) {
                        finished.why = "Integrate term by term.".to_string();
                        out.push(vec![
                            cont(format!("int {} d{}", in_dummy(&text, dummy), dummy), why_first),
                            finished,
                        ]);
                    }
                }
            }
        }
    }
    // An odd power of sine or cosine: one factor stays, the rest go
    // through sin^2 + cos^2 = 1.
    {
        let (coeff, rest) = split_coeff(integrand);
        if rest.len() == 1 {
            if let Expr::Pow(base, n) = &rest[0] {
                if (3..=7).contains(n) && n % 2 == 1 {
                    let pair: Option<(Expr, Expr)> = match base.as_ref() {
                        Expr::Sin(a) if **a == Expr::X => {
                            Some((Expr::Sin(Box::new(Expr::X)), Expr::Cos(Box::new(Expr::X))))
                        }
                        Expr::Cos(a) if **a == Expr::X => {
                            Some((Expr::Cos(Box::new(Expr::X)), Expr::Sin(Box::new(Expr::X))))
                        }
                        _ => None,
                    };
                    if let Some((wave, twin)) = pair {
                        let half = (n - 1) / 2;
                        let one = num(Rational::ONE);
                        let body = mk_mul(
                            wave.clone(),
                            mk_pow(mk_sub(one, mk_pow(twin.clone(), 2)), half),
                        );
                        let rewritten = with_number(coeff, body);
                        // The candidate search wants the terms separated;
                        // the line shown keeps the factored identity.
                        let mut search: Option<Expr> = None;
                        let mut binom = Rational::ONE;
                        for k in 0..=half {
                            let scaled = coeff.times(binom).unwrap_or(coeff);
                            let signed = if k % 2 == 0 {
                                scaled
                            } else {
                                scaled.negated().unwrap_or(scaled)
                            };
                            let term = if k == 0 {
                                wave.clone()
                            } else {
                                mk_mul(wave.clone(), mk_pow(twin.clone(), 2 * k))
                            };
                            let piece = with_number(signed, term);
                            search = Some(match search {
                                None => piece,
                                Some(acc) => mk_add(acc, piece),
                            });
                            binom = Rational::new((half - k) as i128, (k + 1) as i128)
                                .and_then(|ratio| binom.times(ratio))
                                .unwrap_or(binom);
                        }
                        if let (Some(search), Some(text), Some(wave_text), Some(twin_text)) = (
                            search,
                            render_expr(&rewritten),
                            render_expr(&wave),
                            render_expr(&twin),
                        ) {
                            let cand = best_candidate(&search).or_else(|| {
                                odd_wave_f(&search).map(|f| Cand {
                                    f,
                                    kind: CandKind::Termwise,
                                })
                            });
                            if let Some(cand) = cand {
                                if let Some(mut finished) = finished_step(&search, &cand, dummy) {
                                    finished.why = substitution_why(&twin, &twin_text, dummy);
                                    out.push(vec![
                                        cont(
                                            format!("int {} d{}", in_dummy(&text, dummy), dummy),
                                            format!(
                                                "Use {}^2 = 1-{}^2.",
                                                in_dummy(&wave_text, dummy),
                                                in_dummy(&twin_text, dummy)
                                            ),
                                        ),
                                        finished.clone(),
                                    ]);
                                    out.push(vec![finished]);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // `1/(1 + e^x)` is `1 - e^x/(1 + e^x)`.
    if let Expr::Div(top, bottom) = integrand {
        let slopes = match bottom.as_ref() {
            Expr::Add(a, b) => {
                let shaped = |one: &Expr, other: &Expr| {
                    one.constant() == Some(Rational::ONE)
                        && matches!(other, Expr::Exp(base, g) if matches!(base.as_ref(), Expr::E) && **g == Expr::X)
                };
                shaped(a, b) || shaped(b, a)
            }
            _ => false,
        };
        if top.constant() == Some(Rational::ONE) && slopes {
            let exp = Expr::Exp(Box::new(Expr::E), Box::new(Expr::X));
            let rewritten = mk_sub(num(Rational::ONE), mk_div(exp, (**bottom).clone()));
            let log = Expr::Log {
                base: Box::new(Expr::E),
                arg: Box::new((**bottom).clone()),
            };
            let cand = Cand {
                f: mk_sub(Expr::X, log),
                kind: CandKind::Termwise,
            };
            if let (Some(text), Some(finished)) =
                (render_expr(&rewritten), finished_step(integrand, &cand, dummy))
            {
                out.push(vec![
                    cont(
                        format!("int ({}) d{}", in_dummy(&text, dummy), dummy),
                        "Add and take away the same term on top.".to_string(),
                    ),
                    finished.clone(),
                ]);
                out.push(vec![finished]);
            }
        }
    }
    // A linear denominator the top does not divide by termwise:
    // divide first, then the remainder over the denominator.
    {
        if let Expr::Div(top, bottom) = integrand {
            if let (Some(num_poly), Some(den_poly)) = (poly_of_expr(top), poly_of_expr(bottom)) {
                if den_poly.degree() == Some(1) && opened(integrand).is_none() {
                    if let Ok((quotient, remainder)) = num_poly.div_rem(&den_poly) {
                        if !quotient.is_zero() && matches!(remainder.degree(), None | Some(0)) {
                            let rem = remainder.coeff(0);
                            let body = if rem.is_zero() {
                                poly_to_expr(&quotient)
                            } else if rem.numer() < 0 {
                                mk_sub(
                                    poly_to_expr(&quotient),
                                    mk_div(num(rem.abs_value().unwrap_or(rem)), (**bottom).clone()),
                                )
                            } else {
                                mk_add(poly_to_expr(&quotient), mk_div(num(rem), (**bottom).clone()))
                            };
                            if render_expr(&body) != render_expr(integrand) {
                                let cand = best_candidate(&body).or_else(|| {
                                    antiderivative_candidate(&body)
                                        .map(|f| Cand { f, kind: CandKind::Termwise })
                                });
                                if let Some(cand) = cand {
                                    if let Some(finished) = finished_step(&body, &cand, dummy) {
                                        let why = "Divide the top by the bottom.";
                                        if let Some(text) = render_expr(&body) {
                                            out.push(vec![
                                                cont(format!("int {} d{}", in_dummy(&text, dummy), dummy), why),
                                                finished.clone(),
                                            ]);
                                        }
                                        out.push(vec![Step { why: why.to_string(), ..finished }]);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // Partial fractions over two distinct rational roots.
    {
        if let Expr::Div(top, bottom) = integrand {
            if let (Some(num_poly), Some(den_poly)) = (poly_of_expr(top), poly_of_expr(bottom)) {
                if matches!(num_poly.degree(), None | Some(0) | Some(1)) && !num_poly.is_zero() {
                    if let Some((r, s)) = quadratic_roots(&den_poly) {
                        let a = den_poly.coeff(2);
                        let make = |at: Rational, other: Rational| -> Option<Rational> {
                            poly_eval_at(&num_poly, at)?.over(a.times(at.minus(other)?)?)
                        };
                        if let (Some(alpha), Some(beta)) = (make(r, s), make(s, r)) {
                            let term = |coef: Rational, root: Rational| -> Expr {
                                mk_div(num(coef), mk_sub(Expr::X, num(root)))
                            };
                            let body = match (alpha.is_zero(), beta.is_zero()) {
                                (true, true) => num(Rational::ZERO),
                                (true, false) => term(beta, s),
                                (false, true) => term(alpha, r),
                                (false, false) => mk_add(term(alpha, r), term(beta, s)),
                            };
                            if render_expr(&body) != render_expr(integrand) {
                                let piece = |coef: Rational, root: Rational| -> Option<Expr> {
                                    (!coef.is_zero()).then_some(with_number(
                                        coef,
                                        Expr::Log {
                                            base: Box::new(Expr::E),
                                            arg: Box::new(Expr::Abs(Box::new(mk_sub(
                                                Expr::X,
                                                num(root),
                                            )))),
                                        },
                                    ))
                                };
                                let manual = match (piece(alpha, r), piece(beta, s)) {
                                    (Some(x), Some(y)) => Some(Cand {
                                        f: mk_add(x, y),
                                        kind: CandKind::Termwise,
                                    }),
                                    (Some(x), None) | (None, Some(x)) => {
                                        Some(Cand { f: x, kind: CandKind::Termwise })
                                    }
                                    (None, None) => None,
                                };
                                let cand = best_candidate(&body)
                                    .or_else(|| {
                                        antiderivative_candidate(&body)
                                            .map(|f| Cand { f, kind: CandKind::Termwise })
                                    })
                                    .or(manual);
                                if let Some(cand) = cand {
                                    if let Some(mut finished) = finished_step(&body, &cand, dummy) {
                                        finished.why = "Integrate term by term.".to_string();
                                        if let Some(text) = render_expr(&body) {
                                            out.push(vec![
                                                cont(
                                                    format!("int {} d{}", in_dummy(&text, dummy), dummy),
                                                    format!(
                                                        "Partial fractions with A = {} and B = {}.",
                                                        rat_text(alpha),
                                                        rat_text(beta)
                                                    ),
                                                ),
                                                finished,
                                            ]);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // The one-line answers.
    if let Some(cand) = parts_candidate(integrand) {
        if let Some(finished) = finished_step(integrand, &cand, dummy) {
            out.push(vec![finished]);
        }
    }
    if let Some(cand) = best_candidate(integrand) {
        if let Some(finished) = finished_step(integrand, &cand, dummy) {
            out.push(vec![finished]);
        }
    }
    if let Some(f) = antiderivative_candidate(integrand) {
        let cand = Cand { f, kind: CandKind::Termwise };
        if let Some(finished) = finished_step(integrand, &cand, dummy) {
            out.push(vec![finished]);
        }
    }
    // The definite lane's search, for shapes no pattern above reaches.
    if let Some(f) = definite_antiderivative(integrand) {
        let parts = looks_like_parts(integrand);
        let mut forms = vec![f.clone()];
        if let Some(stripped) = strip_log_abs(&f) {
            forms.push(stripped);
        }
        for form in forms {
            let kind = if parts { CandKind::Parts } else { CandKind::Termwise };
            let cand = Cand { f: form, kind };
            if let Some(finished) = finished_step(integrand, &cand, dummy) {
                if !out.iter().filter_map(|variant| variant.last()).any(|step| step.line == finished.line) {
                    out.push(vec![finished]);
                }
            }
        }
    }
    out
}

/// The integrand in `u` for a chain candidate: the constant and the
/// outer factor with `g` swapped for the new letter's place.
fn u_integrand(cand: &Cand) -> Option<(Rational, Expr)> {
    let CandKind::Chain { coeff, factor, g, .. } = &cand.kind else {
        return None;
    };
    let factor_u = replace_expr(factor, g, &Expr::X, 0);
    Some((*coeff, factor_u))
}

/// The `u`-integrand as written inside `int ... du`.
fn u_integrand_text(coeff: Rational, factor_u: &Expr, var: char) -> Option<String> {
    let body = in_dummy(&render_expr(factor_u)?, var);
    if coeff == Rational::ONE {
        Some(body)
    } else {
        let head = if coeff.denom() == 1 && coeff.numer() > 0 {
            rat_text(coeff)
        } else {
            format!("({})", rat_text(coeff))
        };
        Some(format!("{head} {body}"))
    }
}

/// Whether `text` ends in an added constant, and what is left of it.
fn strip_family_c(text: &str) -> Option<String> {
    let trimmed = text.trim_end();
    let last = trimmed.chars().last()?;
    if last != 'C' && last != 'c' {
        return None;
    }
    let rest = trimmed[..trimmed.len() - 1].trim_end();
    let primitive = rest.strip_suffix('+')?.trim_end();
    (!primitive.is_empty()).then(|| primitive.to_string())
}

/// Whether the checker itself calls `f` an antiderivative of the
/// integrand, through its own claim form.
fn is_antiderivative(integrand: &Expr, f: &Expr) -> bool {
    let (Some(body), Some(claimed)) = (render_expr(integrand), render_expr(f)) else {
        return false;
    };
    matches!(
        integral_claim(&format!("int {body} dx = {claimed}")),
        Ok(crate::math::IntegralCheck::Antiderivative { .. })
    )
}

/// The substitution definitions on the page whose body, read in the
/// question's letter, is the chain candidate's `g`.
fn matching_def<'a>(defs: &'a [Def], cand: &Cand, dummy: char) -> Option<&'a Def> {
    let CandKind::Chain { g, .. } = &cand.kind else {
        return None;
    };
    defs.iter().find(|def| {
        bound_expr(&def.body, dummy).is_some_and(|body| body == *g)
    })
}

/// Plans for the working standing at an integral in a new letter, with
/// its definition on the page.
fn other_letter_variants(
    walk: &Walk,
    cur: &ParsedInt,
) -> Vec<Vec<Step>> {
    let Some(def) = walk.defs.iter().find(|d| d.var == cur.dummy) else {
        return Vec::new();
    };
    let Ok(integrand_u) = parse_var(&cur.integrand_text, cur.dummy) else {
        return Vec::new();
    };
    let Some(g) = bound_expr(&def.body, walk.question.dummy) else {
        return Vec::new();
    };
    let Some(cand_u) = best_candidate(&integrand_u) else {
        return Vec::new();
    };
    let back = subst_x(&cand_u.f, &g);
    let back_cand = Cand { f: back.clone(), kind: cand_u.kind.clone() };
    let mut out: Vec<Vec<Step>> = Vec::new();
    if cur.bounds.is_none() {
        if let Some(step_u) = finished_step(&integrand_u, &cand_u, cur.dummy) {
            if let Some(step_back) = finished_step(&integrand_u, &back_cand, walk.question.dummy) {
                out.push(vec![
                    step_u,
                    Step { why: "Substitute back.".to_string(), ..step_back },
                ]);
            }
        }
        if let Some(step_back) = finished_step(&integrand_u, &back_cand, walk.question.dummy) {
            // A full claim still settles it after a substituted
            // line the checker cannot read as a continuation.
            if let Some(content) = step_back.line.strip_prefix("= ") {
                out.push(vec![Step {
                    line: format!("{} = {}", walk.question_line.trim(), content),
                    why: "Substitute back.".to_string(),
                }]);
            }
            out.push(vec![Step { why: "Substitute back.".to_string(), ..step_back }]);
        }
    } else {
        let (Some(lo_u), Some(hi_u)) = (
            cur.bounds.as_ref().map(|b| bound_expr(&b.0, cur.dummy)),
            cur.bounds.as_ref().map(|b| bound_expr(&b.1, cur.dummy)),
        ) else {
            return out;
        };
        let (Some(lo_u), Some(hi_u)) = (lo_u, hi_u) else {
            return out;
        };
        out.extend(definite_variants(&cand_u.f, cur, &lo_u, &hi_u));
        if let Some((lo_t, hi_t)) = &walk.question.bounds {
            if let (Some(lo_e), Some(hi_e)) = (
                bound_expr(lo_t, walk.question.dummy),
                bound_expr(hi_t, walk.question.dummy),
            ) {
                out.extend(definite_variants(
                    &back,
                    &walk.question,
                    &lo_e,
                    &hi_e,
                ));
            }
        }
    }
    out
}

/// Plans when the working stands at a plain written value: the constant
/// still to add, or the limits still to put in.
fn expr_variants(
    walk: &Walk,
    text: &str,
    integrand: &Expr,
) -> Vec<Vec<Step>> {
    let q = &walk.question;
    let mut out: Vec<Vec<Step>> = Vec::new();
    if q.bounds.is_some() {
        // A number already standing there is the finished answer, unless
        // it is the limits difference not yet subtracted.
        if let Ok(expr) = parse_var(text, q.dummy) {
            if let Some(c) = const_value(&expr) {
                let value = const_text(&c);
                if norm(&value) != norm(text) {
                    if let Some(cand) = best_candidate(integrand) {
                        if let Some((lo_t, hi_t)) = &q.bounds {
                            if let (Some(lo_e), Some(hi_e)) = (
                                bound_expr(lo_t, q.dummy),
                                bound_expr(hi_t, q.dummy),
                            ) {
                                if definite_value(&cand.f, &lo_e, &hi_e, &q.prefix, q.dummy)
                                    .is_some_and(|v| norm(&v) == norm(&value))
                                {
                                    out.push(vec![cont(value, "Subtract.")]);
                                }
                            }
                        }
                    }
                }
                return out;
            }
        }
        let primitive = strip_family_c(text).unwrap_or_else(|| text.to_string());
        if let Ok(f0) = parse_var(&primitive, q.dummy) {
            if is_antiderivative(integrand, &f0) {
                if let Some((lo_t, hi_t)) = &q.bounds {
                    if let (Some(lo_e), Some(hi_e)) =
                        (bound_expr(lo_t, q.dummy), bound_expr(hi_t, q.dummy))
                    {
                        out.extend(definite_variants(&f0, q, &lo_e, &hi_e));
                    }
                }
            }
        }
        return out;
    }
    // Indefinite: a finished `+ C` answer leaves nothing to do.
    if strip_family_c(text).is_some() {
        return out;
    }
    // `x e^x - int e^x dx` still has an integral to do.
    let left_over = text.contains("int ") || text.contains('∫');
    if !left_over {
        out.push(vec![cont(format!("{text} + C"), "Add the constant.")]);
    }
    if let Some(cand) = best_candidate(integrand) {
        if let Some(mut finished) = finished_step(integrand, &cand, q.dummy) {
            if left_over {
                // The answer as the question alone would have it.
                if let Some(last) = indefinite_variants(q, integrand).first().and_then(|steps| steps.last()) {
                    finished = last.clone();
                }
                finished.why = "Integrate what is left.".to_string();
                out.push(vec![finished.clone()]);
            }
            if out.iter().all(|steps| finished.line != steps[0].line) || left_over {
                // A full claim still settles it after a choice line
                // the checker cannot read as a continuation.
                if let Some(content) = finished.line.strip_prefix("= ") {
                    out.push(vec![Step {
                        line: format!("{} = {}", walk.question_line.trim(), content),
                        why: finished.why.clone(),
                    }]);
                }
                out.push(vec![finished]);
            }
        }
    }
    out
}

/// Plans when the working stands at an evaluation bracket: put in the
/// limits, then subtract.
fn eval_variants(
    walk: &Walk,
    inner: &str,
    lo_text: &str,
    hi_text: &str,
    integrand: &Expr,
) -> Vec<Vec<Step>> {
    let q = &walk.question;
    if q.bounds.is_none() {
        return Vec::new();
    }
    let (Some(lo_e), Some(hi_e)) = (
        bound_expr(lo_text, q.dummy),
        bound_expr(hi_text, q.dummy),
    ) else {
        return Vec::new();
    };
    let mut out: Vec<Vec<Step>> = Vec::new();
    let mut sources: Vec<Expr> = Vec::new();
    if let Ok(f0) = parse_var(inner, q.dummy) {
        if is_antiderivative(integrand, &f0) {
            sources.push(f0);
        }
    }
    if let Some(cand) = best_candidate(integrand) {
        sources.push(cand.f);
    }
    if let Some(f) = antiderivative_candidate(integrand) {
        sources.push(f);
    }
    for f in &sources {
        let Some(diff) = diff_text(f, &lo_e, &hi_e) else {
            continue;
        };
        let Some(value) = definite_value(f, &lo_e, &hi_e, &q.prefix, q.dummy) else {
            continue;
        };
        let prefix = scaled_prefix(q).unwrap_or_default();
        let diff_line = if prefix.is_empty() {
            cont(in_dummy(&diff, q.dummy), "Put in the limits.")
        } else {
            cont(format!("{prefix}({})", in_dummy(&diff, q.dummy)), "Put in the limits.")
        };
        if diff != value {
            out.push(vec![diff_line, cont(value.clone(), "Subtract.")]);
        }
        out.push(vec![cont(value, "Subtract.")]);
    }
    out
}

/// Steps kept after dropping any that only restate the line before, the
/// harness's own tidying in miniature.
fn tidy_steps(page: &[&str], steps: &[Step]) -> Vec<Step> {
    let mut kept: Vec<Step> = Vec::new();
    let mut prev = page.last().map(|line| norm(line));
    for step in steps {
        let n = norm(&step.line);
        if prev.as_ref() == Some(&n) {
            continue;
        }
        prev = Some(n);
        kept.push(step.clone());
    }
    kept
}

/// Whether every one of `steps` is plainly right on the whole page.
fn proves(page: &[&str], steps: &[Step]) -> bool {
    if steps.is_empty() || steps.len() > 14 {
        return false;
    }
    if steps.iter().any(|s| s.line.len() > 400) {
        return false;
    }
    let mut whole: Vec<&str> = page.to_vec();
    whole.extend(steps.iter().map(|s| s.line.as_str()));
    let states = check(&whole).lines;
    states.len() == whole.len()
        && states[page.len()..].iter().all(plainly_right)
}

/// Exact-constant text with its roots written as the page writes
/// them: the radical glyph and a half power both read `sqrt(n)`.
fn sqrt_text_fix(text: &str) -> String {
    let mut out = String::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '√' {
            let mut digits = String::new();
            while matches!(chars.peek(), Some(d) if d.is_ascii_digit()) {
                digits.push(chars.next().unwrap_or_default());
            }
            out.push_str(&format!("sqrt({digits})"));
        } else {
            out.push(c);
        }
    }
    let bytes: Vec<char> = out.chars().collect();
    let mut fixed = String::new();
    let mut i = 0;
    while i < bytes.len() {
        if i + 6 <= bytes.len() && bytes[i..i + 6] == ['^', '(', '1', '/', '2', ')'] {
            let mut start = fixed.len();
            while start > 0 && fixed.as_bytes()[start - 1].is_ascii_digit() {
                start -= 1;
            }
            let base = fixed[start..].to_string();
            fixed.truncate(start);
            fixed.push_str(&format!("sqrt({base})"));
            i += 6;
        } else {
            fixed.push(bytes[i]);
            i += 1;
        }
    }
    fixed
}

/// The definite plans for a fresh question, substitution first when the
/// page already carries its definitions.
fn definite_from_question(
    walk: &Walk,
    src: &ParsedInt,
    integrand: &Expr,
) -> Vec<Vec<Step>> {
    let mut out: Vec<Vec<Step>> = Vec::new();
    let Some((lo_t, hi_t)) = &src.bounds else {
        return out;
    };
    let improper = improper_variants(walk, src, integrand);
    let (Some(lo_e), Some(hi_e)) = (bound_expr(lo_t, src.dummy), bound_expr(hi_t, src.dummy))
    else {
        return improper;
    };
    let chain = chain_candidate(integrand);
    if let Some(cand) = &chain {
        if let Some(def) = matching_def(&walk.defs, cand, src.dummy) {
            if let Some((coeff, factor_u)) = u_integrand(cand) {
                let u_expr = with_number(coeff, factor_u.clone());
                if let Some(cand_u) = best_candidate(&u_expr) {
                    let mapped = |bound: &Expr, g: &Expr| {
                        const_value(&subst_x(g, bound)).map(|c| const_text(&c))
                    };
                    let CandKind::Chain { g, .. } = &cand.kind else {
                        return out;
                    };
                    if let (Some(mlo), Some(mhi)) = (mapped(&lo_e, g), mapped(&hi_e, g)) {
                        if let (Some(u_text), Some(lo_mu), Some(hi_mu)) = (
                            u_integrand_text(coeff, &factor_u, def.var),
                            bound_expr(&mlo, def.var),
                            bound_expr(&mhi, def.var),
                        ) {
                            let u_src = ParsedInt {
                                prefix: None,
                                bounds: Some((mlo, mhi)),
                                integrand_text: u_text.clone(),
                                dummy: def.var,
                            };
                            let first = cont(
                                format!(
                                    "int_{}^{} {} d{}",
                                    u_src.bounds.as_ref().map_or("".to_string(), |b| b.0.clone()),
                                    u_src.bounds.as_ref().map_or("".to_string(), |b| b.1.clone()),
                                    u_text,
                                    def.var
                                ),
                                format!("Substitute u = {}.", def.body),
                            );
                            for mut variant in definite_variants(&cand_u.f, &u_src, &lo_mu, &hi_mu) {
                                let mut steps = vec![first.clone()];
                                steps.append(&mut variant);
                                out.push(steps);
                            }
                        }
                    }
                }
            }
        }
    }
    let mut fs: Vec<Expr> = Vec::new();
    if let Some(cand) = &chain {
        fs.push(normalize_sum(&cand.f));
    }
    if let Some(f) = antiderivative_candidate(integrand).map(|f| normalize_sum(&plain(f))) {
        if !fs.iter().any(|seen| render_expr(seen) == render_expr(&f)) {
            fs.push(f);
        }
    }
    if let Some(cand) = parts_candidate(integrand) {
        if !fs.iter().any(|seen| render_expr(seen) == render_expr(&normalize_sum(&cand.f))) {
            fs.push(normalize_sum(&cand.f));
        }
    }
    if let Some(f) = definite_antiderivative(integrand).map(|f| normalize_sum(&f)) {
        if !fs.iter().any(|seen| render_expr(seen) == render_expr(&f)) {
            fs.push(f);
        }
    }
    for f in &fs {
        out.extend(definite_variants(f, src, &lo_e, &hi_e));
    }
    // An odd wave power opened through sin^2 + cos^2 = 1: the
    // rewrite line first, then the bracket of the opened sum.
    if let Some((search, rewritten, wave, twin)) = odd_wave_plan(integrand) {
        if let (Some(f), Some(text), Some(wave_text), Some(twin_text)) = (
            odd_wave_f(&search),
            render_expr(&rewritten),
            render_expr(&wave),
            render_expr(&twin),
        ) {
            let text = in_dummy(&text, src.dummy);
            let prefix = scaled_prefix(src).unwrap_or_default();
            let first = cont(
                format!(
                    "{prefix}int_{}^{} ({text}) d{}",
                    bound_text(lo_t),
                    bound_text(hi_t),
                    src.dummy
                ),
                format!(
                    "Use {}^2 = 1-{}^2.",
                    in_dummy(&wave_text, src.dummy),
                    in_dummy(&twin_text, src.dummy)
                ),
            );
            let opened: Vec<Vec<Step>> = definite_variants(&normalize_sum(&f), src, &lo_e, &hi_e)
                .into_iter()
                .map(|steps| std::iter::once(first.clone()).chain(steps).collect())
                .collect();
            out.splice(0..0, opened);
        }
    }
    // A disc the bounds fill: the area is geometry, no bracket needed.
    if scaled_prefix(src).is_none() {
        if let Some(why) = disc_why(integrand, &lo_e, &hi_e) {
            if let Some(value) = definite_expr(integrand, &lo_e, &hi_e)
                .and_then(|e| const_value(&e))
                .map(|c| const_text(&c))
            {
                out.insert(0, vec![cont(value, why)]);
            }
        }
    }
    // Multiplied out or divided through first, when that is the way in.
    if let (None, Some((sum, why))) = (&chain, opened(integrand)) {
        if let (Some(f), Some(text)) = (antiderivative_candidate(&sum).map(plain), render_expr(&sum)) {
            if render_expr(integrand).as_ref() != Some(&text) {
                let text = in_dummy(&text, src.dummy);
                let prefix = scaled_prefix(src).unwrap_or_default();
                let first = cont(format!("{prefix}int_{}^{} ({text}) d{}", bound_text(lo_t), bound_text(hi_t), src.dummy), why);
                let opened: Vec<Vec<Step>> = definite_variants(&f, src, &lo_e, &hi_e)
                    .into_iter()
                    .map(|steps| std::iter::once(first.clone()).chain(steps).collect())
                    .collect();
                out.splice(0..0, opened);
            }
        }
    }
    // No antiderivative line the checker can prove (an inverse
    // sine sits in it, say): the exact value alone still settles
    // it, with the named angles written as the multiples of pi
    // they are. The checker still judges the line before it shows.
    if let Some(value_expr) = definite_expr(integrand, &lo_e, &hi_e) {
        if let Some(mut text) = render_expr(&value_expr) {
            for (from, to) in [
                ("asin(1/2)", "(pi/6)"),
                ("asin(1)", "(pi/2)"),
                ("asin(0)", "0"),
                ("acos(1/2)", "(pi/3)"),
                ("acos(0)", "(pi/2)"),
                ("acos(1)", "0"),
            ] {
                text = text.replace(from, to);
            }
            let settled = parse(&text).ok().and_then(|e| const_value(&e));
            if let Some(value) = settled {
                let clean = sqrt_text_fix(&const_text(&value));
                out.push(vec![cont(clean, "The exact value.".to_string())]);
                out.push(vec![cont(text, "The exact value.".to_string())]);
            }
        }
    }
    // An integrand with no value at a bound is a limit before anything else.
    improper.into_iter().chain(out).collect()
}

/// Whether a written bound is an infinity of the asked sign.
fn bound_is_infinite(text: &str, positive: bool) -> bool {
    let text = text.trim().to_ascii_lowercase().replace('∞', "inf");
    matches!(
        (text.as_str(), positive),
        ("inf" | "+inf" | "infinity" | "+infinity", true) | ("-inf" | "-infinity", false)
    )
}

/// The same antiderivative with `ln|g|` written `ln(g)`, when an
/// absolute value sits inside a logarithm: the barred form is often
/// one the checker cannot differentiate through, and the bare form
/// is only ever offered as its own variant for the checker to judge.
fn strip_log_abs(expr: &Expr) -> Option<Expr> {
    fn go(expr: &Expr) -> Expr {
        match expr {
            Expr::Log { base, arg } => {
                let bare = match arg.as_ref() {
                    Expr::Abs(inner) => (**inner).clone(),
                    other => other.clone(),
                };
                Expr::Log { base: base.clone(), arg: Box::new(go(&bare)) }
            }
            Expr::Abs(inner) => Expr::Abs(Box::new(go(inner))),
            Expr::Neg(a) => Expr::Neg(Box::new(go(a))),
            Expr::Add(a, b) => Expr::Add(Box::new(go(a)), Box::new(go(b))),
            Expr::Sub(a, b) => Expr::Sub(Box::new(go(a)), Box::new(go(b))),
            Expr::Mul(a, b) => Expr::Mul(Box::new(go(a)), Box::new(go(b))),
            Expr::Div(a, b) => Expr::Div(Box::new(go(a)), Box::new(go(b))),
            Expr::Exp(a, b) => Expr::Exp(Box::new(go(a)), Box::new(go(b))),
            Expr::Pow(a, k) => Expr::Pow(Box::new(go(a)), *k),
            Expr::Sqrt(a) => Expr::Sqrt(Box::new(go(a))),
            Expr::Angle(a, kind) => Expr::Angle(Box::new(go(a)), *kind),
            Expr::Sin(a) => Expr::Sin(Box::new(go(a))),
            Expr::Cos(a) => Expr::Cos(Box::new(go(a))),
            Expr::Tan(a) => Expr::Tan(Box::new(go(a))),
            Expr::Sec(a) => Expr::Sec(Box::new(go(a))),
            Expr::Csc(a) => Expr::Csc(Box::new(go(a))),
            Expr::Cot(a) => Expr::Cot(Box::new(go(a))),
            Expr::Asin(a) => Expr::Asin(Box::new(go(a))),
            Expr::Acos(a) => Expr::Acos(Box::new(go(a))),
            Expr::Atan(a) => Expr::Atan(Box::new(go(a))),
            Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => expr.clone(),
        }
    }
    fn changed(expr: &Expr) -> bool {
        match expr {
            Expr::Log { arg, .. } => matches!(arg.as_ref(), Expr::Abs(_)) || changed(arg),
            Expr::Abs(a) | Expr::Neg(a) | Expr::Sqrt(a) | Expr::Angle(a, _) => changed(a),
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b)
            | Expr::Exp(a, b) => changed(a) || changed(b),
            Expr::Pow(a, _) => changed(a),
            Expr::Sin(a) | Expr::Cos(a) | Expr::Tan(a) | Expr::Sec(a) | Expr::Csc(a)
            | Expr::Cot(a) | Expr::Asin(a) | Expr::Acos(a) | Expr::Atan(a) => changed(a),
            Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
        }
    }
    changed(expr).then(|| go(expr))
}

/// Whether `expr` blows up where `at` is put in: a zero denominator,
/// or a negative power of zero.
fn singular_at(expr: &Expr, at: &Expr) -> bool {
    fn zero_const(expr: &Expr) -> bool {
        expr.constant() == Some(Rational::ZERO)
            || const_value(expr).is_some_and(|c| c.text() == "0")
    }
    fn scan(expr: &Expr) -> bool {
        match expr {
            Expr::Div(a, b) => zero_const(b) || scan(a) || scan(b),
            Expr::Exp(a, b) => {
                (matches!(b.constant(), Some(c) if c.numer() < 0) && zero_const(a))
                    || scan(a)
                    || scan(b)
            }
            Expr::Pow(a, k) => (*k < 0 && zero_const(a)) || scan(a),
            Expr::Neg(a) | Expr::Sqrt(a) | Expr::Abs(a) | Expr::Angle(a, _) => scan(a),
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => scan(a) || scan(b),
            Expr::Log { base, arg } => scan(base) || scan(arg),
            Expr::Sin(a) | Expr::Cos(a) | Expr::Tan(a) | Expr::Sec(a) | Expr::Csc(a)
            | Expr::Cot(a) | Expr::Asin(a) | Expr::Acos(a) | Expr::Atan(a) => scan(a),
            Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
        }
    }
    scan(&subst_x(expr, at))
}

/// The sign of a constant expression, read numerically. Only the
/// area-between gate asks, and only to pick which curve rides on
/// top; every line that follows is still judged by the checker.
fn const_sign(expr: &Expr) -> Option<i32> {
    fn value(expr: &Expr) -> Option<f64> {
        match expr {
            Expr::Number(r) => Some(r.numer() as f64 / r.denom() as f64),
            Expr::Pi => Some(std::f64::consts::PI),
            Expr::E => Some(std::f64::consts::E),
            Expr::Neg(inner) => value(inner).map(|v| -v),
            Expr::Add(a, b) => Some(value(a)? + value(b)?),
            Expr::Sub(a, b) => Some(value(a)? - value(b)?),
            Expr::Mul(a, b) => Some(value(a)? * value(b)?),
            Expr::Div(a, b) => Some(value(a)? / value(b)?),
            Expr::Pow(base, k) => Some(value(base)?.powi(*k)),
            Expr::Exp(base, arg) => Some(value(base)?.powf(value(arg)?)),
            Expr::Log { base, arg } => {
                let (base, arg) = (value(base)?, value(arg)?);
                Some(arg.ln() / base.ln())
            }
            Expr::Sqrt(arg) => Some(value(arg)?.sqrt()),
            Expr::Sin(arg) => Some(value(arg)?.sin()),
            Expr::Cos(arg) => Some(value(arg)?.cos()),
            Expr::Tan(arg) => Some(value(arg)?.tan()),
            Expr::Asin(arg) => Some(value(arg)?.asin()),
            Expr::Acos(arg) => Some(value(arg)?.acos()),
            Expr::Atan(arg) => Some(value(arg)?.atan()),
            Expr::Abs(arg) => Some(value(arg)?.abs()),
            _ => None,
        }
    }
    let v = value(expr)?;
    if v > 1e-9 {
        Some(1)
    } else if v < -1e-9 {
        Some(-1)
    } else {
        None
    }
}

/// A limits side folded to its number when it is one: `-e^0`
/// reads `-1`, which the limit line can settle where the power
/// form is refused.
fn folded_side(text: &str) -> String {
    parse(text)
        .ok()
        .and_then(|e| const_value(&e))
        .map(|c| c.text().to_string())
        .unwrap_or_else(|| text.to_string())
}

/// The limit skeleton for an improper question, when the checker
/// itself settles convergence: the limit line first, then the
/// settled claim.
fn improper_variants(walk: &Walk, src: &ParsedInt, integrand: &Expr) -> Vec<Vec<Step>> {
    let Some((lo_t, hi_t)) = &src.bounds else {
        return Vec::new();
    };
    // The verdict the checker settled, whichever way the asked
    // claim came out: a false "converges" still reports its actual.
    let verdict: Option<ImproperVerdict> =
        match improper_claim(&format!("{} converges", walk.question_line.trim())) {
            Ok(ImproperCheck::Right(verdict)) => Some(verdict),
            Ok(ImproperCheck::Wrong {
                evidence: ImproperEvidence::Verdict { actual, .. },
            }) => Some(actual),
            _ => None,
        };
    let Some(f) = best_candidate(integrand)
        .map(|cand| cand.f)
        .or_else(|| antiderivative_candidate(integrand))
        .or_else(|| definite_antiderivative(integrand))
    else {
        return Vec::new();
    };
    let dummy = src.dummy;
    let letter = if dummy == 'b' { 't' } else { 'b' };
    let Some(f_text) = render_expr(&f) else {
        return Vec::new();
    };
    let f_at_letter = substitute_var(&f_text, 'x', &letter.to_string());
    let lo_inf = bound_is_infinite(lo_t, false);
    let hi_inf = bound_is_infinite(hi_t, true);
    if lo_inf && hi_inf {
        return Vec::new();
    }
    let (diff, target): (String, String) = if hi_inf {
        let Some(lo_e) = bound_expr(lo_t, dummy) else {
            return Vec::new();
        };
        let Some(lo_text) = side_text(&f, &lo_e).map(|text| folded_side(&text)) else {
            return Vec::new();
        };
        (join_minus(&f_at_letter, &lo_text), "inf".to_string())
    } else if lo_inf {
        let Some(hi_e) = bound_expr(hi_t, dummy) else {
            return Vec::new();
        };
        let Some(hi_text) = side_text(&f, &hi_e).map(|text| folded_side(&text)) else {
            return Vec::new();
        };
        (join_minus(&hi_text, &f_at_letter), "-inf".to_string())
    } else {
        let (Some(lo_e), Some(hi_e)) = (bound_expr(lo_t, dummy), bound_expr(hi_t, dummy)) else {
            return Vec::new();
        };
        let at_lo = singular_at(integrand, &lo_e);
        let at_hi = singular_at(integrand, &hi_e);
        if at_lo == at_hi {
            return Vec::new();
        }
        fn trim(text: &str) -> &str {
            text.trim().trim_matches(|c| c == '(' || c == ')').trim()
        }
        if at_lo {
            let Some(hi_text) = side_text(&f, &hi_e).map(|text| folded_side(&text)) else {
                return Vec::new();
            };
            (join_minus(&hi_text, &f_at_letter), format!("{}+", trim(lo_t)))
        } else {
            let Some(lo_text) = side_text(&f, &lo_e).map(|text| folded_side(&text)) else {
                return Vec::new();
            };
            (join_minus(&f_at_letter, &lo_text), format!("{}-", trim(hi_t)))
        }
    };
    let diff = in_dummy(&diff, dummy);
    let question = walk.question_line.trim();
    let limit_why = "As a limit: integrate, then take the limit.";
    // No settled verdict (a root over a finite end, say): the
    // value the two sides fold to, for the limit line to carry.
    let finite_value = if verdict.is_none() && !lo_inf && !hi_inf {
        match (bound_expr(lo_t, dummy), bound_expr(hi_t, dummy)) {
            (Some(lo_e), Some(hi_e)) => definite_value(&f, &lo_e, &hi_e, &src.prefix, dummy),
            _ => None,
        }
    } else {
        None
    };
    match verdict {
        Some(ImproperVerdict::Converges { value }) => {
            let value_text = rat_text(value);
            vec![vec![
                Step {
                    line: format!("lim_{{{letter}->{target}}} ({diff}) = {value_text}"),
                    why: limit_why.to_string(),
                },
                Step {
                    line: format!("{question} = {value_text}"),
                    why: "So it converges.".to_string(),
                },
            ]]
        }
        Some(ImproperVerdict::Diverges) => ["inf", "-inf"]
            .iter()
            .map(|end| {
                vec![
                    Step {
                        line: format!("lim_{{{letter}->{target}}} ({diff}) = {end}"),
                        why: limit_why.to_string(),
                    },
                    Step {
                        line: format!("{question} diverges"),
                        why: "So it diverges.".to_string(),
                    },
                ]
            })
            .collect(),
        // No settled verdict: a finite end the integrand blows up
        // at but the antiderivative survives, so the limit line
        // carries the value and the settled claim follows it.
        None => match finite_value {
            Some(value_text) => {
                let lim = Step {
                    line: format!("lim_{{{letter}->{target}}} ({diff}) = {value_text}"),
                    why: limit_why.to_string(),
                };
                vec![
                    vec![
                        lim.clone(),
                        Step {
                            line: format!("{question} = {value_text}"),
                            why: "So it converges.".to_string(),
                        },
                    ],
                    vec![lim],
                ]
            }
            None => Vec::new(),
        },
    }
}

/// The indefinite plans for a fresh question, substitution first when
/// the page already carries its definitions.
fn indefinite_from_question(
    walk: &Walk,
    src: &ParsedInt,
    integrand: &Expr,
) -> Vec<Vec<Step>> {
    let mut out = indefinite_variants(src, integrand);
    if let Some(cand) = chain_candidate(integrand) {
        if let Some(def) = matching_def(&walk.defs, &cand, src.dummy) {
            if let Some((coeff, factor_u)) = u_integrand(&cand) {
                let u_expr = with_number(coeff, factor_u.clone());
                if let (Some(cand_u), Some(u_text)) = (
                    best_candidate(&u_expr),
                    u_integrand_text(coeff, &factor_u, def.var),
                ) {
                    let step1 = cont(
                        format!("int {u_text} d{}", def.var),
                        format!("Substitute u = {}.", def.body),
                    );
                    if let (Some(step_u), Some(step_back)) = (
                        finished_step(&u_expr, &cand_u, def.var),
                        finished_step(integrand, &cand, src.dummy),
                    ) {
                        out.insert(
                            0,
                            vec![
                                step1,
                                step_u,
                                Step { why: "Substitute back.".to_string(), ..step_back },
                            ],
                        );
                    }
                }
            }
        }
    }
    out
}

/// Plans for a words question: the settled claim first, then the
/// working as for an integral. A between-areas claim is shown only
/// where the checker itself proves the signed value is the area.
fn application_variants(walk: &Walk, words: &WordsQ, integrand: &Expr) -> Vec<Vec<Step>> {
    let q = &walk.question;
    let Some((lo_t, hi_t)) = &q.bounds else {
        return Vec::new();
    };
    let (Some(lo_e), Some(hi_e)) = (bound_expr(lo_t, q.dummy), bound_expr(hi_t, q.dummy)) else {
        return Vec::new();
    };
    let mut body_text = q.integrand_text.clone();
    let mut owned_integrand: Option<Expr> = None;
    if words.kind == WordsKind::AreaBetween {
        let Some(value_expr) = definite_expr(integrand, &lo_e, &hi_e) else {
            return Vec::new();
        };
        let Some(signed) = const_value(&value_expr) else {
            return Vec::new();
        };
        let claim = format!(
            "area between {} and {} from {} to {} = {}",
            words.first,
            words.second,
            lo_t,
            hi_t,
            const_text(&signed)
        );
        // The signed claim stands, or the checker's own area value
        // stands against it: then the second curve sits on top and
        // the difference is integrated that way round instead. An
        // irrational area the claim lane cannot name is settled by
        // the sign of the computed value; the steps still face the
        // checker whole before any of them is shown.
        let swap = match integral_claim(&claim) {
            Ok(crate::math::IntegralCheck::Definite | crate::math::IntegralCheck::Area) => {
                false
            }
            Ok(crate::math::IntegralCheck::Wrong {
                evidence: IntegralEvidence::Area { .. } | IntegralEvidence::ValueConst { .. },
            }) => true,
            _ => match const_sign(&value_expr) {
                Some(sign) => sign < 0,
                None => return Vec::new(),
            },
        };
        if swap {
            let swapped = format!("({}) - ({})", words.second, words.first);
            if let Ok(expr) = parse(&swapped) {
                body_text = swapped;
                owned_integrand = Some(expr);
            }
        }
    }
    let integrand = match &owned_integrand {
        Some(expr) => expr,
        None => integrand,
    };
    let average = words.kind == WordsKind::Average;
    let factor_rational: Option<Rational> = if average {
        q.prefix
            .as_ref()
            .and_then(|text| parse(text).ok())
            .and_then(|e| e.constant())
    } else {
        None
    };
    let unscaled = ParsedInt {
        prefix: None,
        bounds: q.bounds.clone(),
        integrand_text: body_text.clone(),
        dummy: q.dummy,
    };
    let lhs = format!(
        "int_{}^{} {} d{}",
        bound_text(lo_t),
        bound_text(hi_t),
        body_text,
        q.dummy
    );
    let (src, lhs, first_why): (ParsedInt, String, String) = match words.kind {
        WordsKind::Average => {
            let why = "The average value is the integral divided by the length.".to_string();
            match factor_rational {
                Some(factor) if factor != Rational::ONE => (
                    q.clone(),
                    format!("{} {lhs}", q.prefix.clone().unwrap_or_default()),
                    why,
                ),
                _ => (unscaled.clone(), lhs.clone(), why),
            }
        }
        WordsKind::AreaUnder => (
            unscaled.clone(),
            lhs.clone(),
            "The area under the curve is this integral.".to_string(),
        ),
        WordsKind::AreaBetween => (
            unscaled.clone(),
            lhs.clone(),
            "The area between the curves is the integral of the difference.".to_string(),
        ),
    };
    let mut fs: Vec<Expr> = Vec::new();
    if let Some(cand) = chain_candidate(integrand) {
        fs.push(normalize_sum(&cand.f));
    }
    if let Some(f) = antiderivative_candidate(integrand).map(|f| normalize_sum(&plain(f))) {
        if !fs.iter().any(|seen| render_expr(seen) == render_expr(&f)) {
            fs.push(f);
        }
    }
    if let Some(cand) = parts_candidate(integrand) {
        if !fs.iter().any(|seen| render_expr(seen) == render_expr(&normalize_sum(&cand.f))) {
            fs.push(normalize_sum(&cand.f));
        }
    }
    if let Some(f) = definite_antiderivative(integrand).map(|f| normalize_sum(&f)) {
        if !fs.iter().any(|seen| render_expr(seen) == render_expr(&f)) {
            fs.push(f);
        }
    }
    let mut out: Vec<Vec<Step>> = Vec::new();
    for f in &fs {
        for mut variant in definite_variants(f, &src, &lo_e, &hi_e) {
            if variant.is_empty() {
                continue;
            }
            let Some(content) = variant[0].line.strip_prefix("= ").map(str::to_string) else {
                continue;
            };
            let mut steps = vec![Step {
                line: format!("{lhs} = {content}"),
                why: first_why.clone(),
            }];
            steps.append(&mut variant);
            steps.remove(1);
            if average && factor_rational.is_none() {
                let Some(value) = definite_value(f, &lo_e, &hi_e, &q.prefix, q.dummy) else {
                    continue;
                };
                steps.push(Step {
                    line: format!("{} = {}", walk.question_line.trim(), value),
                    why: format!("Divide by {} - {}.", hi_t, lo_t),
                });
            }
            out.push(steps);
        }
    }
    out
}

/// The steps from the last line of `page` to the answer.
pub(super) fn plan(page: &[&str], _wrong: Option<&str>) -> Option<Vec<Step>> {
    if page.is_empty() {
        return None;
    }
    let walk = reconstruct(page)?;
    let q = &walk.question;
    let integrand = parse_var(&q.integrand_text, q.dummy).ok()?;
    if node_count(&integrand, 260) > 260 {
        return None;
    }
    let mut variants: Vec<Vec<Step>> = Vec::new();
    match &walk.current {
        Current::Integral(cur) if cur.dummy == q.dummy => {
            let src = cur.clone();
            let src_expr = parse_var(&src.integrand_text, src.dummy).ok()?;
            if src.bounds.is_some() {
                let words = parse_words(walk.question_line.trim()).filter(|_| {
                    norm(&src.integrand_text) == norm(&q.integrand_text) && src.bounds == q.bounds
                });
                match words {
                    Some(words) => variants.extend(application_variants(&walk, &words, &src_expr)),
                    None => variants.extend(definite_from_question(&walk, &src, &src_expr)),
                }
            } else {
                variants.extend(indefinite_from_question(&walk, &src, &src_expr));
            }
        }
        Current::Integral(cur) => variants.extend(other_letter_variants(&walk, cur)),
        Current::Eval { inner, lo, hi } => {
            variants.extend(eval_variants(&walk, inner, lo, hi, &integrand))
        }
        Current::Expr(text) => variants.extend(expr_variants(&walk, text, &integrand)),
    }
    // A question written with a trailing `=` takes full lines first,
    // because a continuation after it has nothing to continue.
    let full_first = walk.trailing && walk.question_is_last;
    for steps in variants {
        let mut steps = tidy_steps(page, &steps);
        if full_first {
            if let Some(first) = steps.first_mut() {
                if let Some(content) = first.line.strip_prefix("= ") {
                    let content = content.to_string();
                    first.line = format!("{} = {}", walk.question_line, content);
                }
            }
        }
        if proves(page, &steps) {
            return Some(steps);
        }
    }
    None
}







