//! One value carried down a page by equals signs: a bare question line and
//! its `= ...` continuations, several equals signs in one line, operators on
//! both sides of an equals sign, evaluation brackets, L'Hôpital steps and
//! worked u-substitution.
//!
//! A chain is split into its written values and each link is handed to the
//! existing exact lanes: synthetic limit, derivative and integral claims,
//! the identity and trig identity lanes, and exact constant evaluation.
//! Nothing here decides by sampling or floating point: a link is green only
//! when a lane proves it, red only when a lane (or exact evaluation through
//! a lane) proves it false, and grey otherwise. A chain's green needs every
//! link proven; one proven-false link makes the chain red; anything else
//! stays grey.

use super::*;
use super::derivative::derivative_parts;
use super::integrals::strip_family;
use super::limit::{limit_rest, parse_limit_target, parse_limit_value, LimitPoint};
use super::trig::has_trig_word;
use super::whole::whole_between;

/// How many equals-linked values one line may carry. Past this the line is
/// grey rather than trusted to lane calls without bound.
const MAX_ELEMENTS: usize = 64;
/// How many additive operator terms one value may carry.
const MAX_TERMS: usize = 32;
/// Recursion bound for nested values (a scaled sum of scaled sums ...).
const MAX_DEPTH: usize = 8;
/// Bytes in a synthetic claim handed to a lane.
const MAX_SYNTHETIC: usize = 16_384;
/// Bytes in one written value this lane will read.
const MAX_VALUE_BYTES: usize = 8_192;

/// One written value that can stand in a chain.
#[derive(Clone, Debug, PartialEq)]
pub enum ChainValue {
    /// `lim_{x->a} body`, kept with its written target and body.
    Limit {
        text: String,
        var: char,
        target: String,
        body: String,
    },
    /// `d/dx body` in one of the derivative lane's spellings.
    Derivative { var: char, body: String },
    /// `int body dvar` or `int_a^b body dvar`; bounds stay written.
    Integral {
        bounds: Option<(String, String)>,
        integrand: String,
        var: char,
    },
    /// `[inner]_lo^hi` or `inner|_lo^hi`.
    Eval {
        text: String,
        inner: String,
        lo: String,
        hi: String,
    },
    /// A sum or difference of operator values, each with its written sign.
    Sum(Vec<(bool, ChainValue)>),
    /// A constant multiple of an operator value, as in `(1/2) int ...`.
    Scaled(String, Box<ChainValue>),
    /// A plain expression (which may carry an antiderivative's `+ C`).
    Expr(String),
}

/// The verdict on one chain, or on one link of it.
#[derive(Clone, Debug)]
pub enum ChainVerdict {
    /// Every link was proven exact.
    Right,
    /// Proven equal only where both sides are defined (trig identity lane).
    DomainOnly(Box<TrigEvidence>),
    /// One link was proven false, with its exact counterexample.
    Wrong(Counterexample),
    /// Nothing proven either way: the line stays grey.
    Grey(StepError),
}

/// One `u = g(x)` substitution definition and its written `du` line, when
/// the working has one.
#[derive(Clone, Debug)]
pub struct SubstDef {
    pub line: usize,
    pub var: char,
    pub body: String,
    pub du_line: Option<usize>,
    pub du_coeff: Option<String>,
}

/// The substitution definitions of one derivation or typed box. A variable
/// defined twice with different bodies (or with two different `du` lines)
/// is blocked: substitutions in its variable stay grey.
#[derive(Clone, Debug, Default)]
pub struct ChainContext {
    defs: Vec<SubstDef>,
    blocked: Vec<char>,
    /// Letters used as a differential (`du`, `dv`, ...) somewhere in the
    /// working. Only these read as substitution variables: a plain
    /// `y = ...` curve or system line is never one.
    used: Vec<char>,
}

impl ChainContext {
    /// Reads every `u = ...` definition and `du = ... dx` line in `lines`.
    pub fn new(lines: &[&str]) -> Self {
        let mut ctx = ChainContext::default();
        for line in lines {
            for var in differential_letters(line) {
                if !ctx.used.contains(&var) {
                    ctx.used.push(var);
                }
            }
        }
        for (index, line) in lines.iter().enumerate() {
            let Some((var, is_du, body)) = substitution_shape(line) else {
                continue;
            };
            if is_du {
                continue;
            }
            if let Some(existing) = ctx.defs.iter_mut().find(|def| def.var == var) {
                let same = match (parse(&existing.body), parse(&body)) {
                    (Ok(left), Ok(right)) => left == right,
                    _ => existing.body == body,
                };
                if !same && !ctx.blocked.contains(&var) {
                    ctx.blocked.push(var);
                }
                continue;
            }
            ctx.defs.push(SubstDef {
                line: index,
                var,
                body,
                du_line: None,
                du_coeff: None,
            });
        }
        for (index, line) in lines.iter().enumerate() {
            let Some((var, true, coeff)) = substitution_shape(line) else {
                continue;
            };
            let Some(def) = ctx.defs.iter_mut().find(|def| def.var == var) else {
                continue;
            };
            match def.du_coeff.as_deref() {
                None => {
                    def.du_line = Some(index);
                    def.du_coeff = Some(coeff);
                }
                Some(written) if written == coeff || matches!(same::functions(written, &coeff), same::Same::Yes) => {}
                Some(_) => {
                    if !ctx.blocked.contains(&var) {
                        ctx.blocked.push(var);
                    }
                }
            }
        }
        ctx
    }

    /// The definition of `var`, unless conflicting definitions block it
    /// or the working never uses `var` as a differential.
    pub fn substitution(&self, var: char) -> Option<&SubstDef> {
        if self.blocked.contains(&var) || !self.used.contains(&var) {
            return None;
        }
        self.defs.iter().find(|def| def.var == var)
    }

    /// Whether a line is substitution context here: a `u = ...`
    /// definition or `du = ... dx` line for a letter the working uses
    /// as a differential.
    pub fn is_context_line(&self, line: &str) -> bool {
        substitution_shape(line).is_some_and(|(var, _, _)| self.used.contains(&var))
    }

    /// Whether a line turns a substitution round: `x = u - 1` under
    /// `u = x + 1`.
    pub fn undoes_substitution(&self, line: &str) -> bool {
        let Some((left, back)) = split_exact_equality(line.trim()) else { return false };
        self.defs.iter().any(|def| {
            left.trim() == "x"
                && names_var(back, def.var)
                && self.substitution(def.var).is_some()
                && matches!(same::functions(&substitute_var(back, def.var, &format!("({})", def.body)), "x"), same::Same::Yes)
        })
    }

    /// The letter of a `du = ... dx` line, however it is turned round.
    pub fn differential_letter(line: &str) -> Option<char> {
        substitution_shape(line).and_then(|(var, is_du, _)| is_du.then_some(var))
    }

    /// Written text with each substitution letter read through its
    /// definition, recording the lines used.
    fn unfolded(&self, text: &str, used: &mut Vec<usize>) -> String {
        let mut text = spaced_parts(text);
        for def in &self.defs {
            if names_var(&text, def.var) && self.substitution(def.var).is_some() {
                record_def(self, def.var, used);
                text = substitute_var(&text, def.var, &format!("({})", def.body));
            }
        }
        text
    }

    /// The line index of the definition of `var`, when one stands.
    pub fn definition_line(&self, var: char) -> Option<usize> {
        self.substitution(var).map(|def| def.line)
    }

    /// Judges `v = e^(2x)/2` on line `at` against a `dv = e^(2x) dx` above
    /// it, with only such lines between, and returns that line with the
    /// verdict.
    pub fn v_step(&self, lines: &[&str], at: usize) -> Option<(usize, ChainVerdict)> {
        // `y = 4` under `dy = 6x dx` is a value and not what was integrated.
        let def = self.defs.iter().find(|def| def.line == at && names_var(&def.body, 'x'))?;
        let given = def.du_line.filter(|given| *given < at && lines[given + 1..at].iter().all(|line| self.is_context_line(line)))?;
        Some((given, du_step(lines[given], self)))
    }
}

/// The variable, `du` flag and written body of a substitution line:
/// `u = g` (the body) or `du = h dx` (the coefficient `h`). Only a bare
/// single-letter name other than `x` counts, and its body must parse.
fn substitution_shape(line: &str) -> Option<(char, bool, String)> {
    let (lhs, rhs) = split_exact_equality(line.trim())?;
    let lhs = lhs.trim();
    let rhs = rhs.trim();
    if lhs.len() == 1 {
        let var = lhs.chars().next()?;
        if !var.is_ascii_alphabetic() || var == 'x' {
            return None;
        }
        if parse(rhs).is_ok() {
            return Some((var, false, rhs.to_string()));
        }
        return None;
    }
    differential_shape(lhs, rhs).or_else(|| differential_shape(rhs, lhs))
}

/// A differential line solved for `du`: `du = 2x dx`, and the same said as
/// `dx = du/(2x)` or `x dx = 1/2 du`. `with_u` is the side holding `du`.
fn differential_shape(with_u: &str, with_x: &str) -> Option<(char, bool, String)> {
    let (var, by, over) = differential(with_u)?;
    let ('x', by_x, over_x) = differential(with_x)? else {
        return None;
    };
    if var == 'x' {
        return None;
    }
    let mut coeff = by_x;
    if let Some(part) = over {
        coeff = if coeff == "1" { part } else { format!("({coeff})*({part})") };
    }
    for part in over_x.into_iter().chain(Some(by).filter(|by| by != "1")) {
        coeff = format!("({coeff})/({part})");
    }
    parse(&coeff).ok()?;
    Some((var, true, coeff))
}

/// The letter, the factor in front and what stands under `2x dx`, `-du/2`,
/// `du` or `3 dx`.
fn differential(side: &str) -> Option<(char, String, Option<String>)> {
    let chars: Vec<char> = side.trim().chars().collect();
    let joined = |at: usize| chars.get(at).is_some_and(|c| c.is_ascii_alphanumeric() || *c == '_');
    let letter = |at: usize| chars[at].is_ascii_alphabetic();
    let at = (0..chars.len().saturating_sub(1)).find(|&at| {
        chars[at] == 'd'
            && chars[at + 1].is_ascii_alphabetic()
            && !joined(at + 2)
            && (at == 0 || !letter(at - 1) || at == 1 || !letter(at - 2))
    })?;
    let text = |from: &[char]| from.iter().collect::<String>().trim().to_string();
    let front = text(&chars[..at]);
    let front = match front.trim_end_matches('*').trim_end() {
        "" => "1".to_string(),
        "-" => "-1".to_string(),
        front => front.to_string(),
    };
    let under = text(&chars[at + 2..]);
    let under = match under.strip_prefix('/') {
        Some(under) => Some(under.trim().to_string()),
        None if under.is_empty() => None,
        None => return None,
    };
    let reads = |text: &String| parse(text).is_ok();
    (reads(&front) && under.iter().all(reads)).then_some((chars[at + 1], front, under))
}

/// Whether a line has the shape of a substitution line (`u = ...` or
/// `du = ... dx`), whatever its letter. Prefer
/// [`ChainContext::is_context_line`], which also asks whether the
/// working uses the letter as a differential.
pub fn is_substitution_line(line: &str) -> bool {
    substitution_shape(line).is_some()
}

/// The letters a line uses as a differential: a bounded `d` plus one
/// letter other than `x`, as in `du`, `dv` or the `du` of `u^3 du`.
fn differential_letters(line: &str) -> Vec<char> {
    let chars: Vec<char> = line.chars().collect();
    let mut found = Vec::new();
    for (index, &ch) in chars.iter().enumerate() {
        if ch != 'd' {
            continue;
        }
        let Some(&var) = chars.get(index + 1) else {
            continue;
        };
        if !var.is_ascii_alphabetic() || var == 'x' {
            continue;
        }
        if index > 0 && (chars[index - 1].is_ascii_alphabetic() || chars[index - 1] == '_') {
            continue;
        }
        if chars
            .get(index + 2)
            .is_some_and(|next| next.is_ascii_alphanumeric() || *next == '_')
        {
            continue;
        }
        if !found.contains(&var) {
            found.push(var);
        }
    }
    found
}

/// Splits a line at its top-level equals signs. Any other top-level
/// relation sign (`<=`, `<`, `≠`, ...) or an empty element refuses the
/// chain reading, as does more than [`MAX_ELEMENTS`] elements.
fn split_top_equals(text: &str) -> Option<Vec<String>> {
    let chars: Vec<char> = text.chars().collect();
    let mut depth = 0i32;
    let mut parts: Vec<String> = Vec::new();
    let mut current = String::new();
    let mut at = 0usize;
    while at < chars.len() {
        let c = chars[at];
        match c {
            '(' | '[' | '{' => {
                depth += 1;
                current.push(c);
            }
            ')' | ']' | '}' => {
                depth -= 1;
                current.push(c);
            }
            '=' if depth == 0 => {
                parts.push(current.trim().to_string());
                current = String::new();
            }
            '<' | '>' | '!' | '≠' | '≈' | '≤' | '≥' | '∼' | '~' if depth == 0 => {
                return None;
            }
            _ => current.push(c),
        }
        at += 1;
    }
    parts.push(current.trim().to_string());
    if parts.len() > MAX_ELEMENTS || parts.iter().any(|part| part.is_empty()) {
        return None;
    }
    Some(parts)
}

/// Splits a value at its top-level `+` and `-` signs into signed terms.
/// A sign right after an operator or opening bracket starts a term; it is
/// not a split point.
fn split_additive(text: &str) -> Vec<(bool, String)> {
    let chars: Vec<char> = text.chars().collect();
    let mut terms: Vec<(bool, String)> = Vec::new();
    let mut depth = 0i32;
    let mut barred = false;
    let mut negated = false;
    let mut start = 0usize;
    let mut at = 0usize;
    if chars.first().is_some_and(|c| *c == '-') {
        negated = true;
        start = 1;
        at = 1;
    } else if chars.first() == Some(&'+') {
        start = 1;
        at = 1;
    }
    while at < chars.len() {
        let c = chars[at];
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '|' if depth == 0 => barred = !barred,
            '+' | '-' if depth == 0 && !barred => {
                let before = chars[start..at]
                    .iter()
                    .rev()
                    .find(|ch| !ch.is_whitespace())
                    .copied();
                let binary = before.is_some_and(|ch| {
                    ch.is_ascii_alphanumeric()
                        || matches!(ch, ')' | ']' | '}' | '|' | '%' | '!' | '\'')
                });
                if binary && before.is_some() {
                    let term: String = chars[start..at].iter().collect();
                    let term = term.trim().to_string();
                    if !term.is_empty() {
                        terms.push((negated, term));
                    }
                    negated = c == '-';
                    start = at + 1;
                }
            }
            _ => {}
        }
        at += 1;
    }
    let term: String = chars[start..].iter().collect();
    let term = term.trim().to_string();
    if !term.is_empty() {
        terms.push((negated, term));
    }
    terms
}

/// Whether `var` stands as its own letter in `text` (not inside a word
/// such as the `x` of `dx` or the `u` of `sqrt`).
pub(crate) fn names_var(text: &str, var: char) -> bool {
    let chars: Vec<char> = text.chars().collect();
    chars.iter().enumerate().any(|(index, c)| {
        *c == var
            && !chars[..index].last().is_some_and(|&prev| joins_word(prev))
            && !chars.get(index + 1).is_some_and(|&next| joins_word(next))
    })
}

/// Whether a character beside a letter makes a longer word of it. The sign
/// `π` does not: `2πr` is two times pi times `r`.
fn joins_word(c: char) -> bool {
    c.is_alphabetic() && c != 'π'
}

/// Replaces every standalone `var` in `text` with `replacement`, in one
/// pass over the written text.
pub(crate) fn substitute_var(text: &str, var: char, replacement: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    for (index, c) in chars.iter().enumerate() {
        let standalone = *c == var
            && !chars[..index].last().is_some_and(|&prev| joins_word(prev))
            && !chars.get(index + 1).is_some_and(|&next| joins_word(next));
        if standalone {
            out.push_str(replacement);
        } else {
            out.push(*c);
        }
    }
    out
}

/// The index of the bracket matching the one at `open`, if it closes.
fn matching_close(chars: &[char], open: usize) -> Option<usize> {
    let opening = chars[open];
    let closing = match opening {
        '(' => ')',
        '[' => ']',
        '{' => '}',
        _ => return None,
    };
    let mut depth = 0i32;
    for (index, c) in chars.iter().enumerate().skip(open) {
        if *c == opening {
            depth += 1;
        } else if *c == closing {
            depth -= 1;
            if depth == 0 {
                return Some(index);
            }
        }
    }
    None
}

/// One bound exactly as a lane reads it: a parseable expression, or a
/// written infinity.
fn bound_text_ok(text: &str) -> bool {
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

/// Strips one outer pair of braces from a bound, when it wraps the whole.
fn unbrace(text: &str) -> String {
    let trimmed = text.trim();
    let chars: Vec<char> = trimmed.chars().collect();
    if chars.first() == Some(&'{')
        && matching_close(&chars, 0) == Some(chars.len() - 1)
    {
        return chars[1..chars.len() - 1].iter().collect::<String>().trim().to_string();
    }
    trimmed.to_string()
}

/// Parses `lo^hi` with braced or bare bounds, as after `int_` or `]`.
fn parse_bounds_pair(text: &str) -> Option<(String, String)> {
    let chars: Vec<char> = text.chars().collect();
    let mut depth = 0i32;
    let mut split = None;
    for (index, c) in chars.iter().enumerate() {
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
    let lo = unbrace(&chars[..at].iter().collect::<String>());
    let hi = unbrace(&chars[at + 1..].iter().collect::<String>());
    if bound_text_ok(&lo) && bound_text_ok(&hi) {
        Some((lo, hi))
    } else {
        None
    }
}

/// Parses the `_lo^hi` that follows an evaluation bracket or bar.
fn parse_bounds_spec(text: &str) -> Option<(String, String)> {
    let text = text.trim();
    let rest = text.strip_prefix('_')?.trim_start();
    parse_bounds_pair(rest)
}

/// `[inner]_lo^hi` or `inner|_lo^hi`, in the braced and bare bounds
/// spellings the reader and typed boxes produce.
fn parse_eval(text: &str) -> Option<ChainValue> {
    let trimmed = text.trim();
    let chars: Vec<char> = trimmed.chars().collect();
    if chars.first() == Some(&'[') {
        let close = matching_close(&chars, 0)?;
        let rest: String = chars[close + 1..].iter().collect();
        let (lo, hi) = parse_bounds_spec(rest.trim())?;
        let inner: String = chars[1..close].iter().collect();
        let inner = inner.trim().to_string();
        if inner.is_empty() {
            return None;
        }
        return Some(ChainValue::Eval {
            text: trimmed.to_string(),
            inner,
            lo,
            hi,
        });
    }
    let mut depth = 0i32;
    for (index, c) in chars.iter().enumerate() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '|' if depth == 0 => {
                let rest: String = chars[index + 1..].iter().collect();
                if let Some((lo, hi)) = parse_bounds_spec(rest.trim()) {
                    let inner: String = chars[..index].iter().collect();
                    let inner = inner.trim().to_string();
                    if !inner.is_empty() {
                        return Some(ChainValue::Eval {
                            text: trimmed.to_string(),
                            inner,
                            lo,
                            hi,
                        });
                    }
                }
            }
            _ => {}
        }
    }
    None
}

/// A written limit with its target read exactly as the limit lane reads
/// it (braced or bare), and its body kept written.
fn parse_limit_chain(text: &str) -> Option<ChainValue> {
    let rest = limit_rest(text)?.trim_start();
    let rest = rest.strip_prefix('_').map_or(rest, str::trim_start);
    let (target, body) = if let Some(after) = rest.strip_prefix('{') {
        let end = after.find('}')?;
        (&after[..end], after[end + 1..].trim())
    } else {
        let end = rest.find(char::is_whitespace)?;
        (&rest[..end], rest[end..].trim())
    };
    let (var, _, _) = parse_limit_target(target).ok()?;
    if body.is_empty() || body.len() > MAX_VALUE_BYTES {
        return None;
    }
    Some(ChainValue::Limit {
        text: text.trim().to_string(),
        var,
        target: target.trim().to_string(),
        body: body.to_string(),
    })
}

/// The integrand and differential variable of a written integral tail
/// (everything after the bounds): `... dx`, `...dx`, or no differential.
fn strip_differential(source: &str) -> Option<(String, char)> {
    let source = source.trim();
    if source.is_empty() {
        return None;
    }
    let spaced = source.rfind(char::is_whitespace).map(|at| {
        let (head, tail) = source.split_at(at);
        (head.trim_end().to_string(), tail.trim())
    });
    if let Some((head, tail)) = spaced {
        let mut chars = tail.chars();
        if tail.chars().count() == 2
            && chars.next() == Some('d')
            && chars.next().is_some_and(|var| var.is_ascii_alphabetic())
            && !head.is_empty()
        {
            let var = tail.chars().nth(1)?;
            return Some((head, var));
        }
    }
    let chars: Vec<char> = source.chars().collect();
    if chars.len() >= 3 {
        let var = chars[chars.len() - 1];
        let before = chars[chars.len() - 3];
        if chars[chars.len() - 2] == 'd'
            && var.is_ascii_alphabetic()
            && (before == ')' || before.is_ascii_digit())
        {
            let head: String = chars[..chars.len() - 2].iter().collect();
            return Some((head.trim().to_string(), var));
        }
    }
    Some((source.to_string(), 'x'))
}

/// `uv` and `vu` as the product they are.
fn spaced_parts(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let word = |at: usize| chars.get(at).is_some_and(|c| c.is_ascii_alphabetic());
    let mut out = String::new();
    for (at, c) in chars.iter().enumerate() {
        out.push(*c);
        let pair = matches!((c, chars.get(at + 1)), ('u', Some('v')) | ('v', Some('u')));
        if pair && (at == 0 || !word(at - 1)) && !word(at + 2) {
            out.push(' ');
        }
    }
    out
}

/// The letters of integration by parts, both read as `x`: good enough to see
/// that `u v` is an expression.
fn parts_in_x(text: &str) -> String {
    substitute_var(&substitute_var(&spaced_parts(text), 'u', "x"), 'v', "x")
}

/// Whether an integrand reads in its own differential variable, by
/// reading it in `x` after the one-letter renaming.
fn integrand_reads(integrand: &str, var: char) -> bool {
    if var == 'x' {
        parse(integrand).is_ok()
    } else {
        parse(&substitute_var(integrand, var, "x")).is_ok()
            || matches!(var, 'u' | 'v') && parse(&parts_in_x(integrand)).is_ok()
    }
}

/// Attached numeric bounds `lo^hi` followed by the integrand, when the
/// whole pattern stands; an integrand starting with digits alone (such
/// as `2x`) is not bounds.
fn attached_bounds(rest: &str) -> Option<((String, String), &str)> {
    if !rest
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_digit() || matches!(c, '.' | '-'))
    {
        return None;
    }
    let run = |from: &str| -> usize {
        from.chars()
            .take_while(|c| c.is_ascii_digit() || *c == '.')
            .map(|c| c.len_utf8())
            .sum()
    };
    let lo_src = rest.strip_prefix('-').map_or(rest, |tail| tail);
    let skip = rest.len() - lo_src.len();
    let lo_len = skip + run(lo_src);
    let after_lo = rest[lo_len..].strip_prefix('^')?;
    let hi_len = run(after_lo);
    if hi_len == 0 {
        return None;
    }
    let tail = after_lo[hi_len..].trim_start();
    if tail.len() == after_lo[hi_len..].len() || tail.is_empty() {
        return None;
    }
    Some((
        (
            rest[..lo_len].trim().to_string(),
            after_lo[..hi_len].trim().to_string(),
        ),
        tail,
    ))
}

/// A written integral, indefinite or definite, with its bounds kept.
fn parse_integral_value(text: &str) -> Option<ChainValue> {
    let trimmed = text.trim();
    let rest = trimmed.strip_prefix('∫').or_else(|| {
        trimmed.strip_prefix("int").filter(|after| {
            !after.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
        })
    })?;
    let rest = rest.trim_start();
    let (bounds, source) = if let Some(after) = rest.strip_prefix('_') {
        let after = after.trim_start();
        let end = after.find(char::is_whitespace).unwrap_or(after.len());
        let (token, tail) = after.split_at(end);
        (Some(parse_bounds_pair(token.trim())?), tail.trim())
    } else if let Some((bounds, tail)) = attached_bounds(rest) {
        // Attached numeric bounds, as in `int0^1 ...`. An integrand that
        // merely starts with digits (`int 2x ...`) is no bounds at all.
        (Some(bounds), tail)
    } else {
        (None, rest)
    };
    let (integrand, var) = strip_differential(source)?;
    if integrand.is_empty() || !integrand_reads(&integrand, var) {
        return None;
    }
    Some(ChainValue::Integral {
        bounds,
        integrand,
        var,
    })
}

/// Whether a term starts an operator value (for the additive gate).
fn operator_start(text: &str) -> bool {
    let text = text.trim();
    text.starts_with('∫')
        || text.starts_with('[')
        || limit_rest(text).is_some()
        || derivative_parts(text).is_some()
        || (text.strip_prefix("int").is_some_and(|after| {
            !after.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
        }))
}

/// Whether an expression reads as written, or with one substituted
/// letter (such as `u^4/4 + C` in a substitution) renamed to `x`.
fn expr_reads(text: &str) -> bool {
    if parse(text).is_ok() || parse(&parts_in_x(text)).is_ok() {
        return true;
    }
    ('a'..='z').any(|var| {
        var != 'x' && names_var(text, var) && parse(&substitute_var(text, var, "x")).is_ok()
    })
}

/// A plain expression, or one carrying a trailing family constant such as
/// `+ C` that the integral lane reads but the expression parser refuses.
fn parse_expr_value(text: &str) -> Option<ChainValue> {
    let trimmed = text.trim();
    if expr_reads(trimmed) {
        return Some(ChainValue::Expr(trimmed.to_string()));
    }
    let terms = split_additive(trimmed);
    if terms.len() > 1 {
        let (negated, last) = terms.last()?;
        let mut last_chars = last.chars();
        if last_chars.next().is_some_and(|c| c.is_ascii_alphabetic())
            && last_chars.next().is_none()
        {
            let mut prefix = String::new();
            for (sign, term) in &terms[..terms.len() - 1] {
                if !prefix.is_empty() {
                    prefix.push(if *sign { '-' } else { '+' });
                } else if *sign {
                    prefix.push('-');
                }
                prefix.push_str(&format!("({term})"));
            }
            let _ = negated;
            if expr_reads(&prefix) {
                return Some(ChainValue::Expr(trimmed.to_string()));
            }
        }
    }
    None
}

/// A constant multiple of an operator value: `(1/2) int ...`, `2 * d/dx ...`.
fn parse_scaled_value(text: &str, depth: usize) -> Option<ChainValue> {
    let trimmed = text.trim();
    let chars: Vec<char> = trimmed.chars().collect();
    for index in 1..chars.len() {
        let suffix: String = chars[index..].iter().collect();
        if !operator_start(&suffix) {
            continue;
        }
        let prefix: String = chars[..index].iter().collect();
        let prefix = prefix.trim().trim_end_matches('*').trim();
        if prefix.is_empty() {
            continue;
        }
        let constant = parse(prefix).ok().and_then(|expr| expr.constant())?;
        let _ = constant;
        let inner = parse_value(&suffix, depth + 1)?;
        if is_operator_value(&inner) {
            return Some(ChainValue::Scaled(
                prefix.to_string(),
                Box::new(inner),
            ));
        }
        return None;
    }
    None
}

/// Reads one written value. `depth` bounds nested scaled and summed
/// readings so a hostile line cannot recurse without limit.
fn parse_value(text: &str, depth: usize) -> Option<ChainValue> {
    let trimmed = text.trim();
    if trimmed.is_empty() || trimmed.len() > MAX_VALUE_BYTES || depth > MAX_DEPTH {
        return None;
    }
    if let Some(eval) = parse_eval(trimmed) {
        return Some(eval);
    }
    let terms = split_additive(trimmed);
    if terms.len() > 1 && terms.len() <= MAX_TERMS {
        let parsed: Option<Vec<(bool, ChainValue)>> = terms
            .iter()
            .map(|(negated, term)| {
                parse_value(term, depth + 1).map(|value| (*negated, value))
            })
            .collect();
        if let Some(parsed) = parsed {
            if parsed.iter().all(|(_, value)| is_operator_value(value)) {
                return Some(ChainValue::Sum(parsed));
            }
        }
        // Integration by parts: `x e^x - int e^x dx`, plain terms beside
        // integrals, perhaps with a `+ C`.
        if let Some(parsed) = parts_terms(&terms, depth) {
            return Some(ChainValue::Sum(parsed));
        }
        // A leading derivative over a sum is one derivative only when its
        // body is parenthesized as written; `d/dx (x^2) + 3x` mixes an
        // operator term with a plain term and stays grey.
        if derivative_parts(trimmed).is_some()
            && terms.first().is_some_and(|(_, term)| {
                parse_value(term, depth + 1).is_some_and(|value| {
                    matches!(value, ChainValue::Derivative { .. })
                })
            })
        {
            return None;
        }
    }
    // A lone negated operator value, as in `-int_1^0 x dx`.
    if let [(true, term)] = terms.as_slice() {
        if operator_start(term) {
            let inner = parse_value(term, depth + 1)?;
            return is_operator_value(&inner).then(|| ChainValue::Scaled("-1".to_string(), Box::new(inner)));
        }
    }
    if let Some(limit) = parse_limit_chain(trimmed) {
        return Some(limit);
    }
    if let Some(scaled) = parse_scaled_value(trimmed, depth) {
        return Some(scaled);
    }
    if let Some((var, body)) = derivative_parts(trimmed) {
        let body = body.trim();
        if !body.is_empty() {
            return Some(ChainValue::Derivative {
                var,
                body: body.to_string(),
            });
        }
        return None;
    }
    if let Some(integral) = parse_integral_value(trimmed) {
        return Some(integral);
    }
    parse_expr_value(trimmed)
}

/// The terms of a sum that mixes plain terms with integrals.
fn parts_terms(terms: &[(bool, String)], depth: usize) -> Option<Vec<(bool, ChainValue)>> {
    fn integral(value: &ChainValue) -> bool {
        match value {
            ChainValue::Integral { .. } => true,
            ChainValue::Scaled(_, inner) => integral(inner),
            _ => false,
        }
    }
    let read: Option<Vec<(bool, ChainValue)>> = terms
        .iter()
        .map(|(negated, term)| {
            let value = match term.as_str() {
                "C" | "c" => ChainValue::Expr(term.clone()),
                term => parse_value(term, depth + 1)?,
            };
            let plain = matches!(value, ChainValue::Expr(_) | ChainValue::Eval { .. });
            (plain || integral(&value)).then_some((*negated, value))
        })
        .collect();
    read.filter(|read| read.iter().any(|(_, value)| integral(value)))
}

/// Whether a value carries a calculus operator (possibly scaled or summed).
fn is_operator_value(value: &ChainValue) -> bool {
    match value {
        ChainValue::Limit { .. }
        | ChainValue::Derivative { .. }
        | ChainValue::Integral { .. }
        | ChainValue::Eval { .. } => true,
        ChainValue::Scaled(_, inner) => is_operator_value(inner),
        ChainValue::Sum(terms) => terms.iter().any(|(_, term)| is_operator_value(term)),
        ChainValue::Expr(_) => false,
    }
}

/// The normalized written form of a value, for identity comparison.
fn norm_text(value: &ChainValue) -> String {
    match value {
        ChainValue::Limit { text, .. } => text.trim().to_string(),
        ChainValue::Derivative { var, body } => format!("d/d{var} ({body})"),
        ChainValue::Integral {
            bounds,
            integrand,
            var,
        } => integral_text(bounds.as_ref(), integrand, *var),
        ChainValue::Eval { text, .. } => text.trim().to_string(),
        ChainValue::Scaled(coeff, inner) => {
            format!("({coeff})*({})", norm_text(inner))
        }
        ChainValue::Sum(terms) => {
            let mut out = String::new();
            for (negated, term) in terms {
                if !out.is_empty() {
                    out.push(if *negated { '-' } else { '+' });
                } else if *negated {
                    out.push('-');
                }
                out.push_str(&norm_text(term));
            }
            out
        }
        ChainValue::Expr(text) => text.trim().to_string(),
    }
}

/// The written form of an integral value in one spelling the lane reads.
fn integral_text(bounds: Option<&(String, String)>, integrand: &str, var: char) -> String {
    match bounds {
        Some((lo, hi)) => format!("int_{lo}^{hi} ({integrand}) d{var}"),
        None => format!("int ({integrand}) d{var}"),
    }
}

/// Reads one bare written value (a whole line or one chain element).
pub fn value_of(text: &str) -> Option<ChainValue> {
    let trimmed = text.trim();
    if trimmed.is_empty() || trimmed.len() > MAX_VALUE_BYTES {
        return None;
    }
    match split_top_equals(trimmed) {
        Some(parts) if parts.len() == 1 => parse_value(trimmed, 0),
        _ => None,
    }
}

/// Whether a line is a bare calculus question: one operator value and no
/// equals sign, as in `lim_{x->3} (x^2-9)/(x-3)` or `int (x^2 + 1) dx`.
pub fn is_bare_chain_question(text: &str) -> bool {
    value_of(text).is_some_and(|value| {
        !matches!(value, ChainValue::Expr(_)) && is_operator_value(&value)
    })
}

/// Whether a line is a bare constant arithmetic value, as in `3 + 4*2`.
/// Such a line has no equals sign and no variable, so no other lane
/// takes it as a question; a following `= ...` line may still continue
/// it, and the derivation caller checks that before seeding a chain.
pub fn is_arithmetic_value(text: &str) -> bool {
    matches!(value_of(text), Some(ChainValue::Expr(ref body))
        if parse(body).is_ok_and(|expr| expr.constant().is_some()))
}

/// Whether the first working line after `index` continues a chain with
/// `= ...`, skipping substitution context lines.
pub fn chain_continues_after(lines: &[&str], index: usize, ctx: &ChainContext) -> bool {
    (index + 1..lines.len())
        .find(|&between| !ctx.is_context_line(lines[between]))
        .is_some_and(|next| is_chain_continuation(lines[next]))
}

/// Whether `= 12` is the value of the `A = 2*6` right above it, where the two
/// are that.
pub fn repeats_sum(above: &str, line: &str) -> Option<bool> {
    let number = |text: &str| {
        let plain = text.len() <= 128 && !text.contains(|c: char| c.is_alphabetic() || c == '=');
        parse(text).ok().filter(|_| plain)?.constant()
    };
    let (left, sum) = above.split_once('=')?;
    let mut name = left.trim().chars();
    let named = name.next().is_some_and(char::is_alphabetic) && name.next().is_none();
    let unworked = sum.trim().trim_start_matches('-').contains(['+', '-', '*', '/', '^']);
    let said = line.trim().strip_prefix('=').filter(|_| named && unworked)?;
    Some(number(sum)? == number(said)?)
}

/// The right side of a plain one-equals line, as the value a following
/// `= ...` line goes on from: `f'(x) = 2x + 2` then `= 2(x + 1)`.
pub fn carried_value(text: &str) -> Option<ChainValue> {
    let parts = split_top_equals(text.trim())?;
    let [left, right] = parts.as_slice() else {
        return None;
    };
    if left.is_empty() {
        return None;
    }
    parse_value(right, 0).filter(|value| matches!(value, ChainValue::Expr(_)))
}

/// Whether a continuation speaks of the same letters as the value it goes
/// on from. `y = 2x + 1` then `= 7` is `x` filled in, not a false step.
pub fn same_letters(from: &ChainValue, rest: &str) -> bool {
    let letters = |text: &str| -> Vec<char> { ('a'..='z').filter(|v| *v != 'e' && names_var(text, *v)).collect() };
    let of = letters(&norm_text(from));
    split_top_equals(rest.trim()).is_some_and(|parts| parts.iter().all(|part| letters(part) == of))
}

/// Whether a line under a question only prepares its answer: a letter or a
/// rate named, a partial fraction set up, a part of the question written
/// another way, or an identity. An equation to solve is work of its own.
pub fn is_side_note(question: &str, line: &str) -> bool {
    let Some((left, right)) = split_exact_equality(line) else { return false };
    let name: Vec<char> = left.chars().filter(|c| !matches!(c, ' ' | '\'' | '(' | ')')).collect();
    let identity = || {
        let value = value_of(left)?;
        let claim = continuation_claim(&value, &value, right, &ChainContext::default()).0;
        matches!(claim, ChainVerdict::Right | ChainVerdict::DomainOnly(_)).then_some(())
    };
    matches!(name[..], [a] | ['d', a, '/', 'd', _] if a.is_ascii_alphabetic())
        || parse_partial_context(line, None).is_some()
        || question.replace(' ', "").contains(&left.replace(' ', ""))
        || identity().is_some()
}

/// Whether line `at` gives a letter of the formula above it, as `x = 3` does
/// under `y = 2x + 1`: `= ...` then goes on with the formula. And a bare
/// number has no other way to be written.
pub fn fills_in(lines: &[&str], at: usize) -> bool {
    let parts = |at: usize| split_exact_equality(lines[at]).map(|(left, right)| (left.trim(), right.trim()));
    let letter = |name: &str| name.chars().next().filter(|c| c.is_alphabetic() && name.chars().count() == 1);
    let Some((Some(given), value)) = parts(at).map(|(name, value)| (letter(name), value)) else { return false };
    let number = |at: usize| parts(at).is_some_and(|(name, value)| letter(name).is_some() && is_arithmetic_value(value));
    let formula = || (0..at).rev().find(|&above| !number(above));
    value.parse::<f64>().is_ok()
        || formula().is_some_and(|above| match parts(above) {
            Some((name, rule)) => (letter(name).is_some() || name.ends_with(')')) && rule.contains(given),
            None => lines[above].contains(given),
        })
}

/// Whether a line carries several equals signs, or an operator on both
/// sides of one, in the chain reading. Plain multi-equals lines keep the
/// equation lanes' reading.
pub fn is_chain_claim(text: &str) -> bool {
    let Some(parts) = split_top_equals(text.trim()) else {
        return false;
    };
    if parts.len() < 2 {
        return false;
    }
    let values: Option<Vec<ChainValue>> =
        parts.iter().map(|part| parse_value(part, 0)).collect();
    let Some(values) = values else {
        return false;
    };
    let any_operator = values.iter().any(is_operator_value);
    if !any_operator {
        return false;
    }
    if values.len() >= 3 {
        return true;
    }
    let both_operator = values.iter().all(is_operator_value);
    let either_eval = values
        .iter()
        .any(|value| matches!(value, ChainValue::Eval { .. }));
    both_operator || either_eval
}

/// Whether a line continues a chain: it starts with `=` and what follows
/// reads as one or more chain values.
pub fn is_chain_continuation(text: &str) -> bool {
    let Some(rest) = text.trim().strip_prefix('=') else {
        return false;
    };
    let rest = rest.trim();
    if rest.is_empty() || rest.starts_with('=') {
        return false;
    }
    match split_top_equals(rest) {
        Some(parts) => parts.iter().all(|part| parse_value(part, 0).is_some()),
        None => false,
    }
}

/// One link's outcome before chain aggregation.
#[derive(Clone, Debug)]
enum Link {
    Right,
    DomainOnly(Box<TrigEvidence>),
    Wrong(Counterexample),
    Grey,
}

/// The constant coefficient of a value (one unless scaled) and the value
/// under any scaling.
fn unscale(value: &ChainValue) -> (Option<Rational>, &ChainValue) {
    let mut coeff = Rational::ONE;
    let mut current = value;
    loop {
        match current {
            ChainValue::Scaled(text, inner) => {
                let Some(step) = parse(text).ok().and_then(|expr| expr.constant()) else {
                    return (Some(coeff), current);
                };
                match coeff.times(step) {
                    Some(next) => coeff = next,
                    None => return (None, current),
                }
                current = inner;
            }
            _ => return (Some(coeff), current),
        }
    }
}

/// The written coefficient of a scaled value as a rational, when exact.
fn coeff_rational(value: &ChainValue) -> Option<Rational> {
    unscale(value).0
}

/// Whether two bounds are proved equal, proved different, or unknown.
/// Different is reported only when both bounds read exactly and differ.
fn bound_compare(left: &str, right: &str) -> Option<bool> {
    if let (Ok(a), Ok(b)) = (parse(left), parse(right)) {
        if let (Some(av), Some(bv)) = (a.constant(), b.constant()) {
            return Some(av == bv);
        }
        return Some(a == b);
    }
    if left.trim() == right.trim() {
        return Some(true);
    }
    None
}

/// Whether two bound pairs are proved equal or proved different.
fn bounds_compare(
    left: &(String, String),
    right: &(String, String),
) -> Option<bool> {
    let lo = bound_compare(&left.0, &right.0)?;
    let hi = bound_compare(&left.1, &right.1)?;
    Some(lo && hi)
}

/// Both bounds as exact rationals, when both read as constants.
fn bounds_rational(bounds: &(String, String)) -> Option<(Rational, Rational)> {
    Some((
        parse(&bounds.0).ok()?.constant()?,
        parse(&bounds.1).ok()?.constant()?,
    ))
}

/// Whether two written values are the same value as written.
fn same_value(left: &ChainValue, right: &ChainValue) -> bool {
    if norm_text(left) == norm_text(right) {
        return true;
    }
    match (left, right) {
        (
            ChainValue::Limit {
                var: va,
                target: ta,
                body: ba,
                ..
            },
            ChainValue::Limit {
                var: vb,
                target: tb,
                body: bb,
                ..
            },
        ) => {
            va == vb
                && matches!(
                    (parse_limit_target(ta), parse_limit_target(tb)),
                    (Ok(a), Ok(b)) if a == b
                )
                && matches!((parse(ba), parse(bb)), (Ok(a), Ok(b)) if a == b)
        }
        (
            ChainValue::Derivative { var: va, body: ba },
            ChainValue::Derivative { var: vb, body: bb },
        ) => {
            va == vb
                && matches!((parse(ba), parse(bb)), (Ok(a), Ok(b)) if a == b)
        }
        (
            ChainValue::Integral {
                bounds: ba,
                integrand: ia,
                var: va,
            },
            ChainValue::Integral {
                bounds: bb,
                integrand: ib,
                var: vb,
            },
        ) => {
            va == vb
                && ba.as_ref().zip(bb.as_ref()).map_or(ba.is_none() && bb.is_none(), |(a, b)| {
                    bounds_compare(a, b) == Some(true)
                })
                && matches!(
                    (parse(&normalize_var(ia, *va)), parse(&normalize_var(ib, *vb))),
                    (Ok(a), Ok(b)) if a == b
                )
        }
        (
            ChainValue::Eval {
                inner: ia,
                lo: la,
                hi: ha,
                ..
            },
            ChainValue::Eval {
                inner: ib,
                lo: lb,
                hi: hb,
                ..
            },
        ) => {
            bound_compare(la, lb) == Some(true)
                && bound_compare(ha, hb) == Some(true)
                && matches!((parse(ia), parse(ib)), (Ok(a), Ok(b)) if a == b)
        }
        (ChainValue::Scaled(_ca, ia), ChainValue::Scaled(_cb, ib)) => {
            coeff_rational(left) == coeff_rational(right)
                && coeff_rational(left).is_some()
                && same_value(ia, ib)
        }
        (ChainValue::Sum(a), ChainValue::Sum(b)) => {
            a.len() == b.len()
                && a.iter().zip(b.iter()).all(|((na, va), (nb, vb))| {
                    na == nb && same_value(va, vb)
                })
        }
        (ChainValue::Expr(a), ChainValue::Expr(b)) => {
            matches!((parse(a), parse(b)), (Ok(x), Ok(y)) if x == y)
        }
        _ => false,
    }
}

/// Reads an integrand in its own variable as an `x` expression text.
pub(super) fn normalize_var(text: &str, var: char) -> String {
    if var == 'x' {
        text.to_string()
    } else {
        substitute_var(text, var, "x")
    }
}

/// A synthetic two-sided claim within the size bound, when it fits.
fn synthetic(left: &str, right: &str) -> Option<String> {
    let claim = format!("{} = {}", left.trim(), right.trim());
    (claim.len() <= MAX_SYNTHETIC).then_some(claim)
}

/// An exact rational in a spelling the parser reads.
fn rat_text(value: Rational) -> String {
    let num = value.numer();
    let den = value.denom();
    if den == 1 {
        num.to_string()
    } else {
        format!("({num})/({den})")
    }
}

/// A polynomial in a spelling the parser reads, or `None` when empty.
fn render_poly(poly: &Polynomial) -> Option<String> {
    if poly.is_zero() {
        return Some("0".to_string());
    }
    let degree = poly.degree()?;
    let mut terms: Vec<String> = Vec::new();
    for power in (0..=degree).rev() {
        let coeff = poly.coeff(power);
        if coeff.is_zero() {
            continue;
        }
        let term = if power == 0 {
            format!("({})", rat_text(coeff))
        } else if coeff == Rational::ONE {
            format!("x^{power}")
        } else {
            format!("({})*(x^{power})", rat_text(coeff))
        };
        terms.push(term);
    }
    if terms.is_empty() {
        return Some("0".to_string());
    }
    Some(terms.join("+"))
}

/// A rational function in a spelling the parser reads.
fn render_rational(function: &RationalFunction) -> Option<String> {
    if function.denominator.is_zero() {
        return None;
    }
    let numerator = render_poly(&function.numerator)?;
    if function.denominator == Polynomial::constant(Rational::ONE) {
        return Some(numerator);
    }
    let denominator = render_poly(&function.denominator)?;
    Some(format!("({numerator})/({denominator})"))
}

/// The exact derivative of a rational written body, rendered as plain
/// text for a synthetic derivative claim. `None` beyond the rational lane.
fn rendered_derivative(body: &str) -> Option<String> {
    let expression = parse(body).ok()?;
    let function = RationalFunction::from_expr(&expression).ok()?;
    let derivative = function.derivative().ok()?;
    render_rational(&derivative)
}

/// An exact value a lane decides for one side of a chain.
#[derive(Clone, Debug)]
#[allow(clippy::large_enum_variant)]
enum Known {
    Limit {
        value: LimitValue,
        continuity: Continuity,
    },
    Algebraic(Algebraic),
}

impl Known {
    /// A value in a free letter, whose spelling says nothing about its size.
    fn is_symbolic(&self) -> bool {
        matches!(self, Known::Limit { value: LimitValue::Symbolic(_), .. })
    }

    fn limit_value(&self) -> Option<LimitValue> {
        match self {
            Known::Limit { value, .. } => Some(*value),
            Known::Algebraic(value) => value
                .rational()
                .map(LimitValue::Finite),
        }
    }
}

/// A written limit body with a trailing top-level `/1` removed: the
/// same body, in the plainer spelling some lane paths read.
fn strip_div_one(body: &str) -> Option<String> {
    let body = body.trim();
    if !body.ends_with("/1") {
        return None;
    }
    // The division must stand at the top level, not inside brackets.
    let chars: Vec<char> = body.chars().collect();
    let mut depth = 0i32;
    let mut slash = None;
    for (index, c) in chars.iter().enumerate() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '/' if depth == 0 => slash = Some(index),
            _ => {}
        }
    }
    let at = slash?;
    let prefix: String = chars[..at].iter().collect();
    let prefix = prefix.trim();
    if prefix.is_empty() {
        None
    } else {
        Some(prefix.to_string())
    }
}

/// One synthetic limit claim through the limit lane, retrying once with
/// a trailing `/1` removed from the body (as L'Hôpital working writes
/// `cos(x)/1`) when the lane refuses the written spelling.
fn limit_decided(text: &str, claimed: &str) -> Option<LimitClaim> {
    let claim = synthetic(text, claimed)?;
    if let Ok(decided) = limit_claim(&claim) {
        return Some(decided);
    }
    let ChainValue::Limit { body, .. } = parse_limit_chain(text)? else {
        return None;
    };
    let stripped = strip_div_one(&body)?;
    let head = text.trim().strip_suffix(body.trim())?;
    let retried = synthetic(&format!("{head}{stripped}"), claimed)?;
    limit_claim(&retried).ok()
}

/// The exact actual limit of a written limit, read from the limit lane
/// with a dummy claimed value. `None` when the lane does not decide.
fn known_limit(text: &str) -> Option<(LimitValue, Continuity)> {
    let decided = limit_decided(text, "0")?;
    Some((decided.actual, decided.continuity))
}

/// Renders a parsed expression back to a written form the lanes read,
/// within a node budget. `None` beyond the budget or outside the forms
/// listed here.
fn render_expr(expr: &Expr, depth: usize, budget: &mut usize) -> Option<String> {
    if depth > 32 || *budget == 0 {
        return None;
    }
    *budget -= 1;
    let rendered = match expr {
        Expr::Number(value) => rat_text(*value),
        Expr::X => "x".to_string(),
        Expr::Pi => "pi".to_string(),
        Expr::E => "e".to_string(),
        Expr::Neg(inner) => format!("-({})", render_expr(inner, depth + 1, budget)?),
        Expr::Add(a, b) => format!(
            "({})+({})",
            render_expr(a, depth + 1, budget)?,
            render_expr(b, depth + 1, budget)?
        ),
        Expr::Sub(a, b) => format!(
            "({})-({})",
            render_expr(a, depth + 1, budget)?,
            render_expr(b, depth + 1, budget)?
        ),
        Expr::Mul(a, b) => format!(
            "({})*({})",
            render_expr(a, depth + 1, budget)?,
            render_expr(b, depth + 1, budget)?
        ),
        Expr::Div(a, b) => format!(
            "({})/({})",
            render_expr(a, depth + 1, budget)?,
            render_expr(b, depth + 1, budget)?
        ),
        Expr::Pow(base, by) => format!(
            "({})^{by}",
            render_expr(base, depth + 1, budget)?
        ),
        Expr::Exp(base, by) => format!(
            "({})^({})",
            render_expr(base, depth + 1, budget)?,
            render_expr(by, depth + 1, budget)?
        ),
        Expr::Sin(inner) => format!("sin({})", render_expr(inner, depth + 1, budget)?),
        Expr::Cos(inner) => format!("cos({})", render_expr(inner, depth + 1, budget)?),
        Expr::Sqrt(inner) => format!("sqrt({})", render_expr(inner, depth + 1, budget)?),
        Expr::Log { base, arg } if **base == Expr::E => {
            format!("ln({})", render_expr(arg, depth + 1, budget)?)
        }
        _ => return None,
    };
    Some(rendered)
}

/// The exact value of a parsed body at one rational point, when a lane
/// decides it (rational evaluation or a trig-lane value).
fn exact_at(expr: &Expr, at: Rational) -> Option<Algebraic> {
    let mut budget = 256usize;
    let text = render_expr(expr, 0, &mut budget)?;
    eval_at(&text, &rat_text(at))
}

/// Whether a parsed body is continuous at one rational point, form by
/// form: constants, sums and products of continuous forms, quotients
/// whose denominator is exactly nonzero there, integer powers, sine,
/// cosine and arctangent of continuous forms, `e` powers, and `ln` or
/// `sqrt` of a form exactly positive there. Anything else is grey.
fn continuous_at(expr: &Expr, at: Rational, depth: usize) -> bool {
    if depth > 64 {
        return false;
    }
    let nonzero = |inner: &Expr| {
        exact_at(inner, at).is_some_and(|value| value != Algebraic::ZERO)
    };
    let positive_rational = |inner: &Expr| {
        exact_at(inner, at)
            .and_then(|value| value.rational())
            .is_some_and(|value| value.numer() > 0)
    };
    match expr {
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => true,
        Expr::Neg(inner) => continuous_at(inner, at, depth + 1),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => {
            continuous_at(a, at, depth + 1) && continuous_at(b, at, depth + 1)
        }
        Expr::Div(a, b) => {
            continuous_at(a, at, depth + 1)
                && continuous_at(b, at, depth + 1)
                && nonzero(b)
        }
        Expr::Pow(base, by) => {
            continuous_at(base, at, depth + 1) && (*by >= 0 || nonzero(base))
        }
        Expr::Exp(base, by) => {
            **base == Expr::E && continuous_at(by, at, depth + 1)
        }
        Expr::Sin(inner) | Expr::Cos(inner) | Expr::Atan(inner) => {
            continuous_at(inner, at, depth + 1)
        }
        Expr::Sqrt(inner) => {
            continuous_at(inner, at, depth + 1) && positive_rational(inner)
        }
        Expr::Log { base, arg } if **base == Expr::E => {
            continuous_at(arg, at, depth + 1) && positive_rational(arg)
        }
        _ => false,
    }
}

/// The exact value of a written limit: the limit lane's decision when
/// it decides, else the point value when the body is proven continuous
/// there form by form and a lane decides the value. `None` otherwise.
fn known_limit_value(text: &str) -> Option<Known> {
    if let Some((value, continuity)) = known_limit(text) {
        return Some(Known::Limit { value, continuity });
    }
    let ChainValue::Limit {
        var, target, body, ..
    } = parse_limit_chain(text)?
    else {
        return None;
    };
    if var != 'x' {
        return None;
    }
    let (_, point, _) = parse_limit_target(&target).ok()?;
    let LimitPoint::Finite(at) = point else {
        return None;
    };
    let expression = parse(&body).ok()?;
    if !continuous_at(&expression, at, 0) {
        return None;
    }
    let value = exact_at(&expression, at)?;
    match value.rational() {
        Some(rational) => Some(Known::Limit {
            value: LimitValue::Finite(rational),
            continuity: Continuity::ContinuousAt(at),
        }),
        None => Some(Known::Algebraic(value)),
    }
}

/// The exact value of a constant trig spelling, read from the trig lane
/// with a dummy claimed value.
fn known_trig(text: &str) -> Option<Algebraic> {
    let claim = synthetic(text, "0")?;
    match trig_claim(&claim) {
        Ok(TrigCheck::Right(TrigProof::Value(value))) => Some(value),
        Ok(TrigCheck::Wrong {
            evidence: TrigEvidence::Value { actual, .. },
        }) => Some(actual),
        _ => None,
    }
}

/// One antiderivative value at one bound, exactly, when a lane decides
/// it: rational functions by exact evaluation, special-angle trig forms
/// by the trig lane.
fn eval_at(inner: &str, bound: &str) -> Option<Algebraic> {
    if let Ok(expression) = parse(inner) {
        if let (Ok(function), Some(at)) = (
            RationalFunction::from_expr(&expression),
            parse(bound).ok().and_then(|expr| expr.constant()),
        ) {
            if let Some(value) = exact_value(&function, at) {
                return Some(Algebraic::from_rat(value));
            }
        }
    }
    let substituted = substitute_var(inner, 'x', &format!("({bound})"));
    known_trig(&substituted)
}

/// The letter an evaluation bracket's bounds stand for: `x`, or the one
/// other letter the inside names.
fn eval_letter(inner: &str) -> Option<char> {
    if names_var(inner, 'x') {
        return Some('x');
    }
    let mut others = ('a'..='z').filter(|var| *var != 'e' && names_var(inner, *var));
    let letter = others.next().unwrap_or('x');
    others.next().is_none().then_some(letter)
}

/// `F(hi) - F(lo)` for an evaluation bracket, exactly, when decided.
fn eval_value(inner: &str, lo: &str, hi: &str) -> Option<Algebraic> {
    let inner = normalize_var(inner, eval_letter(inner)?);
    eval_at(&inner, hi)?.sub(eval_at(&inner, lo)?)
}

/// The exact known value of one side, when a lane decides it outright.
fn known_value(value: &ChainValue, depth: usize) -> Option<Known> {
    if depth > MAX_DEPTH {
        return None;
    }
    match value {
        ChainValue::Limit { text, .. } => known_limit_value(text),
        ChainValue::Eval { inner, lo, hi, .. } => {
            eval_value(inner, lo, hi).map(Known::Algebraic)
        }
        ChainValue::Expr(text) => {
            if let Some(value) = parse(text).ok().and_then(|expr| expr.constant()) {
                return Some(Known::Algebraic(Algebraic::from_rat(value)));
            }
            if has_trig_word(text) {
                known_trig(text).map(Known::Algebraic)
            } else {
                None
            }
        }
        ChainValue::Scaled(_, inner) => {
            let coeff = coeff_rational(value)?;
            let base = known_value(inner, depth + 1)?;
            match base {
                Known::Limit {
                    value: LimitValue::Finite(at),
                    continuity,
                } => coeff.times(at).map(|scaled| Known::Limit {
                    value: LimitValue::Finite(scaled),
                    continuity,
                }),
                Known::Limit { .. } => None,
                Known::Algebraic(at) => at
                    .mul(Algebraic::from_rat(coeff))
                    .map(Known::Algebraic),
            }
        }
        ChainValue::Sum(terms) => {
            let mut knowns: Vec<Known> = Vec::with_capacity(terms.len());
            for (negated, term) in terms {
                let known = known_value(term, depth + 1)?;
                let _ = negated;
                knowns.push(known);
            }
            if knowns.iter().all(|known| {
                matches!(
                    known,
                    Known::Limit {
                        value: LimitValue::Finite(_),
                        ..
                    }
                )
            }) {
                let mut sum = Rational::ZERO;
                for ((negated, _), known) in terms.iter().zip(knowns.iter()) {
                    let Known::Limit {
                        value: LimitValue::Finite(at),
                        ..
                    } = known
                    else {
                        return None;
                    };
                    sum = if *negated {
                        sum.minus(*at)?
                    } else {
                        sum.plus(*at)?
                    };
                }
                return Some(Known::Limit {
                    value: LimitValue::Finite(sum),
                    continuity: Continuity::AtInfinity,
                });
            }
            let mut sum = Algebraic::ZERO;
            for ((negated, _), known) in terms.iter().zip(knowns.iter()) {
                let at = match known {
                    Known::Algebraic(at) => *at,
                    Known::Limit {
                        value: LimitValue::Finite(at),
                        ..
                    } => Algebraic::from_rat(*at),
                    Known::Limit { .. } => return None,
                };
                let at = if *negated { at.neg()? } else { at };
                sum = sum.add(at)?;
            }
            Some(Known::Algebraic(sum))
        }
        ChainValue::Integral { bounds, integrand, var } => {
            let bounds = bounds.as_ref()?;
            let claim = synthetic(
                &integral_text(Some(bounds), &normalize_var(integrand, *var), 'x'),
                "0",
            )?;
            match integral_claim(&claim) {
                Ok(IntegralCheck::Wrong {
                    evidence:
                        IntegralEvidence::Value {
                            actual, claimed: _,
                        },
                }) => Some(Known::Algebraic(Algebraic::from_rat(actual))),
                Ok(
                    IntegralCheck::Antiderivative { .. }
                    | IntegralCheck::Definite
                    | IntegralCheck::Area,
                ) => {
                    Some(Known::Algebraic(Algebraic::from_rat(Rational::ZERO)))
                }
                _ => None,
            }
        }
        ChainValue::Derivative { .. } => None,
    }
}

/// Records a substitution definition (and its `du` line) as used.
fn record_def(ctx: &ChainContext, var: char, used: &mut Vec<usize>) {
    if let Some(def) = ctx.substitution(var) {
        used.push(def.line);
        if let Some(du) = def.du_line {
            used.push(du);
        }
    }
}

/// The written `g'(x)` text for a substitution: the exact rendered
/// derivative when the rational lane decides it, else the `du` the working
/// wrote, once the derivative lane has proven it. With no `du` written, or
/// one the lane cannot judge, the derivative is worked out here. A wrong
/// `du` proves nothing after it.
fn gprime_text(def: &SubstDef) -> Option<String> {
    if let Some(rendered) = rendered_derivative(&def.body) {
        return Some(rendered);
    }
    match def.du_coeff.as_deref().map(|coeff| (coeff, derivative_link('x', &def.body, coeff))) {
        Some((coeff, Link::Right)) => Some(coeff.to_string()),
        Some((_, Link::Wrong(_) | Link::DomainOnly(_))) => None,
        Some((_, Link::Grey)) | None => same::slope(&def.body),
    }
}

/// One bound of `g` evaluated exactly at a written bound.
fn mapped_bound(body: &str, bound: &str) -> Option<Rational> {
    eval_at(body, bound)?.rational()
}

/// An integral value read in the `x` variable: its coefficient, written
/// bounds, `x`-space integrand (the substitution factor included when
/// the differential is another letter), and that letter.
struct XIntegral {
    coeff: Rational,
    bounds: Option<(String, String)>,
    integrand: String,
    var_was: char,
    def_body: Option<String>,
    /// For a changed variable, what must be unbroken over the `x` bounds
    /// for the change to keep the value: the outer form in `x`, and `g`.
    parts: Vec<String>,
}

/// Normalizes a (possibly scaled) integral value to `x` space.
fn normalize_integral(
    value: &ChainValue,
    ctx: &ChainContext,
    used: &mut Vec<usize>,
) -> Option<XIntegral> {
    let (coeff, inner) = unscale(value);
    let coeff = coeff?;
    let ChainValue::Integral {
        bounds,
        integrand,
        var,
    } = inner
    else {
        return None;
    };
    if *var == 'x' {
        return Some(XIntegral {
            coeff,
            bounds: bounds.clone(),
            integrand: integrand.clone(),
            var_was: 'x',
            def_body: None,
            parts: Vec::new(),
        });
    }
    let Some(def) = ctx.substitution(*var) else {
        // The letter of a definite integral is a dummy: any name will do.
        return bounds.is_some().then(|| XIntegral {
            coeff,
            bounds: bounds.clone(),
            integrand: normalize_var(integrand, *var),
            var_was: 'x',
            def_body: None,
            parts: Vec::new(),
        });
    };
    record_def(ctx, *var, used);
    let gp = gprime_text(def)?;
    let substituted = substitute_var(integrand, *var, &format!("({})", def.body));
    Some(XIntegral {
        coeff,
        bounds: bounds.clone(),
        integrand: format!("({substituted})*({gp})"),
        var_was: *var,
        def_body: Some(def.body.clone()),
        parts: vec![substituted, def.body.clone(), gp],
    })
}

/// An `x`-space integrand with its coefficient folded in, as written.
fn folded_integrand(norm: &XIntegral) -> String {
    if norm.coeff == Rational::ONE {
        norm.integrand.clone()
    } else {
        format!("({})*({})", rat_text(norm.coeff), norm.integrand)
    }
}

/// Whether definite bounds match across variables: written bounds when
/// the variables agree, the mapped `x` bounds when they differ. `None`
/// when the match is not decided exactly.
fn bounds_match(
    int_bounds: &(String, String),
    int_var: char,
    other_bounds: &(String, String),
    other_var: char,
    ctx: &ChainContext,
    used: &mut Vec<usize>,
) -> Option<bool> {
    if int_var == other_var {
        return bounds_compare(int_bounds, other_bounds);
    }
    if int_var != 'x' && other_var != 'x' {
        return None;
    }
    let (x_bounds, u_bounds, u_var) = if int_var == 'x' {
        (int_bounds, other_bounds, other_var)
    } else {
        (other_bounds, int_bounds, int_var)
    };
    record_def(ctx, u_var, used);
    let def = ctx.substitution(u_var)?;
    let ends = [
        same::bound_maps(&def.body, &x_bounds.0, &u_bounds.0),
        same::bound_maps(&def.body, &x_bounds.1, &u_bounds.1),
    ];
    if ends.contains(&Some(false)) {
        return Some(false);
    }
    (ends == [Some(true); 2]).then_some(true)
}

/// Mapped bound pairs for a `MethodBounds` counterexample, when exact.
fn method_bounds(
    int_bounds: &(String, String),
    int_var: char,
    other_bounds: &(String, String),
    other_var: char,
    ctx: &ChainContext,
    used: &mut Vec<usize>,
) -> Option<IntegralEvidence> {
    if int_var == other_var {
        let expected = bounds_rational(int_bounds)?;
        let written = bounds_rational(other_bounds)?;
        return Some(IntegralEvidence::MethodBounds {
            expected_lo: expected.0,
            expected_hi: expected.1,
            written_lo: written.0,
            written_hi: written.1,
        });
    }
    let (x_bounds, u_bounds, u_var) = if int_var == 'x' {
        (int_bounds, other_bounds, other_var)
    } else {
        (other_bounds, int_bounds, int_var)
    };
    record_def(ctx, u_var, used);
    let def = ctx.substitution(u_var)?;
    let expected = (
        mapped_bound(&def.body, &x_bounds.0)?,
        mapped_bound(&def.body, &x_bounds.1)?,
    );
    let written = bounds_rational(u_bounds)?;
    Some(IntegralEvidence::MethodBounds {
        expected_lo: expected.0,
        expected_hi: expected.1,
        written_lo: written.0,
        written_hi: written.1,
    })
}

/// The exact derivative of a rational body scaled by a constant,
/// rendered as plain text for a synthetic derivative claim.
fn rendered_derivative_scaled(body: &str, scale: Rational) -> Option<String> {
    let expression = parse(body).ok()?;
    let function = RationalFunction::from_expr(&expression).ok()?;
    let derivative = function.derivative().ok()?;
    if scale == Rational::ONE {
        return render_rational(&derivative);
    }
    let inverse = Rational::ONE.over(scale)?;
    let mut scaled = derivative.clone();
    scaled.numerator = scaled.numerator.divide(inverse).ok()?;
    render_rational(&scaled)
}

/// An integral value against a plain antiderivative text, through the
/// integral lane in `x` space (the substitution factor included when
/// the differential is another letter). Definiteness is dropped here:
/// the antiderivative relation is what is claimed.
fn prove_antiderivative(
    value: &ChainValue,
    claimed: &str,
    ctx: &ChainContext,
    used: &mut Vec<usize>,
) -> Link {
    // `int u^3 du = u^4/4 + C` is a claim about `u` alone.
    if let (Some(coeff), ChainValue::Integral { integrand, var, .. }) = unscale(value) {
        if *var != 'x' && !names_var(claimed, 'x') && !names_var(integrand, 'x') {
            let own = XIntegral {
                coeff,
                bounds: None,
                integrand: normalize_var(integrand, *var),
                var_was: 'x',
                def_body: None,
                parts: Vec::new(),
            };
            let claim = synthetic(
                &integral_text(None, &folded_integrand(&own), 'x'),
                &normalize_var(claimed, *var),
            );
            return claim.map_or(Link::Grey, |claim| integral_link(&claim));
        }
    }
    let Some(norm) = normalize_integral(value, ctx, used) else {
        return Link::Grey;
    };
    // The claimed side may be written in the substituted letter (the
    // integral's own, or another defined one): read it in `x` through
    // the definitions, exactly as the integrand was read.
    let mut claimed_x = claimed.to_string();
    let mut letters: Vec<char> = Vec::new();
    if norm.var_was != 'x' {
        letters.push(norm.var_was);
    }
    for letter in 'a'..='z' {
        if letter != 'x' && !letters.contains(&letter) {
            letters.push(letter);
        }
    }
    for letter in letters {
        if !names_var(&claimed_x, letter) {
            continue;
        }
        if letter == norm.var_was {
            if let Some(body) = &norm.def_body {
                claimed_x = substitute_var(&claimed_x, letter, &format!("({body})"));
            }
            continue;
        }
        record_def(ctx, letter, used);
        if let Some(def) = ctx.substitution(letter) {
            claimed_x = substitute_var(&claimed_x, letter, &format!("({})", def.body));
        }
    }
    let Some(claim) = synthetic(
        &integral_text(None, &folded_integrand(&norm), 'x'),
        &claimed_x,
    ) else {
        return Link::Grey;
    };
    integral_link(&claim)
}

/// An integral value against a plain written value, through the
/// integral lane: definite values keep their written bounds (only the
/// differential letter is renamed to `x`), indefinite values go through
/// the antiderivative reading.
fn prove_integral_plain(
    value: &ChainValue,
    plain: &str,
    ctx: &ChainContext,
    used: &mut Vec<usize>,
) -> Link {
    let (coeff, inner) = unscale(value);
    let ChainValue::Integral {
        bounds,
        integrand,
        var,
    } = inner
    else {
        return Link::Grey;
    };
    if bounds.is_some() {
        let Some(coeff) = coeff else {
            return Link::Grey;
        };
        let renamed = normalize_var(integrand, *var);
        let folded = if coeff == Rational::ONE {
            renamed
        } else {
            format!("({})*({renamed})", rat_text(coeff))
        };
        let Some(claim) = synthetic(
            &integral_text(bounds.as_ref(), &folded, 'x'),
            &normalize_var(plain, *var),
        ) else {
            return Link::Grey;
        };
        return integral_link(&claim);
    }
    prove_antiderivative(value, plain, ctx, used)
}

/// Renames two integrals over the same other letter to `x`: what stands
/// between them is about that letter alone.
fn same_letter(left: &ChainValue, right: &ChainValue) -> Option<(ChainValue, ChainValue)> {
    let (ChainValue::Integral { var: a, .. }, ChainValue::Integral { var: b, .. }) =
        (unscale(left).1, unscale(right).1)
    else {
        return None;
    };
    (a == b && *a != 'x').then(|| (in_x(left), in_x(right)))
}

/// An integral with its own letter written as `x`.
fn in_x(value: &ChainValue) -> ChainValue {
    match value {
        ChainValue::Scaled(k, inner) => ChainValue::Scaled(k.clone(), Box::new(in_x(inner))),
        ChainValue::Integral { bounds, integrand, var } => ChainValue::Integral {
            bounds: bounds.clone(),
            integrand: normalize_var(integrand, *var),
            var: 'x',
        },
        other => other.clone(),
    }
}

/// Two integral values. Indefinite ones are equal when their integrands
/// are, read in `x` with the substitution factor and coefficients.
/// Definite ones are equal when the bounds match as well. Different
/// integrands or bounds do not make two definite integrals different:
/// `int_-1^1 x^2 dx = 2 int_0^1 x^2 dx`. Only their values can do that.
fn prove_integrals(
    left: &ChainValue,
    right: &ChainValue,
    ctx: &ChainContext,
    used: &mut Vec<usize>,
) -> Link {
    if let Some((left, right)) = same_letter(left, right) {
        return prove_integrals(&left, &right, ctx, used);
    }
    let (Some(a), Some(b)) = (
        normalize_integral(left, ctx, used),
        normalize_integral(right, ctx, used),
    ) else {
        return Link::Grey;
    };
    let same = match identity_link(&folded_integrand(&a), &folded_integrand(&b), true) {
        Link::Grey => function_link(&folded_integrand(&a), &folded_integrand(&b)),
        judged => judged,
    };
    let (ab, bb) = match (&a.bounds, &b.bounds) {
        (None, None) => return same,
        (Some(ab), Some(bb)) => (ab, bb),
        _ => return Link::Grey,
    };
    if matches!(same, Link::Right) {
        match bounds_match(ab, a.var_was, bb, b.var_was, ctx, used) {
            Some(true) if unbroken(&a, &b) => return Link::Right,
            Some(false) => {
                if let (Link::Wrong(_), Some(evidence)) = (
                    known_finish(left, right),
                    method_bounds(ab, a.var_was, bb, b.var_was, ctx, used),
                ) {
                    return Link::Wrong(Counterexample::integral(evidence));
                }
            }
            _ => {}
        }
    }
    Link::Grey
}

/// Whether a change of variable between two definite integrals keeps the
/// value: everything is unbroken over the `x` bounds. Nothing to ask when
/// the letter did not change.
fn unbroken(a: &XIntegral, b: &XIntegral) -> bool {
    if a.var_was == b.var_was {
        return true;
    }
    let (x, u) = if a.var_was == 'x' { (a, b) } else { (b, a) };
    let Some((lo, hi)) = &x.bounds else { return false };
    let parts: Vec<&str> = std::iter::once(x.integrand.as_str())
        .chain(u.parts.iter().map(String::as_str))
        .collect();
    x.var_was == 'x' && (whole_between(&parts, lo, hi) || same::unbroken(&parts, lo, hi))
}

/// Two written functions of `x` past the rational and trig lanes.
fn function_link(left: &str, right: &str) -> Link {
    same_link(same::functions(left, right))
}

fn same_link(judged: same::Same) -> Link {
    match judged {
        same::Same::Yes => Link::Right,
        same::Same::No(evidence) => Link::Wrong(Counterexample::integral(evidence)),
        same::Same::Unknown => Link::Grey,
    }
}

/// A definite integral against an evaluation bracket: the bracket's
/// inner form must be an antiderivative of the integrand, the bounds must
/// match, and neither may break anywhere between them.
fn prove_integral_eval(
    integral: &ChainValue,
    eval_inner: &str,
    eval_bounds: &(String, String),
    ctx: &ChainContext,
    used: &mut Vec<usize>,
) -> Link {
    let Some(letter) = eval_letter(eval_inner) else {
        return Link::Grey;
    };
    let (_, ChainValue::Integral { bounds: Some(bounds), var, .. }) = unscale(integral) else {
        return Link::Grey;
    };
    if *var != 'x' && letter == *var {
        let inner = normalize_var(eval_inner, letter);
        return prove_integral_eval(&in_x(integral), &inner, eval_bounds, ctx, used);
    }
    let eval = ChainValue::Eval {
        text: String::new(),
        inner: eval_inner.to_string(),
        lo: eval_bounds.0.clone(),
        hi: eval_bounds.1.clone(),
    };
    match prove_antiderivative(integral, eval_inner, ctx, used) {
        Link::Right => {}
        // The wrong form inside can still come to the right number.
        Link::Wrong(ce) => {
            return match known_finish(integral, &eval) {
                Link::Right => Link::Grey,
                _ => Link::Wrong(ce),
            }
        }
        other => return other,
    }
    match bounds_match(bounds, *var, eval_bounds, letter, ctx, used) {
        Some(true) => {
            let Some(norm) = normalize_integral(integral, ctx, used) else {
                return Link::Grey;
            };
            // Every letter but `x` is read through its definition.
            let in_x = |text: &str, letter: char| match ctx.substitution(letter) {
                Some(def) if letter != 'x' => substitute_var(text, letter, &format!("({})", def.body)),
                _ => text.to_string(),
            };
            let (lo, hi) = if *var == 'x' { bounds } else { eval_bounds };
            let inner = in_x(eval_inner, letter);
            let mut parts = vec![norm.integrand.as_str(), inner.as_str()];
            parts.extend(norm.parts.iter().map(String::as_str));
            if whole_between(&parts, lo, hi) || same::unbroken(&parts, lo, hi) {
                Link::Right
            } else {
                Link::Grey
            }
        }
        Some(false) => {
            match (
                known_finish(integral, &eval),
                method_bounds(bounds, *var, eval_bounds, letter, ctx, used),
            ) {
                (Link::Wrong(_), Some(evidence)) => Link::Wrong(Counterexample::integral(evidence)),
                _ => Link::Grey,
            }
        }
        None => Link::Grey,
    }
}

/// An evaluation bracket against a plain written value: exact endpoint
/// values when a lane decides them, else the symbolic endpoint
/// difference against the written side.
fn prove_eval_plain(
    inner: &str,
    lo: &str,
    hi: &str,
    plain: &str,
) -> Link {
    let plain_algebraic = parse(plain)
        .ok()
        .and_then(|expr| expr.constant())
        .map(Algebraic::from_rat)
        .or_else(|| {
            if has_trig_word(plain) {
                known_trig(plain)
            } else {
                None
            }
        });
    if let (Some(actual), Some(claimed)) =
        (eval_value(inner, lo, hi), plain_algebraic)
    {
        let link = compare_known(
            &Known::Algebraic(actual),
            &Known::Algebraic(claimed),
        );
        if !matches!(link, Link::Grey) {
            return link;
        }
    }
    let Some(letter) = eval_letter(inner) else {
        return Link::Grey;
    };
    let at_hi = substitute_var(inner, letter, &format!("({hi})"));
    let at_lo = substitute_var(inner, letter, &format!("({lo})"));
    let difference = format!("({at_hi})-({at_lo})");
    identity_link(&difference, plain, true)
}

/// Two evaluation brackets: same bounds, and the inner forms differing
/// by a constant (their difference has derivative zero).
fn prove_evals(
    a_inner: &str,
    a_bounds: &(String, String),
    b_inner: &str,
    b_bounds: &(String, String),
) -> Link {
    if bounds_compare(a_bounds, b_bounds) != Some(true)
        || !whole_between(&[a_inner, b_inner], &a_bounds.0, &a_bounds.1)
    {
        return Link::Grey;
    }
    let difference = format!("({a_inner})-({b_inner})");
    match derivative_link('x', &difference, "0") {
        Link::Right => Link::Right,
        _ => Link::Grey,
    }
}

/// Two derivative values with their constant coefficients: the right
/// body rendered through the rational lane and claimed synthetically,
/// or (equal coefficients, trig bodies) the bodies themselves identical
/// by the trig identity lane.
fn prove_derivatives(
    left_var: char,
    left_body: &str,
    left_coeff: Rational,
    right_var: char,
    right_body: &str,
    right_coeff: Rational,
) -> Link {
    if left_coeff.is_zero() || right_coeff.is_zero() {
        return Link::Grey;
    }
    if left_var == 'x' && right_var == 'x' {
        if let Some(ratio) = right_coeff.over(left_coeff) {
            if let Some(rendered) = rendered_derivative_scaled(right_body, ratio) {
                return derivative_link(left_var, left_body, &rendered);
            }
        }
    }
    if left_coeff == right_coeff
        && left_var == 'x'
        && right_var == 'x'
        && (has_trig_word(left_body) || has_trig_word(right_body))
    {
        let Some(claim) = synthetic(
            &format!("({left_body})"),
            &format!("({right_body})"),
        ) else {
            return Link::Grey;
        };
        return match trig_claim(&claim) {
            Ok(TrigCheck::Right(_)) => Link::Right,
            _ => Link::Grey,
        };
    }
    Link::Grey
}

/// A synthetic derivative claim through the derivative lane.
fn derivative_link(var: char, body: &str, claimed: &str) -> Link {
    let Some(claim) = synthetic(&format!("d/d{var} ({body})"), claimed) else {
        return Link::Grey;
    };
    match derivative_claim(&claim) {
        Ok(DerivativeCheck::Right { .. }) => Link::Right,
        Ok(DerivativeCheck::DomainOnly(evidence)) => Link::DomainOnly(evidence),
        Ok(DerivativeCheck::Wrong { evidence }) => {
            Link::Wrong(Counterexample::derivative(evidence))
        }
        Err(_) => Link::Grey,
    }
}

/// A synthetic claim through the integral lane.
fn integral_link(claim: &str) -> Link {
    match integral_claim(claim) {
        Ok(IntegralCheck::Wrong { evidence }) => {
            Link::Wrong(Counterexample::integral(evidence))
        }
        Ok(_) => Link::Right,
        Err(_) => Link::Grey,
    }
}

/// A synthetic claim through the limit lane.
fn limit_link(text: &str, claimed: &str) -> Link {
    match limit_decided(text, claimed) {
        Some(decided) if decided.holds() => Link::Right,
        Some(decided) => Link::Wrong(Counterexample::limit(
            decided.actual,
            decided.claimed,
            decided.continuity,
        )),
        None => Link::Grey,
    }
}

/// A limit with a free letter against what follows it, another limit or an
/// expression in that letter, as on a page of steps.
fn free_limit_link(text: &str, next: &str) -> Link {
    match super::limit_page_step(text, next) {
        Some(step) if step.holds => Link::Right,
        Some(step) => step.counterexample.map_or(Link::Grey, Link::Wrong),
        None => Link::Grey,
    }
}

/// An identity of two plain readings through the identity lane.
/// A domain-only difference is grey when `soft_domain` holds.
fn identity_link(left: &str, right: &str, soft_domain: bool) -> Link {
    if has_trig_word(left) || has_trig_word(right) {
        let Some(claim) = synthetic(&format!("({left})"), &format!("({right})")) else {
            return Link::Grey;
        };
        return match trig_claim(&claim) {
            Ok(TrigCheck::Right(_)) => Link::Right,
            Ok(TrigCheck::Wrong { evidence }) => Link::Wrong(Counterexample::trig(evidence)),
            _ => Link::Grey,
        };
    }
    let (Ok(a), Ok(b)) = (parse(left), parse(right)) else {
        return Link::Grey;
    };
    match check_function_expressions(&a, &b) {
        Ok(Step::Right) => Link::Right,
        Ok(Step::Wrong { counterexample }) => match counterexample.true_elsewhere() {
            Some(_) if soft_domain => Link::Grey,
            Some(evidence) => Link::DomainOnly(evidence),
            None => Link::Wrong(counterexample),
        },
        _ => Link::Grey,
    }
}

/// Compares two exact known values. Equal is proven; different is proven
/// only when the exact difference can be carried as evidence.
fn compare_known(left: &Known, right: &Known) -> Link {
    match (left, right) {
        (
            Known::Algebraic(a),
            Known::Algebraic(b),
        ) => {
            if a == b {
                Link::Right
            } else if let (Some(ar), Some(br)) = (a.rational(), b.rational()) {
                Link::Wrong(Counterexample::numbers(ar, br))
            } else {
                Link::Wrong(Counterexample::trig(TrigEvidence::Value {
                    actual: *a,
                    claimed: *b,
                }))
            }
        }
        _ => {
            let (Some(a_limit), Some(b_limit)) =
                (left.limit_value(), right.limit_value())
            else {
                return Link::Grey;
            };
            if a_limit == b_limit {
                return Link::Right;
            }
            if left.is_symbolic() || right.is_symbolic() {
                return Link::Grey;
            }
            let continuity = match (left, right) {
                (Known::Limit { continuity, .. }, _) => *continuity,
                (_, Known::Limit { continuity, .. }) => *continuity,
                _ => Continuity::AtInfinity,
            };
            Link::Wrong(Counterexample::limit(a_limit, b_limit, continuity))
        }
    }
}

/// The last resort of a link: both sides exactly known and compared.
fn known_finish(left: &ChainValue, right: &ChainValue) -> Link {
    if let (Some(a), Some(b)) = (known_value(left, 0), known_value(right, 0)) {
        return compare_known(&a, &b);
    }
    let (Some(a), Some(b)) = (number(left, 0), number(right, 0)) else {
        return Link::Grey;
    };
    let written = match right {
        ChainValue::Expr(text) => Some(text.as_str()),
        _ => None,
    };
    same_link(same::numbers(&a, &b, written))
}

/// The last resort of a link with a sum in it. Indefinite integrals are the
/// same when their slopes are: that is what `+ C` leaves free.
fn sum_finish(left: &ChainValue, right: &ChainValue, ctx: &ChainContext, used: &mut Vec<usize>) -> Link {
    if !(indefinite(left) || indefinite(right)) {
        return known_finish(left, right);
    }
    let (Some(a), Some(b)) = (slope(left, ctx, used, 0), slope(right, ctx, used, 0)) else {
        return Link::Grey;
    };
    match same::functions(&b, &a) {
        same::Same::Yes => Link::Right,
        same::Same::No(IntegralEvidence::MethodSymbolic { expected, claimed }) => {
            let evidence = DerivativeEvidence::Symbolic { expected, claimed };
            Link::Wrong(Counterexample::integral(IntegralEvidence::Antiderivative(evidence)))
        }
        _ => Link::Grey,
    }
}

fn indefinite(value: &ChainValue) -> bool {
    match value {
        ChainValue::Integral { bounds, .. } => bounds.is_none(),
        ChainValue::Scaled(_, inner) => indefinite(inner),
        ChainValue::Sum(terms) => terms.iter().any(|(_, term)| indefinite(term)),
        _ => false,
    }
}

/// The derivative in `x` of a side that is settled up to a constant.
fn slope(value: &ChainValue, ctx: &ChainContext, used: &mut Vec<usize>, depth: usize) -> Option<String> {
    if depth > MAX_DEPTH {
        return None;
    }
    match value {
        ChainValue::Expr(text) if matches!(text.trim(), "C" | "c") => Some("0".to_string()),
        ChainValue::Expr(text) => same::slope(&ctx.unfolded(&strip_family(text).0, used)),
        ChainValue::Integral { bounds: None, .. } => {
            let read = normalize_integral(value, ctx, used)?;
            Some(ctx.unfolded(&folded_integrand(&read), used))
        }
        ChainValue::Scaled(k, inner) => Some(format!("({k})*({})", slope(inner, ctx, used, depth + 1)?)),
        ChainValue::Sum(terms) => {
            let mut sum = String::from("0");
            for (negated, term) in terms {
                let sign = if *negated { '-' } else { '+' };
                sum.push_str(&format!("{sign}({})", slope(term, ctx, used, depth + 1)?));
            }
            Some(sum)
        }
        _ => None,
    }
}

/// The exact number a side comes to, as an expression: `e^4/2 - 1/2`.
fn number(value: &ChainValue, depth: usize) -> Option<Expr> {
    if depth > MAX_DEPTH {
        return None;
    }
    match value {
        ChainValue::Expr(text) => parse(text).ok().filter(|e| !e.names_x()),
        ChainValue::Eval { inner, lo, hi, .. } => {
            same::bracket_value(&normalize_var(inner, eval_letter(inner)?), lo, hi)
        }
        ChainValue::Integral { bounds: Some((lo, hi)), integrand, var } => {
            same::integral_value(&normalize_var(integrand, *var), lo, hi)
        }
        ChainValue::Scaled(k, inner) => {
            let k = parse(k).ok().filter(|k| !k.names_x())?;
            Some(Expr::Mul(Box::new(k), Box::new(number(inner, depth + 1)?)))
        }
        ChainValue::Sum(terms) => {
            let mut sum = Expr::Number(Rational::ZERO);
            for (negated, term) in terms {
                let (sum_so_far, term) = (Box::new(sum), Box::new(number(term, depth + 1)?));
                sum = if *negated { Expr::Sub(sum_so_far, term) } else { Expr::Add(sum_so_far, term) };
            }
            Some(sum)
        }
        _ => None,
    }
}

/// Joins one signed summand text with its constant coefficient.
fn summand(negated: bool, coeff: Rational, body: &str, first: bool) -> String {
    let core = if coeff == Rational::ONE {
        format!("({body})")
    } else {
        format!("({})*({body})", rat_text(coeff))
    };
    if first {
        if negated {
            format!("-{core}")
        } else {
            core
        }
    } else if negated {
        format!("-{core}")
    } else {
        format!("+{core}")
    }
}

/// A sum of derivative terms joined into one derivative value.
fn joined_derivative(terms: &[(bool, ChainValue)]) -> Option<ChainValue> {
    let mut var = None;
    let mut joined = String::new();
    for (index, (negated, term)) in terms.iter().enumerate() {
        let (coeff, inner) = unscale(term);
        let coeff = coeff?;
        let ChainValue::Derivative { var: term_var, body } = inner else {
            return None;
        };
        match var {
            None => var = Some(*term_var),
            Some(written) if written == *term_var => {}
            Some(_) => return None,
        }
        joined.push_str(&summand(*negated, coeff, body, index == 0));
    }
    Some(ChainValue::Derivative {
        var: var?,
        body: joined,
    })
}

/// A sum of integral terms (one differential variable, one bound pair)
/// joined into one integral value.
fn joined_integral(terms: &[(bool, ChainValue)]) -> Option<ChainValue> {
    let mut var = None;
    let mut bounds: Option<Option<(String, String)>> = None;
    let mut joined = String::new();
    for (index, (negated, term)) in terms.iter().enumerate() {
        let (coeff, inner) = unscale(term);
        let coeff = coeff?;
        let ChainValue::Integral {
            bounds: term_bounds,
            integrand,
            var: term_var,
        } = inner
        else {
            return None;
        };
        match var {
            None => var = Some(*term_var),
            Some(written) if written == *term_var => {}
            Some(_) => return None,
        }
        match &bounds {
            None => bounds = Some(term_bounds.clone()),
            Some(Some(written)) => {
                let Some(current) = term_bounds else {
                    return None;
                };
                if bounds_compare(written, current) != Some(true) {
                    return None;
                }
            }
            Some(None) => {
                if term_bounds.is_some() {
                    return None;
                }
            }
        }
        joined.push_str(&summand(*negated, coeff, integrand, index == 0));
    }
    Some(ChainValue::Integral {
        bounds: bounds?,
        integrand: joined,
        var: var?,
    })
}

/// `k [F]` written as `[k F]`, when a constant stands in front.
fn folded(value: &ChainValue) -> Option<ChainValue> {
    let (Some(k), ChainValue::Eval { inner, lo, hi, .. }) = unscale(value) else {
        return None;
    };
    (k != Rational::ONE).then(|| {
        let inner = format!("({})*({inner})", rat_text(k));
        ChainValue::Eval { text: format!("[{inner}]_{{{lo}}}^{{{hi}}}"), inner, lo: lo.clone(), hi: hi.clone() }
    })
}

/// Proves (or disproves) one equals link between two written values,
/// handing each reading to the existing exact lanes.
fn prove_equal(
    left: &ChainValue,
    right: &ChainValue,
    ctx: &ChainContext,
    used: &mut Vec<usize>,
    depth: usize,
) -> Link {
    if depth > 24 {
        return Link::Grey;
    }
    if same_value(left, right) {
        return Link::Right;
    }
    if let Some((a, b)) = folded(left).zip(Some(right.clone())).or_else(|| Some((left.clone(), folded(right)?))) {
        return prove_equal(&a, &b, ctx, used, depth + 1);
    }
    let (left_coeff, left_inner) = unscale(left);
    let (right_coeff, right_inner) = unscale(right);
    // Sums split first: derivative and integral sums join into one
    // operator value, then the pair rules below decide.
    let left_sum = matches!(left_inner, ChainValue::Sum(_));
    let right_sum = matches!(right_inner, ChainValue::Sum(_));
    if left_sum || right_sum {
        if left_coeff != Some(Rational::ONE) || right_coeff != Some(Rational::ONE) {
            return sum_finish(left, right, ctx, used);
        }
        let joined_left = match left_inner {
            ChainValue::Sum(terms) => joined_derivative(terms),
            _ => None,
        };
        let joined_right = match right_inner {
            ChainValue::Sum(terms) => joined_derivative(terms),
            _ => None,
        };
        if joined_left.is_some() || joined_right.is_some() {
            let joined_left = joined_left.unwrap_or_else(|| left.clone());
            let joined_right = joined_right.unwrap_or_else(|| right.clone());
            let link = prove_equal(&joined_left, &joined_right, ctx, used, depth + 1);
            if !matches!(link, Link::Grey) {
                return link;
            }
            return sum_finish(left, right, ctx, used);
        }
        let joined_left = match left_inner {
            ChainValue::Sum(terms) => joined_integral(terms),
            _ => None,
        };
        let joined_right = match right_inner {
            ChainValue::Sum(terms) => joined_integral(terms),
            _ => None,
        };
        if joined_left.is_some() || joined_right.is_some() {
            let joined_left = joined_left.unwrap_or_else(|| left.clone());
            let joined_right = joined_right.unwrap_or_else(|| right.clone());
            let link = prove_equal(&joined_left, &joined_right, ctx, used, depth + 1);
            if !matches!(link, Link::Grey) {
                return link;
            }
            return sum_finish(left, right, ctx, used);
        }
        if let (ChainValue::Sum(a), ChainValue::Sum(b)) = (left_inner, right_inner) {
            if a.len() == b.len()
                && a.iter().zip(b.iter()).all(|((na, _), (nb, _))| !na && !nb)
            {
                // Term by term can only prove it: the same terms in another
                // order are still the same sum.
                let mut domain = None;
                for ((_, av), (_, bv)) in a.iter().zip(b.iter()) {
                    match prove_equal(av, bv, ctx, used, depth + 1) {
                        Link::Right => {}
                        Link::DomainOnly(ev) => domain = domain.or(Some(ev)),
                        _ => return sum_finish(left, right, ctx, used),
                    }
                }
                return domain.map_or(Link::Right, Link::DomainOnly);
            }
        }
        return sum_finish(left, right, ctx, used);
    }
    let (Some(left_coeff), Some(right_coeff)) = (left_coeff, right_coeff) else {
        return known_finish(left, right);
    };
    let unit = |coeff: Rational| coeff == Rational::ONE;
    let link = match (left_inner, right_inner) {
        (
            ChainValue::Limit { text: a_text, .. },
            ChainValue::Limit { text: b_text, .. },
        ) if unit(left_coeff) && unit(right_coeff) => {
            let step = super::limit_page_step(a_text, b_text);
            match (known_limit_value(a_text), known_limit_value(b_text)) {
                (Some(ka), Some(kb)) if !ka.is_symbolic() && !kb.is_symbolic() => match compare_known(&ka, &kb) {
                    // One value, but not by a step that leads there.
                    Link::Right if step.is_some_and(|step| !step.holds) => return Link::Grey,
                    link => link,
                },
                _ if step.as_ref().is_some_and(|step| !step.holds && step.counterexample.is_none()) => return Link::Grey,
                _ => free_limit_link(a_text, b_text),
            }
        }
        (ChainValue::Limit { text, .. }, ChainValue::Expr(plain))
            if unit(left_coeff) && unit(right_coeff) =>
        {
            if parse_limit_value(plain).is_ok() {
                limit_link(text, plain)
            } else {
                free_limit_link(text, plain)
            }
        }
        (ChainValue::Expr(plain), ChainValue::Limit { text, .. })
            if unit(left_coeff) && unit(right_coeff) =>
        {
            if parse_limit_value(plain).is_ok() {
                limit_link(text, plain)
            } else {
                free_limit_link(text, plain)
            }
        }
        (
            ChainValue::Derivative { var: va, body: ba },
            ChainValue::Derivative { var: vb, body: bb },
        ) => prove_derivatives(*va, ba, left_coeff, *vb, bb, right_coeff),
        (
            ChainValue::Derivative { var, body },
            ChainValue::Expr(plain),
        ) => {
            if left_coeff.is_zero() || right_coeff.is_zero() {
                Link::Grey
            } else if unit(left_coeff) {
                derivative_link(*var, body, plain)
            } else {
                derivative_link(
                    *var,
                    body,
                    &format!("({plain})/({})", rat_text(left_coeff)),
                )
            }
        }
        (
            ChainValue::Expr(plain),
            ChainValue::Derivative { var, body },
        ) => {
            if left_coeff.is_zero() || right_coeff.is_zero() {
                Link::Grey
            } else if unit(right_coeff) {
                derivative_link(*var, body, plain)
            } else {
                derivative_link(
                    *var,
                    body,
                    &format!("({plain})/({})", rat_text(right_coeff)),
                )
            }
        }
        (ChainValue::Integral { .. }, ChainValue::Integral { .. }) => {
            prove_integrals(left, right, ctx, used)
        }
        (ChainValue::Integral { .. }, ChainValue::Expr(plain)) => {
            prove_integral_plain(left, plain, ctx, used)
        }
        (ChainValue::Expr(plain), ChainValue::Integral { .. }) => {
            prove_integral_plain(right, plain, ctx, used)
        }
        (
            ChainValue::Integral { .. },
            ChainValue::Eval {
                inner, lo, hi, ..
            },
        ) => {
            // The right number from the wrong form inside is not a proof.
            return prove_integral_eval(left, inner, &(lo.clone(), hi.clone()), ctx, used);
        }
        (
            ChainValue::Eval {
                inner, lo, hi, ..
            },
            ChainValue::Integral { .. },
        ) => {
            // The right number from the wrong form inside is not a proof.
            return prove_integral_eval(right, inner, &(lo.clone(), hi.clone()), ctx, used);
        }
        (
            ChainValue::Eval { inner, lo, hi, .. },
            ChainValue::Expr(plain),
        ) if unit(left_coeff) && unit(right_coeff) => {
            prove_eval_plain(inner, lo, hi, plain)
        }
        (
            ChainValue::Expr(plain),
            ChainValue::Eval { inner, lo, hi, .. },
        ) if unit(left_coeff) && unit(right_coeff) => {
            prove_eval_plain(inner, lo, hi, plain)
        }
        (
            ChainValue::Eval {
                inner: ia,
                lo: la,
                hi: ha,
                ..
            },
            ChainValue::Eval {
                inner: ib,
                lo: lb,
                hi: hb,
                ..
            },
        ) if unit(left_coeff) && unit(right_coeff) => {
            prove_evals(ia, &(la.clone(), ha.clone()), ib, &(lb.clone(), hb.clone()))
        }
        (ChainValue::Expr(a_text), ChainValue::Expr(b_text))
            if unit(left_coeff) && unit(right_coeff) =>
        {
            prove_expr_pair(a_text, b_text)
        }
        _ => Link::Grey,
    };
    if matches!(link, Link::Grey) {
        known_finish(left, right)
    } else {
        link
    }
}

/// Two plain values: the trig identity lane when either carries a trig
/// word, exact constants when neither names `x`, else the identity lane
/// (a domain-only difference with a constant side stays grey).
fn prove_expr_pair(left: &str, right: &str) -> Link {
    if has_trig_word(left) || has_trig_word(right) {
        let Some(claim) = synthetic(left, right) else {
            return Link::Grey;
        };
        return match trig_claim(&claim) {
            Ok(TrigCheck::Right(_)) => Link::Right,
            Ok(TrigCheck::DomainOnly(evidence)) => Link::DomainOnly(evidence),
            Ok(TrigCheck::Wrong { evidence }) => {
                Link::Wrong(Counterexample::trig(evidence))
            }
            Err(_) => Link::Grey,
        };
    }
    let left_const = parse(left).ok().and_then(|expr| expr.constant());
    let right_const = parse(right).ok().and_then(|expr| expr.constant());
    if let (Some(a), Some(b)) = (left_const, right_const) {
        return if a == b {
            Link::Right
        } else {
            Link::Wrong(Counterexample::numbers(a, b))
        };
    }
    let soft_domain = names_var(left, 'x') != names_var(right, 'x');
    identity_link(left, right, soft_domain)
}

/// Aggregates link outcomes over one chain: red when any link is proven
/// false, green only when every link is proven, yellow when every link
/// is proven with one domain-only, else grey.
fn aggregate(links: Vec<Link>) -> ChainVerdict {
    let mut domain_only = None;
    let mut grey = false;
    for link in links {
        match link {
            Link::Wrong(ce) => return ChainVerdict::Wrong(ce),
            Link::DomainOnly(ev) => {
                if domain_only.is_none() {
                    domain_only = Some(ev);
                }
            }
            Link::Grey => grey = true,
            Link::Right => {}
        }
    }
    if grey {
        return ChainVerdict::Grey(StepError::NoCounterexample);
    }
    match domain_only {
        Some(evidence) => ChainVerdict::DomainOnly(evidence),
        None => ChainVerdict::Right,
    }
}

/// Sorts and deduplicates the definition lines a verdict used.
fn finish_used(mut used: Vec<usize>) -> Vec<usize> {
    used.sort_unstable();
    used.dedup();
    used
}

/// The written values of one equals-joined line, when every element
/// reads as a chain value.
pub fn chain_elements(text: &str) -> Option<Vec<ChainValue>> {
    let parts = split_top_equals(text.trim())?;
    parts.iter().map(|part| parse_value(part, 0)).collect()
}

/// Judges one written chain line (several values joined by equals signs)
/// on its own, with the derivation's substitution context. Returns the
/// verdict and the context lines it depended on.
pub fn chain_claim(text: &str, ctx: &ChainContext) -> (ChainVerdict, Vec<usize>) {
    let Some(parts) = split_top_equals(text.trim()) else {
        return (ChainVerdict::Grey(StepError::MixedForms), Vec::new());
    };
    let values: Option<Vec<ChainValue>> =
        parts.iter().map(|part| parse_value(part, 0)).collect();
    let Some(values) = values else {
        return (ChainVerdict::Grey(StepError::MixedForms), Vec::new());
    };
    if values.len() < 2 {
        return (ChainVerdict::Grey(StepError::MixedForms), Vec::new());
    }
    let mut used: Vec<usize> = Vec::new();
    let links: Vec<Link> = values
        .windows(2)
        .map(|pair| prove_equal(&pair[0], &pair[1], ctx, &mut used, 0))
        .collect();
    (aggregate(links), finish_used(used))
}

/// Judges a continuation (the text after a leading `=`) against both the
/// chain's question value and its last proven value. Direct-to-question
/// is tried first; a proven stepwise reading agrees with it whenever
/// both are decided, and any conflict stays grey. Returns the verdict,
/// the context lines used, and the last written value.
pub fn continuation_claim(
    question: &ChainValue,
    last: &ChainValue,
    rest: &str,
    ctx: &ChainContext,
) -> (ChainVerdict, Vec<usize>, Option<ChainValue>) {
    let Some(parts) = split_top_equals(rest.trim()) else {
        return (
            ChainVerdict::Grey(StepError::MixedForms),
            Vec::new(),
            None,
        );
    };
    let values: Option<Vec<ChainValue>> =
        parts.iter().map(|part| parse_value(part, 0)).collect();
    let Some(values) = values else {
        return (
            ChainVerdict::Grey(StepError::MixedForms),
            Vec::new(),
            None,
        );
    };
    let mut used: Vec<usize> = Vec::new();
    let mut direct_links = vec![prove_equal(question, &values[0], ctx, &mut used, 0)];
    for pair in values.windows(2) {
        direct_links.push(prove_equal(&pair[0], &pair[1], ctx, &mut used, 0));
    }
    let direct = aggregate(direct_links);
    let verdict = if same_value(question, last) {
        direct
    } else {
        let mut step_links = vec![prove_equal(last, &values[0], ctx, &mut used, 0)];
        for pair in values.windows(2) {
            step_links.push(prove_equal(&pair[0], &pair[1], ctx, &mut used, 0));
        }
        let stepwise = aggregate(step_links);
        match (&direct, &stepwise) {
            (ChainVerdict::Right | ChainVerdict::DomainOnly(_), ChainVerdict::Wrong(_))
            | (ChainVerdict::Wrong(_), ChainVerdict::Right | ChainVerdict::DomainOnly(_)) => {
                ChainVerdict::Grey(StepError::NoCounterexample)
            }
            (ChainVerdict::Right, _) | (_, ChainVerdict::Right) => ChainVerdict::Right,
            (ChainVerdict::Wrong(_), _) => direct,
            (_, ChainVerdict::Wrong(_)) => stepwise,
            (ChainVerdict::DomainOnly(_), _) => direct,
            (_, ChainVerdict::DomainOnly(_)) => stepwise,
            _ => ChainVerdict::Grey(StepError::NoCounterexample),
        }
    };
    (verdict, finish_used(used), values.last().cloned())
}

/// Judges a `du = ... dx` line against its `u = g(x)` definition through
/// the derivative lane. The definition line is one the caller lists as a
/// dependency of a wrong verdict.
pub fn du_step(line: &str, ctx: &ChainContext) -> ChainVerdict {
    let Some((var, true, coeff)) = substitution_shape(line) else {
        return ChainVerdict::Grey(StepError::NoContext);
    };
    let Some(def) = ctx.substitution(var) else {
        return ChainVerdict::Grey(StepError::NoContext);
    };
    match derivative_link('x', &def.body, &coeff) {
        Link::Right => ChainVerdict::Right,
        Link::Wrong(ce) => ChainVerdict::Wrong(ce),
        Link::DomainOnly(evidence) => ChainVerdict::DomainOnly(evidence),
        Link::Grey => ChainVerdict::Grey(StepError::UnsupportedDerivative),
    }
}

/// The pair step behind [`crate::math::check_step`] hints: a continuation
/// judged against the previous line's first and last values, or a chain
/// line judged on its own. No substitution context stands in a pair.
pub fn step(previous: &str, current: &str) -> Step {
    let ctx = ChainContext::default();
    let verdict = if is_chain_continuation(current) {
        let rest = current.trim().strip_prefix('=').unwrap_or_default();
        let previous_parts = split_top_equals(previous.trim());
        let first = previous_parts
            .as_ref()
            .and_then(|parts| parts.first())
            .and_then(|part| parse_value(part, 0));
        let last = previous_parts
            .as_ref()
            .and_then(|parts| parts.last())
            .and_then(|part| parse_value(part, 0));
        match (first, last) {
            (Some(first), Some(last)) => {
                continuation_claim(&first, &last, rest, &ctx).0
            }
            _ => ChainVerdict::Grey(StepError::NoContext),
        }
    } else if is_chain_claim(current) {
        if is_matrix_claim(previous) || is_vector_claim(previous) {
            return Step::Unsupported(StepError::MixedForms);
        }
        chain_claim(current, &ctx).0
    } else {
        ChainVerdict::Grey(StepError::MixedForms)
    };
    match verdict {
        ChainVerdict::Right => Step::Right,
        // A pair step reports equality wherever both sides are defined,
        // as the trig identity lane does.
        ChainVerdict::DomainOnly(_) => Step::Right,
        ChainVerdict::Wrong(counterexample) => Step::Wrong { counterexample },
        ChainVerdict::Grey(error) => Step::Unsupported(error),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_parse_in_their_written_spellings() {
        assert!(matches!(
            value_of("lim_{x->3} (x^2-9)/(x-3)"),
            Some(ChainValue::Limit { var: 'x', .. })
        ));
        assert!(matches!(
            value_of("d/dx (x^2 + 3x)"),
            Some(ChainValue::Derivative { var: 'x', .. })
        ));
        // Attached bounds need the full written shape: `2x` after `int`
        // is the integrand's start, never a bound.
        assert!(matches!(
            value_of("int 2x (x^2+1)^3 dx"),
            Some(ChainValue::Integral { bounds: None, var: 'x', .. })
        ));
        assert!(matches!(
            value_of("int_0^2 x^2 dx"),
            Some(ChainValue::Integral { bounds: Some(ref lo), .. }) if lo.0 == "0" && lo.1 == "2"
        ));
        assert!(matches!(
            value_of("int_{0}^{2} x^2 dx"),
            Some(ChainValue::Integral { bounds: Some(ref lo), .. }) if lo.0 == "0" && lo.1 == "2"
        ));
        for eval in ["[x^3/3]_0^2", "x^3/3|_0^2", "[x^3/3]_{0}^{2}"] {
            assert!(matches!(
                value_of(eval),
                Some(ChainValue::Eval { ref lo, ref hi, .. }) if lo == "0" && hi == "2"
            ), "{eval}");
        }
        // A plain value with an equals sign is not one bare value.
        assert!(value_of("x = 3").is_none());
        assert!(value_of("").is_none());
    }

    #[test]
    fn rendered_integrals_parse_back() {
        for (bounds, integrand, var) in [
            (None, "x^2 + 1", 'x'),
            (Some(("0".to_string(), "2".to_string())), "x^2", 'x'),
            (None, "u^3", 'u'),
        ] {
            let text = integral_text(bounds.as_ref(), integrand, var);
            assert!(matches!(
                value_of(&text),
                Some(ChainValue::Integral { var: v, .. }) if v == var
            ), "{text}");
        }
    }

    #[test]
    fn only_chain_shapes_claim_the_chain_reading() {
        // Ordinary single claims keep their own lanes.
        assert!(!is_chain_claim("lim_{x->0} sin(x)/x = 1"));
        assert!(!is_chain_claim("d/dx (x^2) = 2x"));
        assert!(!is_chain_claim("int x dx = x^2/2 + C"));
        assert!(!is_chain_claim("x = 3"));
        assert!(!is_chain_claim("x = x = x"));
        // Operator forms and evaluation brackets are chain claims.
        assert!(is_chain_claim("d/dx (x^2) = d/dx (x^2)"));
        assert!(is_chain_claim("int_0^2 x^2 dx = [x^3/3]_0^2"));
        assert!(is_chain_claim("lim_{x->0} sin(x)/x = lim_{x->0} cos(x)/1 = 1"));
        assert!(is_chain_claim("int_0^2 x^2 dx = 8/3 - 0 = 8/3"));
    }

    #[test]
    fn continuations_start_with_one_equals_sign() {
        assert!(is_chain_continuation("= 6"));
        assert!(is_chain_continuation("= lim_{x->3} (x+3)"));
        assert!(!is_chain_continuation("6"));
        assert!(!is_chain_continuation("="));
        assert!(!is_chain_continuation("== 6"));
    }

    #[test]
    fn substitution_shapes_and_differential_letters() {
        assert_eq!(
            substitution_shape("u = x^2 + 1"),
            Some(('u', false, "x^2 + 1".to_string()))
        );
        assert_eq!(
            substitution_shape("du = 2x dx"),
            Some(('u', true, "2x".to_string()))
        );
        // `x` itself is never a substitution variable.
        assert!(substitution_shape("x = 3").is_none());
        assert_eq!(differential_letters("int u^3 du"), vec!['u']);
        assert_eq!(differential_letters("d/dx (x^2)"), Vec::<char>::new());
        assert_eq!(differential_letters("du = 2x dx"), vec!['u']);
    }

    #[test]
    fn only_used_differentials_read_as_substitutions() {
        // A curve definition is not a substitution: `y` is never a
        // differential here.
        let ctx = ChainContext::new(&["y = x^2 + 2x", "y = x(x+2)"]);
        assert!(ctx.substitution('y').is_none());
        assert!(!ctx.is_context_line("y = x^2 + 2x"));
        // In worked substitution the letter is used as a differential.
        let ctx = ChainContext::new(&[
            "u = x^2 + 1",
            "du = 2x dx",
            "int 2x (x^2+1)^3 dx = int u^3 du",
        ]);
        assert!(ctx.substitution('u').is_some());
        assert!(ctx.is_context_line("u = x^2 + 1"));
        assert!(ctx.is_context_line("du = 2x dx"));
    }

    #[test]
    fn arithmetic_values_are_constant_expressions() {
        assert!(is_arithmetic_value("3 + 4*2"));
        assert!(!is_arithmetic_value("(x+1)^2 - 1"));
        assert!(!is_arithmetic_value("x = 3"));
    }
}
