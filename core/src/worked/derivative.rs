//! Derivatives, from `d/dx (...)` or a function and its `dy/dx`.
//!
//! The rule is written in the open where the checker proves the pieces:
//! a sum split into `d/dx` parts, a constant taken out, then the rule
//! applied with each part already worked out. Where those pieces stay
//! grey the steps fall back to the rule's direct result, then to the
//! answer alone. Every candidate is checked against the whole page
//! here, so a grey intermediate simply drops out.

use super::gather::{gathered, hidden_power, Roots};
use super::{settled, Step, MAX_STEPS};
use crate::check::check;
use crate::insight::{diff, norm, rat_text, render_expr, render_nice, render_poly, simp};
use crate::math::{const_value, names_var, no_value_at, parse, substitute_var, Expr, Polynomial, Rational, RationalFunction};

/// The steps from the last line of `page` to the answer.
pub(super) fn plan(page: &[&str], wrong: Option<&str>) -> Option<Vec<Step>> {
    if tangent_asked(page, wrong) {
        return tangent(page, wrong);
    }
    // `f'(x) = 0`: solve it, whether it stands on the page or was attempted.
    if let Some(lhs) = wrong.and_then(zero_lhs) {
        if let Some(ask) = parse_ask(lhs) {
            if let Some(steps) = critical_steps(page, &ask, page.len()) {
                return Some(steps);
            }
        }
    }
    let last = page.last()?.trim();
    if let Some(lhs) = zero_lhs(last) {
        if let Some(ask) = parse_ask(lhs) {
            if let Some(steps) = critical_steps(page, &ask, page.len() - 1) {
                return Some(steps);
            }
        }
    }
    // A words-only last line after `f'(x) = 0` (a second derivative test
    // ask) still takes the solve steps from that line.
    if !last.contains('=') {
        for (index, line) in page.iter().enumerate().rev() {
            if let Some(lhs) = zero_lhs(line) {
                if let Some(ask) = parse_ask(lhs) {
                    if let Some(steps) = critical_steps(page, &ask, index) {
                        return Some(steps);
                    }
                }
            }
        }
    }
    // `f'(c)` over an interval: the mean value theorem. A bare interval
    // last line: extremes on the closed interval. `L(x)`: linear
    // approximation at the stated point.
    if mean_value_asked(page) {
        return mean_value_steps(page);
    }
    if interval_of(last).is_some() {
        return interval_steps(page);
    }
    if let Some(letter) = linear_ask(last) {
        let _ = letter;
        return linear_steps(page, page.len() - 1);
    }
    // A pending claim, or a bare `d/dx (...)` question, is the ask.
    if let Some(mut ask) = pending_ask(last).or_else(|| bare_ask(last)) {
        // A bare derivative ask under a stated point (`y = x^2`, `x = 3`,
        // `dy/dx`) asks for the value there.
        if split_eq_top(last).is_none() {
            let point = match &ask.kind {
                Kind::Named(named) if named.order == 1 && named.point.is_none() => {
                    stated_point(page, named.ind, page.len() - 1).map(|point| {
                        (named.name, named.order, named.arg_var, named.ind, point)
                    })
                }
                _ => None,
            };
            if let Some((name, order, arg_var, ind, point)) = point {
                ask.kind = Kind::Named(Box::new(Named { name, order, arg_var, ind, point: Some(point) }));
            }
        }
        return work(page, &ask, page.len() - 1);
    }
    if last.contains('=') {
        // A finished line: only a wrong attempt under it can ask, or a
        // value still to put in after a point was stated.
        if let Some(wrong) = wrong {
            if let Some(ask) = attempt_ask(wrong) {
                return work(page, &ask, page.len());
            }
            return None;
        }
        return value_after_point(page);
    }
    // No equals sign and no ask in the line itself.
    if let Some(wrong) = wrong {
        if let Some(ask) = attempt_ask(wrong) {
            return work(page, &ask, page.len());
        }
    }
    None
}

/// Work one ask out: the steps are already in the writer's notation and
/// letter, worked in `x` underneath and named back.
fn work(page: &[&str], ask: &Ask, ask_at: usize) -> Option<Vec<Step>> {
    match &ask.kind {
        Kind::Dx { body, letter } => {
            let body_x = renamed(body, *letter)?;
            if let Some(steps) = ftc_steps(page, &ask.lhs, &body_x, *letter) {
                return Some(steps);
            }
            let expr = parse_shallow(&body_x)?;
            first_steps(page, &ask.lhs, &expr, *letter, true, None)
        }
        Kind::Dx2 { body, letter } => {
            let body_x = renamed(body, *letter)?;
            let expr = parse_shallow(&body_x)?;
            let first = diff_of(&expr)?;
            let second = diff_of(&first)?;
            let first_text = final_texts(&first, false).into_iter().next()?;
            let second_text = final_texts(&second, false).into_iter().next()?;
            let first_lhs = format!("d/d{letter} ({body})");
            let step1 = named_step(&first_lhs, &first_text, classify(&expr), *letter);
            let second_lhs = format!("d/d{letter} ({})", named_text(&first_text, *letter));
            let step2 = named_step(&second_lhs, &second_text, "Differentiate again.", *letter);
            pick(page, vec![vec![step1.clone(), step2.clone()], vec![step2]])
        }
        Kind::Named(named) => {
            let def = find_def(page, named.name, ask_at)?;
            let letter = def.letter;
            let body_x = renamed(&def.body, letter)?;
            if named.order == 1 {
                if let Some(steps) = ftc_steps(page, &ask.lhs, &body_x, letter) {
                    return Some(steps);
                }
            }
            let expr = parse_shallow(&body_x)?;
            if named.order == 0 {
                match &named.point {
                    Some(point) => function_value_steps(page, &ask.lhs, &expr, letter, point),
                    None => None,
                }
            } else if named.order == 2 {
                second_steps(page, ask, named, &def, &expr, ask_at)
            } else if let Some(point) = &named.point {
                value_steps(page, ask, named, &def, &expr, point, ask_at)
            } else {
                first_steps(page, &ask.lhs, &expr, letter, false, Some(named.name))
            }
        }
    }
}

/// `int_a^b f(t) dt` read apart: lower limit, upper limit,
/// integrand, dummy letter.
fn parse_integral(text: &str) -> Option<(String, String, String, char)> {
    fn limit(rest: &str, braced: bool, stop_at_caret: bool) -> Option<(String, &str)> {
        let rest = rest.trim_start();
        if braced {
            let inner = rest.strip_prefix('{')?;
            let mut depth = 1i32;
            for (i, c) in inner.char_indices() {
                match c {
                    '{' => depth += 1,
                    '}' => {
                        depth -= 1;
                        if depth == 0 {
                            return Some((inner[..i].trim().to_string(), &inner[i + 1..]));
                        }
                    }
                    _ => {}
                }
            }
            None
        } else {
            let mut end = rest.find(char::is_whitespace).unwrap_or(rest.len());
            if stop_at_caret {
                end = end.min(rest.find('^').unwrap_or(rest.len()));
            }
            if end == 0 {
                None
            } else {
                Some((rest[..end].trim().to_string(), &rest[end..]))
            }
        }
    }
    let text = text.trim();
    let rest = text
        .strip_prefix("int")
        .or_else(|| text.strip_prefix('∫'))?
        .trim_start();
    let (lower, rest) = match rest.strip_prefix('_') {
        Some(r) => limit(r, r.trim_start().starts_with('{'), true)?,
        None => ("0".to_string(), rest),
    };
    let rest = rest.trim_start().strip_prefix('^')?;
    let (upper, rest) = limit(rest, rest.trim_start().starts_with('{'), false)?;
    let tail = rest.trim();
    let (integrand, dummy) = match tail.strip_suffix(|c: char| c.is_ascii_alphabetic()) {
        Some(without) if without.ends_with('d') => {
            let dummy = tail.chars().last()?;
            (without[..without.len() - 1].trim_end().to_string(), dummy)
        }
        _ => (tail.to_string(), 'x'),
    };
    if integrand.is_empty() {
        return None;
    }
    Some((lower, upper, integrand, dummy))
}

/// Differentiate an integral with a moving limit. The integrand at
/// the limit, times the limit's derivative, with the chain rule
/// spelled out when the limit itself moves.
fn ftc_steps(page: &[&str], lhs: &str, body_x: &str, letter: char) -> Option<Vec<Step>> {
    let (lower_text, upper_text, integrand_text, dummy) = parse_integral(body_x)?;
    let lower = parse_shallow(&lower_text)?;
    let upper = parse_shallow(&upper_text)?;
    let integrand_x = if dummy == 'x' {
        integrand_text
    } else {
        substitute_var(&integrand_text, dummy, "x")
    };
    let integrand = parse_shallow(&integrand_x)?;
    // (integrand at the limit, the limit's derivative, negated?)
    let mut parts: Vec<(Expr, Expr, bool)> = Vec::new();
    if has_x(&upper) {
        parts.push((subst_expr_with(&integrand, &upper), diff_of(&upper)?, false));
    }
    if has_x(&lower) {
        parts.push((subst_expr_with(&integrand, &lower), diff_of(&lower)?, true));
    }
    if parts.is_empty() {
        return None;
    }
    if parts.len() == 1 && !parts[0].2 && is_one(&parts[0].1) {
        let outer_text = dress(&render_expr(&parts[0].0), false);
        let step = named_step(lhs, &outer_text, "Fundamental theorem of calculus.", letter);
        return pick(page, vec![vec![step]]);
    }
    let mut text1 = String::new();
    let mut why1 = "Fundamental theorem of calculus.".to_string();
    for (at, (outer, dg, neg)) in parts.iter().enumerate() {
        let outer_text = render_expr(outer);
        let dg_text = render_expr(dg);
        let core = chain_text(&outer_text, &dg_text);
        let piece = if *neg { format!("-{core}") } else { core };
        if at == 0 {
            text1 = piece;
            if parts.len() == 1 {
                let inner = if *neg { &lower } else { &upper };
                why1 = chain_why(inner, &dg_text);
            }
        } else if let Some(stripped) = piece.strip_prefix('-') {
            text1 = format!("{text1} - {stripped}");
        } else {
            text1 = format!("{text1} + {piece}");
        }
    }
    let mut total = num(Rational::ZERO);
    for (outer, dg, neg) in &parts {
        let term = mk_mul(dg.clone(), outer.clone());
        total = if *neg { mk_sub(total, term) } else { mk_add(total, term) };
    }
    let final_text = final_texts(&total, false)
        .into_iter()
        .next()
        .unwrap_or_else(|| dress(&render_expr(&combine_numbers(&reorder(&total))), false));
    let step1 = named_step(lhs, &text1, &why1, letter);
    let step2 = named_step(lhs, &final_text, "Put the factors in order.", letter);
    let step2_chain = named_step(lhs, &final_text, &why1, letter);
    pick(page, vec![
        vec![step1.clone(), step2],
        vec![step2_chain],
        vec![step1],
    ])
}

fn is_one(e: &Expr) -> bool {
    matches!(e, Expr::Number(r) if r.numer() == r.denom())
}

/// `expr` with every `x` replaced by `replacement`.
fn subst_expr_with(expr: &Expr, replacement: &Expr) -> Expr {
    match expr {
        Expr::X => replacement.clone(),
        Expr::Number(_) | Expr::Pi | Expr::E => expr.clone(),
        Expr::Neg(a) => Expr::Neg(Box::new(subst_expr_with(a, replacement))),
        Expr::Add(a, b) => Expr::Add(
            Box::new(subst_expr_with(a, replacement)),
            Box::new(subst_expr_with(b, replacement)),
        ),
        Expr::Sub(a, b) => Expr::Sub(
            Box::new(subst_expr_with(a, replacement)),
            Box::new(subst_expr_with(b, replacement)),
        ),
        Expr::Mul(a, b) => Expr::Mul(
            Box::new(subst_expr_with(a, replacement)),
            Box::new(subst_expr_with(b, replacement)),
        ),
        Expr::Div(a, b) => Expr::Div(
            Box::new(subst_expr_with(a, replacement)),
            Box::new(subst_expr_with(b, replacement)),
        ),
        Expr::Pow(a, n) => Expr::Pow(Box::new(subst_expr_with(a, replacement)), *n),
        Expr::Exp(a, b) => Expr::Exp(
            Box::new(subst_expr_with(a, replacement)),
            Box::new(subst_expr_with(b, replacement)),
        ),
        Expr::Sqrt(a) => Expr::Sqrt(Box::new(subst_expr_with(a, replacement))),
        Expr::Abs(a) => Expr::Abs(Box::new(subst_expr_with(a, replacement))),
        Expr::Log { base, arg } => Expr::Log {
            base: Box::new(subst_expr_with(base, replacement)),
            arg: Box::new(subst_expr_with(arg, replacement)),
        },
        Expr::Sin(a) => Expr::Sin(Box::new(subst_expr_with(a, replacement))),
        Expr::Cos(a) => Expr::Cos(Box::new(subst_expr_with(a, replacement))),
        Expr::Tan(a) => Expr::Tan(Box::new(subst_expr_with(a, replacement))),
        Expr::Sec(a) => Expr::Sec(Box::new(subst_expr_with(a, replacement))),
        Expr::Csc(a) => Expr::Csc(Box::new(subst_expr_with(a, replacement))),
        Expr::Cot(a) => Expr::Cot(Box::new(subst_expr_with(a, replacement))),
        Expr::Asin(a) => Expr::Asin(Box::new(subst_expr_with(a, replacement))),
        Expr::Acos(a) => Expr::Acos(Box::new(subst_expr_with(a, replacement))),
        Expr::Atan(a) => Expr::Atan(Box::new(subst_expr_with(a, replacement))),
        Expr::Angle(a, u) => Expr::Angle(Box::new(subst_expr_with(a, replacement)), *u),
    }
}

/// `outer * inner` with the brackets off a plain inner derivative,
/// and no `* 1` at all: `cos(x^2) * 2x`, not `cos(x^2) * (2x)`.
fn chain_text(outer: &str, dg: &str) -> String {
    if dg == "1" {
        return outer.to_string();
    }
    let plain = !dg.starts_with('-')
        && !dg.contains('+')
        && !dg.contains('*')
        && !dg.contains(" - ");
    if plain {
        format!("{outer} * {dg}")
    } else {
        format!("{outer} * ({dg})")
    }
}

/// The body rewritten in `x`, or nothing when it is not one-letter work.
fn renamed(body: &str, letter: char) -> Option<String> {
    if letter == 'x' {
        Some(body.to_string())
    } else if letter == 'e' || letter == 'i' {
        None
    } else {
        let out = substitute_var(body, letter, "x");
        (!names_var(&out, letter)).then_some(out)
    }
}

/// Parse with a depth bound, so bracket soup refuses cheaply.
fn parse_shallow(text: &str) -> Option<Expr> {
    let mut depth = 0i32;
    for c in text.chars() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            _ => {}
        }
        if !(0..=60).contains(&depth) {
            return None;
        }
    }
    if let Ok(expr) = parse(text) {
        return Some(expr);
    }
    // `x^sin(x)` as written: the parser wants the exponent bracketed.
    parse(&bracket_func_exponents(text)).ok()
}

/// Brackets around a function-call exponent: `x^sin(x)` to `x^(sin(x))`.
fn bracket_func_exponents(text: &str) -> String {
    const FUNCS: [&str; 19] = [
        "arcsin", "arccos", "arctan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "sin", "cos", "tan",
        "sec", "csc", "cot", "ln", "log", "sqrt", "abs",
    ];
    let chars: Vec<char> = text.chars().collect();
    let mut out: Vec<char> = Vec::with_capacity(chars.len() + 4);
    let mut i = 0;
    while i < chars.len() {
        out.push(chars[i]);
        if chars[i] == '^' {
            let start = i + 1;
            let mut end = start;
            while end < chars.len() && chars[end].is_ascii_alphabetic() {
                end += 1;
            }
            let name: String = chars[start..end].iter().collect();
            if FUNCS.contains(&name.as_str()) && end < chars.len() && chars[end] == '(' {
                let mut depth = 0i32;
                let mut j = end;
                while j < chars.len() {
                    match chars[j] {
                        '(' => depth += 1,
                        ')' => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        _ => {}
                    }
                    j += 1;
                }
                if j < chars.len() && depth == 0 {
                    out.push('(');
                    out.extend_from_slice(&chars[start..=j]);
                    out.push(')');
                    i = j + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    out.into_iter().collect()
}

/// The last `<letter> = <number>` line before `before`, as written.
fn stated_point(page: &[&str], letter: char, before: usize) -> Option<(String, Rational)> {
    for line in page.iter().take(before.min(page.len())).rev() {
        let Some((lhs, rhs)) = split_eq_top(line) else { continue };
        if lhs.trim().len() == 1 && lhs.trim().starts_with(letter) {
            if let Some(value) = parse(rhs.trim()).ok().and_then(|e| e.constant()) {
                return Some((rhs.trim().to_string(), value));
            }
        }
    }
    None
}

// ---- what is being asked ----

/// One ask: the left side as the writer put it, and what it means.
struct Ask {
    lhs: String,
    kind: Kind,
}

enum Kind {
    Dx { body: String, letter: char },
    Dx2 { body: String, letter: char },
    Named(Box<Named>),
}

struct Named {
    name: char,
    order: u8,
    /// The letter in the brackets, when they hold one letter.
    arg_var: Option<char>,
    /// A number in the brackets, with its written text.
    point: Option<(String, Rational)>,
    /// The letter after the second `d` in `dy/dx`.
    ind: char,
}

/// A pending claim: `f'(x) =` with nothing after the equals sign.
fn pending_ask(last: &str) -> Option<Ask> {
    let (lhs, rhs) = split_eq_top(last)?;
    if !rhs.trim().is_empty() {
        return None;
    }
    parse_ask(lhs.trim())
}

/// A bare ask with no equals sign: `d/dx (x^2 + 3x)`.
fn bare_ask(last: &str) -> Option<Ask> {
    if split_eq_top(last).is_some() {
        return None;
    }
    parse_ask(last)
}

/// The ask inside a wrong line written under a function.
fn attempt_ask(wrong: &str) -> Option<Ask> {
    let text = wrong.trim();
    match split_eq_top(text) {
        Some((lhs, _)) => parse_ask(lhs.trim()),
        None => parse_ask(text),
    }
}

/// The first top-level equals sign of a line, as its two sides.
fn split_eq_top(line: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    for (i, c) in line.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '=' if depth == 0 && !line[..i].ends_with(['<', '>', '!']) => {
                return Some((&line[..i], &line[i + 1..]));
            }
            _ => {}
        }
        if depth < 0 {
            return None;
        }
    }
    None
}

/// Read a derivative left side: `d/dx (...)`, `f'(x)`, `dy/dx`, `y''`.
fn parse_ask(lhs: &str) -> Option<Ask> {
    let compact: String = lhs.chars().filter(|c| !c.is_whitespace()).collect();
    if let Some(ask) = dx_ask(lhs, &compact) {
        return Some(ask);
    }
    if let Some(ask) = dx2_ask(lhs, &compact) {
        return Some(ask);
    }
    named_ask(lhs, &compact).map(|named| Ask { lhs: lhs.trim().to_string(), kind: Kind::Named(Box::new(named)) })
}

/// `d/dx` and its bracketed spellings, with the body it acts on.
fn dx_ask(lhs: &str, compact: &str) -> Option<Ask> {
    let (letter, rest) = dx_prefix(compact)?;
    if rest.is_empty() {
        return None;
    }
    let body = original_body(lhs, letter).unwrap_or_else(|| {
        match rest.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
            Some(inner) if spans_parens(rest) => inner.to_string(),
            _ => rest.to_string(),
        }
    });
    if body.is_empty() {
        return None;
    }
    Some(Ask { lhs: lhs.trim().to_string(), kind: Kind::Dx { body, letter } })
}

/// The variable of a `d/d<letter>` opening, and what follows it.
fn dx_prefix(compact: &str) -> Option<(char, &str)> {
    for prefix in ["((d)/(dx))", "((d)/(d", "\\frac{d}{dx}", "\\frac{d}{d", "(d/dx)", "(d/d"] {
        if let Some(rest) = compact.strip_prefix(prefix) {
            // The short forms carry one more letter: `(d/dt`, `((d)/(dt)`.
            if prefix.ends_with("/d") || prefix.ends_with("(d/d") {
                let mut chars = rest.chars();
                let letter = chars.next().filter(|c| c.is_ascii_alphabetic())?;
                let after = chars.as_str();
                let after = match prefix {
                    "(d/d" => after.strip_prefix(')')?,
                    "((d)/(d" => after.strip_prefix("))")?,
                    "\\frac{d}{d" => after.strip_prefix('}')?,
                    _ => after,
                };
                return Some((letter, after));
            }
            return Some(('x', rest));
        }
    }
    let rest = compact.strip_prefix("d/d")?;
    let mut chars = rest.chars();
    let letter = chars.next().filter(|c| c.is_ascii_alphabetic())?;
    Some((letter, chars.as_str()))
}

/// The body in the writer's own spacing, after a plain `d/dx` opening.
fn original_body(lhs: &str, letter: char) -> Option<String> {
    let text = lhs.trim();
    let rest = text.strip_prefix("d/d").and_then(|r| r.strip_prefix(letter))?;
    let body = rest.trim();
    if body.is_empty() {
        return None;
    }
    match body.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
        Some(inner) if spans_parens(body) => Some(inner.trim().to_string()),
        _ => Some(body.to_string()),
    }
}

/// Whether the opening bracket of `rest` closes at its very end.
fn spans_parens(rest: &str) -> bool {
    let mut depth = 0i32;
    for (i, c) in rest.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 && i + 1 != rest.len() {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
}

/// A bare second derivative: `d^2/dx^2 (x^4)`.
fn dx2_ask(lhs: &str, compact: &str) -> Option<Ask> {
    let rest = compact.strip_prefix("d^2/d")?;
    let mut chars = rest.chars();
    let letter = chars.next().filter(|c| c.is_ascii_alphabetic())?;
    let rest = chars.as_str().strip_prefix("^2")?;
    if rest.is_empty() {
        return None;
    }
    let body = match rest.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
        Some(inner) if spans_parens(rest) => inner.to_string(),
        _ => rest.to_string(),
    };
    if body.is_empty() {
        return None;
    }
    Some(Ask {
        lhs: lhs.trim().to_string(),
        kind: Kind::Dx2 { body, letter },
    })
}

/// `f'(x)`, `f''(2)`, `dy/dx`, `d^2y/dx^2`, `y'`: who is differentiated.
fn named_ask(_lhs: &str, compact: &str) -> Option<Named> {
    let chars: Vec<char> = compact.chars().collect();
    // d^2y/dx^2
    if chars.len() == 9 && chars[0] == 'd' && chars[1] == '^' && chars[2] == '2' && chars[4] == '/' && chars[5] == 'd' && chars[7] == '^' && chars[8] == '2' {
        let (dep, ind) = (chars[3], chars[6]);
        if dep.is_ascii_alphabetic() && ind.is_ascii_alphabetic() {
            return Some(Named { name: dep, order: 2, arg_var: None, point: None, ind });
        }
        return None;
    }
    // dy/dx
    if chars.len() == 5 && chars[0] == 'd' && chars[2] == '/' && chars[3] == 'd' {
        let (dep, ind) = (chars[1], chars[4]);
        if dep.is_ascii_alphabetic() && ind.is_ascii_alphabetic() {
            return Some(Named { name: dep, order: 1, arg_var: None, point: None, ind });
        }
        return None;
    }
    // f(3): the value of the function itself.
    if chars.len() >= 4
        && chars[0].is_ascii_alphabetic()
        && chars[1] == '('
        && chars[chars.len() - 1] == ')'
    {
        let arg: String = chars[2..chars.len() - 1].iter().collect();
        return parse(&arg).ok().and_then(|e| e.constant()).map(|value| Named {
            name: chars[0],
            order: 0,
            arg_var: None,
            point: Some((arg, value)),
            ind: 'x',
        });
    }
    // f'(x), f''(2)
    if chars.len() >= 4 && chars[0].is_ascii_alphabetic() && is_prime(chars[1]) {
        return call_ask(&chars);
    }
    // y', y''
    if chars.len() == 2 && chars[0].is_ascii_alphabetic() && is_prime(chars[1]) {
        return Some(Named { name: chars[0], order: 1, arg_var: None, point: None, ind: 'x' });
    }
    if chars.len() == 3 && chars[0].is_ascii_alphabetic() && is_prime(chars[1]) && is_prime(chars[2]) {
        return Some(Named { name: chars[0], order: 2, arg_var: None, point: None, ind: 'x' });
    }
    None
}

fn is_prime(c: char) -> bool {
    c == '\'' || c == '′' || c == '″'
}

/// `f'(x)` once the name and first prime are seen.
fn call_ask(chars: &[char]) -> Option<Named> {
    let name = chars[0];
    let mut i = 1;
    let mut order = 0u8;
    while i < chars.len() && is_prime(chars[i]) {
        order += 1;
        i += 1;
        if order > 2 {
            return None;
        }
    }
    if order == 0 || i >= chars.len() || chars[i] != '(' || chars[chars.len() - 1] != ')' {
        return None;
    }
    let arg: String = chars[i + 1..chars.len() - 1].iter().collect();
    if arg.is_empty() {
        return None;
    }
    let single: Vec<char> = arg.chars().collect();
    if single.len() == 1 && single[0].is_ascii_alphabetic() {
        return Some(Named { name, order, arg_var: Some(single[0]), point: None, ind: single[0] });
    }
    let value = parse(&arg).ok().and_then(|e| e.constant())?;
    Some(Named { name, order, arg_var: None, point: Some((arg, value)), ind: 'x' })
}

/// A function definition on the page: its name and the letter it is in.
struct Def {
    /// The letter the body is written in.
    letter: char,
    body: String,
}

/// The last explicit definition of `name` before the ask.
fn find_def(page: &[&str], name: char, ask_at: usize) -> Option<Def> {
    let mut found = None;
    for (at, line) in page.iter().enumerate().take(ask_at.min(page.len())) {
        let Some((lhs, body)) = split_eq_top(line) else { continue };
        let (lhs, body) = (lhs.trim(), body.trim());
        if body.is_empty() || body.contains('\'') {
            continue;
        }
        let compact: String = lhs.chars().filter(|c| !c.is_whitespace()).collect();
        let chars: Vec<char> = compact.chars().collect();
        let (def_name, letter) = if chars.len() == 1 && chars[0].is_ascii_alphabetic() {
            (chars[0], sole_body_letter(body).unwrap_or('x'))
        } else if chars.len() == 3 && chars[0].is_ascii_alphabetic() && chars[1] == '(' && chars[2] == ')' {
            continue;
        } else if chars.len() == 4 && chars[0].is_ascii_alphabetic() && chars[1] == '(' && chars[3] == ')' {
            (chars[0], chars[2])
        } else {
            continue;
        };
        if def_name != name {
            continue;
        }
        // `y = ...` with `y` still in the body is a relation, not a definition.
        if chars.len() == 1 && names_var(body, name) {
            continue;
        }
        let _ = at;
        found = Some(Def { letter, body: body.to_string() });
    }
    found
}

/// The one letter a bare definition's body is in, besides `x`.
fn sole_body_letter(body: &str) -> Option<char> {
    if names_var(body, 'x') {
        return Some('x');
    }
    ('a'..='z').find(|&c| c != 'e' && names_var(body, c))
}

// ---- building the steps ----

/// First-derivative steps for one body, in the writer's letter.
fn first_steps(page: &[&str], lhs: &str, expr: &Expr, letter: char, is_dx: bool, dep: Option<char>) -> Option<Vec<Step>> {
    // A letter raised to a letter: logs first, where they are named for.
    if let Some(steps) = log_diff_steps(page, lhs, expr, letter, is_dx, dep) {
        return Some(steps);
    }
    let derived = diff_of(expr)?;
    // A root or a power under a line is still the power rule, and its
    // working by quotient or product says less than the rule does.
    let hidden = hidden_power(expr);
    let rule_why: String = if hidden {
        "Power rule.".to_string()
    } else {
        product_parts_why(expr).unwrap_or_else(|| classify(expr).to_string())
    };
    // The rule with its parts substituted, where that line is worth
    // showing before the tidy answer: a quotient's formula, a chain's
    // outer function times the inner derivative. A product's line is
    // usually the answer itself, so there the parts go in the words
    // of the one finished step instead.
    let substituted = if hidden { None } else { substituted_rule(expr, Some(&derived)) };
    let roots = if lhs.contains("/2)") || page.iter().any(|line| line.contains("/2)")) { Roots::Powers } else { Roots::Signs };
    // The second engine writes some answers in the form this one only
    // reaches unsimplified; both get their chance, in order.
    let mut candidates: Vec<Expr> = vec![derived];
    if let Some(wide) = diff_wide(expr) {
        if render_expr(&wide) != render_expr(&candidates[0]) {
            candidates.push(wide);
        }
    }
    let mut variants: Vec<Vec<Step>> = Vec::new();
    'build: for derived in &candidates {
    for (final_text, stars) in styled_finals(derived, roots) {
        let rule_text = if hidden { None } else { ruled_text(derived, stars) };
        // A substituted rule line earns its own step only when it says
        // something the answer does not: otherwise it is a repeat.
        let sub = substituted
            .as_ref()
            .filter(|(text, _, _)| !same_maths(text, &final_text) && !same_quotient(text, &final_text));
        let mut full: Vec<Step> = Vec::new();
        let mut last_why: String = rule_why.clone();
        let mut pre_steps = 0usize;
        if is_dx {
            if let Some(rewritten) = sqrt_rewrite(expr) {
                let rewritten_line = format!("d/dx ({rewritten})");
                let already_power = lhs.contains("^(") && !lhs.contains("sqrt");
                if !already_power && norm(&rewritten_line) != norm(lhs) {
                    full.push(named_step(lhs, &rewritten_line, "Write the root as a power.", letter));
                }
            }
            if let Some(split) = sum_split(expr) {
                full.push(named_step(lhs, &split, "Split the sum.", letter));
                last_why = "Differentiate each part.".to_string();
            } else if let Some(step) = constant_step(lhs, expr, letter) {
                full.push(step);
            }
            pre_steps = full.len();
        }
        let after_rule_why = |own: &str| -> String {
            if pre_steps > 0 && is_dx { last_why.clone() } else { own.to_string() }
        };
        if let Some((text, why_first, why_second)) = sub {
            // Kept starred, so the brackets a plain factor needs
            // stay: dropping the stars would strip them and turn
            // `* (-2x)` into ` -2x`.
            let text = dress(&text.replace("log_e(", "ln("), true);
            let first = named_step(lhs, &text, &after_rule_why(why_first), letter);
            let mut two = full.clone();
            two.push(first);
            let factored = why_second == PRODUCT_COLLECTED && !super::limit::bare_sum(&final_text);
            two.push(named_step(lhs, &final_text, if factored { "Take out the common factor." } else { why_second }, letter));
            variants.push(two);
            let mut one = full.clone();
            one.push(named_step(lhs, &final_text, &after_rule_why(why_first), letter));
            variants.push(one);
            if variants.len() >= 12 {
                break 'build;
            }
            continue;
        }
        let second_why = "Collect the numbers.".to_string();
        if !same_pieces(rule_text.as_deref().unwrap_or_default(), &final_text) {
            if let Some(rule) = &rule_text {
                full.push(named_step(lhs, rule, &last_why, letter));
                last_why = second_why.clone();
            }
        }
        full.push(named_step(lhs, &final_text, &last_why, letter));
        variants.push(full);
        let finished = named_step(lhs, &final_text, &rule_why, letter);
        match rule_text.filter(|rule| !same_pieces(rule, &final_text)) {
            Some(rule) => {
                let ruled = named_step(lhs, &rule, &rule_why, letter);
                variants.push(vec![ruled.clone(), named_step(lhs, &final_text, &second_why, letter)]);
                variants.push(vec![finished]);
                variants.push(vec![ruled]);
            }
            None => variants.push(vec![finished]),
        }
        if variants.len() >= 12 {
            break 'build;
        }
    }
    }
    pick(page, variants)
}

/// Whether two texts say the same things in another order, as
/// `1 + x^2` and `x^2 + 1` do: not worth a step of its own.
fn same_pieces(a: &str, b: &str) -> bool {
    let sorted = |text: &str| {
        let mut chars: Vec<char> = norm(text).chars().collect();
        chars.sort_unstable();
        chars
    };
    sorted(a) == sorted(b)
}

/// The finished forms, plainest first, spaced then starred.
fn styled_finals(derived: &Expr, roots: Roots) -> Vec<(String, bool)> {
    let simplified = combine_numbers(&reorder(&simp(derived)));
    let mut bases: Vec<String> = Vec::new();
    if let Some(plain) = gathered(derived, roots) {
        let plain = cancel_numeric(&plain).unwrap_or(plain);
        bases.push(render_expr(&reorder(&plain)));
    }
    if let Some(cancelled) = cancel_common(&simplified) {
        bases.push(render_expr(&reorder(&cancelled)));
    }
    bases.push(render_expr(&simplified));
    if let Some(nice) = render_nice(&simplified) {
        bases.push(nice);
    }
    // A shorter factored or trig-identity form goes first: it reads
    // better than the multiplied-out one.
    if let Some(text) = trig_identity_candidate(&simplified)
        .map(|e| render_expr(&reorder(&combine_numbers(&e))))
    {
        if bases.first().is_none_or(|first| text.len() < first.len()) {
            bases.insert(0, text);
        }
    }
    if let Some(text) = factored_candidate(derived)
        .map(|e| render_expr(&reorder(&combine_numbers(&e))))
    {
        if bases.first().is_none_or(|first| text.len() < first.len()) {
            bases.insert(0, text);
        }
    }
    // A quotient numerator with a factor common to its terms factored
    // out, and cancelled against the denominator when it can be.
    if let Some(text) = factored_quotient(derived).map(|e| render_expr(&reorder(&combine_numbers(&e)))) {
        if bases.first().is_none_or(|first| first != &text) {
            bases.insert(0, text);
        }
    }
    // A polynomial numerator that opens with a negative term reads with
    // its positive terms first: `(1 - x^2)/...`, not `(-x^2 + 1)/...`.
    if let Some(text) = positive_first_numerator(derived)
        .or_else(|| positive_first_numerator(&simplified))
        .map(|e| render_expr(&reorder(&combine_numbers(&e))))
    {
        if bases.first().is_none_or(|first| first != &text) {
            bases.insert(0, text);
        }
    }
    let mut out: Vec<(String, bool)> = Vec::new();
    for stars in [false, true] {
        for base in &bases {
            let text = dress(base, stars);
            if !out.iter().any(|(seen, _)| *seen == text) {
                out.push((text, stars));
            }
        }
    }
    out
}

/// A quotient whose top numbers and bottom number share a factor,
/// divided through: `(2x + 2)/(2 sqrt(x))` as `(x + 1)/sqrt(x)`.
fn cancel_numeric(e: &Expr) -> Option<Expr> {
    let Expr::Div(top, bottom) = e else { return None };
    let poly = super::limit::poly_of_expr(top)?;
    let degree = poly.degree()?;
    let coeffs: Vec<Rational> = (0..=degree).map(|p| poly.coeff(p)).collect();
    if coeffs.iter().any(|c| c.is_zero()) && coeffs.iter().all(|c| c.is_zero()) {
        return None;
    }
    if !coeffs.iter().all(|c| c.denom() == 1) {
        return None;
    }
    let content = coeffs.iter().fold(0i128, |a, c| gcd128(a, c.numer()));
    let (den_coeff, den_factors) = split_factors(bottom)?;
    if den_coeff.denom() != 1 {
        return None;
    }
    let g = gcd128(content, den_coeff.numer());
    if g <= 1 {
        return None;
    }
    let new_top = super::limit::poly_to_expr(&poly.divide(Rational::from_int(g)).ok()?);
    let mut den_parts: Vec<Expr> = Vec::new();
    let new_coeff = den_coeff.numer() / g;
    if new_coeff != 1 {
        den_parts.push(num(Rational::from_int(new_coeff)));
    }
    den_parts.extend(den_factors);
    if den_parts.is_empty() {
        return Some(new_top);
    }
    Some(Expr::Div(
        Box::new(new_top),
        Box::new(rebuild_mul(&den_parts)),
    ))
}

/// `sin(u)^2 + cos(u)^2` in a numerator read as `1`, as in
/// `(-sin(x)^2 - cos(x)^2)/sin(x)^2` becoming `-1/sin(x)^2`.
fn trig_identity_candidate(derived: &Expr) -> Option<Expr> {
    let Expr::Div(top, bottom) = derived else { return None };
    let mut terms: Vec<(bool, Expr)> = Vec::new();
    flatten_sum(top, false, &mut terms);
    if terms.len() < 2 {
        return None;
    }
    let piece = |term: &Expr| -> Option<(Rational, Expr, bool)> {
        let (coeff, factors) = split_factors(term)?;
        if factors.len() != 2 || factors[0] != factors[1] {
            return None;
        }
        match &factors[0] {
            Expr::Sin(u) => Some((coeff, (**u).clone(), false)),
            Expr::Cos(u) => Some((coeff, (**u).clone(), true)),
            _ => None,
        }
    };
    let mut sin_at: Option<(usize, Rational, Expr)> = None;
    let mut cos_at: Option<(usize, Rational, Expr)> = None;
    for (at, (neg, term)) in terms.iter().enumerate() {
        if let Some((coeff, u, is_cos)) = piece(term) {
            let signed = if *neg { coeff.negated().unwrap_or(coeff) } else { coeff };
            if is_cos {
                cos_at = Some((at, signed, u));
            } else {
                sin_at = Some((at, signed, u));
            }
        }
    }
    let (sin_i, sin_c, sin_u) = sin_at?;
    let (cos_i, cos_c, cos_u) = cos_at?;
    if sin_u != cos_u || sin_c != cos_c || sin_c.is_zero() {
        return None;
    }
    let mut new_top = num(Rational::ZERO);
    for (at, (neg, term)) in terms.iter().enumerate() {
        if at == sin_i || at == cos_i {
            continue;
        }
        new_top = if *neg { mk_sub(new_top, term.clone()) } else { mk_add(new_top, term.clone()) };
    }
    new_top = if cos_c.numer() < 0 {
        mk_sub(new_top, num(cos_c.negated().unwrap_or(cos_c)))
    } else {
        mk_add(new_top, num(cos_c))
    };
    Some(Expr::Div(Box::new(new_top), bottom.clone()))
}

/// A sum with a factor common to every term, factored back out:
/// `2x (x + 1)^3 + 3x^2 (x + 1)^2` as `x (x + 1)^2 (5x + 2)`.
pub(super) fn factored_candidate(derived: &Expr) -> Option<Expr> {
    let mut terms: Vec<(bool, Expr)> = Vec::new();
    flatten_sum(derived, false, &mut terms);
    if terms.len() < 2 {
        return None;
    }
    let mut split: Vec<(Rational, Vec<Expr>)> = Vec::new();
    for (_, term) in &terms {
        split.push(split_factors(term)?);
    }
    let common = common_factors(&split);
    if common.is_empty() {
        return None;
    }
    let mut rest = num(Rational::ZERO);
    for (at, (neg, _)) in terms.iter().enumerate() {
        let (coeff, factors) = &split[at];
        let mut remaining = factors.clone();
        for c in &common {
            if let Some(at) = remaining.iter().position(|f| f == c) {
                remaining.remove(at);
            }
        }
        let mut parts: Vec<Expr> = Vec::new();
        if *coeff != Rational::ONE || remaining.is_empty() {
            parts.push(num(*coeff));
        }
        parts.extend(remaining);
        let term = rebuild_mul(&parts);
        rest = if *neg { mk_sub(rest, term) } else { mk_add(rest, term) };
    }
    let rest = gathered(&rest, super::gather::Roots::Signs).unwrap_or(rest);
    // An integer content in the last bracket comes out in front:
    // `(10x - 4)` as `2 (5x - 2)`.
    let (rest, content) = pull_poly_content(&rest).unwrap_or((rest, Rational::ONE));
    let rest = plain_sum(&rest).unwrap_or(rest);
    let mut whole: Vec<Expr> = packed_factors(&common);
    if content.numer() != content.denom() {
        whole.insert(0, num(content));
    }
    whole.push(rest);
    Some(rebuild_mul(&whole))
}

/// `-2x^2 + 1` as `1 - 2x^2` and `-x*(1/2) + 1` as `1 - x/2`. None when the
/// sum already reads well.
fn plain_sum(e: &Expr) -> Option<Expr> {
    let poly = Polynomial::from_expr(e).ok()?;
    let top = poly.degree().filter(|d| *d > 0)?;
    let falling = poly.coeff(top).numer() < 0;
    if !falling && (0..=top).all(|d| poly.coeff(d).denom() == 1) {
        return None;
    }
    let mut powers: Vec<usize> = (0..=top).filter(|d| !poly.coeff(*d).is_zero()).collect();
    if !(falling && poly.coeff(powers[0]).numer() > 0) {
        powers.reverse();
    }
    let mut out = num(Rational::ZERO);
    for d in powers {
        let c = poly.coeff(d);
        let size = if c.numer() < 0 { c.negated()? } else { c };
        let letter = match d {
            0 => num(Rational::from_int(size.numer())),
            1 => mk_mul(num(Rational::from_int(size.numer())), Expr::X),
            _ => mk_mul(num(Rational::from_int(size.numer())), Expr::Pow(Box::new(Expr::X), d as i32)),
        };
        let term = match (d, size.denom()) {
            (_, 1) => letter,
            (0, _) => num(size),
            (_, down) => Expr::Div(Box::new(letter), Box::new(num(Rational::from_int(down)))),
        };
        out = if c.numer() < 0 { mk_sub(out, term) } else { mk_add(out, term) };
    }
    Some(out)
}

/// The factors every split piece shares, with multiplicities.
fn common_factors(split: &[(Rational, Vec<Expr>)]) -> Vec<Expr> {
    let mut common: Vec<Expr> = Vec::new();
    let Some((_, first)) = split.first() else { return common };
    for factor in first {
        let used = common.iter().filter(|f| *f == factor).count();
        let shared = split
            .iter()
            .map(|(_, fs)| fs.iter().filter(|f| *f == factor).count())
            .min()
            .unwrap_or(0);
        if used < shared {
            common.push(factor.clone());
        }
    }
    common
}

/// Factors grouped into powers, in first-seen order.
fn packed_factors(factors: &[Expr]) -> Vec<Expr> {
    let mut whole: Vec<(Expr, i32)> = Vec::new();
    for factor in factors {
        match whole.iter_mut().find(|(base, _)| *base == *factor) {
            Some((_, n)) => *n += 1,
            None => whole.push((factor.clone(), 1)),
        }
    }
    whole.into_iter().map(|(base, n)| pow_factor(base, n)).collect()
}

/// An integer content shared by every coefficient of a polynomial,
/// pulled out in front: `10x - 4` as `2 (5x - 2)`.
fn pull_poly_content(e: &Expr) -> Option<(Expr, Rational)> {
    let poly = super::limit::poly_of_expr(e)?;
    let degree = poly.degree()?;
    let coeffs: Vec<Rational> = (0..=degree).map(|p| poly.coeff(p)).collect();
    if !coeffs.iter().all(|c| c.denom() == 1) {
        return None;
    }
    let content = coeffs.iter().fold(0i128, |a, c| gcd128(a, c.numer()));
    if content <= 1 {
        return None;
    }
    let rest = super::limit::poly_to_expr(&poly.divide(Rational::from_int(content)).ok()?);
    Some((rest, Rational::from_int(content)))
}

/// `a + -b` as `a - b`, for texts built term by term.
fn clean_signs(text: &str) -> String {
    text.replace("+ -", "- ").replace("- -", "+ ")
}

/// The factored form multiplied back out into a sum: the shape the
/// product rule first gives, before any factoring.
fn distributed_text(derived: &Expr) -> Option<String> {
    let factored = factored_candidate(derived)?;
    let mut factors: Vec<&Expr> = Vec::new();
    flatten_mul(&factored, &mut factors);
    let pos = factors.iter().position(|f| matches!(f, Expr::Add(..) | Expr::Sub(..)))?;
    let mut terms: Vec<(bool, Expr)> = Vec::new();
    flatten_sum(factors[pos], false, &mut terms);
    if terms.len() < 2 {
        return None;
    }
    let prefix: Vec<Expr> = factors
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != pos)
        .map(|(_, f)| (*f).clone())
        .collect();
    let mut out = num(Rational::ZERO);
    for (neg, term) in &terms {
        let mut parts = prefix.clone();
        parts.push(term.clone());
        let t = rebuild_mul(&parts);
        out = if *neg { mk_sub(out, t) } else { mk_add(out, t) };
    }
    Some(dress(&render_expr(&reorder(&combine_numbers(&out))), false))
}

/// A quotient whose numerator terms share a factor, factored out and
/// cancelled against the denominator when it can be, with the rest
/// simplified: `(e^x (x + 1) - e^x)/(x + 1)^2` as `x e^x/(x + 1)^2`,
/// `(x^2 cos(x) - 2x sin(x))/x^4` as `(x cos(x) - 2 sin(x))/x^3`.
fn factored_quotient(derived: &Expr) -> Option<Expr> {
    let Expr::Div(top, bottom) = derived else { return None };
    let mut terms: Vec<(bool, Expr)> = Vec::new();
    flatten_sum(top, false, &mut terms);
    if terms.len() < 2 {
        return None;
    }
    let mut split: Vec<(Rational, Vec<Expr>)> = Vec::new();
    for (_, term) in &terms {
        split.push(expanded_split(term)?);
    }
    let common = common_factors(&split);
    if common.is_empty() {
        return None;
    }
    let mut rest = num(Rational::ZERO);
    for (at, (neg, _)) in terms.iter().enumerate() {
        let (coeff, factors) = &split[at];
        let mut remaining = factors.clone();
        for c in &common {
            if let Some(p) = remaining.iter().position(|f| f == c) {
                remaining.remove(p);
            }
        }
        let mut parts: Vec<Expr> = Vec::new();
        if *coeff != Rational::ONE || remaining.is_empty() {
            parts.push(num(*coeff));
        }
        parts.extend(remaining);
        let term = rebuild_mul(&parts);
        rest = if *neg { mk_sub(rest, term) } else { mk_add(rest, term) };
    }
    let rest_raw = rest;
    let rest = simp(&rest_raw);
    let (den_coeff, den_factors) = expanded_split(bottom)?;
    let den_len = den_factors.len();
    let mut remaining_common = common;
    let mut kept_den: Vec<Expr> = Vec::new();
    for factor in &den_factors {
        match remaining_common.iter().position(|c| c == factor) {
            Some(p) => {
                remaining_common.remove(p);
            }
            None => kept_den.push(factor.clone()),
        }
    }
    let cancelled = kept_den.len() < den_len;
    // Progress is a cancellation below, or simp changing the rest.
    if !cancelled && render_expr(&rest) == render_expr(&rest_raw) {
        return None;
    }
    let mut num_parts: Vec<Expr> = Vec::new();
    let ratio = Rational::ONE.over(den_coeff)?;
    if ratio.numer() != ratio.denom() {
        num_parts.push(num(ratio));
    }
    num_parts.extend(packed_factors(&remaining_common));
    if !is_one_expr(&rest) {
        num_parts.push(rest);
    }
    let numerator = if num_parts.is_empty() { num(Rational::ONE) } else { rebuild_mul(&num_parts) };
    if kept_den.is_empty() {
        return Some(numerator);
    }
    Some(Expr::Div(Box::new(numerator), Box::new(rebuild_mul(&packed_factors(&kept_den)))))
}

/// `split_factors`, with nested powers opened out too, so `(x^2)^2`
/// matches a plain `x` factor from the numerator.
fn expanded_split(e: &Expr) -> Option<(Rational, Vec<Expr>)> {
    let (coeff, factors) = split_factors(e)?;
    let mut out: Vec<Expr> = Vec::new();
    for factor in &factors {
        expand_pow(factor, &mut out);
        if out.len() > 16 {
            return None;
        }
    }
    Some((coeff, out))
}

fn expand_pow(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Pow(base, n) if *n >= 0 && *n <= 8 => {
            for _ in 0..*n {
                expand_pow(base, out);
            }
        }
        other => out.push(other.clone()),
    }
}

fn is_one_expr(e: &Expr) -> bool {
    matches!(e, Expr::Number(r) if r.numer() == r.denom())
}

/// A polynomial quotient numerator with its positive terms first.
fn positive_first_numerator(derived: &Expr) -> Option<Expr> {
    let Expr::Div(top, bottom) = derived else { return None };
    super::limit::poly_of_expr(top)?;
    let mut terms: Vec<(bool, Expr)> = Vec::new();
    flatten_sum(top, false, &mut terms);
    if terms.len() < 2 || !terms[0].0 || !terms.iter().any(|(neg, _)| !*neg) {
        return None;
    }
    let mut out = num(Rational::ZERO);
    for (neg, term) in terms.iter().filter(|(n, _)| !*n).chain(terms.iter().filter(|(n, _)| *n)) {
        out = if *neg { mk_sub(out, term.clone()) } else { mk_add(out, term.clone()) };
    }
    Some(Expr::Div(Box::new(out), bottom.clone()))
}

/// A quotient with a factor common to top and bottom divided out:
/// `(2x)/x^2` as `2/x`, `(2x)/(2 sqrt(x))` as `x/sqrt(x)`.
fn cancel_common(e: &Expr) -> Option<Expr> {
    let Expr::Div(a, b) = e else { return None };
    let (coeff_num, mut factors_num) = split_factors(a)?;
    let (coeff_den, mut factors_den) = split_factors(b)?;
    let den_before = factors_den.len();
    let mut kept_den: Vec<Expr> = Vec::new();
    for factor in factors_den.drain(..) {
        match factors_num.iter().position(|other| *other == factor) {
            Some(at) => {
                factors_num.remove(at);
            }
            None => kept_den.push(factor),
        }
    }
    let shared = kept_den.len() < den_before;
    let ratio = coeff_num.over(coeff_den)?;
    let coeff_event = coeff_num.denom() == 1
        && coeff_den.denom() == 1
        && gcd128(coeff_num.numer(), coeff_den.numer()) > 1;
    if !shared && !coeff_event {
        return None;
    }
    let mut num_parts: Vec<Expr> = Vec::new();
    if ratio.numer() != ratio.denom() {
        num_parts.push(Expr::Number(ratio));
    }
    num_parts.extend(factors_num);
    let numerator = rebuild_mul(&num_parts);
    if kept_den.is_empty() {
        return Some(numerator);
    }
    let denominator = rebuild_mul(&kept_den);
    Some(Expr::Div(Box::new(numerator), Box::new(denominator)))
}

fn gcd128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// The number and the factors of a product piece, powers opened out.
fn split_factors(e: &Expr) -> Option<(Rational, Vec<Expr>)> {
    match e {
        Expr::Number(r) => Some((*r, Vec::new())),
        Expr::Neg(inner) => split_factors(inner).map(|(c, factors)| (c.negated().unwrap_or(c), factors)),
        Expr::Mul(..) => {
            let mut factors = Vec::new();
            flatten_mul(e, &mut factors);
            let mut coeff = Rational::ONE;
            let mut rest: Vec<Expr> = Vec::new();
            for factor in factors {
                match factor {
                    Expr::Number(r) => coeff = coeff.times(*r)?,
                    Expr::Pow(base, n) if *n >= 0 && *n <= 8 => {
                        for _ in 0..*n {
                            rest.push((**base).clone());
                        }
                    }
                    other => rest.push(other.clone()),
                }
            }
            Some((coeff, rest))
        }
        Expr::Pow(base, n) if *n >= 0 && *n <= 8 => {
            let mut rest = Vec::new();
            for _ in 0..*n {
                rest.push((**base).clone());
            }
            Some((Rational::ONE, rest))
        }
        other => Some((Rational::ONE, vec![other.clone()])),
    }
}

/// A step named back into the writer's letter, with its words retold.
fn named_step(lhs: &str, rhs: &str, why: &str, letter: char) -> Step {
    let rhs = if letter == 'x' { rhs.to_string() } else { substitute_var(rhs, 'x', &letter.to_string()) };
    let why = if letter == 'x' { why.to_string() } else { named_words(why, letter) };
    Step::new(format!("{lhs} = {rhs}"), why)
}

/// The lone `x` in a step's words takes the writer's letter,
/// including the `x` of `du/dx`.
fn named_words(why: &str, letter: char) -> String {
    let mut out = String::with_capacity(why.len());
    let chars: Vec<char> = why.chars().collect();
    for (i, &c) in chars.iter().enumerate() {
        let after_dx = i > 1 && chars[i - 1] == 'd' && chars[i - 2] == '/';
        let lone = c == 'x'
            && !chars.get(i + 1).is_some_and(|n| n.is_alphabetic())
            && (!(i > 0 && chars[i - 1].is_alphabetic()) || after_dx);
        out.push(if lone { letter } else { c });
    }
    out
}

/// The rule-applied text, as the unsimplified derivative reads.
fn ruled_text(derived: &Expr, stars: bool) -> Option<String> {
    let text = render_expr(&combine_numbers(derived));
    Some(dress(&text, stars))
}

/// The parts of a product, named in its words: with two or more
/// factors that move, `Product rule with parts x^2 and sin(x).`
fn product_parts_why(expr: &Expr) -> Option<String> {
    let Expr::Mul(..) = expr else { return None };
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let moving: Vec<String> = factors
        .iter()
        .filter(|f| has_x(f))
        .map(|f| super::limit::render_expr(f).unwrap_or_else(|| render_expr(f)))
        .collect();
    if moving.len() < 2 {
        return None;
    }
    let mut parts = String::new();
    for (index, part) in moving.iter().enumerate() {
        if index > 0 {
            parts.push_str(if index + 1 == moving.len() { " and " } else { ", " });
        }
        parts.push_str(part);
    }
    Some(format!("Product rule with parts {parts}."))
}

/// Whether an inner part is more than the variable itself, so a chain
/// step says something.
fn inner_moves(inner: &Expr) -> bool {
    match inner {
        Expr::X | Expr::Number(_) | Expr::Pi | Expr::E => false,
        Expr::Neg(a) if matches!(a.as_ref(), Expr::X) => false,
        _ => has_x(inner),
    }
}

/// Whether two maths texts say the same thing, ignoring stars, spaces
/// and brackets: `2x*e^(x)` and `2x e^x` are one step, not two.
fn same_maths(a: &str, b: &str) -> bool {
    let key = |text: &str| -> String {
        text.chars().filter(|c| !matches!(c, '*' | ' ' | '(' | ')')).collect()
    };
    key(a) == key(b)
}

/// The terms of a sum text at the top level, signs attached.
fn sum_terms_text(text: &str) -> Vec<String> {
    let mut terms = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    let bytes: Vec<char> = text.chars().collect();
    for (index, c) in bytes.iter().enumerate() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            '+' | '-' if depth == 0 && index > 0 => {
                terms.push(bytes[start..index].iter().collect::<String>().trim().trim_start_matches('+').to_string());
                start = index;
            }
            _ => {}
        }
    }
    terms.push(bytes[start..].iter().collect::<String>().trim().trim_start_matches('+').to_string());
    terms
}

/// Whether two texts are the same quotient with each side's terms only
/// rearranged: `(cos(x)*x - sin(x))/x^2` against `(x cos(x) - sin(x))/x^2`
/// is one step, not two.
/// The two sides of a quotient text at the top level.
fn split_top_slash(text: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    for (index, c) in text.char_indices() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            '/' if depth == 0 => return Some((&text[..index], &text[index + 1..])),
            _ => {}
        }
    }
    None
}

fn same_quotient(a: &str, b: &str) -> bool {
    let (Some((a_top, a_bottom)), Some((b_top, b_bottom))) =
        (split_top_slash(a), split_top_slash(b))
    else {
        return false;
    };
    let key = |term: &str| -> String {
        let mut chars: Vec<char> = term.chars().filter(|c| !matches!(c, '*' | ' ' | '(' | ')')).collect();
        chars.sort_unstable();
        chars.into_iter().collect()
    };
    let mut a_terms: Vec<String> = sum_terms_text(a_top).iter().map(|t| key(t)).collect();
    let mut b_terms: Vec<String> = sum_terms_text(b_top).iter().map(|t| key(t)).collect();
    a_terms.sort();
    b_terms.sort();
    a_terms == b_terms && key(a_bottom) == key(b_bottom)
}

/// The inner derivative as written inside a chain line: its own rule
/// first where there is one (rules go outside in), else its plain
/// derivative.
fn inner_deriv_text(inner: &Expr, depth: usize) -> Option<String> {
    if depth > 12 {
        return None;
    }
    if let Some((text, _, _)) = substituted_rule_at(inner, depth + 1, None) {
        return Some(text);
    }
    diff_of(inner).map(|d| {
        let text = render_expr(&d);
        // `-(2x)` reads as it stands once the brackets are off.
        match text.strip_prefix("-(").and_then(|rest| rest.strip_suffix(')')) {
            Some(rest) if !rest.contains(" + ") && !rest.contains(" - ") => format!("-{rest}"),
            _ => text,
        }
    })
}

/// The words for a chain line: the inside named, and its derivative.
fn chain_why(inner: &Expr, inner_text: &str) -> String {
    format!("Let u = {}, du/dx = {}.", render_nice(inner).unwrap_or_else(|| render_expr(inner)), dress(inner_text, false))
}

/// The words after a quotient's substituted line: expanding the
/// numerator, and cancelling when the answer is shorter for it.
fn quotient_second_why(expr: &Expr, numerator: &Expr, derived: Option<&Expr>) -> String {
    let mut rule_terms: Vec<(bool, Expr)> = Vec::new();
    flatten_sum(numerator, false, &mut rule_terms);
    let owned;
    let source = match derived {
        Some(d) => Some(d),
        None => {
            owned = diff_of(expr);
            owned.as_ref()
        }
    };
    let final_terms = source
        .map(simp)
        .map(|d| match d {
            Expr::Div(top, _) => *top,
            other => other,
        })
        .map(|top| {
            let mut terms: Vec<(bool, Expr)> = Vec::new();
            flatten_sum(&top, false, &mut terms);
            terms.len()
        })
        .unwrap_or(rule_terms.len());
    if final_terms < rule_terms.len() {
        "Expand and cancel.".to_string()
    } else {
        "Multiply out.".to_string()
    }
}

const PRODUCT_COLLECTED: &str = "Multiply out and collect.";

/// The rule with its parts substituted, as one line, with the words
/// for reaching it and for tidying it into the answer. None where the
/// plain ruled line says as much.
fn substituted_rule(expr: &Expr, derived: Option<&Expr>) -> Option<(String, String, String)> {
    substituted_rule_at(expr, 0, derived)
}

fn substituted_rule_at(expr: &Expr, depth: usize, derived: Option<&Expr>) -> Option<(String, String, String)> {
    if depth > 12 {
        return None;
    }
    match expr {
        Expr::Mul(..) => {
            let mut factors = Vec::new();
            flatten_mul(expr, &mut factors);
            let moving: Vec<usize> = factors
                .iter()
                .enumerate()
                .filter(|(_, f)| has_x(f))
                .map(|(i, _)| i)
                .collect();
            if moving.len() < 2 {
                return None;
            }
            let mut text = String::new();
            for (slot, at) in moving.iter().enumerate() {
                let mut parts: Vec<Expr> = Vec::new();
                for (index, factor) in factors.iter().enumerate() {
                    parts.push(if index == *at { diff_of(factor)? } else { (*factor).clone() });
                }
                let term = super::limit::render_expr(&rebuild_mul(&parts))
                    .unwrap_or_else(|| render_expr(&rebuild_mul(&parts)));
                if slot == 0 {
                    text.push_str(&term);
                } else if let Some(rest) = term.strip_prefix('-') {
                    text.push_str(&format!(" - {rest}"));
                } else {
                    text.push_str(&format!(" + {term}"));
                }
            }
            Some((
                text,
                product_parts_why(expr)?,
                PRODUCT_COLLECTED.to_string(),
            ))
        }
        Expr::Div(top, bottom) if has_x(bottom) => {
            let numerator = mk_sub(
                mk_mul(diff_of(top)?, (**bottom).clone()),
                // The plain factor first: `2x (x^2 + 1)`, not `(x^2 + 1)*2*x`.
                mk_mul(diff_of(bottom)?, (**top).clone()),
            );
            let whole = Expr::Div(Box::new(numerator.clone()), Box::new(Expr::Pow(bottom.clone(), 2)));
            let why_second = quotient_second_why(expr, &numerator, derived);
            Some((render_expr(&whole), "Quotient rule.".to_string(), why_second))
        }
        Expr::Sin(inner) if inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let text = chain_text(&render_expr(&Expr::Cos(inner.clone())), &dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Cos(inner) if inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let text = chain_text(&format!("-{}", render_expr(&Expr::Sin(inner.clone()))), &dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Tan(inner) if inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let outer = Expr::Pow(Box::new(Expr::Sec(inner.clone())), 2);
            let text = chain_text(&render_expr(&outer), &dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Sec(inner) if inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let outer = Expr::Mul(Box::new(Expr::Sec(inner.clone())), Box::new(Expr::Tan(inner.clone())));
            let text = chain_text(&render_expr(&outer), &dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Csc(inner) if inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let outer = Expr::Mul(Box::new(Expr::Csc(inner.clone())), Box::new(Expr::Cot(inner.clone())));
            let text = chain_text(&format!("-{}", render_expr(&outer)), &dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Cot(inner) if inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let outer = Expr::Pow(Box::new(Expr::Csc(inner.clone())), 2);
            let text = chain_text(&format!("-{}", render_expr(&outer)), &dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Exp(base, inner) if matches!(base.as_ref(), Expr::E) && inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            // The limit renderer's brackets: `e^(-x^2)`, not `e^-x^2`,
            // which the checker will not read back.
            let outer = super::limit::render_expr(expr).unwrap_or_else(|| render_expr(expr));
            let text = chain_text(&outer, &dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Exp(base, inner) if !has_x(base) && inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let log_base = Expr::Log { base: Box::new(Expr::E), arg: base.clone() };
            let outer = super::limit::render_expr(expr).unwrap_or_else(|| render_expr(expr));
            let text = chain_text(&format!("{} * {}", outer, render_expr(&log_base)), &dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Pow(inner, k) if *k != 1 && inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let head = mk_mul(num(Rational::from_int(i128::from(*k))), pow_factor((**inner).clone(), *k - 1));
            let text = chain_text(&render_expr(&head), &dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Log { base, arg: inner } if matches!(base.as_ref(), Expr::E) && inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let inner_text = render_expr(inner);
            let inner_text = if inner_text.contains(" + ") || inner_text.contains(" - ") {
                format!("({inner_text})")
            } else {
                inner_text
            };
            let text = format!("({dg})/{inner_text}");
            Some((text, chain_why(inner, &dg), "Cancel the common factor.".to_string()))
        }
        _ => None,
    }
}

/// One negation pulled out front, and a factor cancelled against
/// its reciprocal: `2(-sin(2x))` as `-2 sin(2x)`, `x (1/x)` as `1`.
fn tidy_product(mut factors: Vec<Expr>) -> Expr {
    if factors.len() > 1 {
        factors.retain(|f| !matches!(f, Expr::Number(r) if r.numer() == r.denom()));
    }
    if let Some(at) = factors.iter().position(|f| matches!(f, Expr::Neg(inner) if !matches!(inner.as_ref(), Expr::Add(..) | Expr::Sub(..)))) {
        let Expr::Neg(inner) = factors.remove(at) else { unreachable!() };
        factors.insert(at, *inner);
        return Expr::Neg(Box::new(rebuild_mul(&factors)));
    }
    let mut at = 0;
    while at < factors.len() {
        let reciprocal = matches!(&factors[at], Expr::Div(num, _) if matches!(num.as_ref(), Expr::Number(r) if r.numer() == r.denom()));
        if reciprocal {
            if let Expr::Div(_, den) = &factors[at] {
                if let Some(other) = factors.iter().position(|f| f == den.as_ref()) {
                    if other != at {
                        let (hi, lo) = if at > other { (at, other) } else { (other, at) };
                        factors.remove(hi);
                        factors.remove(lo);
                        continue;
                    }
                }
            }
        }
        at += 1;
    }
    rebuild_mul(&factors)
}

/// Adjacent number factors combined, so `4*3x^2` never reads as `43x^2`.
fn combine_numbers(e: &Expr) -> Expr {
    match e {
        Expr::Mul(..) => {
            let mut factors = Vec::new();
            flatten_mul(e, &mut factors);
            let mut out: Vec<Expr> = Vec::new();
            for factor in factors {
                let factor = combine_numbers(factor);
                match (&factor, out.last_mut()) {
                    (Expr::Number(r), Some(Expr::Number(previous))) => {
                        if let Some(total) = previous.times(*r) {
                            *previous = total;
                            continue;
                        }
                        out.push(factor);
                    }
                    _ => out.push(factor),
                }
            }
            tidy_product(out)
        }
        Expr::Add(a, b) => Expr::Add(Box::new(combine_numbers(a)), Box::new(combine_numbers(b))),
        Expr::Sub(a, b) => Expr::Sub(Box::new(combine_numbers(a)), Box::new(combine_numbers(b))),
        Expr::Neg(a) => Expr::Neg(Box::new(combine_numbers(a))),
        Expr::Div(a, b) => Expr::Div(Box::new(combine_numbers(a)), Box::new(combine_numbers(b))),
        Expr::Pow(a, n) => Expr::Pow(Box::new(combine_numbers(a)), *n),
        Expr::Exp(a, b) => Expr::Exp(Box::new(combine_numbers(a)), Box::new(combine_numbers(b))),
        Expr::Sqrt(a) => Expr::Sqrt(Box::new(combine_numbers(a))),
        Expr::Abs(a) => Expr::Abs(Box::new(combine_numbers(a))),
        Expr::Log { base, arg } => Expr::Log { base: Box::new(combine_numbers(base)), arg: Box::new(combine_numbers(arg)) },
        Expr::Sin(a) => Expr::Sin(Box::new(combine_numbers(a))),
        Expr::Cos(a) => Expr::Cos(Box::new(combine_numbers(a))),
        Expr::Tan(a) => Expr::Tan(Box::new(combine_numbers(a))),
        Expr::Sec(a) => Expr::Sec(Box::new(combine_numbers(a))),
        Expr::Csc(a) => Expr::Csc(Box::new(combine_numbers(a))),
        Expr::Cot(a) => Expr::Cot(Box::new(combine_numbers(a))),
        Expr::Asin(a) => Expr::Asin(Box::new(combine_numbers(a))),
        Expr::Acos(a) => Expr::Acos(Box::new(combine_numbers(a))),
        Expr::Atan(a) => Expr::Atan(Box::new(combine_numbers(a))),
        Expr::Angle(a, unit) => Expr::Angle(Box::new(combine_numbers(a)), *unit),
        other => other.clone(),
    }
}

/// The finished forms in one dress, plainest first.
fn final_texts(derived: &Expr, stars: bool) -> Vec<String> {
    styled_finals(derived, Roots::Signs).into_iter().filter(|(_, s)| *s == stars).map(|(text, _)| text).collect()
}

/// `ln` for the natural log, brackets dropped where they only boxed
/// a sign or one letter, spaces between factors.
fn dress(text: &str, stars: bool) -> String {
    let text = text.replace("log_e(", "ln(");
    // `-1(` multiplies by minus one; the bracket already says it.
    let text = text.replace("= -1(", "= -(").replace("(-1(", "(-(").replace(" -1(", " -(");
    let text = text.strip_prefix("-1(").map(|rest| format!("-({rest}")).unwrap_or(text);
    let text = unparen_singles(&text);
    let text = paren_neg_powers(&text);
    let text = strip_caret_one(&text);
    let text = unparen_simple_products(&text);
    let text = unparen_denoms(&text);
    let text = bare_products(&text).replace(" - -", " + ").replace(" + -", " - ").replace(" - 1x", " - x");
    let text = if stars { text } else { text.replace('*', " ") };
    space_before_funcs(&text)
}

/// `sin(x)^1` as `sin(x)`: a power of one is no power at all.
/// `x^10` and `x^1/2` are left alone.
fn strip_caret_one(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '^'
            && chars.get(i + 1) == Some(&'1')
            && !chars.get(i + 2).is_some_and(|c| c.is_ascii_digit() || *c == '/')
        {
            i += 2;
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out
}

/// `cos(x) * (2x)` as `cos(x) * 2x`: brackets around a plain
/// factor after a star only box what needs no box.
fn unparen_simple_products(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '*'
            && chars.get(i + 1) == Some(&' ')
            && chars.get(i + 2) == Some(&'(')
        {
            if let Some(close) = matching_paren(&chars, i + 2) {
                let inside = &chars[i + 3..close];
                if simple_factor(inside) {
                    out.push('*');
                    out.push(' ');
                    out.extend(inside);
                    i = close + 1;
                    continue;
                }
            }
        }
        out.push(chars[i]);
        i += 1;
    }
    out
}

/// No top-level sign, so the brackets do no work.
fn simple_factor(inside: &[char]) -> bool {
    if inside.is_empty() {
        return false;
    }
    let mut depth = 0i32;
    for c in inside.iter() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            '+' if depth == 0 => return false,
            '-' if depth == 0 => return false,
            _ => {}
        }
    }
    true
}

/// `cos(x)/sin(x)`, not `cos(x)/(sin(x))`: brackets around one
/// plain denominator factor do no work.
fn unparen_denoms(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '/' && chars.get(i + 1) == Some(&'(') {
            if let Some(close) = matching_paren(&chars, i + 1) {
                let inside = &chars[i + 2..close];
                if plain_denominator(inside) {
                    out.push('/');
                    out.extend(inside);
                    i = close + 1;
                    continue;
                }
            }
        }
        out.push(chars[i]);
        i += 1;
    }
    out
}

/// One plain factor: `sin(x)`, `x^2`, `x`, `3`. A product like
/// `2x` keeps its brackets, or `1/2x` would read wrong.
fn plain_denominator(inside: &[char]) -> bool {
    if inside.is_empty() || inside[0] == '(' {
        return false;
    }
    let mut depth = 0i32;
    for (at, c) in inside.iter().enumerate() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            '+' | '*' | '/' | ' ' if depth == 0 => return false,
            '-' if depth == 0 && inside.get(at.wrapping_sub(1)) != Some(&'^') => return false,
            c if depth == 0
                && c.is_ascii_digit()
                && inside.get(at + 1).is_some_and(|n| n.is_ascii_alphabetic()) =>
            {
                return false;
            }
            _ => {}
        }
    }
    true
}

/// `(2x)/(x^2 + 1)` as `2x/(x^2 + 1)`: a product over a line needs no
/// brackets where nothing stands before it to be drawn in.
fn bare_products(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < chars.len() {
        let first = match i {
            0 => true,
            1 => chars[0] == '-',
            _ => chars[i - 1] == '(' || chars[i - 1] == ' ' && matches!(chars[i - 2], '+' | '-') || chars[i - 1] == '-' && chars[i - 2] == '(',
        };
        if first && chars[i] == '(' {
            if let Some(close) = matching_paren(&chars, i).filter(|c| chars.get(c + 1) == Some(&'/')) {
                let inside = &chars[i + 1..close];
                let mut depth = 0;
                let product = inside.iter().all(|c| {
                    depth += (*c == '(') as i32 - (*c == ')') as i32;
                    depth > 0 || !matches!(c, '+' | '-' | '/')
                });
                if product {
                    out.extend(inside);
                    i = close + 1;
                    continue;
                }
            }
        }
        out.push(chars[i]);
        i += 1;
    }
    out
}

/// `x^-1/3` as `x^(-1/3)`: a bare negative power would read as
/// a quotient of the power by three.
fn paren_neg_powers(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out: Vec<char> = Vec::with_capacity(chars.len() + 2);
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '^' && chars.get(i + 1) == Some(&'-') && chars.get(i + 2).is_some_and(|c| c.is_ascii_digit()) {
            let mut j = i + 2;
            while j < chars.len() && chars[j].is_ascii_digit() {
                j += 1;
            }
            if j < chars.len() && chars[j] == '/' {
                let start = j + 1;
                let mut k = start;
                while k < chars.len() && chars[k].is_ascii_digit() {
                    k += 1;
                }
                if k > start {
                    j = k;
                }
            }
            out.push('^');
            out.push('(');
            out.extend(&chars[i + 1..j]);
            out.push(')');
            i = j;
            continue;
        }
        out.push(chars[i]);
        i += 1;
    }
    out.into_iter().collect()
}

/// `(-3)/x^2` as `-3/x^2`, `e^(x)` as `e^x`: the brackets that only
/// boxed a sign before a quotient, or one letter after a caret.
fn unparen_singles(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out: Vec<char> = Vec::with_capacity(chars.len());
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '^' && chars.get(i + 1) == Some(&'(') && chars.get(i + 2).is_some_and(|c| c.is_alphabetic()) && chars.get(i + 3) == Some(&')') {
            out.push('^');
            out.push(chars[i + 2]);
            i += 4;
            continue;
        }
        let prev_ok = out.last().is_none_or(|prev| matches!(prev, '=' | '+' | '-' | '*' | '/' | '(' | ' '));
        // After a star, a slash or a caret a sign still needs its brackets:
        // `cos(x) * (-sin(x))`, not `cos(x) * -sin(x)`, and `e^(-x/2)`.
        let prev_sign_ok = out
            .iter()
            .rev()
            .find(|prev| **prev != ' ')
            .is_none_or(|prev| matches!(prev, '=' | '+' | '-' | '('));
        if prev_sign_ok && chars[i] == '(' && chars.get(i + 1) == Some(&'-') {
            if let Some(close) = matching_paren(&chars, i) {
                let content: Vec<char> = chars[i + 2..close].to_vec();
                if !content.is_empty() && !top_level_sign(&content) {
                    // `(-1/2)x` is `-(1/2)x`: `-1/2x` could be read another way.
                    let split = content.contains(&'/') && chars.get(close + 1).is_some_and(|c| c.is_alphanumeric() || *c == '(');
                    out.push('-');
                    if split {
                        out.push('(');
                    }
                    out.extend(content);
                    if split {
                        out.push(')');
                    }
                    i = close + 1;
                    continue;
                }
            }
        }
        if prev_ok && chars[i] == '-' && chars.get(i + 1) == Some(&'(') {
            if let Some(close) = matching_paren(&chars, i + 1) {
                let content: Vec<char> = chars[i + 2..close].to_vec();
                if !content.is_empty() && !top_level_sign(&content) {
                    out.push('-');
                    out.extend(content);
                    i = close + 1;
                    continue;
                }
            }
        }
        out.push(chars[i]);
        i += 1;
    }
    out.into_iter().collect()
}

fn matching_paren(chars: &[char], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (offset, c) in chars[open..].iter().enumerate() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(open + offset);
                }
            }
            _ => {}
        }
    }
    None
}

/// Whether a bracketed piece holds a sum sign of its own.
fn top_level_sign(content: &[char]) -> bool {
    let mut depth = 0i32;
    for c in content {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            '+' | '-' if depth == 0 => return true,
            _ => {}
        }
    }
    false
}

/// A space before a function name glued to its coefficient: `2 sin(x)`.
fn space_before_funcs(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out: Vec<char> = Vec::with_capacity(chars.len() + 4);
    for (i, &c) in chars.iter().enumerate() {
        out.push(c);
        if c.is_ascii_digit() {
            let rest: String = chars[i + 1..].iter().collect();
            for name in ["asin", "acos", "atan", "sin", "cos", "tan", "sec", "csc", "cot", "ln", "log", "sqrt"] {
                if rest.starts_with(name) && rest[name.len()..].starts_with('(') {
                    out.push(' ');
                    break;
                }
            }
        }
    }
    out.into_iter().collect()
}

/// Product factors in textbook order: number, the letter, the rest.
fn reorder(e: &Expr) -> Expr {
    match e {
        Expr::Mul(..) => {
            // A minus on any factor belongs in front of the whole product.
            fn open<'a>(e: &'a Expr, minus: &mut bool, out: &mut Vec<&'a Expr>) {
                match e {
                    Expr::Mul(a, b) => {
                        open(a, minus, out);
                        open(b, minus, out);
                    }
                    Expr::Neg(inner) => {
                        *minus = !*minus;
                        open(inner, minus, out);
                    }
                    other => out.push(other),
                }
            }
            let (mut minus, mut factors) = (false, Vec::new());
            open(e, &mut minus, &mut factors);
            let mut factors: Vec<Expr> = factors.into_iter().map(reorder).collect();
            factors.sort_by_key(|f| match f {
                Expr::Number(_) => 0,
                Expr::X => 1,
                Expr::Pow(base, _) if matches!(base.as_ref(), Expr::X) => 1,
                Expr::Exp(base, _) if matches!(base.as_ref(), Expr::X) => 1,
                _ => 2,
            });
            let product = rebuild_mul(&factors);
            if minus { Expr::Neg(Box::new(product)) } else { product }
        }
        Expr::Add(a, b) => Expr::Add(Box::new(reorder(a)), Box::new(reorder(b))),
        Expr::Sub(a, b) => Expr::Sub(Box::new(reorder(a)), Box::new(reorder(b))),
        Expr::Neg(a) => Expr::Neg(Box::new(reorder(a))),
        Expr::Div(a, b) => Expr::Div(Box::new(reorder(a)), Box::new(reorder(b))),
        Expr::Pow(a, n) => Expr::Pow(Box::new(reorder(a)), *n),
        Expr::Exp(a, b) => Expr::Exp(Box::new(reorder(a)), Box::new(reorder(b))),
        Expr::Sqrt(a) => Expr::Sqrt(Box::new(reorder(a))),
        Expr::Abs(a) => Expr::Abs(Box::new(reorder(a))),
        Expr::Log { base, arg } => Expr::Log { base: Box::new(reorder(base)), arg: Box::new(reorder(arg)) },
        Expr::Sin(a) => Expr::Sin(Box::new(reorder(a))),
        Expr::Cos(a) => Expr::Cos(Box::new(reorder(a))),
        Expr::Tan(a) => Expr::Tan(Box::new(reorder(a))),
        Expr::Sec(a) => Expr::Sec(Box::new(reorder(a))),
        Expr::Csc(a) => Expr::Csc(Box::new(reorder(a))),
        Expr::Cot(a) => Expr::Cot(Box::new(reorder(a))),
        Expr::Asin(a) => Expr::Asin(Box::new(reorder(a))),
        Expr::Acos(a) => Expr::Acos(Box::new(reorder(a))),
        Expr::Atan(a) => Expr::Atan(Box::new(reorder(a))),
        Expr::Angle(a, unit) => Expr::Angle(Box::new(reorder(a)), *unit),
        other => other.clone(),
    }
}

fn flatten_mul<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Mul(a, b) => {
            flatten_mul(a, out);
            flatten_mul(b, out);
        }
        other => out.push(other),
    }
}

/// The factors of a product, one by one.
pub(super) fn factors_of(e: &Expr) -> Vec<Expr> {
    let mut out = Vec::new();
    flatten_mul(e, &mut out);
    out.into_iter().cloned().collect()
}

/// An expression as a writer would put it.
pub(super) fn dressed(e: &Expr) -> String {
    dress(&render_expr(&reorder(&combine_numbers(e))), false)
}

fn rebuild_mul(factors: &[Expr]) -> Expr {
    let mut iter = factors.iter();
    let first = iter.next().cloned().unwrap_or(Expr::Number(Rational::ONE));
    iter.fold(first, |acc, factor| Expr::Mul(Box::new(acc), Box::new(factor.clone())))
}

/// The sum written as separate `d/dx` parts, for a `d/dx` ask.
fn sum_split(expr: &Expr) -> Option<String> {
    let mut terms: Vec<(bool, Expr)> = Vec::new();
    flatten_sum(expr, false, &mut terms);
    if terms.len() < 2 || terms.len() > 8 {
        return None;
    }
    let mut out = String::new();
    for (neg, term) in &terms {
        let part = format!("d/dx ({})", dress(&render_expr(term), false));
        if out.is_empty() {
            if *neg {
                out.push_str("- ");
            }
            out.push_str(&part);
        } else {
            out.push_str(if *neg { " - " } else { " + " });
            out.push_str(&part);
        }
    }
    Some(out)
}

fn flatten_sum(e: &Expr, neg: bool, out: &mut Vec<(bool, Expr)>) {
    match e {
        Expr::Add(a, b) => {
            flatten_sum(a, neg, out);
            flatten_sum(b, neg, out);
        }
        Expr::Sub(a, b) => {
            flatten_sum(a, neg, out);
            flatten_sum(b, !neg, out);
        }
        Expr::Neg(a) => flatten_sum(a, !neg, out),
        other => out.push((neg, other.clone())),
    }
}

/// `4 * d/dx (x^3)` for a body with one number factor taken out.
fn constant_step(lhs: &str, expr: &Expr, letter: char) -> Option<Step> {
    let Expr::Mul(..) = expr else { return None };
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut constant: Option<&Expr> = None;
    let mut rest: Vec<Expr> = Vec::new();
    for factor in &factors {
        match *factor {
            Expr::Number(_) | Expr::Pi if constant.is_none() => constant = Some(factor),
            _ => rest.push((*factor).clone()),
        }
    }
    let constant = constant?;
    if rest.is_empty() || matches!(constant, Expr::Number(r) if *r == Rational::ONE || *r == Rational::from_int(-1)) {
        return None;
    }
    let rhs = format!("{} * d/dx ({})", dress(&render_expr(constant), false), dress(&render_expr(&rebuild_mul(&rest)), false));
    Some(named_step(lhs, &rhs, "Take the constant out.", letter))
}

/// Every `sqrt` rewritten as a half power, for the first step.
fn sqrt_rewrite(expr: &Expr) -> Option<String> {
    fn go(e: &Expr, seen: &mut bool) -> Expr {
        match e {
            Expr::Sqrt(a) => {
                *seen = true;
                Expr::Exp(Box::new(go(a, seen)), Box::new(Expr::Number(Rational::new(1, 2).unwrap_or(Rational::ZERO))))
            }
            Expr::Add(a, b) => Expr::Add(Box::new(go(a, seen)), Box::new(go(b, seen))),
            Expr::Sub(a, b) => Expr::Sub(Box::new(go(a, seen)), Box::new(go(b, seen))),
            Expr::Mul(a, b) => Expr::Mul(Box::new(go(a, seen)), Box::new(go(b, seen))),
            Expr::Div(a, b) => Expr::Div(Box::new(go(a, seen)), Box::new(go(b, seen))),
            Expr::Neg(a) => Expr::Neg(Box::new(go(a, seen))),
            Expr::Pow(a, n) => Expr::Pow(Box::new(go(a, seen)), *n),
            Expr::Exp(a, b) => Expr::Exp(Box::new(go(a, seen)), Box::new(go(b, seen))),
            Expr::Abs(a) => Expr::Abs(Box::new(go(a, seen))),
            Expr::Log { base, arg } => Expr::Log { base: Box::new(go(base, seen)), arg: Box::new(go(arg, seen)) },
            Expr::Sin(a) => Expr::Sin(Box::new(go(a, seen))),
            Expr::Cos(a) => Expr::Cos(Box::new(go(a, seen))),
            Expr::Tan(a) => Expr::Tan(Box::new(go(a, seen))),
            Expr::Sec(a) => Expr::Sec(Box::new(go(a, seen))),
            Expr::Csc(a) => Expr::Csc(Box::new(go(a, seen))),
            Expr::Cot(a) => Expr::Cot(Box::new(go(a, seen))),
            Expr::Asin(a) => Expr::Asin(Box::new(go(a, seen))),
            Expr::Acos(a) => Expr::Acos(Box::new(go(a, seen))),
            Expr::Atan(a) => Expr::Atan(Box::new(go(a, seen))),
            Expr::Angle(a, u) => Expr::Angle(Box::new(go(a, seen)), *u),
            other => other.clone(),
        }
    }
    let mut seen = false;
    let out = go(expr, &mut seen);
    seen.then(|| dress(&render_expr(&out), false))
}

/// What the top shape of the body is called, in a few plain words.
fn classify(expr: &Expr) -> &'static str {
    match expr {
        Expr::Number(_) | Expr::Pi | Expr::E => "A constant has derivative zero.",
        Expr::X => "Power rule.",
        Expr::Neg(a) => classify(a),
        Expr::Add(..) | Expr::Sub(..) => "Differentiate each term.",
        Expr::Mul(..) => {
            let mut factors = Vec::new();
            flatten_mul(expr, &mut factors);
            let varying: Vec<&Expr> = factors.iter().copied().filter(|f| !matches!(f, Expr::Number(_) | Expr::Pi | Expr::E)).collect();
            match varying.len() {
                0 => "A constant has derivative zero.",
                1 => classify(varying[0]),
                _ => "Product rule.",
            }
        }
        Expr::Div(a, b) => {
            if has_x(b) {
                "Quotient rule."
            } else {
                classify(a)
            }
        }
        Expr::Pow(base, _) => {
            if matches!(base.as_ref(), Expr::X) { "Power rule." } else { "Chain rule." }
        }
        Expr::Sqrt(a) => {
            if matches!(a.as_ref(), Expr::X) { "Power rule." } else { "Chain rule." }
        }
        Expr::Sin(a) => inner_or(a, "Derivative of sine."),
        Expr::Cos(a) => inner_or(a, "Derivative of cosine."),
        Expr::Tan(a) => inner_or(a, "Derivative of tangent."),
        Expr::Sec(a) => inner_or(a, "Derivative of secant."),
        Expr::Csc(a) => inner_or(a, "Derivative of cosecant."),
        Expr::Cot(a) => inner_or(a, "Derivative of cotangent."),
        Expr::Asin(a) => inner_or(a, "Derivative of inverse sine."),
        Expr::Acos(a) => inner_or(a, "Derivative of inverse cosine."),
        Expr::Atan(a) => inner_or(a, "Derivative of inverse tangent."),
        Expr::Exp(a, b) => {
            if has_x(a) && has_x(b) {
                "Use logarithmic differentiation."
            } else if matches!(a.as_ref(), Expr::E) {
                inner_or(b, "Derivative of e^x.")
            } else if !has_x(a) {
                inner_or(b, "Exponential rule.")
            } else if !has_x(b) {
                "Power rule."
            } else {
                "Chain rule."
            }
        }
        Expr::Log { base, arg } => {
            if matches!(base.as_ref(), Expr::E) {
                inner_or(arg, "Derivative of ln(x).")
            } else {
                inner_or(arg, "Chain rule.")
            }
        }
        Expr::Abs(_) => "Differentiate the absolute value.",
        Expr::Angle(a, _) => classify(a),
    }
}

fn inner_or(inner: &Expr, plain: &'static str) -> &'static str {
    match inner {
        Expr::X => plain,
        Expr::Neg(a) if matches!(a.as_ref(), Expr::X) => plain,
        _ => "Chain rule.",
    }
}

fn has_x(e: &Expr) -> bool {
    match e {
        Expr::X => true,
        Expr::Number(_) | Expr::Pi | Expr::E => false,
        Expr::Neg(a) | Expr::Abs(a) | Expr::Sqrt(a) | Expr::Sin(a) | Expr::Cos(a) | Expr::Tan(a)
        | Expr::Sec(a) | Expr::Csc(a) | Expr::Cot(a) | Expr::Asin(a) | Expr::Acos(a)
        | Expr::Atan(a) | Expr::Angle(a, _) => has_x(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b)
        | Expr::Exp(a, b) => has_x(a) || has_x(b),
        Expr::Pow(a, _) => has_x(a),
        Expr::Log { base, arg } => has_x(base) || has_x(arg),
    }
}

/// `u^v` with both parts moving: logs, for a named function, or the
/// direct result for a bare `d/dx`.
fn log_diff_steps(page: &[&str], lhs: &str, expr: &Expr, letter: char, is_dx: bool, dep: Option<char>) -> Option<Vec<Step>> {
    let Expr::Exp(base, expo) = expr else { return None };
    if !has_x(base) || !has_x(expo) {
        return None;
    }
    let db = diff_of(base)?;
    let dv = diff_of(expo)?;
    let ln_base = Expr::Log { base: Box::new(Expr::E), arg: base.clone() };
    let is_one = |e: &Expr| matches!(e, Expr::Number(r) if r.numer() == r.denom());
    let first = if is_one(&dv) {
        ln_base
    } else {
        Expr::Mul(Box::new(dv), Box::new(ln_base))
    };
    let second = if is_one(&db) && **expo == **base {
        Expr::Number(Rational::ONE)
    } else if is_one(&db) {
        Expr::Div(Box::new((**expo).clone()), base.clone())
    } else {
        Expr::Mul(Box::new((**expo).clone()), Box::new(Expr::Div(Box::new(db), base.clone())))
    };
    let inner = simp(&Expr::Add(Box::new(first), Box::new(second)));
    let inner_text = dress(&render_expr(&inner), false);
    let body_text = dress(&render_expr(expr), false);
    let mut variants: Vec<Vec<Step>> = Vec::new();
    if !is_dx {
        // A named function: the log chain with the plain letter.
        let dep = dep?;
        let take_logs = {
            let left = dress(&format!("ln({dep})"), false);
            let right = dress(&render_expr(&Expr::Mul(Box::new((**expo).clone()), Box::new(Expr::Log { base: Box::new(Expr::E), arg: base.clone() }))), false);
            let right = if letter == 'x' { right } else { substitute_var(&right, 'x', &letter.to_string()) };
            Step::new(format!("{left} = {right}"), "Take logs of both sides.")
        };
        let ratio = Step::new(format!("{dep}'/{dep} = {}", named_text(&inner_text, letter)), "Differentiate both sides.");
        let last = named_step(lhs, &format!("{body_text} ({inner_text})"), &format!("Multiply both sides by {dep}."), letter);
        variants.push(vec![take_logs, ratio, last.clone()]);
        variants.push(vec![last]);
    } else {
        let direct = simp(&Expr::Mul(Box::new(expr.clone()), Box::new(inner.clone())));
        let direct_text = final_texts(&direct, false)
            .into_iter()
            .next()
            .unwrap_or_else(|| dress(&render_expr(&direct), false));
        variants.push(vec![named_step(lhs, &direct_text, "Use logarithmic differentiation.", letter)]);
        variants.push(vec![named_step(lhs, &format!("{body_text} ({inner_text})"), "Use logarithmic differentiation.", letter)]);
    }
    pick(page, variants)
}

fn named_text(text: &str, letter: char) -> String {
    if letter == 'x' { text.to_string() } else { substitute_var(text, 'x', &letter.to_string()) }
}

/// Second-derivative steps, from a stated first derivative when there
/// is one and from the function itself when there is not.
fn second_steps(page: &[&str], ask: &Ask, named: &Named, def: &Def, expr: &Expr, ask_at: usize) -> Option<Vec<Step>> {
    let letter = def.letter;
    if let Some(point) = &named.point {
        // The value of the second derivative: work it, then put the point in.
        let first = diff_of(expr)?;
        let second = diff_of(&first)?;
        return value_of(page, &ask.lhs, &second, letter, point, None);
    }
    let first_lhs = first_lhs_of(ask, named, def);
    if let Some((_, rhs)) = derivative_line(page, &first_lhs, 0, ask_at) {
        let body = parse_shallow(&renamed(&rhs, letter)?)?;
        let derived = diff_of(&body)?;
        let finals = final_texts(&derived, false);
        let final_text = finals.first()?.clone();
        let rule = ruled_text(&derived, false);
        let mut variants: Vec<Vec<Step>> = Vec::new();
        if let Some(rule) = &rule {
            if norm(rule) != norm(&final_text) {
                variants.push(vec![
                    named_step(&ask.lhs, rule, classify(&body), letter),
                    named_step(&ask.lhs, &final_text, "Simplify.", letter),
                ]);
            }
        }
        variants.push(vec![named_step(&ask.lhs, &final_text, "Differentiate again.", letter)]);
        return pick(page, variants);
    }
    let first = diff_of(expr)?;
    let second = diff_of(&first)?;
    let first_text = final_texts(&first, false).into_iter().next()?;
    let second_text = final_texts(&second, false).into_iter().next()?;
    let variants = vec![
        vec![
            named_step(&first_lhs, &first_text, classify(expr), letter),
            named_step(&ask.lhs, &second_text, "Differentiate again.", letter),
        ],
        vec![named_step(&ask.lhs, &second_text, "Differentiate again.", letter)],
    ];
    pick(page, variants)
}

/// The left side of a line that sets a derivative to zero: `f'(x) = 0`.
fn zero_lhs(line: &str) -> Option<&str> {
    let (lhs, rhs) = split_eq_top(line)?;
    parse(rhs.trim()).ok().and_then(|e| e.constant()).filter(|v| *v == Rational::ZERO)?;
    Some(lhs.trim())
}

/// Solve `f'(x) = 0`: differentiate, factor, give the solutions, then
/// the critical points, classified when the page asks for the test.
fn critical_steps(page: &[&str], ask: &Ask, ask_at: usize) -> Option<Vec<Step>> {
    let (named, letter, f_expr, stated, order, first_lhs) = match &ask.kind {
        Kind::Dx { body, letter } => {
            let body_x = renamed(body, *letter)?;
            let expr = parse_shallow(&body_x)?;
            (None, *letter, expr, None, 1, format!("d/d{letter} ({body})"))
        }
        Kind::Dx2 { body, letter } => {
            let body_x = renamed(body, *letter)?;
            let expr = parse_shallow(&body_x)?;
            (None, *letter, expr, None, 2, format!("d/d{letter} ({body})"))
        }
        Kind::Named(named) if named.order == 2 && named.point.is_none() => {
            let def = find_def(page, named.name, ask_at)?;
            let letter = def.letter;
            let body_x = renamed(&def.body, letter)?;
            let expr = parse_shallow(&body_x)?;
            let stated = derivative_line(page, &ask.lhs, 0, ask_at)
                .or_else(|| derivative_line(page, &format!("{}''({})", named.name, letter), 0, ask_at))
                .map(|(_, rhs)| rhs);
            (Some(named.name), letter, expr, stated, 2, format!("{}'({})", named.name, letter))
        }
        Kind::Named(named) if named.order == 1 && named.point.is_none() => {
            let def = find_def(page, named.name, ask_at)?;
            let letter = def.letter;
            let body_x = renamed(&def.body, letter)?;
            let expr = parse_shallow(&body_x)?;
            let stated = derivative_line(page, &ask.lhs, 0, ask_at)
                .or_else(|| {
                    derivative_line(page, &format!("{}'({})", named.name, letter), 0, ask_at)
                })
                .or_else(|| derivative_line(page, &format!("d{}/d{}", named.name, letter), 0, ask_at))
                .map(|(_, rhs)| rhs);
            (Some(named.name), letter, expr, stated, 1, ask.lhs.clone())
        }
        _ => return None,
    };
    let derived = match &stated {
        Some(rhs) => {
            let body = renamed(rhs, letter)?;
            parse_shallow(&body)?
        }
        None => {
            let first = diff_of(&f_expr)?;
            if order == 2 { diff_of(&first)? } else { first }
        }
    };
    let derived_text = final_texts(&derived, false).into_iter().next()?;
    let why1 = if stated.is_some() {
        "Substitute the derivative.".to_string()
    } else if let Some(name) = named {
        format!("Differentiate {}({}).", name, letter)
    } else {
        "Differentiate.".to_string()
    };
    // Words after the `= 0` line break the checker's context; restate
    // the derivative so the lines after it still prove. A second
    // derivative ask shows the first derivative, then the second.
    let mut steps = Vec::new();
    if order == 2 {
        let first = diff_of(&f_expr)?;
        let first_text = final_texts(&first, false).into_iter().next()?;
        steps.push(named_step(&first_lhs, &first_text, classify(&f_expr), letter));
        let second_lhs = match named {
            Some(name) => format!("{name}''({letter})"),
            None => ask.lhs.clone(),
        };
        steps.push(named_step(&second_lhs, &derived_text, "Differentiate again.", letter));
    } else if ask_at + 1 < page.len() && named.is_some() {
        steps.push(named_step(&ask.lhs, &derived_text, &why1, letter));
    }
    let zero_line = Step::new(
        format!("{derived_text} = 0"),
        if order == 2 {
            "Set the second derivative to zero.".to_string()
        } else if steps.is_empty() {
            why1.clone()
        } else {
            "Set the derivative to zero.".to_string()
        },
    );
    let Some((middle, roots)) = solve_zero_steps(&derived, letter, &derived_text) else {
        // Any other equation is solved as one: `2x ln(x) + x = 0`.
        if let Some(solved) = super::algebra::plan(&[&zero_line.line], None).and_then(|solved| kept_inside(solved, &f_expr, named?, letter)) {
            let mut whole = steps.clone();
            whole.push(zero_line.clone());
            whole.extend(solved);
            if let Some(picked) = pick(page, vec![whole]) {
                return Some(picked);
            }
        }
        // No solve past the derivative itself: show the derivative
        // line, which is as far as the checker follows.
        if named.is_some() {
            if order == 2 {
                return pick(page, vec![steps]);
            }
            return pick(page, vec![vec![named_step(&ask.lhs, &derived_text, &why1, letter)]]);
        }
        return None;
    };
    // A root where the function has no value is no critical point.
    let name = named.unwrap_or('f');
    let middle = kept_inside(middle, &f_expr, name, letter)?;
    let roots: Vec<_> = roots.into_iter().filter(|(at, _)| !no_value_at(&f_expr, &num(*at))).collect();
    let divided = middle.iter().any(|s| s.why.starts_with("Divide by"));
    let solutions_step = middle.last().cloned()?;
    steps.push(zero_line.clone());
    steps.extend(middle);
    let mut full = steps.clone();
    if let Some(name) = named {
        let test_asked = page
            .iter()
            .any(|line| line.to_ascii_lowercase().contains("second derivative"));
        let second = if test_asked { diff_of(&derived) } else { None };
        let mut values: Vec<(Rational, Rational)> = Vec::new();
        let mut values_ok = true;
        for (r, _) in &roots {
            match eval_at(&f_expr, *r) {
                Some(v) => values.push((*r, v)),
                None => {
                    values_ok = false;
                    break;
                }
            }
        }
        if values_ok {
            for (r, v) in &values {
                let rr = rat_text(*r);
                full.push(Step::new(
                    format!("{}({}) = {}", name, rr, rat_text(*v)),
                    format!("Put in {letter} = {rr}."),
                ));
                if test_asked {
                    if let (Some(_), Some(w)) = (&second, second.as_ref().and_then(|e| eval_at(e, *r))) {
                        let vv = rat_text(w);
                        let why = if w.numer() > 0 {
                            format!("{name}''({rr}) = {vv} > 0, so it is a local minimum.")
                        } else if w.numer() < 0 {
                            format!("{name}''({rr}) = {vv} < 0, so it is a local maximum.")
                        } else {
                            "The second derivative test is inconclusive there.".to_string()
                        };
                        full.push(Step::new(format!("{name}''({rr}) = {vv}"), why));
                    }
                }
            }
        }
    }
    let mut variants = vec![full.clone()];
    if divided {
        let mut without = full.clone();
        if let Some(at) = without.iter().position(|s| s.why.starts_with("Divide by")) {
            without.remove(at);
        }
        variants.push(without);
    }
    variants.push(vec![zero_line, solutions_step.clone()]);
    variants.push(vec![steps[0].clone(), solutions_step]);
    if let Some(picked) = pick(page, variants) {
        return Some(picked);
    }
    // Past the solve the checker may still follow the derivative
    // itself, in one of its written forms.
    if named.is_some() && order == 1 {
        let mut fallback: Vec<Vec<Step>> = Vec::new();
        let raw = dress(&render_expr(&derived), false);
        fallback.push(vec![named_step(&ask.lhs, &raw, &why1, letter)]);
        if let Some(text) = distributed_text(&derived) {
            fallback.push(vec![named_step(&ask.lhs, &clean_signs(&text), &why1, letter)]);
        }
        if let Some(text) = super::limit::render_expr(&derived) {
            fallback.push(vec![named_step(&ask.lhs, &clean_signs(&text), &why1, letter)]);
        }
        for text in final_texts(&derived, false) {
            fallback.push(vec![named_step(&ask.lhs, &text, &why1, letter)]);
            fallback.push(vec![Step::new(format!("{text} = 0"), why1.clone())]);
        }
        return pick(page, fallback);
    }
    None
}

/// The steps with every answer left out where `f` has no value, and the
/// reason said. None when no answer is left.
fn kept_inside(mut steps: Vec<Step>, f: &Expr, name: char, letter: char) -> Option<Vec<Step>> {
    let at = |piece: &str| split_eq_top(piece).filter(|(l, _)| l.trim().chars().eq([letter])).and_then(|(_, r)| parse(r.trim()).ok());
    let last = steps.last_mut()?;
    let pieces: Vec<String> = last.line.split(" or ").map(str::to_string).collect();
    let (out, kept): (Vec<String>, Vec<String>) = pieces.into_iter().partition(|piece| at(piece).is_some_and(|v| no_value_at(f, &v)));
    if kept.is_empty() {
        return None;
    }
    if !out.is_empty() {
        last.line = kept.join(" or ");
        last.why = format!("{} {name}({letter}) has no value at {}.", last.why, out.join(" or "));
    }
    Some(steps)
}

/// The steps that solve an equation set to zero, with their roots.
type ZeroSolve = (Vec<Step>, Vec<(Rational, usize)>);

/// Steps from `{derived} = 0` to the solutions line, with the roots:
/// divide out a shared number, factor, then set each factor to zero.
/// A rational derivative is put over one denominator first; a
/// factored derivative reads off its linear factors, with factors
/// that are never zero (an exponential, a mere number) set aside.
fn solve_zero_steps(derived: &Expr, letter: char, derived_text: &str) -> Option<ZeroSolve> {
    if let Ok(mut poly) = Polynomial::from_expr(derived) {
        if poly.degree().is_none_or(|d| d == 0) {
            return None;
        }
        let mut steps: Vec<Step> = Vec::new();
        // Divide by the number every coefficient shares.
        let degree = poly.degree()?;
        let coeffs: Vec<Rational> = (0..=degree).map(|p| poly.coeff(p)).collect();
        if coeffs.iter().all(|c| c.denom() == 1) {
            let g = coeffs.iter().fold(0i128, |a, c| gcd128(a, c.numer()));
            if g > 1 {
                if let Ok(scaled) = poly.divide(Rational::from_int(g)) {
                    poly = scaled;
                    steps.push(Step::new(
                        format!("{} = 0", super::limit::render_poly_of(&poly)),
                        format!("Divide by {g}."),
                    ));
                }
            }
        }
        if let Some(roots) = rational_roots(&poly) {
            if poly.degree().is_some_and(|d| (2..=12).contains(&d)) {
                if let Some(eq) = factored_eq_text(&poly, &roots) {
                    if steps.last().is_none_or(|s| s.line != eq) {
                        steps.push(Step::new(eq, "Factor."));
                    }
                }
            }
            steps.push(solutions_step_of(&roots, letter));
            return Some((steps, roots));
        }
    }
    if let Some(solved) = solve_rational_zero(derived, letter, derived_text) {
        return Some(solved);
    }
    solve_factored_zero(derived, letter)
}

fn solutions_step_of(roots: &[(Rational, usize)], letter: char) -> Step {
    let text = roots
        .iter()
        .map(|(r, _)| format!("{letter} = {}", rat_text(*r)))
        .collect::<Vec<_>>()
        .join(" or ");
    Step::new(text, "Set each factor to zero.")
}

/// A rational derivative set to zero through its numerator:
/// `(x^2 - 1)/x^2 = 0`, factored, then the roots that are not holes.
fn solve_rational_zero(derived: &Expr, letter: char, derived_text: &str) -> Option<ZeroSolve> {
    let function = RationalFunction::from_expr(derived).ok()?;
    let poly = function.numerator.clone();
    if poly.degree().is_none_or(|d| d == 0) || function.denominator.degree().is_none_or(|d| d == 0) {
        return None;
    }
    let roots = rational_roots(&poly)?;
    if roots.is_empty() {
        return None;
    }
    for (r, _) in &roots {
        if function.denominator.evaluate(*r) == Some(Rational::ZERO)
            || function.exclusions.iter().any(|ex| ex.evaluate(*r) == Some(Rational::ZERO))
        {
            return None;
        }
    }
    let den_e = super::limit::poly_to_expr(&function.denominator);
    let mut steps: Vec<Step> = Vec::new();
    let whole = Expr::Div(Box::new(super::limit::poly_to_expr(&poly)), Box::new(den_e.clone()));
    let div_text = dress(&render_expr(&whole), false);
    if !matches!(derived, Expr::Div(..)) && norm(&div_text) != norm(derived_text) {
        steps.push(Step::new(format!("{div_text} = 0"), "Put over one denominator."));
    }
    if poly.degree().is_some_and(|d| d >= 2) {
        let factored = factored_expr(&poly, &roots)?;
        let whole = Expr::Div(Box::new(factored), Box::new(den_e));
        steps.push(Step::new(format!("{} = 0", dress(&render_expr(&whole), false)), "Factor."));
    }
    steps.push(solutions_step_of(&roots, letter));
    Some((steps, roots))
}

/// A derivative already factored (or factorable) as a product: read
/// the roots off the linear factors. Any other factor refuses.
fn solve_factored_zero(derived: &Expr, letter: char) -> Option<ZeroSolve> {
    let factored = factored_candidate(derived)?;
    let mut factors: Vec<&Expr> = Vec::new();
    flatten_mul(&factored, &mut factors);
    if factors.len() > 12 {
        return None;
    }
    let mut roots: Vec<Rational> = Vec::new();
    for factor in factors {
        let base = match factor {
            Expr::Pow(b, _) => (**b).clone(),
            other => other.clone(),
        };
        match &base {
            Expr::Exp(a, _) => {
                if matches!(&**a, Expr::Number(r) if r.is_zero()) {
                    return None;
                }
                continue;
            }
            Expr::Number(r) => {
                if r.is_zero() {
                    return None;
                }
                continue;
            }
            _ => {}
        }
        let poly = Polynomial::from_expr(&base).ok()?;
        if poly.degree() != Some(1) {
            return None;
        }
        let root = poly.coeff(0).negated()?.over(poly.coeff(1))?;
        if !roots.contains(&root) {
            roots.push(root);
        }
    }
    if roots.is_empty() {
        return None;
    }
    roots.sort_by(|a, b| (b.numer() * a.denom()).cmp(&(a.numer() * b.denom())));
    let roots: Vec<(Rational, usize)> = roots.into_iter().map(|r| (r, 1)).collect();
    let mut steps: Vec<Step> = Vec::new();
    let factored_text = dress(&render_expr(&reorder(&combine_numbers(&factored))), false);
    steps.push(Step::new(format!("{factored_text} = 0"), "Factor."));
    steps.push(solutions_step_of(&roots, letter));
    Some((steps, roots))
}

/// Every rational root of `poly` with its multiplicity, largest first.
/// None when a root is not rational, or the numbers are too large
/// to search.
fn rational_roots(poly: &Polynomial) -> Option<Vec<(Rational, usize)>> {
    fn bump(roots: &mut Vec<(Rational, usize)>, r: Rational) {
        match roots.iter_mut().find(|(at, _)| *at == r) {
            Some((_, n)) => *n += 1,
            None => roots.push((r, 1)),
        }
    }
    fn divisors(mut n: i128) -> Vec<i128> {
        if n < 0 {
            n = -n;
        }
        let mut out = Vec::new();
        let mut d = 1i128;
        while d * d <= n {
            if n % d == 0 {
                out.push(d);
                if d * d != n {
                    out.push(n / d);
                }
            }
            d += 1;
        }
        out
    }
    let mut rest = poly.clone();
    let mut roots: Vec<(Rational, usize)> = Vec::new();
    while !rest.is_zero() && rest.coeff(0).is_zero() {
        let linear = Polynomial::trimmed(vec![Rational::ZERO, Rational::ONE]);
        let (q, rem) = rest.div_rem(&linear).ok()?;
        if !rem.is_zero() {
            break;
        }
        rest = q;
        bump(&mut roots, Rational::ZERO);
    }
    if rest.degree().is_some_and(|d| d >= 1) {
        let degree = rest.degree()?;
        let coeffs: Vec<Rational> = (0..=degree).map(|p| rest.coeff(p)).collect();
        let mut scale: i128 = 1;
        for c in &coeffs {
            scale = scale.checked_mul(c.denom())?;
            if scale > 1_000_000 {
                return None;
            }
        }
        let ints: Vec<i128> = coeffs.iter().map(|c| c.numer() * (scale / c.denom())).collect();
        if ints.iter().any(|n| n.abs() > 1_000_000) {
            return None;
        }
        let (a0, an) = (ints[0].abs(), ints[degree].abs());
        if a0 == 0 || an == 0 {
            return None;
        }
        let mut candidates: Vec<Rational> = Vec::new();
        for p in divisors(a0) {
            for q in divisors(an) {
                for sign in [1i128, -1] {
                    if let Some(r) = Rational::new(sign * p, q) {
                        if !candidates.contains(&r) {
                            candidates.push(r);
                        }
                    }
                }
            }
        }
        candidates.sort_by(|a, b| {
            (b.numer() * a.denom()).cmp(&(a.numer() * b.denom()))
        });
        for r in candidates {
            let mut count = 0usize;
            loop {
                if rest.is_zero() || rest.degree().is_none() {
                    break;
                }
                let linear = Polynomial::trimmed(vec![r.negated().unwrap_or(r), Rational::ONE]);
                let (q, rem) = rest.div_rem(&linear).ok()?;
                if !rem.is_zero() {
                    break;
                }
                rest = q;
                count += 1;
            }
            if count > 0 {
                roots.push((r, count));
            }
        }
        if !rest.is_zero() && rest.degree().is_some_and(|d| d >= 1) {
            return None;
        }
    }
    roots.sort_by(|a, b| (b.0.numer() * a.0.denom()).cmp(&(a.0.numer() * b.0.denom())));
    Some(roots)
}

/// The factored form of `poly`, from its roots: `(x - 1)(x + 1)`.
fn factored_expr(poly: &Polynomial, roots: &[(Rational, usize)]) -> Option<Expr> {
    let mut factors: Vec<Expr> = Vec::new();
    if poly.leading() != Rational::ONE {
        factors.push(num(poly.leading()));
    }
    for (r, m) in roots {
        let lin = super::limit::mk_sub(Expr::X, num(*r));
        factors.push(super::limit::mk_pow(lin, *m as i32));
    }
    factors.into_iter().reduce(super::limit::mk_mul)
}

/// The factored form of `poly = 0`, from its roots: `(x - 1)(x + 1) = 0`.
fn factored_eq_text(poly: &Polynomial, roots: &[(Rational, usize)]) -> Option<String> {
    let whole = factored_expr(poly, roots)?;
    super::limit::render_expr(&whole).map(|t| format!("{t} = 0"))
}

/// The first-derivative left side matching a second-derivative ask.
fn first_lhs_of(ask: &Ask, named: &Named, def: &Def) -> String {
    let compact: String = ask.lhs.chars().filter(|c| !c.is_whitespace()).collect();
    if compact.starts_with("d^2") {
        format!("d{}/d{}", named.name, named.ind)
    } else if let Some(var) = named.arg_var {
        format!("{}'({})", named.name, var)
    } else {
        let _ = def;
        format!("{}'", named.name)
    }
}

/// `f(3)`: put the point into the function itself, then simplify.
fn function_value_steps(
    page: &[&str],
    lhs: &str,
    expr: &Expr,
    letter: char,
    point: &(String, Rational),
) -> Option<Vec<Step>> {
    let (point_text, point_value) = point;
    let value_text = match eval_at(expr, *point_value) {
        Some(v) => rat_text(v),
        None => const_value(&subst_number(expr, *point_value))?.text(),
    };
    let substituted = subst_number(expr, *point_value);
    let sub_text = dress(&render_expr(&combine_numbers(&reorder(&substituted))), false);
    let put_in = format!("Put in {letter} = {point_text}.");
    let variants = vec![
        vec![
            named_step(lhs, &sub_text, &put_in, letter),
            named_step(lhs, &value_text, "Simplify.", letter),
        ],
        vec![named_step(lhs, &value_text, &put_in, letter)],
    ];
    pick(page, variants)
}

/// Value-at-a-point steps for `f'(2)`, from the function itself.
fn value_steps(page: &[&str], ask: &Ask, named: &Named, def: &Def, expr: &Expr, point: &(String, Rational), ask_at: usize) -> Option<Vec<Step>> {
    let letter = def.letter;
    let derived = diff_of(expr)?;
    let first_lhs = format!("{}'({})", named.name, letter);
    let written = derivative_line(page, &first_lhs, 0, ask_at)
        .or_else(|| derivative_line(page, &format!("d{}/d{}", named.name, letter), 0, ask_at))
        .or_else(|| derivative_line(page, &format!("{}'", named.name), 0, ask_at))
        .map(|(_, rhs)| rhs);
    let symbolic = match &written {
        Some(rhs) => {
            let body = parse_shallow(&renamed(rhs, letter)?)?;
            (body, false)
        }
        None => (derived, true),
    };
    value_of(page, &ask.lhs, &symbolic.0, letter, point, written.as_deref())
}

/// Put the point into a derivative and finish: substituted, then value.
fn value_of(page: &[&str], lhs: &str, derived: &Expr, letter: char, point: &(String, Rational), written: Option<&str>) -> Option<Vec<Step>> {
    let (point_text, point_value) = point;
    let value_text = match eval_at(derived, *point_value) {
        Some(v) => rat_text(v),
        None => const_value(&subst_number(derived, *point_value))?.text(),
    };
    let symbolic_text = final_texts(derived, false).into_iter().next()?;
    let bracketed = format!("({point_text})");
    let substituted = plain_numbers(&substitute_var(&symbolic_text, 'x', &bracketed).replace(&format!("({bracketed})"), &bracketed));
    let value = Step::new(format!("{lhs} = {value_text}"), "Simplify.");
    let put_in = Step::new(format!("{lhs} = {substituted}"), "Substitute the value.");
    let direct = Step::new(value.line.clone(), "Substitute the value.");
    let mut variants = Vec::new();
    // With no derivative line on the page, it is the first thing to show.
    if let Some(sym_lhs) = symbolic_lhs(lhs, letter).filter(|_| written.is_none()) {
        let sym = named_step(&sym_lhs, &symbolic_text, "Differentiate the function.", letter);
        variants.push(vec![sym.clone(), put_in.clone(), value.clone()]);
        variants.push(vec![sym, direct.clone()]);
    }
    variants.push(vec![put_in, value]);
    variants.push(vec![direct]);
    pick(page, variants)
}

/// `1/(1)` as `1/1` and `(1 + (0))` as `(1 + 0)`: a number put in keeps its
/// brackets only where a product or a power needs them.
fn plain_numbers(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '(' {
            if let Some(close) = matching_paren(&chars, i) {
                let inside = &chars[i + 1..close];
                let before = out.trim_end().chars().next_back();
                let after = chars[close + 1..].iter().find(|c| !c.is_whitespace());
                let whole = !inside.is_empty() && inside.iter().all(char::is_ascii_digit);
                let alone = matches!(before, None | Some('(' | '+' | '-' | '/' | '=')) && matches!(after, None | Some(')' | '+' | '-' | '^'));
                if whole && alone {
                    out.extend(inside);
                    i = close + 1;
                    continue;
                }
            }
        }
        out.push(chars[i]);
        i += 1;
    }
    out
}

/// `f'(2)` with no stated derivative line: the symbolic left side.
fn symbolic_lhs(lhs: &str, letter: char) -> Option<String> {
    let open = lhs.find('(')?;
    let close = lhs.rfind(')')?;
    if close <= open + 1 {
        return None;
    }
    parse(lhs[open + 1..close].trim()).ok().and_then(|e| e.constant())?;
    Some(format!("{}({})", &lhs[..open], letter))
}

/// A stated point after a derivative line: `x = 2` then the value.
fn value_after_point(page: &[&str]) -> Option<Vec<Step>> {
    let last = page.last()?.trim();
    let (lhs, rhs) = split_eq_top(last)?;
    let letter = lhs.trim();
    if letter.len() != 1 {
        return None;
    }
    let letter = letter.chars().next().filter(|c| c.is_ascii_alphabetic())?;
    let point_value = parse(rhs.trim()).ok().and_then(|e| e.constant())?;
    // The derivative line above, latest first.
    for idx in (0..page.len() - 1).rev() {
        let Some((dlhs, drhs)) = split_eq_top(page[idx]) else { continue };
        let (dlhs, drhs) = (dlhs.trim(), drhs.trim());
        if drhs.is_empty() || parse_ask(dlhs).is_none_or(|a| match &a.kind {
            Kind::Named(n) => n.order != 1 || n.point.is_some(),
            Kind::Dx { .. } | Kind::Dx2 { .. } => true,
        }) {
            continue;
        }
        let Some(Ask { kind: Kind::Named(named), .. }) = parse_ask(dlhs) else { continue };
        if named.ind != letter && named.arg_var != Some(letter) {
            continue;
        }
        let Some(def) = find_def(page, named.name, idx) else { continue };
        if def.letter != letter {
            continue;
        }
        let body = parse_shallow(drhs)?;
        let point = (rhs.trim().to_string(), point_value);
        return value_of(page, dlhs, &body, letter, &point, Some(drhs));
    }
    None
}

/// The nearest line before `to` whose left side is `lhs`, with its right side.
fn derivative_line(page: &[&str], lhs: &str, from: usize, to: usize) -> Option<(String, String)> {
    let want: String = lhs.chars().filter(|c| !c.is_whitespace()).collect();
    for line in page.iter().take(to.min(page.len())).skip(from.min(page.len())).rev() {
        let (l, r) = split_eq_top(line)?;
        let got: String = l.chars().filter(|c| !c.is_whitespace()).collect();
        if got == want && !r.trim().is_empty() {
            return Some((l.trim().to_string(), r.trim().to_string()));
        }
    }
    None
}

/// A derivative expression put to a rational point, exactly.
fn eval_at(expr: &Expr, at: Rational) -> Option<Rational> {
    subst_number(expr, at).constant()
}

fn subst_number(expr: &Expr, at: Rational) -> Expr {
    match expr {
        Expr::X => Expr::Number(at),
        Expr::Number(_) | Expr::Pi | Expr::E => expr.clone(),
        Expr::Neg(a) => Expr::Neg(Box::new(subst_number(a, at))),
        Expr::Add(a, b) => Expr::Add(Box::new(subst_number(a, at)), Box::new(subst_number(b, at))),
        Expr::Sub(a, b) => Expr::Sub(Box::new(subst_number(a, at)), Box::new(subst_number(b, at))),
        Expr::Mul(a, b) => Expr::Mul(Box::new(subst_number(a, at)), Box::new(subst_number(b, at))),
        Expr::Div(a, b) => Expr::Div(Box::new(subst_number(a, at)), Box::new(subst_number(b, at))),
        Expr::Pow(a, n) => Expr::Pow(Box::new(subst_number(a, at)), *n),
        Expr::Exp(a, b) => Expr::Exp(Box::new(subst_number(a, at)), Box::new(subst_number(b, at))),
        Expr::Sqrt(a) => Expr::Sqrt(Box::new(subst_number(a, at))),
        Expr::Abs(a) => Expr::Abs(Box::new(subst_number(a, at))),
        Expr::Log { base, arg } => Expr::Log { base: Box::new(subst_number(base, at)), arg: Box::new(subst_number(arg, at)) },
        Expr::Sin(a) => Expr::Sin(Box::new(subst_number(a, at))),
        Expr::Cos(a) => Expr::Cos(Box::new(subst_number(a, at))),
        Expr::Tan(a) => Expr::Tan(Box::new(subst_number(a, at))),
        Expr::Sec(a) => Expr::Sec(Box::new(subst_number(a, at))),
        Expr::Csc(a) => Expr::Csc(Box::new(subst_number(a, at))),
        Expr::Cot(a) => Expr::Cot(Box::new(subst_number(a, at))),
        Expr::Asin(a) => Expr::Asin(Box::new(subst_number(a, at))),
        Expr::Acos(a) => Expr::Acos(Box::new(subst_number(a, at))),
        Expr::Atan(a) => Expr::Atan(Box::new(subst_number(a, at))),
        Expr::Angle(a, u) => Expr::Angle(Box::new(subst_number(a, at)), *u),
    }
}

// ---- tangent lines ----

/// Whether the page or the wrong line plainly asks for a tangent.
fn tangent_asked(page: &[&str], wrong: Option<&str>) -> bool {
    let word = |text: &str| text.to_ascii_lowercase().contains("tangent");
    if page.last().is_some_and(|line| word(line)) || wrong.is_some_and(word) {
        return true;
    }
    // A bare `x = 1` after a definition asks for the tangent there,
    // unless a derivative line above makes it a value to put in.
    // The checker leaves such a line unproved, so it also arrives
    // as the page's wrong line.
    let last_is_wrong = wrong.is_some_and(|w| page.last().is_some_and(|l| l.trim() == w.trim()));
    if wrong.is_none() || last_is_wrong {
        if let Some(last) = page.last() {
            let text = last.trim();
            let text = if text.len() > 3 && text.get(..3).is_some_and(|p| p.eq_ignore_ascii_case("at ")) {
                text[3..].trim()
            } else {
                text
            };
            if let Some((lhs, rhs)) = split_eq_top(text) {
                let lhs = lhs.trim();
                if lhs.len() == 1
                    && lhs.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
                    && parse(rhs.trim()).ok().and_then(|e| e.constant()).is_some()
                {
                    if let Some((name, _, def)) = latest_def(page, page.len().saturating_sub(1)) {
                        if lhs.starts_with(def.letter) {
                            let has_deriv = page[..page.len().saturating_sub(1)].iter().any(|line| {
                                split_eq_top(line).is_some_and(|(l, _)| {
                                    parse_ask(l.trim()).is_some_and(|ask| {
                                        matches!(ask.kind, Kind::Named(ref n) if n.name == name && n.order == 1)
                                    })
                                })
                            });
                            if !has_deriv {
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }
    let Some(wrong) = wrong else { return false };
    let compact: String = wrong.chars().filter(|c| !c.is_whitespace()).collect();
    if compact.starts_with("y-") || compact.starts_with("y+") {
        return true;
    }
    compact.starts_with("y=") && page.iter().any(|line| {
        split_eq_top(line).is_some_and(|(lhs, _)| {
            parse_ask(lhs.trim()).is_some_and(|ask| matches!(ask.kind, Kind::Named(ref n) if n.point.is_some()))
        })
    })
}

/// The last explicit definition on the page, call or bare.
fn latest_def(page: &[&str], before: usize) -> Option<(char, bool, Def)> {
    let mut found = None;
    for line in page.iter().take(before.min(page.len())) {
        let Some((lhs, body)) = split_eq_top(line) else { continue };
        let (lhs, body) = (lhs.trim(), body.trim());
        if body.is_empty() || body.contains('\'') {
            continue;
        }
        let compact: String = lhs.chars().filter(|c| !c.is_whitespace()).collect();
        let chars: Vec<char> = compact.chars().collect();
        let (name, is_call, letter) = if chars.len() == 1 && chars[0].is_ascii_alphabetic() {
            if names_var(body, chars[0]) {
                continue;
            }
            (chars[0], false, sole_body_letter(body).unwrap_or('x'))
        } else if chars.len() == 4 && chars[0].is_ascii_alphabetic() && chars[1] == '(' && chars[3] == ')' {
            (chars[0], true, chars[2])
        } else {
            continue;
        };
        found = Some((name, is_call, Def { letter, body: body.to_string() }));
    }
    found
}

/// The point of a tangent ask: `x = 3`, a tuple, or `(x - 3)`.
fn tangent_point(text: &str, letter: char) -> Option<(String, Rational)> {
    let read_token = |rest: &str| -> Option<(String, Rational)> {
        let rest = rest.trim_start();
        let token: String = rest.chars().take_while(|c| c.is_ascii_digit() || matches!(c, '-' | '+' | '/' | '.')).collect();
        let token = token.trim_end_matches('.');
        if token.is_empty() {
            return None;
        }
        parse(token).ok().and_then(|e| e.constant()).map(|v| (token.to_string(), v))
    };
    // `x = 3`, with whatever spaces the writer left.
    let chars: Vec<char> = text.chars().collect();
    for i in 0..chars.len() {
        if chars[i] != letter {
            continue;
        }
        let mut j = i + 1;
        while j < chars.len() && chars[j].is_whitespace() {
            j += 1;
        }
        if j < chars.len() && chars[j] == '=' {
            let rest: String = chars[j + 1..].iter().collect();
            if let Some(hit) = read_token(&rest) {
                return Some(hit);
            }
        }
    }
    // `(3, 4)`
    if let Some(open) = text.find('(') {
        if let Some(comma) = text[open..].find(',') {
            let first = text[open + 1..open + comma].trim();
            if let Some(value) = parse(first).ok().and_then(|e| e.constant()) {
                return Some((first.to_string(), value));
            }
        }
    }
    // `(x - 3)` in a point-slope attempt.
    for i in 0..chars.len() {
        if chars[i] != '(' {
            continue;
        }
        let mut j = i + 1;
        while j < chars.len() && chars[j].is_whitespace() {
            j += 1;
        }
        if j >= chars.len() || chars[j] != letter {
            continue;
        }
        j += 1;
        while j < chars.len() && chars[j].is_whitespace() {
            j += 1;
        }
        if j >= chars.len() || !matches!(chars[j], '-' | '+') {
            continue;
        }
        let sign = chars[j];
        let rest: String = chars[j + 1..].iter().collect();
        let trimmed = rest.trim_start();
        let token: String = trimmed.chars().take_while(|c| c.is_ascii_digit() || matches!(c, '/' | '.')).collect();
        let token = token.trim_end_matches('.');
        if token.is_empty() {
            continue;
        }
        if let Some(mut value) = parse(token).ok().and_then(|e| e.constant()) {
            if sign == '+' {
                value = value.negated()?;
            }
            return Some((rat_text(value), value));
        }
    }
    None
}

/// `x - 3` and the like, for one point.
fn lin_text(letter: char, at: Rational) -> String {
    if at.is_zero() {
        letter.to_string()
    } else if at.numer() < 0 {
        format!("{letter} + {}", rat_text(at.negated().unwrap_or(Rational::ZERO)))
    } else {
        format!("{letter} - {}", rat_text(at))
    }
}

/// A number as written: rational when it stays rational, else the
/// constant text (`1/4`, `e`).
fn value_text_of(expr: &Expr, at: Rational) -> Option<String> {
    match eval_at(expr, at) {
        Some(v) => Some(rat_text(v)),
        None => const_value(&subst_number(expr, at)).map(|v| v.text()),
    }
}

fn rat_cmp(a: &Rational, b: &Rational) -> Option<std::cmp::Ordering> {
    let left = a.numer().checked_mul(b.denom())?;
    let right = b.numer().checked_mul(a.denom())?;
    Some(left.cmp(&right))
}

/// A closed interval as a bare line: `[0, 3]`, or `on [0, 3]`.
/// Written bounds, then the values.
fn interval_of(line: &str) -> Option<(String, Rational, String, Rational)> {
    let text = line.trim();
    let start = text.find('[')?;
    let end = text.rfind(']')?;
    if end <= start {
        return None;
    }
    let prefix = text[..start].trim();
    if !prefix.is_empty() && !prefix.chars().all(|c| c.is_ascii_alphabetic() || c.is_whitespace()) {
        return None;
    }
    let parts: Vec<&str> = text[start + 1..end].split(',').collect();
    if parts.len() != 2 {
        return None;
    }
    let lo_text = parts[0].trim().to_string();
    let hi_text = parts[1].trim().to_string();
    let lo = parse(&lo_text).ok()?.constant()?;
    let hi = parse(&hi_text).ok()?.constant()?;
    Some((lo_text, lo, hi_text, hi))
}

/// Is the last line `f'(c)` (some other letter than the function's)
/// over an interval line above it?
fn mean_value_asked(page: &[&str]) -> bool {
    let Some(last) = page.last() else { return false };
    let lhs = split_eq_top(last).map_or(last.trim(), |(lhs, _)| lhs.trim());
    let Some(ask) = parse_ask(lhs.trim()) else { return false };
    let Kind::Named(named) = &ask.kind else { return false };
    if named.order != 1 || named.point.is_some() {
        return false;
    }
    let Some(other) = named.arg_var else { return false };
    let Some(def) = find_def(page, named.name, page.len().saturating_sub(1)) else { return false };
    if def.letter == other {
        return false;
    }
    page.iter().rev().skip(1).any(|line| interval_of(line).is_some())
}

/// Mean value theorem steps: the values at the ends, the average
/// slope, that slope as `f'(c)`, and the derivative line.
fn mean_value_steps(page: &[&str]) -> Option<Vec<Step>> {
    let last_at = page.len().saturating_sub(1);
    let last = page.last()?;
    let lhs_text = split_eq_top(last).map_or(last.trim(), |(lhs, _)| lhs.trim()).to_string();
    let ask = parse_ask(&lhs_text)?;
    let Kind::Named(named) = &ask.kind else { return None };
    let (name, other) = (named.name, named.arg_var?);
    let (lo_text, lo, hi_text, hi) = page
        .iter()
        .rev()
        .skip(1)
        .find_map(|line| interval_of(line))?;
    if rat_cmp(&hi, &lo) != Some(std::cmp::Ordering::Greater) {
        return None;
    }
    let def = find_def(page, name, last_at)?;
    let letter = def.letter;
    let body_x = renamed(&def.body, letter)?;
    let expr = parse_shallow(&body_x)?;
    let vlo = eval_at(&expr, lo)?;
    let vhi = eval_at(&expr, hi)?;
    let span = hi.minus(lo)?;
    let avg = vhi.minus(vlo)?.over(span)?;
    let derived = diff_of(&expr)?;
    let derived_text = final_texts(&derived, false).into_iter().next()?;
    let f_hi = Step::new(
        format!("{name}({hi_text}) = {}", rat_text(vhi)),
        format!("Put in {letter} = {hi_text}."),
    );
    let f_lo = Step::new(
        format!("{name}({lo_text}) = {}", rat_text(vlo)),
        format!("Put in {letter} = {lo_text}."),
    );
    let avg_line = Step::new(
        format!("({name}({hi_text}) - {name}({lo_text}))/({hi_text} - {lo_text}) = {}", rat_text(avg)),
        "Average rate of change.",
    );
    let mvt_line = Step::new(
        format!("{name}'({other}) = ({name}({hi_text}) - {name}({lo_text}))/({hi_text} - {lo_text})"),
        "Mean value theorem.",
    );
    let deriv_line = named_step(&format!("{name}'({letter})"), &derived_text, classify(&expr), letter);
    let mut variants: Vec<Vec<Step>> = Vec::new();
    // Setting the derivative at c equal to the average slope, solved
    // for c when the derivative is linear enough to read off.
    let c0 = eval_at(&derived, Rational::ZERO);
    let slope = match (c0, eval_at(&derived, Rational::ONE)) {
        (Some(a), Some(b)) => b.minus(a).filter(|v| !v.is_zero()),
        _ => None,
    };
    if let (Some(c0), Some(slope)) = (c0, slope) {
        if let Some(root) = avg.minus(c0).and_then(|d| d.over(slope)) {
            let at_c = substitute_var(&derived_text, 'x', &other.to_string());
            variants.push(vec![
                f_hi.clone(),
                f_lo.clone(),
                avg_line.clone(),
                mvt_line.clone(),
                Step::new(format!("{at_c} = {}", rat_text(avg)), "Set the derivative equal to the average slope."),
                Step::new(format!("{other} = {}", rat_text(root)), format!("Solve for {other}.")),
            ]);
        }
    }
    variants.push(vec![f_hi.clone(), f_lo.clone(), avg_line.clone(), mvt_line.clone(), deriv_line]);
    variants.push(vec![f_hi.clone(), f_lo.clone(), avg_line, mvt_line]);
    variants.push(vec![f_hi, f_lo]);
    pick(page, variants)
}

/// Extremes on a closed interval: critical points inside, values at
/// them and at the ends, then the largest and smallest.
fn interval_steps(page: &[&str]) -> Option<Vec<Step>> {
    let ask_at = page.len().saturating_sub(1);
    let (lo_text, lo, hi_text, hi) = interval_of(page.last()?)?;
    if rat_cmp(&hi, &lo) != Some(std::cmp::Ordering::Greater) {
        return None;
    }
    let (name, is_call, def) = latest_def(page, ask_at)?;
    let letter = def.letter;
    let body_x = renamed(&def.body, letter)?;
    let expr = parse_shallow(&body_x)?;
    let derived = diff_of(&expr)?;
    let derived_text = final_texts(&derived, false).into_iter().next()?;
    let why1 = if is_call {
        format!("Differentiate {name}({letter}).")
    } else {
        "Differentiate.".to_string()
    };
    // The interval line breaks the checker's context for a bare
    // derivative equation; restating the derivative restores it.
    let restate = named_step(&format!("{name}'({letter})"), &derived_text, &why1, letter);
    let zero_line = Step::new(format!("{derived_text} = 0"), "Set the derivative to zero.");
    let mut middle: Vec<Step> = Vec::new();
    let mut roots: Vec<Rational> = Vec::new();
    if let Some((found_steps, found)) = solve_zero_steps(&derived, letter, &derived_text) {
        middle = found_steps;
        roots = found.iter().map(|(r, _)| *r).collect();
    }
    let inside: Vec<Rational> = roots
        .iter()
        .filter(|r| {
            rat_cmp(r, &lo) == Some(std::cmp::Ordering::Greater)
                && rat_cmp(r, &hi) == Some(std::cmp::Ordering::Less)
        })
        .cloned()
        .collect();
    let mut points: Vec<Rational> = inside.clone();
    points.push(lo);
    points.push(hi);
    let mut value_steps: Vec<Step> = Vec::new();
    for point in &points {
        if let Some(v) = value_text_of(&expr, *point) {
            value_steps.push(Step::new(
                format!("{name}({}) = {}", rat_text(*point), v),
                format!("Put in {letter} = {}.", rat_text(*point)),
            ));
        }
    }
    let absolute: Vec<Step> = match points.iter().map(|pt| eval_at(&expr, *pt)).collect::<Option<Vec<_>>>() {
        Some(values) if !values.is_empty() => {
            let mut best_max = 0usize;
            let mut best_min = 0usize;
            for i in 1..values.len() {
                if rat_cmp(&values[i], &values[best_max]) == Some(std::cmp::Ordering::Greater) {
                    best_max = i;
                }
                if rat_cmp(&values[i], &values[best_min]) == Some(std::cmp::Ordering::Less) {
                    best_min = i;
                }
            }
            vec![
                Step::new(
                    format!(
                        "{} on [{}, {}] has maximum {} at {} = {}",
                        def.body,
                        lo_text,
                        hi_text,
                        rat_text(values[best_max]),
                        letter,
                        rat_text(points[best_max])
                    ),
                    "Find the largest value.",
                ),
                Step::new(
                    format!(
                        "{} on [{}, {}] has minimum {} at {} = {}",
                        def.body,
                        lo_text,
                        hi_text,
                        rat_text(values[best_min]),
                        letter,
                        rat_text(points[best_min])
                    ),
                    "Find the smallest value.",
                ),
            ]
        }
        _ => Vec::new(),
    };
    let mut variants: Vec<Vec<Step>> = Vec::new();
    let with_solve = |head: &[Step]| -> Vec<Step> {
        let mut v: Vec<Step> = head.to_vec();
        v.push(zero_line.clone());
        v.extend(middle.iter().cloned());
        v.extend(value_steps.iter().cloned());
        v.extend(absolute.iter().cloned());
        v
    };
    variants.push(with_solve(std::slice::from_ref(&restate)));
    variants.push(with_solve(&[]));
    let mut no_absolute = vec![restate];
    no_absolute.push(zero_line.clone());
    no_absolute.extend(middle.iter().cloned());
    no_absolute.extend(value_steps.iter().cloned());
    variants.push(no_absolute);
    variants.push(value_steps.clone());
    if !absolute.is_empty() {
        variants.push(absolute);
    }
    variants.push(value_steps);
    pick(page, variants)
}

/// A bare or pending `L(<letter>)` ask line.
fn linear_ask(line: &str) -> Option<char> {
    let core = line.trim().trim_end_matches('=').trim();
    let chars: Vec<char> = core.chars().collect();
    match chars.as_slice() {
        ['L', '(', letter, ')'] if letter.is_ascii_alphabetic() => Some(*letter),
        _ => None,
    }
}

/// Linear approximation at the stated point: `f(a)`, `f'(a)`, then
/// `L(x) = f(a) + f'(a)(x - a)`.
fn linear_steps(page: &[&str], ask_at: usize) -> Option<Vec<Step>> {
    let letter = linear_ask(page.last()?)?;
    // The function definition, not a bare point line like `a = 4`:
    // a call form, or a bare name whose body is in the letter.
    let mut found: Option<(char, Def)> = None;
    for line in page.iter().take(ask_at.min(page.len())) {
        let Some((lhs, body)) = split_eq_top(line) else { continue };
        let lhs = lhs.trim();
        let body = body.trim();
        if body.contains('\'') {
            continue;
        }
        let chars: Vec<char> = lhs.chars().collect();
        match chars.as_slice() {
            [name, '(', var, ')'] if name.is_ascii_alphabetic() && *var == letter => {
                found = Some((*name, Def { letter, body: body.to_string() }));
            }
            [name] if name.is_ascii_alphabetic() && sole_body_letter(body) == Some(letter) => {
                found = Some((*name, Def { letter, body: body.to_string() }));
            }
            _ => {}
        }
    }
    let (name, def) = found?;
    let point = stated_point(page, 'a', ask_at)
        .or_else(|| stated_point(page, letter, ask_at))
        .or_else(|| {
            page.iter()
                .take(ask_at)
                .rev()
                .find_map(|line| tangent_point(line, letter))
        })?;
    let (a_text, a) = point;
    let body_x = renamed(&def.body, letter)?;
    let expr = parse_shallow(&body_x)?;
    let derived = diff_of(&expr)?;
    let f_val = value_text_of(&expr, a)?;
    let slope_val = value_text_of(&derived, a)?;
    let sym_text = final_texts(&derived, false).into_iter().next()?;
    let at_lhs = format!("{name}({a_text})");
    let prime_lhs = format!("{name}'({letter})");
    let prime_at = format!("{name}'({a_text})");
    let f_line = Step::new(format!("{at_lhs} = {f_val}"), format!("Put in {letter} = {a_text}."));
    let sym_line = named_step(&prime_lhs, &sym_text, classify(&expr), letter);
    let slope_line = Step::new(format!("{prime_at} = {slope_val}"), format!("Put in {letter} = {a_text}."));
    let rhs = approx_rhs(&f_val, &slope_val, letter, a);
    let l_line = Step::new(format!("L({letter}) = {rhs}"), "Write the linear approximation.");
    let variants = vec![
        vec![f_line.clone(), sym_line.clone(), slope_line.clone(), l_line.clone()],
        vec![f_line.clone(), slope_line.clone(), l_line.clone()],
        vec![sym_line, slope_line, l_line.clone()],
        vec![l_line],
    ];
    pick(page, variants)
}

/// `f(a) + f'(a)(x - a)` as one written right side.
fn approx_rhs(f_val: &str, slope: &str, letter: char, a: Rational) -> String {
    let lin = lin_text(letter, a);
    let term = if slope == "1" {
        format!("({lin})")
    } else if let Some(stripped) = slope.strip_prefix('-') {
        format!("-{stripped}({lin})")
    } else if slope.contains('/') {
        format!("({slope})({lin})")
    } else {
        format!("{slope}({lin})")
    };
    if f_val == "0" {
        term
    } else if let Some(rest) = term.strip_prefix('-') {
        format!("{f_val} - {rest}")
    } else {
        format!("{f_val} + {term}")
    }
}

/// Tangent steps: the slope, point-slope form, then collected.
fn tangent(page: &[&str], wrong: Option<&str>) -> Option<Vec<Step>> {
    if wrong.is_none() {
        if let Some(line) = page.last() {
            if line.to_ascii_lowercase().contains("tangent") {
                let rhs = line.rsplit('=').next().unwrap_or("");
                if !rhs.trim().is_empty() && !rhs.contains(':') {
                    return None;
                }
            }
        }
    }
    let ask_text = match wrong {
        Some(wrong) if wrong.to_ascii_lowercase().contains("tangent") || is_point_slope(wrong) => wrong.to_string(),
        _ => page.last()?.to_string(),
    };
    // The point line itself can look like a definition (`x = 1`); when it
    // is the ask, the definition is the line above it.
    let before = if wrong.is_none()
        && split_eq_top(&ask_text).is_some_and(|(lhs, rhs)| {
            lhs.trim().len() == 1
                && parse(rhs.trim()).ok().and_then(|e| e.constant()).is_some()
        }) {
        page.len().saturating_sub(1)
    } else {
        page.len()
    };
    let (name, is_call, def) = latest_def(page, before)?;
    let letter = def.letter;
    let (point_text, point) = tangent_point(&ask_text, letter)?;
    let body_x = renamed(&def.body, letter)?;
    let expr = parse_shallow(&body_x)?;
    let on = eval_at(&expr, point)?;
    let slope = eval_at(&diff_of(&expr)?, point)?;
    let prefix = match ask_text.find(':') {
        Some(at) if ask_text[..at].to_ascii_lowercase().contains("tangent") => format!("{}: ", ask_text[..at].trim()),
        _ => String::new(),
    };
    let lin = lin_text(letter, point);
    let y_side = if on.is_zero() {
        "y".to_string()
    } else if on.numer() < 0 {
        format!("y + {}", rat_text(on.negated()?))
    } else {
        format!("y - {}", rat_text(on))
    };
    let factor = if slope == Rational::ONE {
        String::new()
    } else if slope == Rational::ONE.negated()? {
        "-".to_string()
    } else {
        crate::insight::num_text(&slope)
    };
    let rhs = if factor.is_empty() {
        lin.clone()
    } else if factor == "-" {
        format!("-({lin})")
    } else {
        format!("{factor}({lin})")
    };
    let point_slope = format!("{y_side} = {rhs}");
    let intercept = on.minus(slope.times(point)?)?;
    let mut poly = vec![intercept, slope];
    while poly.len() > 1 && poly[poly.len() - 1].is_zero() {
        poly.pop();
    }
    let final_rhs = render_poly(&poly);
    let final_rhs = if letter == 'x' { final_rhs } else { substitute_var(&final_rhs, 'x', &letter.to_string()) };
    let final_line = format!("y = {final_rhs}");
    let slope_step = (is_call && {
        let line_text = format!("{}'({point_text}) = {}", name, rat_text(slope));
        !page.iter().any(|line| norm(line) == norm(&line_text))
    })
    .then(|| Step::new(format!("{}'({point_text}) = {}", name, rat_text(slope)), "Find the slope."));
    let with_prefix = |line: &str| Step::new(format!("{prefix}{line}"), line_side_why(line, &point_slope));
    let variants: Vec<Vec<Step>> = {
        let mut list: Vec<Vec<Step>> = Vec::new();
        if !prefix.is_empty() {
            let mut steps: Vec<Step> = Vec::new();
            if let Some(step) = &slope_step {
                steps.push(step.clone());
            }
            steps.push(with_prefix(&point_slope));
            steps.push(Step::new(format!("{prefix}{final_line}"), "Simplify."));
            list.push(steps);
            list.push(vec![Step::new(format!("{prefix}{final_line}"), "Find the tangent line.")]);
        }
        let mut steps: Vec<Step> = Vec::new();
        if let Some(step) = &slope_step {
            steps.push(step.clone());
        }
        steps.push(Step::new(point_slope.clone(), "Use the point-slope form."));
        let without_final = steps.clone();
        steps.push(Step::new(final_line.clone(), "Simplify."));
        list.push(steps);
        // After a words line the collected form may stay grey while
        // point-slope proves; prefer the full sequence when it does.
        list.push(without_final);
        list.push(vec![Step::new(final_line, "Find the tangent line.")]);
        list
    };
    pick(page, variants)
}

/// The why for a point-slope line under a tangent prefix.
fn line_side_why(line: &str, point_slope: &str) -> &'static str {
    if line == point_slope { "Use the point-slope form." } else { "Simplify." }
}

fn is_point_slope(text: &str) -> bool {
    let compact: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    (compact.starts_with("y-") || compact.starts_with("y+")) && compact.contains("(x-") || compact.contains("(x+")
}

// ---- the wider derivative, and choosing steps ----

/// The insight derivative, widened to fractional powers where needed.
fn diff_of(expr: &Expr) -> Option<Expr> {
    diff(expr).or_else(|| diff_wide(expr))
}

fn num(r: Rational) -> Expr {
    Expr::Number(r)
}

fn mk_add(a: Expr, b: Expr) -> Expr {
    match (&a, &b) {
        (Expr::Number(x), Expr::Number(y)) => x.plus(*y).map_or_else(|| Expr::Add(Box::new(a), Box::new(b)), num),
        (Expr::Number(x), _) if x.is_zero() => b,
        (_, Expr::Number(y)) if y.is_zero() => a,
        _ => Expr::Add(Box::new(a), Box::new(b)),
    }
}

fn mk_sub(a: Expr, b: Expr) -> Expr {
    match (&a, &b) {
        (Expr::Number(x), Expr::Number(y)) => x.minus(*y).map_or_else(|| Expr::Sub(Box::new(a), Box::new(b)), num),
        (_, Expr::Number(y)) if y.is_zero() => a,
        (Expr::Number(x), _) if x.is_zero() => match b {
            Expr::Number(y) => y.negated().map_or_else(|| Expr::Sub(Box::new(a), Box::new(b)), num),
            other => Expr::Neg(Box::new(other)),
        },
        _ => Expr::Sub(Box::new(a), Box::new(b)),
    }
}

fn mk_mul(a: Expr, b: Expr) -> Expr {
    match (&a, &b) {
        (Expr::Number(x), Expr::Number(y)) => x.times(*y).map_or_else(|| Expr::Mul(Box::new(a), Box::new(b)), num),
        (Expr::Number(x), _) if x.is_zero() => num(Rational::ZERO),
        (_, Expr::Number(y)) if y.is_zero() => num(Rational::ZERO),
        (Expr::Number(x), _) if x.numer() == x.denom() => b,
        (_, Expr::Number(y)) if y.numer() == y.denom() => a,
        _ => Expr::Mul(Box::new(a), Box::new(b)),
    }
}

fn mk_neg(e: Expr) -> Expr {
    match e {
        Expr::Number(r) => r.negated().map_or_else(|| Expr::Neg(Box::new(num(r))), num),
        Expr::Neg(inner) => *inner,
        other => Expr::Neg(Box::new(other)),
    }
}

/// The same rules with written fractional powers kept as powers.
fn diff_wide(e: &Expr) -> Option<Expr> {
    match e {
        Expr::Number(_) | Expr::Pi | Expr::E => Some(num(Rational::ZERO)),
        Expr::X => Some(num(Rational::ONE)),
        Expr::Neg(a) => diff_wide(a).map(mk_neg),
        Expr::Add(a, b) => Some(mk_add(diff_wide(a)?, diff_wide(b)?)),
        Expr::Sub(a, b) => Some(mk_sub(diff_wide(a)?, diff_wide(b)?)),
        Expr::Mul(a, b) => {
            let (da, db) = (diff_wide(a)?, diff_wide(b)?);
            Some(mk_add(mk_mul(da, (**b).clone()), mk_mul((**a).clone(), db)))
        }
        Expr::Div(a, b) => {
            if !has_x(b) {
                return diff_wide(a).map(|da| match b.as_ref() {
                    Expr::Number(r) if r.numer() == r.denom() => da,
                    _ => Expr::Div(Box::new(da), b.clone()),
                });
            }
            let top = mk_sub(mk_mul(diff_wide(a)?, (**b).clone()), mk_mul((**a).clone(), diff_wide(b)?));
            Some(Expr::Div(Box::new(top), Box::new(Expr::Pow(b.clone(), 2))))
        }
        Expr::Pow(base, n) => {
            if *n == 0 {
                return Some(num(Rational::ZERO));
            }
            let db = diff_wide(base)?;
            if matches!(db, Expr::Number(r) if r.is_zero()) {
                return Some(num(Rational::ZERO));
            }
            Some(mk_mul(mk_mul(num(Rational::from_int(i128::from(*n))), pow_factor((**base).clone(), n - 1)), db))
        }
        Expr::Sqrt(a) => {
            let da = diff_wide(a)?;
            Some(Expr::Div(Box::new(da), Box::new(mk_mul(num(Rational::from_int(2)), Expr::Sqrt(a.clone())))))
        }
        Expr::Sin(a) => diff_wide(a).map(|d| mk_mul(Expr::Cos(a.clone()), d)),
        Expr::Cos(a) => diff_wide(a).map(|d| mk_mul(mk_neg(Expr::Sin(a.clone())), d)),
        Expr::Tan(a) => diff_wide(a).map(|d| mk_mul(Expr::Pow(Box::new(Expr::Sec(a.clone())), 2), d)),
        Expr::Sec(a) => diff_wide(a).map(|d| mk_mul(mk_mul(Expr::Sec(a.clone()), Expr::Tan(a.clone())), d)),
        Expr::Csc(a) => diff_wide(a).map(|d| mk_mul(mk_neg(Expr::Mul(Box::new(Expr::Csc(a.clone())), Box::new(Expr::Cot(a.clone())))), d)),
        Expr::Cot(a) => diff_wide(a).map(|d| mk_mul(mk_neg(Expr::Pow(Box::new(Expr::Csc(a.clone())), 2)), d)),
        Expr::Exp(a, b) => {
            if matches!(a.as_ref(), Expr::E) {
                diff_wide(b).map(|d| mk_mul(Expr::Exp(a.clone(), b.clone()), d))
            } else if !has_x(a) {
                let db = diff_wide(b)?;
                let log = Expr::Log { base: Box::new(Expr::E), arg: a.clone() };
                Some(mk_mul(mk_mul(Expr::Exp(a.clone(), b.clone()), log), db))
            } else if let Some(r) = b.constant() {
                let da = diff_wide(a)?;
                let down = r.minus(Rational::ONE)?;
                Some(mk_mul(mk_mul(num(r), Expr::Exp(a.clone(), Box::new(num(down)))), da))
            } else {
                None
            }
        }
        Expr::Log { base, arg } => {
            if matches!(base.as_ref(), Expr::E) {
                match arg.as_ref() {
                    Expr::Abs(inner) => diff_wide(inner).map(|d| Expr::Div(Box::new(d), inner.clone())),
                    _ => diff_wide(arg).map(|d| Expr::Div(Box::new(d), arg.clone())),
                }
            } else if !has_x(base) {
                let da = diff_wide(arg)?;
                let log = Expr::Log { base: Box::new(Expr::E), arg: base.clone() };
                Some(Expr::Div(Box::new(da), Box::new(mk_mul((**arg).clone(), log))))
            } else {
                None
            }
        }
        Expr::Asin(a) => diff_wide(a).map(|d| {
            let inside = mk_sub(num(Rational::ONE), Expr::Pow(a.clone(), 2));
            Expr::Div(Box::new(d), Box::new(Expr::Sqrt(Box::new(inside))))
        }),
        Expr::Acos(a) => diff_wide(a).map(|d| {
            let inside = mk_sub(num(Rational::ONE), Expr::Pow(a.clone(), 2));
            mk_neg(Expr::Div(Box::new(d), Box::new(Expr::Sqrt(Box::new(inside)))))
        }),
        Expr::Atan(a) => diff_wide(a).map(|d| Expr::Div(Box::new(d), Box::new(mk_add(num(Rational::ONE), Expr::Pow(a.clone(), 2))))),
        Expr::Angle(a, _) => diff_wide(a),
        // |u| differentiates to u times u' over |u|.
        Expr::Abs(a) => diff_wide(a).map(|d| {
            Expr::Div(
                Box::new(mk_mul((**a).clone(), d)),
                Box::new(Expr::Abs(a.clone())),
            )
        }),
    }
}

/// A power with the `^1` and `^0` folded away.
fn pow_factor(base: Expr, k: i32) -> Expr {
    match k {
        0 => num(Rational::ONE),
        1 => base,
        _ => Expr::Pow(Box::new(base), k),
    }
}

/// The first candidate the checker proves on the whole page.
fn pick(page: &[&str], variants: Vec<Vec<Step>>) -> Option<Vec<Step>> {
    for variant in variants {
        let mut steps: Vec<Step> = Vec::new();
        for step in variant {
            if steps.last().is_none_or(|last: &Step| norm(&last.line) != norm(&step.line)) {
                steps.push(step);
            }
        }
        if steps.is_empty() || steps.len() > MAX_STEPS || steps.iter().any(|s| s.line.len() > 400) {
            continue;
        }
        if page.last().is_some_and(|line| norm(line) == norm(&steps[0].line)) {
            continue;
        }
        if proved(page, &steps) {
            return Some(steps);
        }
    }
    None
}

/// Whether every step is plainly right under the page.
fn proved(page: &[&str], steps: &[Step]) -> bool {
    let mut whole = page.to_vec();
    whole.extend(steps.iter().map(|s| s.line.as_str()));
    let states = check(&whole).lines;
    states.len() == whole.len() && settled(&states[page.len()..], steps)
}
