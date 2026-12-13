//! Derivatives, from `d/dx (...)` or a function and its `dy/dx`.
//!
//! The rule is written in the open where the checker proves the pieces:
//! a sum split into `d/dx` parts, a constant taken out, then the rule
//! applied with each part already worked out. Where those pieces stay
//! grey the steps fall back to the rule's direct result, then to the
//! answer alone. Every candidate is checked against the whole page
//! here, so a grey intermediate simply drops out.

use super::gather::{gathered, hidden_power, Roots};
use super::{plainly_right, Step, MAX_STEPS};
use crate::check::check;
use crate::insight::{diff, norm, rat_text, render_expr, render_nice, render_poly, simp};
use crate::math::{names_var, parse, substitute_var, Expr, Rational};

/// The steps from the last line of `page` to the answer.
pub(super) fn plan(page: &[&str], wrong: Option<&str>) -> Option<Vec<Step>> {
    if tangent_asked(page, wrong) {
        return tangent(page, wrong);
    }
    let last = page.last()?.trim();
    // A pending claim, or a bare `d/dx (...)` question, is the ask.
    if let Some(ask) = pending_ask(last).or_else(|| bare_ask(last)) {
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
            let expr = parse_shallow(&body_x)?;
            first_steps(page, &ask.lhs, &expr, *letter, true, None)
        }
        Kind::Named(named) => {
            let def = find_def(page, named.name, ask_at)?;
            let letter = def.letter;
            let body_x = renamed(&def.body, letter)?;
            let expr = parse_shallow(&body_x)?;
            if named.order == 2 {
                second_steps(page, ask, named, &def, &expr, ask_at)
            } else if let Some(point) = &named.point {
                value_steps(page, ask, named, &def, &expr, point, ask_at)
            } else {
                first_steps(page, &ask.lhs, &expr, letter, false, Some(named.name))
            }
        }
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
    parse(text).ok()
}

// ---- what is being asked ----

/// One ask: the left side as the writer put it, and what it means.
struct Ask {
    lhs: String,
    kind: Kind,
}

enum Kind {
    Dx { body: String, letter: char },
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
            // Kept starred and bracketed: dropping the stars would
            // strip the brackets after them and turn `* (-2x)` into
            // ` -2x`, and unparen would bare `e^(-x^2)` to `e^-x^2`.
            let text = text.replace("log_e(", "ln(");
            let first = named_step(lhs, &text, &after_rule_why(why_first), letter);
            let mut two = full.clone();
            two.push(first);
            two.push(named_step(lhs, &final_text, why_second, letter));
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
        bases.push(render_expr(&reorder(&plain)));
    }
    if let Some(cancelled) = cancel_common(&simplified) {
        bases.push(render_expr(&reorder(&cancelled)));
    }
    bases.push(render_expr(&simplified));
    if let Some(nice) = render_nice(&simplified) {
        bases.push(nice);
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

/// The lone `x` in a step's words takes the writer's letter.
fn named_words(why: &str, letter: char) -> String {
    let mut out = String::with_capacity(why.len());
    let chars: Vec<char> = why.chars().collect();
    for (i, &c) in chars.iter().enumerate() {
        let lone = c == 'x' && !chars.get(i + 1).is_some_and(|n| n.is_alphabetic()) && !(i > 0 && chars[i - 1].is_alphabetic());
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
    format!("Let u = {}, du/dx = {}.", render_expr(inner), inner_text)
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
                "Multiply out and collect.".to_string(),
            ))
        }
        Expr::Div(top, bottom) if has_x(bottom) => {
            let numerator = mk_sub(
                mk_mul(diff_of(top)?, (**bottom).clone()),
                mk_mul((**top).clone(), diff_of(bottom)?),
            );
            let whole = Expr::Div(Box::new(numerator.clone()), Box::new(Expr::Pow(bottom.clone(), 2)));
            let why_second = quotient_second_why(expr, &numerator, derived);
            Some((render_expr(&whole), "Quotient rule.".to_string(), why_second))
        }
        Expr::Sin(inner) if inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let text = format!("{} * ({})", render_expr(&Expr::Cos(inner.clone())), dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Cos(inner) if inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let text = format!("-{} * ({})", render_expr(&Expr::Sin(inner.clone())), dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Tan(inner) if inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let outer = Expr::Pow(Box::new(Expr::Sec(inner.clone())), 2);
            let text = format!("{} * ({})", render_expr(&outer), dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Sec(inner) if inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let outer = Expr::Mul(Box::new(Expr::Sec(inner.clone())), Box::new(Expr::Tan(inner.clone())));
            let text = format!("{} * ({})", render_expr(&outer), dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Csc(inner) if inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let outer = Expr::Mul(Box::new(Expr::Csc(inner.clone())), Box::new(Expr::Cot(inner.clone())));
            let text = format!("-{} * ({})", render_expr(&outer), dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Cot(inner) if inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let outer = Expr::Pow(Box::new(Expr::Csc(inner.clone())), 2);
            let text = format!("-{} * ({})", render_expr(&outer), dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Exp(base, inner) if matches!(base.as_ref(), Expr::E) && inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            // The limit renderer's brackets: `e^(-x^2)`, not `e^-x^2`,
            // which the checker will not read back.
            let outer = super::limit::render_expr(expr).unwrap_or_else(|| render_expr(expr));
            let text = format!("{} * ({})", outer, dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Exp(base, inner) if !has_x(base) && inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let log_base = Expr::Log { base: Box::new(Expr::E), arg: base.clone() };
            let outer = super::limit::render_expr(expr).unwrap_or_else(|| render_expr(expr));
            let text = format!("{} * {} * ({})", outer, render_expr(&log_base), dg);
            Some((text, chain_why(inner, &dg), "Put the factors in order.".to_string()))
        }
        Expr::Pow(inner, k) if *k != 1 && inner_moves(inner) => {
            let dg = inner_deriv_text(inner, depth)?;
            let head = mk_mul(num(Rational::from_int(i128::from(*k))), Expr::Pow(inner.clone(), *k - 1));
            let text = format!("{} * ({})", render_expr(&head), dg);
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
    let text = unparen_singles(&text);
    let text = paren_neg_powers(&text);
    let text = bare_products(&text).replace(" - -", " + ");
    let text = if stars { text } else { text.replace('*', " ") };
    space_before_funcs(&text)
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
        let prev_ok = out.last().is_none_or(|prev| matches!(prev, '=' | '+' | '-' | '*' | '/' | '^' | '(' | ' '));
        if prev_ok && chars[i] == '(' && chars.get(i + 1) == Some(&'-') {
            if let Some(close) = matching_paren(&chars, i) {
                let content: Vec<char> = chars[i + 2..close].to_vec();
                if !content.is_empty() && !top_level_sign(&content) {
                    out.push('-');
                    out.extend(content);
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
        Expr::Abs(_) => "Differentiate.",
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
        let direct_text = dress(&render_expr(&direct), false);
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
fn value_of(page: &[&str], lhs: &str, derived: &Expr, letter: char, point: &(String, Rational), _written: Option<&str>) -> Option<Vec<Step>> {
    let (point_text, point_value) = point;
    let value = eval_at(derived, *point_value)?;
    let symbolic_text = final_texts(derived, false).into_iter().next()?;
    let _ = letter;
    let bracketed = format!("({point_text})");
    let substituted = substitute_var(&symbolic_text, 'x', &bracketed).replace(&format!("({bracketed})"), &bracketed);
    let value_text = rat_text(value);
    let variants = vec![
        vec![
            Step::new(format!("{lhs} = {substituted}"), "Substitute the value."),
            Step::new(format!("{lhs} = {value_text}"), "Simplify."),
        ],
        vec![Step::new(format!("{lhs} = {value_text}"), "Substitute the value.")],
    ];
    pick(page, variants)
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
            Kind::Dx { .. } => true,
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
    let (name, is_call, def) = latest_def(page, page.len())?;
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
        steps.push(Step::new(final_line.clone(), "Simplify."));
        list.push(steps);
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
            Some(mk_mul(mk_mul(num(Rational::from_int(i128::from(*n))), Expr::Pow(Box::new((**base).clone()), n - 1)), db))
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
        Expr::Abs(_) => None,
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
    states.len() == whole.len() && states[page.len()..].iter().all(plainly_right)
}
