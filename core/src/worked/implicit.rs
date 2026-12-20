//! Implicit differentiation and related rates.
//!
//! The relation is differentiated term by term with the rate kept as
//! one piece, the rate terms are gathered and factored out, and the
//! rate is isolated. A stated point or known rates are put in before
//! solving. Each candidate is checked against the whole page here, so
//! a form the checker only holds yellow drops away to nothing.

use super::{allowed, Step, MAX_STEPS, WHERE_NOT_ZERO};
use crate::check::{check, LineState};
use crate::insight::{norm, rat_text};
use crate::math::Rational;
use std::collections::{BTreeMap, BTreeSet};

/// The steps from the last line of `page` to the answer.
pub(super) fn plan(page: &[&str], wrong: Option<&str>) -> Option<Vec<Step>> {
    // A tangent ask on an implicit relation is left to the explicit lane.
    let tangent = |text: &str| text.to_ascii_lowercase().contains("tangent");
    if page.last().is_some_and(|line| tangent(line)) || wrong.is_some_and(tangent) {
        return None;
    }
    // Nothing to gather without a rate anywhere: the relation alone
    // asks nothing, unless it is a constraint with a product to maximise.
    let any_rate = page.iter().any(|line| rate_token(line).is_some() || operator_line(line))
        || wrong.is_some_and(|line| rate_token(line).is_some());
    if !any_rate {
        if let Some(w) = wrong {
            if let Some(steps) = rate_forgotten(page, w) {
                return Some(steps);
            }
        }
        return optimisation_steps(page);
    }
    let Some(ctx) = Context::build(page, wrong) else {
        return optimisation_steps(page);
    };
    match ctx.mode {
        Mode::Implicit => implicit_steps(page, &ctx),
        Mode::Related => related_steps(page, &ctx, wrong),
    }
}

/// `2x + 2y = 0` under `x^2 + y^2 = 25`: differentiated, with the `dy/dx`
/// that comes of differentiating `y` left out.
fn rate_forgotten(page: &[&str], wrong: &str) -> Option<Vec<Step>> {
    let ctx = Context::build(page, Some("dy/dx ="))?;
    if ctx.mode != Mode::Implicit || ctx.stage != Stage::AtRelation || ctx.vars != BTreeSet::from(['x', 'y']) {
        return None;
    }
    let rates = BTreeMap::from([('y', ctx.rate.clone())]);
    let one = BTreeMap::from([(ctx.rate.clone(), A::Num(Rational::ONE))]);
    let side = |e: &A| Some(nice(&subst(&diff_total(e, 'x', &rates)?, &BTreeMap::new(), &one)));
    let without = eq_line(&side(&ctx.left)?, &side(&ctx.right)?);
    (canonical_line(wrong, &ctx) == canonical_line(&without, &ctx)).then(|| implicit_steps(page, &ctx))?
}

/// Optimisation by substitution: a linear constraint in two letters
/// and a product of them (`x + y = 20`, `A = x y`). Solve the
/// constraint for one letter, put it in the product, and finish as a
/// derivative-zero question in the other letter.
fn optimisation_steps(page: &[&str]) -> Option<Vec<Step>> {
    let mut target: Option<(usize, char, char, char, A)> = None;
    for (i, line) in page.iter().enumerate() {
        let Some((lhs, rhs)) = split_eq_top(line) else { continue };
        let lhs = lhs.trim();
        let mut ch = lhs.chars();
        let (Some(name), None) = (ch.next(), ch.next()) else { continue };
        if !name.is_ascii_alphabetic() {
            continue;
        }
        let Some(A::Mul(a, b)) = parse_ast(rhs.trim()) else { continue };
        let (A::Var(u), A::Var(v)) = (*a, *b) else { continue };
        if u == v || name == u || name == v {
            continue;
        }
        target = Some((i, name, u, v, A::Mul(Box::new(A::Var(u)), Box::new(A::Var(v)))));
    }
    let (at, name, u, v, rhs) = target?;
    // The constraint before the product: `cu*u + cv*v + k = 0` over the
    // two letters alone, with a number on the other side.
    let mut constraint: Option<(Rational, Rational, Rational)> = None;
    for line in page.iter().take(at) {
        let Some((lhs, rhs_line)) = split_eq_top(line) else { continue };
        let (Some(el), Some(er)) = (parse_ast(lhs.trim()), parse_ast(rhs_line.trim())) else { continue };
        let diff = nice(&A::Sub(Box::new(el), Box::new(er)));
        let mut terms = Vec::new();
        sum_terms(&diff, false, &mut terms);
        let (mut cu, mut cv, mut k) = (Rational::ZERO, Rational::ZERO, Rational::ZERO);
        let (mut ok, mut seen) = (true, false);
        for (neg, term) in &terms {
            let (coeff, var) = match term {
                A::Num(r) => (*r, None),
                A::Var(w) => (Rational::ONE, Some(*w)),
                A::Mul(a, b) => match (&**a, &**b) {
                    (A::Num(r), A::Var(w)) => (*r, Some(*w)),
                    (A::Var(w), A::Num(r)) => (*r, Some(*w)),
                    _ => {
                        ok = false;
                        break;
                    }
                },
                _ => {
                    ok = false;
                    break;
                }
            };
            let coeff = if *neg { coeff.negated()? } else { coeff };
            match var {
                None => k = k.plus(coeff)?,
                Some(w) if w == u => {
                    cu = cu.plus(coeff)?;
                    seen = true;
                }
                Some(w) if w == v => {
                    cv = cv.plus(coeff)?;
                    seen = true;
                }
                Some(_) => {
                    ok = false;
                    break;
                }
            }
        }
        if ok && seen && !cv.is_zero() {
            constraint = Some((cu, cv, k));
        }
    }
    let (cu, cv, k) = constraint?;
    let solved = nice(&A::Div(
        Box::new(nice(&A::Sub(Box::new(A::Num(k.negated()?)), Box::new(A::Mul(Box::new(A::Num(cu)), Box::new(A::Var(u))))))),
        Box::new(A::Num(cv)),
    ));
    let target_sub = nice(&subst(&rhs, &BTreeMap::from([(v, solved.clone())]), &BTreeMap::new()));
    let derived = nice(&diff_total(&target_sub, u, &BTreeMap::new())?);
    let at_value = |value: i128| -> Option<Rational> {
        let put = subst(&derived, &BTreeMap::from([(u, A::Num(Rational::from_int(value)))]), &BTreeMap::new());
        const_rational(&nice(&put))
    };
    let c0 = at_value(0)?;
    let coeff = at_value(1)?.minus(c0)?;
    if coeff.is_zero() {
        return None;
    }
    let root = c0.negated()?.over(coeff)?;
    if root.denom() > 1_000_000 || root.numer().abs() > 1_000_000 {
        return None;
    }
    let solve_v = Step::new(format!("{v} = {}", render(&solved)), format!("Solve for {v}."));
    let subst_target = Step::new(
        format!("{name} = {}", render(&target_sub)),
        format!("Substitute for {v}."),
    );
    let deriv = Step::new(
        format!("d{name}/d{u} = {}", render(&derived)),
        format!("Differentiate {name}({u})."),
    );
    let zero = Step::new(format!("{} = 0", render(&derived)), "Set the derivative to zero.");
    let root_line = Step::new(format!("{u} = {}", rat_text(root)), format!("Solve for {u}."));
    let value = const_rational(&nice(&subst(&target_sub, &BTreeMap::from([(u, A::Num(root))]), &BTreeMap::new())))
        .map(|val| Step::new(format!("{name}({}) = {}", rat_text(root), rat_text(val)), format!("Put in {u} = {}.", rat_text(root))));
    let mut variants: Vec<Vec<Step>> = Vec::new();
    if let Some(value) = &value {
        variants.push(vec![solve_v.clone(), subst_target.clone(), deriv.clone(), zero.clone(), root_line.clone(), value.clone()]);
        variants.push(vec![solve_v.clone(), subst_target.clone(), deriv.clone(), root_line.clone(), value.clone()]);
    }
    variants.push(vec![solve_v.clone(), subst_target.clone(), deriv.clone(), zero.clone(), root_line]);
    // Other letters: the checker reads the `... = 0` and root lines as
    // premises there, never plainly right, so the proved part stops here.
    variants.push(vec![solve_v, subst_target, deriv]);
    opt_pick(page, variants)
}

fn opt_pick(page: &[&str], variants: Vec<Vec<Step>>) -> Option<Vec<Step>> {
    let last = page.last().copied().unwrap_or_default().trim();
    for variant in variants {
        if variant.is_empty() || variant.len() > MAX_STEPS {
            continue;
        }
        if norm(&variant[0].line) == norm(last) {
            continue;
        }
        let mut whole: Vec<&str> = page.to_vec();
        whole.extend(variant.iter().map(|s| s.line.as_str()));
        let states = check(&whole).lines;
        let proved = variant.iter().enumerate().all(|(i, step)| {
            states.get(page.len() + i).is_some_and(|state| allowed(state, step))
        });
        if proved {
            return Some(variant);
        }
    }
    None
}

/// Everything read off the page for one relation.
struct Context {
    mode: Mode,
    /// The dependent letter and the letter it is taken against.
    dep: char,
    ind: char,
    /// The rate as the writer writes it: `dy/dx` or `y'`.
    rate: String,
    left: A,
    right: A,
    stage: Stage,
    vars: BTreeSet<char>,
    var_givens: BTreeMap<char, A>,
    rate_givens: BTreeMap<String, A>,
    /// A point tuple as written after `at`, when stated.
    at_tuple: Option<String>,
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Implicit,
    Related,
}

#[derive(Clone, Copy, PartialEq)]
enum Stage {
    AtRelation,
    AfterDiff,
    AfterSolved,
}

impl Context {
    fn build(page: &[&str], wrong: Option<&str>) -> Option<Context> {
        // The ask's place: a pending or bare last line is the ask
        // itself; anything else asks from after the page.
        let last = page.last().copied().unwrap_or("");
        let pending = split_eq_top(last).is_some_and(|(_, rhs)| rhs.trim().is_empty());
        let bare = split_eq_top(last).is_none() && rate_token(last).is_some();
        let ask_at = if (pending || bare) && page.len() > 1 { page.len() - 1 } else { page.len() };
        let (left, right, rel_at) = operator_relation(page.last().copied().unwrap_or(""), ask_at)
            .or_else(|| find_relation(page, ask_at))?;
        let mut vars = BTreeSet::new();
        collect_vars(&left, &mut vars);
        collect_vars(&right, &mut vars);
        if vars.len() < 2 {
            return None;
        }
        // The rate the writer is after: pending ask first, then the
        // wrong attempt, then the page's own working.
        let ask_texts: [&str; 3] = [last, wrong.unwrap_or(""), ""];
        let mut found: Option<(char, Option<char>, String, bool)> = None;
        for (i, text) in ask_texts.iter().enumerate() {
            if i == 2 {
                for line in page[..ask_at.min(page.len())].iter().rev() {
                    if let Some(hit) = rate_token(line) {
                        found = Some(hit);
                        break;
                    }
                }
                break;
            }
            if let Some(hit) = rate_token(text) {
                found = Some(hit);
                break;
            }
        }
        let (dep, ind_opt, rate, _prime) = found?;
        let ind = match ind_opt {
            Some(ind) => ind,
            None => {
                let others: Vec<char> = vars.iter().copied().filter(|v| *v != dep).collect();
                if others.len() == 1 {
                    others[0]
                } else if vars.contains(&'x') {
                    'x'
                } else {
                    *others.first()?
                }
            }
        };
        let mode = if vars.contains(&ind) { Mode::Implicit } else { Mode::Related };
        // An explicit `y = ...` is the derivative lane's page.
        if mode == Mode::Implicit && is_explicit(&left, &right, dep) {
            return None;
        }
        // How far the page has travelled past the relation.
        let rate_lhs_form = rate.clone();
        let mut stage = Stage::AtRelation;
        let mut solved_lhs = None;
        let mut seen_diff = false;
        for line in &page[rel_at + 1..ask_at.min(page.len())] {
            let Some((lhs, rhs)) = split_eq_top(line) else { continue };
            if rhs.trim().is_empty() {
                continue;
            }
            let lhs_text = lhs.trim().to_string();
            let compact: String = lhs_text.chars().filter(|c| !c.is_whitespace()).collect();
            let rate_lhs = compact == rate_lhs_form
                || rate_token(line).is_some_and(|(d, _, _, prime)| prime && d == dep && compact == format!("{d}'"))
                || compact == format!("d{dep}/d{ind}");
            let own_rate = |text: &str| rate_token(text).is_some_and(|(d, i, _, prime)| d == dep && (prime || i == Some(ind)));
            if rate_lhs && rate_token(rhs).is_some() {
                // `dV/dt = 4 pi r^2 dr/dt` is differentiated, not solved.
                seen_diff = true;
                stage = Stage::AfterDiff;
            } else if rate_lhs {
                // A number given up front for the rate is a known, not the
                // answer; a rate in terms of the letters is the answer.
                let mut letters = BTreeSet::new();
                if let Some(read) = parse_ast(rhs.trim()) {
                    collect_vars(&read, &mut letters);
                }
                if seen_diff || letters.contains(&ind) || letters.contains(&dep) {
                    stage = Stage::AfterSolved;
                    solved_lhs = Some(lhs_text);
                }
            } else if own_rate(rhs) || (own_rate(lhs) && rate_token(lhs).is_none_or(|(_, _, token, _)| token != lhs_text.trim())) {
                seen_diff = true;
                stage = Stage::AfterDiff;
            }
        }
        // A pending ask keeps its own notation for the answer.
        let mut rate_text = rate.clone();
        if pending {
            if let Some((lhs, _)) = split_eq_top(last) {
                rate_text = lhs.trim().to_string();
            }
        }
        if let Some(solved) = &solved_lhs {
            rate_text = solved.clone();
        }
        let (var_givens, rate_givens) = givens(page, ask_at, rel_at, ind, dep, mode);
        let at_tuple = [last, wrong.unwrap_or("")].iter().find_map(|text| at_point(text));
        let mut ctx = Context {
            mode,
            dep,
            ind,
            rate: rate_text,
            left,
            right,
            stage,
            vars,
            var_givens,
            rate_givens,
            at_tuple,
        };
        // A point stated after `at` counts as given, for its value.
        if mode == Mode::Implicit {
            if let Some(tuple) = &ctx.at_tuple {
                let parts: Vec<&str> = tuple.trim().trim_matches(['(', ')']).split(',').collect();
                if parts.len() == 2 {
                    if let Some(a) = parse_ast(parts[0].trim()) {
                        ctx.var_givens.insert(ind, a);
                    }
                    if let Some(b) = parse_ast(parts[1].trim()) {
                        ctx.var_givens.insert(dep, b);
                    }
                }
            }
        }
        Some(ctx)
    }
}

/// Whether one side is the dependent letter alone, with none in the rest.
fn is_explicit(left: &A, right: &A, dep: char) -> bool {
    let alone = |a: &A| matches!(a, A::Var(v) if *v == dep);
    let has_dep = |a: &A| {
        let mut vars = BTreeSet::new();
        collect_vars(a, &mut vars);
        vars.contains(&dep)
    };
    (alone(left) && !has_dep(right)) || (alone(right) && !has_dep(left))
}

/// The relation line: both sides read, at least two letters between them.
fn find_relation(page: &[&str], ask_at: usize) -> Option<(A, A, usize)> {
    let mut found = None;
    for (at, line) in page.iter().enumerate().take(ask_at.min(page.len())) {
        let Some((lhs, rhs)) = split_eq_top(line) else { continue };
        if rate_token(line).is_some() || operator_line(line) {
            continue;
        }
        let (Some(left), Some(right)) = (parse_ast(lhs.trim()), parse_ast(rhs.trim())) else { continue };
        let mut vars = BTreeSet::new();
        collect_vars(&left, &mut vars);
        collect_vars(&right, &mut vars);
        if vars.len() >= 2 {
            found = Some((left, right, at));
        }
    }
    found
}

/// `d/dx (x^2 + y^2) = d/dx (25)`: the relation inside the operators.
fn operator_relation(line: &str, at: usize) -> Option<(A, A, usize)> {
    let (lhs, rhs) = split_eq_top(line)?;
    let inner = |side: &str| -> Option<A> {
        let side = side.trim();
        let rest = side.strip_prefix("d/d").and_then(|r| r.get(1..))?;
        let rest = rest.trim();
        let inner = rest.strip_prefix('(').and_then(|r| r.strip_suffix(')'))?;
        parse_ast(inner.trim())
    };
    Some((inner(lhs)?, inner(rhs)?, at.saturating_sub(1)))
}

/// Whether a line is the operator form on both sides.
fn operator_line(line: &str) -> bool {
    let Some((lhs, rhs)) = split_eq_top(line) else { return false };
    lhs.trim().starts_with("d/d") && rhs.trim().starts_with("d/d")
}

/// Known values from the page: `r = 5`, `dV/dt = 100`, a `(3, 4)` line.
fn givens(page: &[&str], ask_at: usize, rel_at: usize, ind: char, dep: char, mode: Mode) -> (BTreeMap<char, A>, BTreeMap<String, A>) {
    let mut var_givens = BTreeMap::new();
    let mut rate_givens = BTreeMap::new();
    for (at, line) in page.iter().enumerate().take(ask_at.min(page.len())) {
        if at == rel_at {
            continue;
        }
        let text = line.trim();
        // A tuple line names the point.
        if mode == Mode::Implicit && text.starts_with('(') && text.ends_with(')') && text.matches(',').count() == 1 {
            let parts: Vec<&str> = text.trim_matches(['(', ')']).split(',').collect();
            if parts.len() == 2 {
                if let Some(a) = parse_ast(parts[0].trim()) {
                    var_givens.insert(ind, a);
                }
                if let Some(b) = parse_ast(parts[1].trim()) {
                    var_givens.insert(dep, b);
                }
            }
            continue;
        }
        let Some((lhs, rhs)) = split_eq_top(line) else { continue };
        let (lhs, rhs) = (lhs.trim(), rhs.trim());
        if rhs.is_empty() || rate_token(rhs).is_some() {
            continue;
        }
        if let Some((d, Some(i), _, _)) = rate_token(lhs) {
            if let Some(value) = parse_ast(rhs) {
                rate_givens.insert(format!("d{d}/d{i}"), value);
            }
            continue;
        }
        let chars: Vec<char> = lhs.chars().filter(|c| !c.is_whitespace()).collect();
        if chars.len() == 1 && chars[0].is_ascii_alphabetic() {
            if let Some(value) = parse_ast(rhs) {
                var_givens.insert(chars[0], value);
            }
        }
    }
    (var_givens, rate_givens)
}

/// The `(3, 4)` after `at` in a line, as written.
fn at_point(text: &str) -> Option<String> {
    let at = text.rfind(" at ")?;
    let rest = text[at + 4..].trim();
    let open = rest.find('(')?;
    let close = rest[open..].find(')')? + open;
    let tuple = &rest[open..=close];
    (tuple.matches(',').count() == 1).then(|| tuple.to_string())
}

/// The first rate in a line: dependent letter, independent letter when
/// written in Leibniz form, the written rate, and whether it is primed.
fn rate_token(text: &str) -> Option<(char, Option<char>, String, bool)> {
    let chars: Vec<char> = text.chars().collect();
    for i in 0..chars.len().saturating_sub(4) {
        if chars[i] == 'd' && chars[i + 1].is_ascii_alphabetic() && chars[i + 2] == '/' && chars[i + 3] == 'd' && chars[i + 4].is_ascii_alphabetic() {
            let (dep, ind) = (chars[i + 1], chars[i + 4]);
            return Some((dep, Some(ind), format!("d{dep}/d{ind}"), false));
        }
    }
    for (i, &c) in chars.iter().enumerate() {
        if is_prime_char(c) && i > 0 && chars[i - 1].is_ascii_alphabetic() {
            let dep = chars[i - 1];
            return Some((dep, None, format!("{dep}'"), true));
        }
    }
    None
}

fn is_prime_char(c: char) -> bool {
    c == '\'' || c == '′'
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

// ---- the relation's own little tree ----

/// One side of a relation, with the rate kept as one piece.
#[derive(Clone, Debug, PartialEq)]
enum A {
    Num(Rational),
    Var(char),
    Pi,
    Eul,
    Rate(String),
    Neg(Box<A>),
    Add(Box<A>, Box<A>),
    Sub(Box<A>, Box<A>),
    Mul(Box<A>, Box<A>),
    Div(Box<A>, Box<A>),
    PowI(Box<A>, i32),
    PowR(Box<A>, Rational),
    Exp(Box<A>, Box<A>),
    Sqrt(Box<A>),
    Abs(Box<A>),
    Func(Fn1, Box<A>),
    LogN(Box<A>),
    LogB(Box<A>, Box<A>),
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Fn1 {
    Sin,
    Cos,
    Tan,
    Sec,
    Csc,
    Cot,
    Asin,
    Acos,
    Atan,
}

impl Fn1 {
    fn name(self) -> &'static str {
        match self {
            Fn1::Sin => "sin",
            Fn1::Cos => "cos",
            Fn1::Tan => "tan",
            Fn1::Sec => "sec",
            Fn1::Csc => "csc",
            Fn1::Cot => "cot",
            Fn1::Asin => "asin",
            Fn1::Acos => "acos",
            Fn1::Atan => "atan",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Num(Rational),
    Var(char),
    Pi,
    Eul,
    Plus,
    Minus,
    Star,
    Slash,
    Caret,
    LParen,
    RParen,
    Bar,
    Func(Fn1),
    Ln,
    LogB(String),
    Sqrt,
}

/// Read one side of a relation, or nothing when it is not plain work.
fn parse_ast(text: &str) -> Option<A> {
    if text.is_empty() || text.len() > 220 {
        return None;
    }
    let toks = lex(text)?;
    let mut parser = Parser { toks, pos: 0 };
    let out = parser.expr(0)?;
    (parser.pos == parser.toks.len()).then_some(out)
}

fn decimal_rational(text: &str) -> Option<Rational> {
    let (whole, frac) = match text.split_once('.') {
        Some((w, f)) => (w, f),
        None => (text, ""),
    };
    if whole.is_empty() && frac.is_empty() {
        return None;
    }
    if !whole.chars().all(|c| c.is_ascii_digit()) || !frac.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let scale = 10i128.checked_pow(u32::try_from(frac.len()).ok()?)?;
    let w: i128 = if whole.is_empty() { 0 } else { whole.parse().ok()? };
    let f: i128 = if frac.is_empty() { 0 } else { frac.parse().ok()? };
    Rational::new(w.checked_mul(scale)?.checked_add(f)?, scale)
}

fn lex(text: &str) -> Option<Vec<Tok>> {
    let chars: Vec<char> = text.chars().collect();
    let mut out: Vec<Tok> = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c.is_ascii_digit() || (c == '.' && chars.get(i + 1).is_some_and(|n| n.is_ascii_digit())) {
            let start = i;
            let mut seen_dot = false;
            while i < chars.len() && (chars[i].is_ascii_digit() || (chars[i] == '.' && !seen_dot)) {
                seen_dot = seen_dot || chars[i] == '.';
                i += 1;
            }
            let token: String = chars[start..i].iter().collect();
            out.push(Tok::Num(decimal_rational(&token)?));
            continue;
        }
        if c.is_alphabetic() {
            let start = i;
            while i < chars.len() && chars[i].is_alphabetic() {
                i += 1;
            }
            let word: String = chars[start..i].iter().collect();
            match word.as_str() {
                "sin" => out.push(Tok::Func(Fn1::Sin)),
                "cos" => out.push(Tok::Func(Fn1::Cos)),
                "tan" => out.push(Tok::Func(Fn1::Tan)),
                "sec" => out.push(Tok::Func(Fn1::Sec)),
                "csc" => out.push(Tok::Func(Fn1::Csc)),
                "cot" => out.push(Tok::Func(Fn1::Cot)),
                "asin" | "arcsin" => out.push(Tok::Func(Fn1::Asin)),
                "acos" | "arccos" => out.push(Tok::Func(Fn1::Acos)),
                "atan" | "arctan" => out.push(Tok::Func(Fn1::Atan)),
                "sqrt" => out.push(Tok::Sqrt),
                "ln" => out.push(Tok::Ln),
                "pi" | "π" => out.push(Tok::Pi),
                "e" => out.push(Tok::Eul),
                "log" => {
                    let mut base = String::new();
                    if chars.get(i) == Some(&'_') {
                        i += 1;
                        while i < chars.len() && chars[i].is_ascii_alphanumeric() {
                            base.push(chars[i]);
                            i += 1;
                        }
                    }
                    out.push(Tok::LogB(base));
                }
                _ => {
                    for letter in word.chars() {
                        out.push(Tok::Var(letter));
                    }
                }
            }
            continue;
        }
        match c {
            '+' => out.push(Tok::Plus),
            '-' | '−' => out.push(Tok::Minus),
            '*' | '·' | '×' => out.push(Tok::Star),
            '/' => out.push(Tok::Slash),
            '^' => out.push(Tok::Caret),
            '(' => out.push(Tok::LParen),
            ')' => out.push(Tok::RParen),
            '|' => out.push(Tok::Bar),
            '²' => {
                out.push(Tok::Caret);
                out.push(Tok::Num(Rational::from_int(2)));
            }
            '³' => {
                out.push(Tok::Caret);
                out.push(Tok::Num(Rational::from_int(3)));
            }
            _ => return None,
        }
        i += 1;
        if out.len() > 200 {
            return None;
        }
    }
    Some(out)
}

struct Parser {
    toks: Vec<Tok>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn bump(&mut self) -> Option<Tok> {
        let tok = self.toks.get(self.pos).cloned();
        if tok.is_some() {
            self.pos += 1;
        }
        tok
    }

    fn expr(&mut self, depth: u32) -> Option<A> {
        if depth > 40 {
            return None;
        }
        let mut out = self.term(depth)?;
        loop {
            match self.peek() {
                Some(Tok::Plus) => {
                    self.bump();
                    out = A::Add(Box::new(out), Box::new(self.term(depth)?));
                }
                Some(Tok::Minus) => {
                    self.bump();
                    out = A::Sub(Box::new(out), Box::new(self.term(depth)?));
                }
                _ => return Some(out),
            }
        }
    }

    fn term(&mut self, depth: u32) -> Option<A> {
        let mut out = self.factor(depth)?;
        loop {
            match self.peek() {
                Some(Tok::Star) => {
                    self.bump();
                    out = A::Mul(Box::new(out), Box::new(self.factor(depth)?));
                }
                Some(Tok::Slash) => {
                    self.bump();
                    out = A::Div(Box::new(out), Box::new(self.factor(depth)?));
                }
                Some(tok) if starts_factor(tok) => {
                    out = A::Mul(Box::new(out), Box::new(self.factor(depth)?));
                }
                _ => return Some(out),
            }
        }
    }

    fn factor(&mut self, depth: u32) -> Option<A> {
        match self.peek() {
            Some(Tok::Minus) => {
                self.bump();
                Some(A::Neg(Box::new(self.factor(depth)?)))
            }
            Some(Tok::Plus) => {
                self.bump();
                self.factor(depth)
            }
            _ => self.power(depth),
        }
    }

    fn power(&mut self, depth: u32) -> Option<A> {
        let base = self.atom(depth)?;
        if self.peek() != Some(&Tok::Caret) {
            return Some(base);
        }
        self.bump();
        let expo = self.exponent(depth)?;
        Some(classify_pow(base, expo))
    }

    fn exponent(&mut self, depth: u32) -> Option<A> {
        if self.peek() == Some(&Tok::LParen) {
            self.bump();
            let inside = self.expr(depth + 1)?;
            if self.bump() != Some(Tok::RParen) {
                return None;
            }
            return Some(inside);
        }
        let neg = self.peek() == Some(&Tok::Minus);
        if neg {
            self.bump();
        }
        let atom = self.atom(depth)?;
        Some(if neg { A::Neg(Box::new(atom)) } else { atom })
    }

    fn atom(&mut self, depth: u32) -> Option<A> {
        match self.bump()? {
            Tok::Num(r) => Some(A::Num(r)),
            Tok::Var(c) => Some(A::Var(c)),
            Tok::Pi => Some(A::Pi),
            Tok::Eul => Some(A::Eul),
            Tok::LParen => {
                let inside = self.expr(depth + 1)?;
                if self.bump() != Some(Tok::RParen) {
                    return None;
                }
                Some(inside)
            }
            Tok::Bar => {
                let inside = self.expr(depth + 1)?;
                if self.bump() != Some(Tok::Bar) {
                    return None;
                }
                Some(A::Abs(Box::new(inside)))
            }
            Tok::Sqrt => self.arg(depth).map(|a| A::Sqrt(Box::new(a))),
            Tok::Ln => self.arg(depth).map(|a| A::LogN(Box::new(a))),
            Tok::LogB(base) => {
                let arg = self.arg(depth)?;
                if base.is_empty() {
                    return Some(A::LogN(Box::new(arg)));
                }
                let base_ast = match base.as_str() {
                    "e" => A::Eul,
                    "pi" => A::Pi,
                    _ if base.chars().count() == 1 => A::Var(base.chars().next()?),
                    _ => A::Num(decimal_rational(&base)?),
                };
                Some(A::LogB(Box::new(base_ast), Box::new(arg)))
            }
            Tok::Func(kind) => {
                if self.peek() == Some(&Tok::Caret) {
                    self.bump();
                    let n = match self.bump()? {
                        Tok::Num(r) if r.denom() == 1 => i32::try_from(r.numer()).ok()?,
                        _ => return None,
                    };
                    let arg = self.paren_arg(depth)?;
                    return Some(A::PowI(Box::new(A::Func(kind, Box::new(arg))), n));
                }
                let arg = self.arg(depth)?;
                Some(A::Func(kind, Box::new(arg)))
            }
            _ => None,
        }
    }

    /// A bracketed argument, or one powered atom without brackets.
    fn arg(&mut self, depth: u32) -> Option<A> {
        if self.peek() == Some(&Tok::LParen) {
            return self.paren_arg(depth);
        }
        self.power(depth + 1)
    }

    fn paren_arg(&mut self, depth: u32) -> Option<A> {
        if self.bump() != Some(Tok::LParen) {
            return None;
        }
        let inside = self.expr(depth + 1)?;
        if self.bump() != Some(Tok::RParen) {
            return None;
        }
        Some(inside)
    }
}

fn starts_factor(tok: &Tok) -> bool {
    matches!(tok, Tok::Num(_) | Tok::Var(_) | Tok::Pi | Tok::Eul | Tok::LParen | Tok::Func(_) | Tok::Ln | Tok::LogB(_) | Tok::Sqrt | Tok::Bar)
}

/// A constant exponent becomes an integer or rational power.
fn classify_pow(base: A, expo: A) -> A {
    match const_rational(&expo) {
        Some(r) if r.denom() == 1 => match i32::try_from(r.numer()) {
            Ok(n) => A::PowI(Box::new(base), n),
            Err(_) => A::Exp(Box::new(base), Box::new(expo)),
        },
        Some(r) => A::PowR(Box::new(base), r),
        None => A::Exp(Box::new(base), Box::new(expo)),
    }
}

/// A tree of numbers only, at its exact value.
fn const_rational(e: &A) -> Option<Rational> {
    match e {
        A::Num(r) => Some(*r),
        A::Neg(a) => const_rational(a).and_then(|r| r.negated()),
        A::Add(a, b) => const_rational(a)?.plus(const_rational(b)?),
        A::Sub(a, b) => const_rational(a)?.minus(const_rational(b)?),
        A::Mul(a, b) => const_rational(a)?.times(const_rational(b)?),
        A::Div(a, b) => const_rational(a)?.over(const_rational(b)?),
        A::PowI(a, n) => {
            let base = const_rational(a)?;
            if n.unsigned_abs() > 64 {
                return None;
            }
            base.pow(*n)
        }
        _ => None,
    }
}

// ---- plain dress: fold, carry the coefficient, combine like terms ----

/// The plain form of a tree: numbers folded, coefficients first,
/// like terms and like powers together.
fn nice(e: &A) -> A {
    match e {
        A::Num(_) | A::Var(_) | A::Pi | A::Eul | A::Rate(_) => e.clone(),
        A::Neg(a) => match nice(a) {
            A::Num(r) => r.negated().map_or_else(|| A::Neg(Box::new(A::Num(r))), A::Num),
            A::Neg(inner) => *inner,
            other => A::Neg(Box::new(other)),
        },
        A::Add(..) | A::Sub(..) => nice_sum(e),
        A::Mul(..) => nice_product(e),
        A::Div(a, b) => {
            let (mut a, mut b) = (nice(a), nice(b));
            if a == b {
                return A::Num(Rational::ONE);
            }
            if matches!(a, A::Num(ref r) if r.is_zero()) {
                return A::Num(Rational::ZERO);
            }
            if matches!(b, A::Num(ref r) if r.numer() == r.denom()) {
                return a;
            }
            if let (Some(x), Some(y)) = (const_rational(&a), const_rational(&b)) {
                if let Some(r) = x.over(y) {
                    return A::Num(r);
                }
            }
            if let Some(r) = const_rational(&b) {
                if !r.is_zero() {
                    if let Some(inv) = Rational::ONE.over(r) {
                        return nice(&A::Mul(Box::new(a), Box::new(A::Num(inv))));
                    }
                }
            }
            match (a, b) {
                (A::Neg(top), A::Neg(foot)) => return nice(&A::Div(top, foot)),
                (A::Neg(top), b) => return nice(&A::Neg(Box::new(A::Div(top, Box::new(b))))),
                (a, A::Neg(foot)) => return nice(&A::Neg(Box::new(A::Div(Box::new(a), foot)))),
                (top, foot) => (a, b) = (top, foot),
            }
            if let Some(folded) = fold_quotient_coeffs(&a, &b) {
                return nice(&folded);
            }
            if let Some(cancelled) = cancel_shared_factors(&a, &b) {
                return nice(&cancelled);
            }
            if let A::Div(x, y) = &a {
                return nice(&A::Div(x.clone(), Box::new(A::Mul(y.clone(), Box::new(b)))));
            }
            if let A::Div(x, y) = &b {
                return nice(&A::Div(Box::new(A::Mul(Box::new(a), y.clone())), x.clone()));
            }
            let mut below = Vec::new();
            mul_factors(&b, &mut below);
            if let Some(at) = below.iter().position(|f| matches!(f, A::Div(..))) {
                if let A::Div(x, y) = below.remove(at) {
                    below.push(*x);
                    return nice(&A::Div(Box::new(A::Mul(Box::new(a), y)), Box::new(rebuild_product(&below))));
                }
            }
            A::Div(Box::new(a), Box::new(b))
        }
        A::PowI(a, n) => {
            let base = nice(a);
            if *n == 0 {
                return A::Num(Rational::ONE);
            }
            if *n == 1 {
                return base;
            }
            if let A::PowI(inner, m) = &base {
                if let Some(k) = m.checked_mul(*n) {
                    if k != 0 {
                        return nice(&A::PowI(inner.clone(), k));
                    }
                }
            }
            if let Some(r) = const_rational(&base) {
                if n.unsigned_abs() <= 64 {
                    if let Some(v) = r.pow(*n) {
                        return A::Num(v);
                    }
                }
            }
            A::PowI(Box::new(base), *n)
        }
        A::PowR(a, r) => {
            let base = nice(a);
            if r.is_zero() {
                A::Num(Rational::ONE)
            } else if *r == Rational::ONE {
                base
            } else if r.denom() == 1 {
                let n = i32::try_from(r.numer()).unwrap_or(0);
                nice(&A::PowI(Box::new(base), n))
            } else {
                A::PowR(Box::new(base), *r)
            }
        }
        A::Exp(a, b) => {
            let (a, b) = (nice(a), nice(b));
            if matches!(b, A::Num(ref r) if r.is_zero()) {
                A::Num(Rational::ONE)
            } else {
                A::Exp(Box::new(a), Box::new(b))
            }
        }
        A::Sqrt(a) => A::Sqrt(Box::new(nice(a))),
        A::Abs(a) => A::Abs(Box::new(nice(a))),
        A::Func(k, a) => A::Func(*k, Box::new(nice(a))),
        A::LogN(a) => A::LogN(Box::new(nice(a))),
        A::LogB(b, a) => A::LogB(Box::new(nice(b)), Box::new(nice(a))),
    }
}

/// Signed terms of a sum, flattened.
fn sum_terms(e: &A, neg: bool, out: &mut Vec<(bool, A)>) {
    match e {
        A::Add(a, b) => {
            sum_terms(a, neg, out);
            sum_terms(b, neg, out);
        }
        A::Sub(a, b) => {
            sum_terms(a, neg, out);
            sum_terms(b, !neg, out);
        }
        A::Neg(a) => sum_terms(a, !neg, out),
        A::Num(r) if r.numer() < 0 => out.push((!neg, r.negated().map_or_else(|| e.clone(), A::Num))),
        A::Mul(..) if split_coeff(e).0.numer() < 0 => {
            let (coeff, rest) = split_coeff(e);
            match coeff.negated() {
                Some(one) if one == Rational::ONE => out.push((!neg, rest)),
                Some(size) => out.push((!neg, rebuild_product(&[A::Num(size), rest]))),
                None => out.push((neg, e.clone())),
            }
        }
        _ => out.push((neg, e.clone())),
    }
}

/// The number in front of a term, and what is left behind it.
fn strip_coeff(term: &A) -> (Rational, A) {
    fn go(e: &A, coeff: &mut Rational) -> Option<A> {
        match e {
            A::Num(r) => {
                *coeff = coeff.times(*r)?;
                Some(A::Num(Rational::ONE))
            }
            A::Neg(inner) => {
                *coeff = coeff.negated()?;
                go(inner, coeff)
            }
            A::Mul(a, b) => {
                let left = go(a, coeff)?;
                let right = go(b, coeff)?;
                if matches!(left, A::Num(ref r) if r.numer() == r.denom()) {
                    Some(right)
                } else if matches!(right, A::Num(ref r) if r.numer() == r.denom()) {
                    Some(left)
                } else {
                    Some(nice_product_parts(vec![left, right]))
                }
            }
            A::Div(a, b) => {
                if let Some(r) = const_rational(b) {
                    let inv = Rational::ONE.over(r)?;
                    *coeff = coeff.times(inv)?;
                    go(a, coeff)
                } else {
                    Some(e.clone())
                }
            }
            _ => Some(e.clone()),
        }
    }
    let mut coeff = Rational::ONE;
    match go(term, &mut coeff) {
        Some(rest) => (coeff, rest),
        None => (Rational::ONE, term.clone()),
    }
}

fn nice_sum(e: &A) -> A {
    let mut terms = Vec::new();
    sum_terms(e, false, &mut terms);
    let mut combined: Vec<(Rational, A)> = Vec::new();
    for (neg, term) in &terms {
        let term = nice(term);
        let (coeff, rest) = strip_coeff(&term);
        let coeff = if *neg { coeff.negated().unwrap_or(coeff) } else { coeff };
        let key = render(&rest);
        match combined.iter_mut().find(|(_, rest)| render(rest) == key) {
            Some((total, _)) => {
                *total = total.plus(coeff).unwrap_or(*total);
            }
            None => combined.push((coeff, rest)),
        }
    }
    rebuild_sum(&combined)
}

/// Terms with coefficients back into one sum, first positive.
fn rebuild_sum(terms: &[(Rational, A)]) -> A {
    let mut out: Option<A> = None;
    for (coeff, rest) in terms {
        if coeff.is_zero() {
            continue;
        }
        let body = term_with_coeff(*coeff, rest);
        out = Some(match out {
            None => body,
            Some(acc) => {
                if matches!(body, A::Neg(_)) {
                    A::Sub(Box::new(acc), Box::new(negated(body)))
                } else {
                    A::Add(Box::new(acc), Box::new(body))
                }
            }
        });
    }
    out.unwrap_or(A::Num(Rational::ZERO))
}

/// One term carrying its coefficient; negative stays a negation.
fn term_with_coeff(coeff: Rational, rest: &A) -> A {
    let absolute = coeff.numer().abs();
    let mag = Rational::new(absolute, coeff.denom()).unwrap_or(Rational::ONE);
    let body = if matches!(rest, A::Num(ref r) if r.numer() == r.denom()) {
        A::Num(mag)
    } else if mag.numer() == mag.denom() {
        rest.clone()
    } else {
        nice_product_parts(vec![A::Num(mag), rest.clone()])
    };
    if coeff.numer() < 0 {
        match body {
            A::Num(r) => r.negated().map_or_else(|| A::Neg(Box::new(A::Num(r))), A::Num),
            other => A::Neg(Box::new(other)),
        }
    } else {
        body
    }
}

fn negated(e: A) -> A {
    match e {
        A::Neg(inner) => *inner,
        A::Num(r) => r.negated().map_or_else(|| A::Neg(Box::new(A::Num(r))), A::Num),
        other => A::Neg(Box::new(other)),
    }
}

fn mul_factors(e: &A, out: &mut Vec<A>) {
    match e {
        A::Mul(a, b) => {
            mul_factors(a, out);
            mul_factors(b, out);
        }
        A::Neg(a) => out.push(A::Neg(a.clone())),
        _ => out.push(e.clone()),
    }
}

fn nice_product(e: &A) -> A {
    let mut factors = Vec::new();
    mul_factors(e, &mut factors);
    let factors: Vec<A> = factors.iter().map(nice).collect();
    nice_product_parts(factors)
}

/// Factors with one number first and like powers together.
/// The number in front of an expression, and what is left behind it.
fn split_coeff(e: &A) -> (Rational, A) {
    match e {
        A::Num(r) => (*r, A::Num(Rational::ONE)),
        A::Neg(inner) => {
            let (coeff, rest) = split_coeff(inner);
            (coeff.negated().unwrap_or(coeff), rest)
        }
        A::Mul(..) => {
            let mut factors = Vec::new();
            mul_factors(e, &mut factors);
            let mut coeff = Rational::ONE;
            let mut rest: Vec<A> = Vec::new();
            for factor in factors {
                match factor {
                    A::Num(r) => coeff = coeff.times(r).unwrap_or(coeff),
                    other => rest.push(other.clone()),
                }
            }
            (coeff, rebuild_product(&rest))
        }
        other => (Rational::ONE, other.clone()),
    }
}

/// A quotient's two numbers folded into one: `(1/3) x / ((1/3) y)` as `-x/y` shape.
fn fold_quotient_coeffs(top: &A, bottom: &A) -> Option<A> {
    let (coeff_top, rest_top) = split_coeff(top);
    let (coeff_bottom, rest_bottom) = split_coeff(bottom);
    if coeff_bottom.numer() == coeff_bottom.denom() {
        return None;
    }
    let ratio = coeff_top.over(coeff_bottom)?;
    let numerator = match rest_top {
        A::Num(r) if r.numer() == r.denom() => A::Num(ratio),
        rest => rebuild_product(&[A::Num(ratio), rest]),
    };
    match rest_bottom {
        A::Num(r) if r.numer() == r.denom() => Some(numerator),
        denominator => Some(A::Div(Box::new(numerator), Box::new(denominator))),
    }
}

/// A quotient with a factor shared by top and bottom divided out.
fn cancel_shared_factors(top: &A, bottom: &A) -> Option<A> {
    fn opened(e: &A) -> Vec<A> {
        match e {
            A::Mul(..) => {
                let mut factors = Vec::new();
                mul_factors(e, &mut factors);
                factors.iter().flat_map(opened).collect()
            }
            A::PowI(base, n) if *n > 0 && *n <= 8 => {
                let mut factors = Vec::new();
                for _ in 0..*n {
                    factors.push((**base).clone());
                }
                factors
            }
            A::Neg(inner) => vec![A::Neg(inner.clone())],
            other => vec![other.clone()],
        }
    }
    let mut top_factors = opened(top);
    let mut bottom_factors: Vec<A> = Vec::new();
    let mut shared = false;
    for factor in opened(bottom) {
        match top_factors.iter().position(|other| *other == factor) {
            Some(at) => {
                top_factors.remove(at);
                shared = true;
            }
            None => bottom_factors.push(factor),
        }
    }
    if !shared {
        return None;
    }
    let numerator = rebuild_product(&top_factors);
    match rebuild_product(&bottom_factors) {
        A::Num(r) if r.numer() == r.denom() => Some(numerator),
        denominator => Some(A::Div(Box::new(numerator), Box::new(denominator))),
    }
}

fn nice_product_parts(factors: Vec<A>) -> A {
    let mut coeff = Rational::ONE;
    let mut powers: Vec<(A, i32)> = Vec::new();
    let mut others: Vec<A> = Vec::new();
    let mut stack: Vec<A> = factors;
    stack.reverse();
    while let Some(factor) = stack.pop() {
        match factor {
            A::Num(r) => {
                coeff = coeff.times(r).unwrap_or(coeff);
            }
            A::Neg(inner) => {
                coeff = coeff.negated().unwrap_or(coeff);
                let mut inner_factors = Vec::new();
                mul_factors(&inner, &mut inner_factors);
                inner_factors.reverse();
                stack.extend(inner_factors);
            }
            A::PowI(base, n) => add_power(&mut powers, *base, n),
            A::Div(a, b) => {
                if let Some(r) = const_rational(&b) {
                    if let Some(inv) = Rational::ONE.over(r) {
                        coeff = coeff.times(inv).unwrap_or(coeff);
                        let mut inner_factors = Vec::new();
                        mul_factors(&a, &mut inner_factors);
                        inner_factors.reverse();
                        stack.extend(inner_factors);
                    } else {
                        others.push(A::Div(a, b));
                    }
                } else {
                    others.push(A::Div(a, b));
                }
            }
            other => add_power(&mut powers, other, 1),
        }
    }
    if coeff.is_zero() {
        return A::Num(Rational::ZERO);
    }
    let mut parts: Vec<A> = Vec::new();
    let unit = coeff.numer() == coeff.denom();
    let minus_one = coeff == Rational::from_int(-1);
    if !unit && !minus_one {
        parts.push(A::Num(coeff));
    }
    for (base, n) in &powers {
        if *n == 0 {
            continue;
        }
        parts.push(if *n == 1 { base.clone() } else { A::PowI(Box::new(base.clone()), *n) });
    }
    parts.extend(others);
    let product = rebuild_product(&parts);
    if minus_one && !parts.is_empty() {
        A::Neg(Box::new(product))
    } else if minus_one {
        A::Num(coeff)
    } else {
        product
    }
}

fn add_power(powers: &mut Vec<(A, i32)>, base: A, n: i32) {
    // Only plain bases combine; the rest rides along as its own factor.
    let combinable = matches!(base, A::Var(_) | A::Pi | A::Eul | A::Rate(_) | A::Sqrt(_) | A::Func(..) | A::Exp(..) | A::PowR(..));
    if combinable {
        if let Some(slot) = powers.iter_mut().find(|(b, _)| *b == base) {
            slot.1 = slot.1.saturating_add(n);
            return;
        }
    }
    powers.push((base, n));
}

fn rebuild_product(parts: &[A]) -> A {
    let mut iter = parts.iter();
    match iter.next() {
        None => A::Num(Rational::ONE),
        Some(first) => {
            let mut out = first.clone();
            for part in iter {
                out = A::Mul(Box::new(out), Box::new(part.clone()));
            }
            out
        }
    }
}

// ---- writing it back ----

/// A tree as checker text, spaces between factors.
fn render(e: &A) -> String {
    render_at(e, 0)
}

fn render_at(e: &A, min_prec: u8) -> String {
    match e {
        A::Num(r) => {
            let text = rat_text(*r);
            if r.numer() < 0 && min_prec > 3 { format!("({text})") } else { text }
        }
        A::Var(c) => c.to_string(),
        A::Pi => "pi".to_string(),
        A::Eul => "e".to_string(),
        A::Rate(text) => text.clone(),
        A::Neg(a) => {
            let inner = render_at(a, 2);
            if matches!(a.as_ref(), A::Add(..) | A::Sub(..)) {
                format!("-({})", render_at(a, 0))
            } else {
                format!("-{inner}")
            }
        }
        A::Add(..) | A::Sub(..) => {
            let mut terms = Vec::new();
            sum_terms(e, false, &mut terms);
            let mut out = String::new();
            for (i, (neg, term)) in terms.iter().enumerate() {
                if i == 0 {
                    if *neg {
                        out.push('-');
                    }
                    out.push_str(&render_at(term, 2));
                } else {
                    out.push_str(if *neg { " - " } else { " + " });
                    out.push_str(&render_at(term, 2));
                }
            }
            if min_prec > 1 { format!("({out})") } else { out }
        }
        A::Mul(..) => {
            let mut factors = Vec::new();
            mul_factors(e, &mut factors);
            let mut out = String::new();
            for (i, factor) in factors.iter().enumerate() {
                if i > 0 {
                    let glued = matches!(factors[i - 1], A::Num(_))
                        && matches!(factor, A::Var(_) | A::PowI(_, _));
                    if !glued {
                        out.push(' ');
                    }
                }
                out.push_str(&render_factor(factor));
            }
            if min_prec > 2 { format!("({out})") } else { out }
        }
        // A number under a line belongs with what is already there:
        // `1/(2y)`, never `1/2/y`.
        A::Div(a, b) if split_coeff(a).0.denom() != 1 => {
            let (coeff, rest) = split_coeff(a);
            let one = |n: i128| n == 1;
            let top = match (coeff.numer(), rest) {
                (n, A::Num(_)) => A::Num(Rational::from_int(n)),
                (n, rest) if one(n) => rest,
                (n, rest) => A::Mul(Box::new(A::Num(Rational::from_int(n))), Box::new(rest)),
            };
            let foot = A::Mul(Box::new(A::Num(Rational::from_int(coeff.denom()))), b.clone());
            render_at(&A::Div(Box::new(top), Box::new(foot)), min_prec)
        }
        // A rate over something reads as a fraction times the rate.
        A::Div(a, b) if rate_split(a).is_some() => {
            let (rest, rate) = rate_split(a).unwrap_or((A::Num(Rational::ONE), String::new()));
            let out = format!("({}) {rate}", render_at(&A::Div(Box::new(rest), b.clone()), 0));
            if min_prec > 2 { format!("({out})") } else { out }
        }
        A::Div(a, b) => {
            let num_text = if matches!(a.as_ref(), A::Div(..)) {
                format!("({})", render_at(a, 0))
            } else {
                render_at(a, 2)
            };
            let den = match b.as_ref() {
                A::Mul(..) | A::Add(..) | A::Sub(..) | A::Div(..) | A::Neg(_) => format!("({})", render_at(b, 0)),
                _ => render_at(b, 0),
            };
            let out = format!("{num_text}/{den}");
            if min_prec > 2 { format!("({out})") } else { out }
        }
        A::PowI(base, n) => {
            let base_text = render_base(base);
            if *n >= 0 {
                format!("{base_text}^{n}")
            } else {
                format!("{base_text}^({n})")
            }
        }
        A::PowR(base, r) => format!("{}^({})", render_base(base), rat_text(*r)),
        A::Exp(base, expo) => {
            let base_text = render_base(base);
            match expo.as_ref() {
                A::Var(_) => format!("{base_text}^{}", render_at(expo, 4)),
                A::Num(r) if r.numer() >= 0 => format!("{base_text}^{}", render_at(expo, 4)),
                _ => format!("{base_text}^({})", render_at(expo, 0)),
            }
        }
        A::Sqrt(a) => format!("sqrt({})", render_at(a, 0)),
        A::Abs(a) => format!("|{}|", render_at(a, 0)),
        A::Func(kind, a) => format!("{}({})", kind.name(), render_at(a, 0)),
        A::LogN(a) => format!("ln({})", render_at(a, 0)),
        A::LogB(base, a) => format!("log_{}({})", render_at(base, 4), render_at(a, 0)),
    }
}

/// A product with one bare rate in it, as what is left and that rate.
fn rate_split(e: &A) -> Option<(A, String)> {
    let mut factors = Vec::new();
    mul_factors(e, &mut factors);
    let at = factors.iter().position(|f| matches!(f, A::Rate(_)))?;
    let A::Rate(rate) = factors.remove(at) else { return None };
    Some((rebuild_product(&factors), rate))
}

/// One factor of a product, bracketed where it needs it.
fn render_factor(e: &A) -> String {
    match e {
        A::Add(..) | A::Sub(..) | A::Div(..) => format!("({})", render_at(e, 0)),
        A::Neg(a) => format!("(-{})", render_at(a, 2)),
        _ => render_at(e, 3),
    }
}

/// The base of a power, bracketed where it needs it.
fn render_base(e: &A) -> String {
    match e {
        A::Var(_) | A::Pi | A::Eul | A::Rate(_) | A::Sqrt(_) | A::Func(..) | A::PowI(..) | A::PowR(..)
        | A::Abs(..) => render_at(e, 0),
        A::Num(r) if r.numer() >= 0 => render_at(e, 0),
        _ => format!("({})", render_at(e, 0)),
    }
}

fn collect_vars(e: &A, out: &mut BTreeSet<char>) {
    match e {
        A::Var(c) => {
            out.insert(*c);
        }
        A::Neg(a) | A::Sqrt(a) | A::Abs(a) | A::Func(_, a) | A::LogN(a) => collect_vars(a, out),
        A::Add(a, b) | A::Sub(a, b) | A::Mul(a, b) | A::Div(a, b) | A::Exp(a, b) | A::LogB(a, b) => {
            collect_vars(a, out);
            collect_vars(b, out);
        }
        A::PowI(a, _) | A::PowR(a, _) => collect_vars(a, out),
        _ => {}
    }
}

fn collect_rates(e: &A, out: &mut BTreeSet<String>) {
    match e {
        A::Rate(text) => {
            out.insert(text.clone());
        }
        A::Neg(a) | A::Sqrt(a) | A::Abs(a) | A::Func(_, a) | A::LogN(a) => collect_rates(a, out),
        A::Add(a, b) | A::Sub(a, b) | A::Mul(a, b) | A::Div(a, b) | A::Exp(a, b) | A::LogB(a, b) => {
            collect_rates(a, out);
            collect_rates(b, out);
        }
        A::PowI(a, _) | A::PowR(a, _) => collect_rates(a, out),
        _ => {}
    }
}

fn has_rate(e: &A, rate: &str) -> bool {
    let mut rates = BTreeSet::new();
    collect_rates(e, &mut rates);
    rates.contains(rate)
}

/// Letters replaced by whole trees.
fn subst(e: &A, vars: &BTreeMap<char, A>, rates: &BTreeMap<String, A>) -> A {
    match e {
        A::Var(c) => vars.get(c).cloned().unwrap_or_else(|| e.clone()),
        A::Rate(text) => rates.get(text).cloned().unwrap_or_else(|| e.clone()),
        A::Neg(a) => A::Neg(Box::new(subst(a, vars, rates))),
        A::Add(a, b) => A::Add(Box::new(subst(a, vars, rates)), Box::new(subst(b, vars, rates))),
        A::Sub(a, b) => A::Sub(Box::new(subst(a, vars, rates)), Box::new(subst(b, vars, rates))),
        A::Mul(a, b) => A::Mul(Box::new(subst(a, vars, rates)), Box::new(subst(b, vars, rates))),
        A::Div(a, b) => A::Div(Box::new(subst(a, vars, rates)), Box::new(subst(b, vars, rates))),
        A::PowI(a, n) => A::PowI(Box::new(subst(a, vars, rates)), *n),
        A::PowR(a, r) => A::PowR(Box::new(subst(a, vars, rates)), *r),
        A::Exp(a, b) => A::Exp(Box::new(subst(a, vars, rates)), Box::new(subst(b, vars, rates))),
        A::Sqrt(a) => A::Sqrt(Box::new(subst(a, vars, rates))),
        A::Abs(a) => A::Abs(Box::new(subst(a, vars, rates))),
        A::Func(k, a) => A::Func(*k, Box::new(subst(a, vars, rates))),
        A::LogN(a) => A::LogN(Box::new(subst(a, vars, rates))),
        A::LogB(b, a) => A::LogB(Box::new(subst(b, vars, rates)), Box::new(subst(a, vars, rates))),
        other => other.clone(),
    }
}

/// A tree at exact values, or nothing when a letter or root stays.
fn eval_with(e: &A, vars: &BTreeMap<char, Rational>) -> Option<Rational> {
    let text = subst(e, &vars.iter().map(|(c, r)| (*c, A::Num(*r))).collect(), &BTreeMap::new());
    if let Some(r) = const_rational(&text) {
        return Some(r);
    }
    match &text {
        A::Sqrt(inner) => {
            let r = eval_with(inner, vars)?;
            exact_root(r)
        }
        A::PowR(base, r) => {
            let b = eval_with(base, vars)?;
            if *r == Rational::new(1, 2).unwrap_or(Rational::ZERO) {
                exact_root(b)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// The exact square root of a rational square, when it has one.
fn exact_root(r: Rational) -> Option<Rational> {
    fn root(n: i128) -> Option<i128> {
        if n < 0 {
            return None;
        }
        let mut guess = (n as f64).sqrt() as i128;
        while guess * guess > n {
            guess -= 1;
        }
        while (guess + 1) * (guess + 1) <= n {
            guess += 1;
        }
        (guess * guess == n).then_some(guess)
    }
    Rational::new(root(r.numer())?, root(r.denom())?)
}

// ---- differentiating the relation ----

/// Whether a tree moves: the independent letter or a dependent one.
fn depends(e: &A, ind: char, rates: &BTreeMap<char, String>) -> bool {
    let mut vars = BTreeSet::new();
    collect_vars(e, &mut vars);
    vars.contains(&ind) || vars.iter().any(|v| rates.contains_key(v))
}

/// The total derivative against `ind`, each dependent letter moving
/// at its named rate.
fn diff_total(e: &A, ind: char, rates: &BTreeMap<char, String>) -> Option<A> {
    let step = |part: &A| -> Option<A> {
        if depends(part, ind, rates) {
            diff_total(part, ind, rates)
        } else {
            Some(A::Num(Rational::ZERO))
        }
    };
    match e {
        A::Num(_) | A::Pi | A::Eul => Some(A::Num(Rational::ZERO)),
        A::Rate(_) => None,
        A::Var(v) => Some(if *v == ind {
            A::Num(Rational::ONE)
        } else if let Some(rate) = rates.get(v) {
            A::Rate(rate.clone())
        } else {
            A::Num(Rational::ZERO)
        }),
        A::Neg(a) => step(a).map(|d| nice(&A::Neg(Box::new(d)))),
        A::Add(a, b) => Some(nice(&A::Add(Box::new(step(a)?), Box::new(step(b)?)))),
        A::Sub(a, b) => Some(nice(&A::Sub(Box::new(step(a)?), Box::new(step(b)?)))),
        A::Mul(a, b) => {
            let (da, db) = (step(a)?, step(b)?);
            Some(nice(&A::Add(
                Box::new(A::Mul(Box::new(da), b.clone())),
                Box::new(A::Mul(a.clone(), Box::new(db))),
            )))
        }
        A::Div(a, b) => {
            let da = step(a)?;
            if !depends(b, ind, rates) {
                return Some(nice(&A::Div(Box::new(da), b.clone())));
            }
            let db = step(b)?;
            let top = A::Sub(
                Box::new(A::Mul(Box::new(da), b.clone())),
                Box::new(A::Mul(a.clone(), Box::new(db))),
            );
            Some(nice(&A::Div(Box::new(top), Box::new(A::PowI(b.clone(), 2)))))
        }
        A::PowI(base, n) => {
            if *n == 0 || !depends(base, ind, rates) {
                return Some(A::Num(Rational::ZERO));
            }
            let db = step(base)?;
            Some(nice(&A::Mul(
                Box::new(A::Mul(Box::new(A::Num(Rational::from_int(i128::from(*n)))), Box::new(A::PowI(base.clone(), n - 1)))),
                Box::new(db),
            )))
        }
        A::PowR(base, r) => {
            if r.is_zero() || !depends(base, ind, rates) {
                return Some(A::Num(Rational::ZERO));
            }
            let db = step(base)?;
            let down = r.minus(Rational::ONE)?;
            Some(nice(&A::Mul(
                Box::new(A::Mul(Box::new(A::Num(*r)), Box::new(A::PowR(base.clone(), down)))),
                Box::new(db),
            )))
        }
        A::Exp(a, b) => {
            let (da, db) = (step(a)?, step(b)?);
            if matches!(db, A::Num(ref r) if r.is_zero()) {
                if matches!(da, A::Num(ref r) if r.is_zero()) {
                    return Some(A::Num(Rational::ZERO));
                }
                let down = nice(&A::Sub(b.clone(), Box::new(A::Num(Rational::ONE))));
                return Some(nice(&A::Mul(
                    Box::new(A::Mul(b.clone(), Box::new(A::Exp(a.clone(), Box::new(down))))),
                    Box::new(da),
                )));
            }
            if depends(a, ind, rates) {
                return None;
            }
            if matches!(a.as_ref(), A::Eul) {
                Some(nice(&A::Mul(Box::new(A::Exp(a.clone(), b.clone())), Box::new(db))))
            } else {
                Some(nice(&A::Mul(
                    Box::new(A::Mul(Box::new(A::Exp(a.clone(), b.clone())), Box::new(A::LogN(a.clone())))),
                    Box::new(db),
                )))
            }
        }
        A::Sqrt(a) => {
            let da = step(a)?;
            Some(nice(&A::Div(
                Box::new(da),
                Box::new(A::Mul(Box::new(A::Num(Rational::from_int(2))), Box::new(A::Sqrt(a.clone())))),
            )))
        }
        A::Func(kind, a) => {
            let da = step(a)?;
            let outer = match kind {
                Fn1::Sin => A::Func(Fn1::Cos, a.clone()),
                Fn1::Cos => A::Neg(Box::new(A::Func(Fn1::Sin, a.clone()))),
                Fn1::Tan => A::PowI(Box::new(A::Func(Fn1::Sec, a.clone())), 2),
                Fn1::Sec => A::Mul(Box::new(A::Func(Fn1::Sec, a.clone())), Box::new(A::Func(Fn1::Tan, a.clone()))),
                Fn1::Csc => A::Neg(Box::new(A::Mul(Box::new(A::Func(Fn1::Csc, a.clone())), Box::new(A::Func(Fn1::Cot, a.clone()))))),
                Fn1::Cot => A::Neg(Box::new(A::PowI(Box::new(A::Func(Fn1::Csc, a.clone())), 2))),
                Fn1::Asin => {
                    let inside = nice(&A::Sub(Box::new(A::Num(Rational::ONE)), Box::new(A::PowI(a.clone(), 2))));
                    return Some(nice(&A::Div(Box::new(da), Box::new(A::Sqrt(Box::new(inside))))));
                }
                Fn1::Acos => {
                    let inside = nice(&A::Sub(Box::new(A::Num(Rational::ONE)), Box::new(A::PowI(a.clone(), 2))));
                    return Some(nice(&A::Neg(Box::new(A::Div(Box::new(da), Box::new(A::Sqrt(Box::new(inside))))))));
                }
                Fn1::Atan => {
                    let den = nice(&A::Add(Box::new(A::Num(Rational::ONE)), Box::new(A::PowI(a.clone(), 2))));
                    return Some(nice(&A::Div(Box::new(da), Box::new(den))));
                }
            };
            Some(nice(&A::Mul(Box::new(outer), Box::new(da))))
        }
        A::LogN(a) => {
            let da = step(a)?;
            Some(nice(&A::Div(Box::new(da), a.clone())))
        }
        A::LogB(base, a) => {
            if depends(base, ind, rates) {
                return None;
            }
            let da = step(a)?;
            Some(nice(&A::Div(
                Box::new(da),
                Box::new(A::Mul(a.clone(), Box::new(A::LogN(base.clone())))),
            )))
        }
        A::Abs(_) => None,
    }
}

// ---- gathering the rate terms and isolating the rate ----

/// The gathered equation `coeff * rate = rhs`, solved both ways.
struct Solve {
    coeff: A,
    rhs: A,
    raw: A,
    cancelled: Option<A>,
}

/// Signed terms of `left - right`, split at the rate.
fn solve_for(left: &A, right: &A, rate: &str) -> Option<Solve> {
    let mut terms = Vec::new();
    sum_terms(&nice(&rate_opened(left, rate)), false, &mut terms);
    let mut right_terms = Vec::new();
    sum_terms(&nice(&rate_opened(right, rate)), false, &mut right_terms);
    terms.extend(right_terms.into_iter().map(|(neg, term)| (!neg, term)));
    let mut coeff_parts: Vec<(bool, A)> = Vec::new();
    let mut plain: Vec<(bool, A)> = Vec::new();
    for (neg, term) in terms {
        if has_rate(&term, rate) {
            coeff_parts.push((neg, coeff_part(&term, rate)?));
        } else {
            plain.push((neg, term));
        }
    }
    if coeff_parts.is_empty() {
        return None;
    }
    let mut coeff = signed_sum(&coeff_parts);
    let mut rhs = nice(&negated(signed_sum(&plain)));
    let mut signs = Vec::new();
    sum_terms(&coeff, false, &mut signs);
    if signs.iter().all(|(neg, _)| *neg) {
        for (neg, _) in &mut signs {
            *neg = false;
        }
        coeff = signed(&signs)?;
        rhs = nice(&negated(rhs));
    }
    if matches!(coeff, A::Num(ref r) if r.is_zero()) {
        return None;
    }
    rhs = opened_sign(rhs);
    let raw = if matches!(coeff, A::Num(ref r) if r.numer() == r.denom()) {
        rhs.clone()
    } else {
        nice(&A::Div(Box::new(rhs.clone()), Box::new(coeff.clone())))
    };
    let cancelled = cancel_common(&rhs, &coeff);
    Some(Solve { coeff, rhs, raw, cancelled })
}

/// `6y - 3x^2` for `-(3x^2 - 6y)`: a minus in front goes in when a term
/// inside takes it away again.
fn opened_sign(e: A) -> A {
    let A::Neg(inner) = &e else { return e };
    let mut terms = Vec::new();
    sum_terms(inner, true, &mut terms);
    let Some(first) = terms.iter().position(|(neg, _)| !neg) else { return e };
    let first = terms.remove(first);
    terms.insert(0, first);
    signed(&terms).unwrap_or(e)
}

fn signed(terms: &[(bool, A)]) -> Option<A> {
    terms.iter().fold(None, |sum: Option<A>, (neg, term)| {
        let term = Box::new(term.clone());
        Some(match (sum, neg) {
            (None, false) => *term,
            (None, true) => A::Neg(term),
            (Some(sum), false) => A::Add(Box::new(sum), term),
            (Some(sum), true) => A::Sub(Box::new(sum), term),
        })
    })
}

fn signed_sum(parts: &[(bool, A)]) -> A {
    let mut combined: Vec<(Rational, A)> = Vec::new();
    for (neg, term) in parts {
        let (coeff, rest) = strip_coeff(term);
        let coeff = if *neg { coeff.negated().unwrap_or(coeff) } else { coeff };
        let key = render(&rest);
        match combined.iter_mut().find(|(_, rest)| render(rest) == key) {
            Some((total, _)) => *total = total.plus(coeff).unwrap_or(*total),
            None => combined.push((coeff, rest)),
        }
    }
    rebuild_sum(&combined)
}

/// What stands in front of the rate in one term, rate taken out.
fn coeff_part(term: &A, rate: &str) -> Option<A> {
    match term {
        A::Rate(text) if text == rate => Some(A::Num(Rational::ONE)),
        A::Neg(inner) => coeff_part(inner, rate).map(negated),
        A::Mul(..) => {
            let mut factors = Vec::new();
            mul_factors(term, &mut factors);
            let mut rest: Vec<A> = Vec::new();
            let mut seen = 0;
            for factor in factors {
                match &factor {
                    A::Rate(text) if text == rate => seen += 1,
                    A::PowI(base, 1) if matches!(base.as_ref(), A::Rate(text) if text == rate) => seen += 1,
                    _ => {
                        if has_rate(&factor, rate) {
                            return None;
                        }
                        rest.push(factor);
                    }
                }
            }
            if seen != 1 {
                return None;
            }
            Some(nice_product_parts(rest))
        }
        A::Div(num, den) => {
            if has_rate(den, rate) {
                return None;
            }
            let inner = coeff_part(num, rate)?;
            Some(nice(&A::Div(Box::new(inner), den.clone())))
        }
        A::PowI(base, 1) if matches!(base.as_ref(), A::Rate(text) if text == rate) => Some(A::Num(Rational::ONE)),
        _ => None,
    }
}

/// Every term of a sum times one number.
fn scaled(e: &A, by: Rational) -> A {
    let mut terms = Vec::new();
    sum_terms(e, false, &mut terms);
    for (_, term) in &mut terms {
        *term = nice(&A::Mul(Box::new(A::Num(by)), Box::new(term.clone())));
    }
    signed(&terms).unwrap_or_else(|| e.clone())
}

/// Brackets with the rate inside multiplied out, so its terms can be
/// gathered: `2(x + y)(1 + dy/dx)`, `(y + x dy/dx) cos(x y)`.
fn rate_opened(e: &A, rate: &str) -> A {
    let each = |sum: &A, wrap: &dyn Fn(A) -> A| {
        let mut terms = Vec::new();
        sum_terms(sum, false, &mut terms);
        for (_, term) in &mut terms {
            *term = rate_opened(&wrap(term.clone()), rate);
        }
        signed(&terms).unwrap_or_else(|| e.clone())
    };
    let is_sum = |a: &A| matches!(a, A::Add(..) | A::Sub(..));
    match e {
        _ if !has_rate(e, rate) => e.clone(),
        A::Neg(a) => {
            let mut terms = Vec::new();
            sum_terms(&rate_opened(a, rate), true, &mut terms);
            signed(&terms).unwrap_or_else(|| e.clone())
        }
        A::Add(..) | A::Sub(..) => each(e, &|term| term),
        A::Mul(..) => {
            let mut factors = Vec::new();
            mul_factors(e, &mut factors);
            match factors.iter().position(|f| is_sum(f) && has_rate(f, rate)) {
                Some(at) => {
                    let sum = factors.remove(at);
                    let rest = rebuild_product(&factors);
                    each(&sum, &|term| A::Mul(Box::new(rest.clone()), Box::new(term)))
                }
                None => e.clone(),
            }
        }
        A::Div(a, b) if has_rate(a, rate) => {
            let top = nice(&rate_opened(a, rate));
            if is_sum(&top) { each(&top, &|term| A::Div(Box::new(term), b.clone())) } else { e.clone() }
        }
        _ => e.clone(),
    }
}

/// The quotient with any common number or monomial divided out.
fn cancel_common(num: &A, den: &A) -> Option<A> {
    let (mut top, mut bottom) = (num.clone(), den.clone());
    // A common integer in every coefficient.
    let coeffs = |e: &A| -> Vec<Rational> {
        let mut terms = Vec::new();
        sum_terms(e, false, &mut terms);
        terms.iter().map(|(neg, term)| {
            let (coeff, _) = strip_coeff(term);
            if *neg { coeff.negated().unwrap_or(coeff) } else { coeff }
        }).collect()
    };
    let all: Vec<Rational> = [coeffs(&top), coeffs(&bottom)].concat();
    if !all.is_empty() && all.iter().all(|r| r.denom() == 1 && !r.is_zero()) {
        let mut g: i128 = 0;
        for r in &all {
            g = gcd(g, r.numer());
        }
        if g > 1 {
            if let Some(inv) = Rational::ONE.over(Rational::from_int(g)) {
                top = scaled(&top, inv);
                bottom = scaled(&bottom, inv);
                // The inverse scaled the denominator sum; keep its terms whole.
            }
        }
    }
    // A common monomial letter power in two single terms.
    if let Some(reduced) = cancel_monomial(&top, &bottom) {
        top = reduced.0;
        bottom = reduced.1;
    }
    if matches!(bottom, A::Num(ref r) if r.numer() == r.denom()) {
        return Some(top);
    }
    let out = nice(&A::Div(Box::new(top), Box::new(bottom)));
    (render(&out) != render(&nice(&A::Div(Box::new(num.clone()), Box::new(den.clone()))))).then_some(out)
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// One term of each side divided by their shared letter powers.
fn cancel_monomial(num: &A, den: &A) -> Option<(A, A)> {
    let split = |e: &A| -> Option<(Rational, Vec<(char, i32)>)> {
        let (coeff, rest) = strip_coeff(e);
        let mut factors = Vec::new();
        mul_factors(&rest, &mut factors);
        let mut powers: Vec<(char, i32)> = Vec::new();
        for factor in &factors {
            match factor {
                A::Var(c) => powers.push((*c, 1)),
                A::PowI(base, n) if matches!(base.as_ref(), A::Var(_)) => {
                    if let A::Var(c) = base.as_ref() {
                        powers.push((*c, *n));
                    }
                }
                A::Num(ref r) if r.numer() == r.denom() => {}
                _ => return None,
            }
        }
        Some((coeff, powers))
    };
    let mut num_terms = Vec::new();
    sum_terms(num, false, &mut num_terms);
    let mut den_terms = Vec::new();
    sum_terms(den, false, &mut den_terms);
    if num_terms.len() != 1 || den_terms.len() != 1 {
        return None;
    }
    let (ncoeff, npowers) = split(&num_terms[0].1)?;
    if num_terms[0].0 {
        return None;
    }
    let (dcoeff, dpowers) = split(&den_terms[0].1)?;
    if den_terms[0].0 {
        return None;
    }
    let shared: Vec<(char, i32)> = npowers.iter().filter_map(|(c, n)| {
        let in_den = dpowers.iter().find(|(d, _)| d == c).map_or(0, |(_, m)| *m);
        let common = (*n).min(in_den).max(0);
        (common > 0).then_some((*c, common))
    }).collect();
    if shared.is_empty() {
        return None;
    }
    let rebuild = |coeff: Rational, powers: &[(char, i32)]| -> A {
        let mut parts: Vec<A> = Vec::new();
        if coeff.numer() != coeff.denom() {
            parts.push(A::Num(coeff));
        }
        for (c, n) in powers {
            let left = n - shared.iter().find(|(d, _)| d == c).map_or(0, |(_, m)| *m);
            if left == 1 {
                parts.push(A::Var(*c));
            } else if left > 1 {
                parts.push(A::PowI(Box::new(A::Var(*c)), left));
            }
        }
        rebuild_product(&parts)
    };
    Some((rebuild(ncoeff, &npowers), rebuild(dcoeff, &dpowers)))
}

/// `2y dy/dx = -2x`: the gathered line, coefficient by the rate.
fn gather_line(solve: &Solve, rate: &str) -> String {
    let lhs = if matches!(solve.coeff, A::Num(ref r) if r.numer() == r.denom()) {
        rate.to_string()
    } else if matches!(solve.coeff, A::Add(..) | A::Sub(..)) {
        format!("({}) {rate}", render(&solve.coeff))
    } else {
        format!("{} {rate}", render(&solve.coeff))
    };
    format!("{lhs} = {}", render(&solve.rhs))
}

/// Why the division reads as it does: the coefficient named.
fn divide_why(solve: &Solve, rate: &str) -> String {
    if matches!(solve.coeff, A::Num(ref r) if r.numer() == r.denom()) {
        format!("Solve for {rate}.")
    } else if matches!(solve.coeff, A::Add(..) | A::Sub(..)) {
        format!("Divide both sides by ({}).", render(&solve.coeff))
    } else {
        format!("Divide both sides by {}.", render(&solve.coeff))
    }
}

// ---- the two lanes' steps ----

fn eq_line(left: &A, right: &A) -> String {
    format!("{} = {}", render(left), render(right))
}

/// Given values at exact rationals, when both letters have one.
fn point_values(ctx: &Context) -> Option<BTreeMap<char, Rational>> {
    let ind = const_rational(ctx.var_givens.get(&ctx.ind)?)?;
    let dep = const_rational(ctx.var_givens.get(&ctx.dep)?)?;
    let mut out = BTreeMap::new();
    out.insert(ctx.ind, ind);
    out.insert(ctx.dep, dep);
    Some(out)
}

/// The value line for a point, plain and with its `at` tuple.
fn value_lines(ctx: &Context, value: Rational) -> Vec<(String, &'static str)> {
    let plain = format!("{} = {}", ctx.rate, rat_text(value));
    let mut out = vec![(plain, "Substitute the value.")];
    if let Some(tuple) = &ctx.at_tuple {
        out.push((format!("{} = {} at {tuple}", ctx.rate, rat_text(value)), "Substitute the value."));
    }
    out
}

/// Implicit steps: differentiate, gather, isolate, then the point.
fn implicit_steps(page: &[&str], ctx: &Context) -> Option<Vec<Step>> {
    let mut rate_map = BTreeMap::new();
    rate_map.insert(ctx.dep, ctx.rate.clone());
    let d_left = diff_total(&ctx.left, ctx.ind, &rate_map)?;
    let d_right = diff_total(&ctx.right, ctx.ind, &rate_map)?;
    let diff_line = Step::new(eq_line(&d_left, &d_right), "Differentiate both sides.");
    let solve = solve_for(&d_left, &d_right, &ctx.rate)?;
    let point = point_values(ctx);
    if ctx.stage == Stage::AfterSolved {
        let value = point.and_then(|values| eval_with(&solve.raw, &values))?;
        let variants = value_lines(ctx, value).into_iter().map(|(line, why)| vec![Step::new(line, why)]).collect();
        return pick(page, variants, ctx);
    }
    if let Some(values) = &point {
        let value = eval_with(&solve.raw, values)?;
        let sub_left = nice(&subst(&d_left, &ctx.var_givens, &BTreeMap::new()));
        let sub_right = nice(&subst(&d_right, &ctx.var_givens, &BTreeMap::new()));
        let subst_line = Step::new(eq_line(&sub_left, &sub_right), "Substitute the point.");
        let plain_value = Step::new(format!("{} = {}", ctx.rate, rat_text(value)), format!("Solve for {}.", ctx.rate));
        let mut variants: Vec<Vec<Step>> = match ctx.stage {
            Stage::AtRelation => vec![
                vec![diff_line.clone(), subst_line.clone(), plain_value.clone()],
                vec![diff_line.clone(), plain_value.clone()],
                vec![subst_line.clone(), plain_value.clone()],
                vec![plain_value.clone()],
            ],
            _ => vec![
                vec![subst_line.clone(), plain_value.clone()],
                vec![plain_value.clone()],
            ],
        };
        if let Some(tuple) = &ctx.at_tuple {
            let suffixed = Step::new(format!("{} = {} at {tuple}", ctx.rate, rat_text(value)), format!("Solve for {}.", ctx.rate));
            variants.push(match ctx.stage {
                Stage::AtRelation => vec![diff_line.clone(), suffixed],
                _ => vec![suffixed],
            });
        }
        return pick(page, variants, ctx);
    }
    let opened = eq_line(&nice(&rate_opened(&d_left, &ctx.rate)), &nice(&rate_opened(&d_right, &ctx.rate)));
    let opened = (norm(&opened) != norm(&diff_line.line)).then(|| Step::new(opened, "Multiply out the brackets."));
    symbolic_steps(page, ctx, &diff_line, opened, &solve)
}

/// Gather, isolate, and simplify, with plainer falls after each piece.
fn symbolic_steps(page: &[&str], ctx: &Context, diff_line: &Step, opened: Option<Step>, solve: &Solve) -> Option<Vec<Step>> {
    let rate = &ctx.rate;
    let gather = Step::new(gather_line(solve, rate), format!("Collect the {rate} terms."));
    let raw = Step::new(format!("{rate} = {}", render(&solve.raw)), divide_why(solve, rate));
    let simplified = solve.cancelled.as_ref().map(|expr| Step::new(format!("{rate} = {}", render(expr)), "Simplify."));
    let at_one = matches!(solve.coeff, A::Num(ref r) if r.numer() == r.denom());
    let gathered_already = ctx.stage == Stage::AfterDiff
        && page.last().is_some_and(|line| norm(line) == norm(&gather.line));
    let with_gather = !at_one && !gathered_already && norm(&gather.line) != norm(&diff_line.line);
    let finish: Vec<Step> = simplified.as_ref().map_or_else(|| vec![raw.clone()], |step| vec![raw.clone(), step.clone()]);
    let mut variants: Vec<Vec<Step>> = Vec::new();
    let head: Option<Step> = (ctx.stage == Stage::AtRelation).then(|| diff_line.clone());
    let mut push = |steps: Vec<Step>| variants.push(steps);
    // Full working first, then each piece dropped in turn.
    let mut full: Vec<Step> = Vec::new();
    if let Some(step) = &head {
        full.push(step.clone());
    }
    if !gathered_already {
        full.extend(opened);
    }
    if with_gather {
        full.push(gather.clone());
    }
    full.extend(finish.iter().cloned());
    push(full);
    let mut no_cancel: Vec<Step> = Vec::new();
    if let Some(step) = &head {
        no_cancel.push(step.clone());
    }
    if with_gather {
        no_cancel.push(gather.clone());
    }
    no_cancel.push(raw.clone());
    push(no_cancel);
    let mut no_gather: Vec<Step> = Vec::new();
    if let Some(step) = &head {
        no_gather.push(step.clone());
    }
    no_gather.extend(finish.iter().cloned());
    push(no_gather);
    push(vec![finish.last().cloned()?]);
    pick(page, variants, ctx)
}

/// Related-rates steps: differentiate against time, put the knowns
/// in, and isolate the one rate still moving.
fn related_steps(page: &[&str], ctx: &Context, wrong: Option<&str>) -> Option<Vec<Step>> {
    if ctx.stage == Stage::AfterSolved {
        return None;
    }
    let mut rate_map = BTreeMap::new();
    for var in &ctx.vars {
        if *var != ctx.ind {
            rate_map.insert(*var, format!("d{var}/d{}", ctx.ind));
        }
    }
    let d_left = diff_total(&ctx.left, ctx.ind, &rate_map)?;
    let d_right = diff_total(&ctx.right, ctx.ind, &rate_map)?;
    let diff_line = Step::new(
        eq_line(&d_left, &d_right),
        format!("Differentiate both sides with respect to {}.", ctx.ind),
    );
    let mut present = BTreeSet::new();
    collect_rates(&d_left, &mut present);
    collect_rates(&d_right, &mut present);
    let unknowns: Vec<String> = present.iter().filter(|r| !ctx.rate_givens.contains_key(r.as_str())).cloned().collect();
    // A wrong line that only differentiates is finished by that line.
    let diff_attempt = wrong.is_some_and(|text| {
        let Some((lhs, _)) = split_eq_top(text) else { return false };
        rate_token(lhs.trim()).is_some_and(|(_, _, written, _)| defined_rate(ctx, &written).is_some())
            && rate_token(text).is_some_and(|(_, _, written, _)| unknowns.contains(&written) || ctx.rate_givens.contains_key(&written))
    }) || asks_to_differentiate(page, ctx);
    if unknowns.is_empty() {
        if let Some((asked, other)) = defined_value(ctx, &d_left, &d_right) {
            let value_ast = nice(&subst(&other, &ctx.var_givens, &ctx.rate_givens));
            let value = Step::new(format!("{asked} = {}", render(&value_ast)), "Substitute the known values.");
            let variants = match ctx.stage {
                Stage::AtRelation => vec![vec![diff_line.clone(), value.clone()], vec![value]],
                _ => vec![vec![value]],
            };
            return pick(page, variants, ctx);
        }
        if diff_attempt {
            return pick(page, vec![vec![diff_line]], ctx);
        }
        return None;
    }
    // The asked rate is the defined side (dV/dt under V = ...): show the
    // differentiation, with any known values put in, as the finish. Not
    // when that rate already has a value given: then the unknown rate is
    // the one to solve for below.
    if let Some(asked) = defined_rate(ctx, &ctx.rate).filter(|rate| !ctx.rate_givens.contains_key(rate.as_str())) {
        {
            let other = match (&d_left, &d_right) {
                (A::Rate(rate), other) if *rate == asked => Some(other.clone()),
                (other, A::Rate(rate)) if *rate == asked => Some(other.clone()),
                _ => None,
            };
            if let Some(other) = other {
                let subbed = Step::new(
                    format!("{asked} = {}", render(&nice(&subst(&other, &ctx.var_givens, &ctx.rate_givens)))),
                    "Substitute the known values.",
                );
                if norm(&subbed.line) == norm(&diff_line.line) {
                    return pick(page, vec![vec![diff_line]], ctx);
                }
                return pick(page, vec![vec![diff_line.clone(), subbed.clone()], vec![subbed], vec![diff_line]], ctx);
            }
        }
    }
    if unknowns.len() != 1 {
        if diff_attempt {
            return pick(page, vec![vec![diff_line]], ctx);
        }
        return None;
    }
    if ctx.stage == Stage::AtRelation && wrong.is_none() && ctx.var_givens.is_empty() && ctx.rate_givens.is_empty() {
        return None;
    }
    let unknown = &unknowns[0];
    let sub_left = nice(&subst(&d_left, &ctx.var_givens, &ctx.rate_givens));
    let sub_right = nice(&subst(&d_right, &ctx.var_givens, &ctx.rate_givens));
    let substituted = Step::new(eq_line(&sub_left, &sub_right), "Substitute the known values.");
    let changed = norm(&substituted.line) != norm(&diff_line.line);
    let solve = solve_for(&sub_left, &sub_right, unknown)?;
    let mut coeff_rates = BTreeSet::new();
    collect_rates(&solve.coeff, &mut coeff_rates);
    if !coeff_rates.iter().all(|r| r == unknown) {
        return None;
    }
    let gather = Step::new(gather_line(&solve, unknown), format!("Collect the {unknown} terms."));
    let raw = Step::new(format!("{unknown} = {}", render(&solve.raw)), divide_why(&solve, unknown));
    let simplified = solve.cancelled.as_ref().map(|expr| Step::new(format!("{unknown} = {}", render(expr)), "Simplify."));
    let at_one = matches!(solve.coeff, A::Num(ref r) if r.numer() == r.denom());
    let turned = split_eq_top(&substituted.line).is_some_and(|(a, b)| norm(&gather.line) == norm(&format!("{b} = {a}")));
    let with_gather = !at_one && !turned && norm(&gather.line) != norm(&substituted.line);
    let finish: Vec<Step> = simplified.as_ref().map_or_else(|| vec![raw.clone()], |step| vec![raw.clone(), step.clone()]);
    let mut variants: Vec<Vec<Step>> = Vec::new();
    let mut full: Vec<Step> = Vec::new();
    if ctx.stage == Stage::AtRelation {
        full.push(diff_line.clone());
    }
    if changed {
        full.push(substituted.clone());
    }
    if with_gather {
        full.push(gather.clone());
    }
    full.extend(finish.iter().cloned());
    variants.push(full);
    let mut no_cancel: Vec<Step> = Vec::new();
    if ctx.stage == Stage::AtRelation {
        no_cancel.push(diff_line.clone());
    }
    if changed {
        no_cancel.push(substituted.clone());
    }
    if with_gather {
        no_cancel.push(gather.clone());
    }
    no_cancel.push(raw.clone());
    variants.push(no_cancel);
    let mut no_subst: Vec<Step> = Vec::new();
    if ctx.stage == Stage::AtRelation {
        no_subst.push(diff_line.clone());
    }
    if with_gather {
        no_subst.push(gather.clone());
    }
    no_subst.extend(finish.iter().cloned());
    variants.push(no_subst);
    variants.push(vec![finish.last().cloned()?]);
    if diff_attempt {
        variants.push(vec![diff_line]);
    }
    pick(page, variants, ctx)
}

/// `dA/dt =` under `A = pi r^2` with nothing known yet: differentiating is
/// all there is to do.
fn asks_to_differentiate(page: &[&str], ctx: &Context) -> bool {
    let last = page.last().copied().unwrap_or_default();
    let Some((lhs, rhs)) = split_eq_top(last) else {
        return ctx.stage == Stage::AtRelation
            && ctx.var_givens.is_empty()
            && ctx.rate_givens.is_empty()
            && rate_token(last.trim()).is_some_and(|(_, _, written, _)| defined_rate(ctx, &written).is_some());
    };
    rhs.trim().is_empty()
        && ctx.stage == Stage::AtRelation
        && ctx.var_givens.is_empty()
        && ctx.rate_givens.is_empty()
        && rate_token(lhs.trim()).is_some_and(|(_, _, written, _)| defined_rate(ctx, &written).is_some())
}

/// The rate named by a definition's own letter, when one side is it alone.
fn defined_rate(ctx: &Context, written: &str) -> Option<String> {
    let alone = |a: &A| match a {
        A::Var(v) => Some(format!("d{v}/d{}", ctx.ind)),
        _ => None,
    };
    [alone(&ctx.left), alone(&ctx.right)].into_iter().flatten().find(|rate| rate == written)
}

/// The asked rate and the other side's derivative, for a definition
/// whose every moving part is given.
fn defined_value(ctx: &Context, d_left: &A, d_right: &A) -> Option<(String, A)> {
    let (asked, other) = match (&ctx.left, &ctx.right) {
        (A::Var(v), _) => (format!("d{v}/d{}", ctx.ind), d_right.clone()),
        (_, A::Var(v)) => (format!("d{v}/d{}", ctx.ind), d_left.clone()),
        _ => return None,
    };
    let mut vars = BTreeSet::new();
    collect_vars(&other, &mut vars);
    if !vars.iter().all(|v| ctx.var_givens.contains_key(v)) {
        return None;
    }
    let mut rates = BTreeSet::new();
    collect_rates(&other, &mut rates);
    if !rates.iter().all(|r| ctx.rate_givens.contains_key(r)) {
        return None;
    }
    Some((asked, other))
}

/// The first candidate the checker proves on the whole page.
/// A line with the rate written as one mark and both sides tidied,
/// so `2y dy/dx = -(2x)` and `2y dy/dx = -2x` compare the same.
fn canonical_line(line: &str, ctx: &Context) -> String {
    let mark = "\u{3c9}";
    let mut text = line.replace(&ctx.rate, mark);
    text = text.replace(&format!("{}'", ctx.dep), mark);
    let side = |side: &str| -> String {
        let side = side.trim();
        match parse_ast(side) {
            Some(parsed) => render(&nice(&parsed)),
            None => side.chars().filter(|c| !c.is_whitespace()).collect(),
        }
    };
    match split_eq_top(&text) {
        Some((lhs, rhs)) => format!("{}={}", side(lhs), side(rhs)),
        None => side(&text),
    }
}

fn pick(page: &[&str], variants: Vec<Vec<Step>>, ctx: &Context) -> Option<Vec<Step>> {
    let same = |a: &str, b: &str| canonical_line(a, ctx) == canonical_line(b, ctx);
    let mut seen = BTreeSet::new();
    for variant in variants {
        let mut steps: Vec<Step> = Vec::new();
        for step in variant {
            if steps.last().is_none_or(|last: &Step| !same(&last.line, &step.line)) {
                steps.push(step);
            }
        }
        if steps.is_empty() || steps.len() > MAX_STEPS || steps.iter().any(|s| s.line.len() > 400) {
            continue;
        }
        if page.last().is_some_and(|line| same(line, &steps[0].line)) {
            continue;
        }
        let key: Vec<String> = steps.iter().map(|s| norm(&s.line)).collect();
        if !seen.insert(key) {
            continue;
        }
        if let Some(steps) = proved(page, steps) {
            return Some(steps);
        }
    }
    None
}

/// The steps when every one is right under the page. A division that only
/// holds where the divisor is not zero says so in its words, and whatever
/// is tidied after it is said in the same breath.
fn proved(page: &[&str], mut steps: Vec<Step>) -> Option<Vec<Step>> {
    let mut whole = page.to_vec();
    whole.extend(steps.iter().map(|s| s.line.as_str()));
    let states = check(&whole).lines;
    if states.len() != whole.len() {
        return None;
    }
    for (state, step) in states[page.len()..].iter().zip(&mut steps) {
        if matches!(state, LineState::ImplicitDomainOnly { .. }) && step.why.starts_with("Divide both sides by ") {
            step.why = format!("{}{WHERE_NOT_ZERO}", step.why.trim_end_matches('.'));
        }
        if !allowed(state, step) {
            return None;
        }
    }
    Some(steps)
}
