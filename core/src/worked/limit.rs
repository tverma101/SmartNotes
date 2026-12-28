//! Limits.
//!
//! The steps below are shared with the integral lane: printing an
//! expression in the plain form the checker reads, folding constructors,
//! and a small differentiator for L'Hopital's rule.

use super::Step;
use crate::insight::rat_text;
use crate::math::{
    const_value, limit_claim, names_var, parse, parse_limit_target, parse_var, subst_x,
    substitute_var, AngleUnit, Expr, LimitPoint, LimitSide, LimitValue, Polynomial, Rational,
    RationalFunction,
};

/// Splits `text` at top-level `=` signs, honouring bracket depth.
pub(super) fn split_top_eq(text: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (index, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '=' if depth == 0 => {
                parts.push(text[start..index].trim());
                start = index + 1;
            }
            _ => {}
        }
    }
    parts.push(text[start..].trim());
    parts
}

/// Whether `text` begins with a limit sign, as the checker reads one.
pub(super) fn is_lim_start(text: &str) -> bool {
    let text = text.trim_start();
    let Some(rest) = text.strip_prefix("\\lim").or_else(|| {
        text.get(..3)
            .filter(|p| p.eq_ignore_ascii_case("lim"))
            .map(|_| &text[3..])
    }) else {
        return false;
    };
    rest.chars()
        .next()
        .is_none_or(|c| c.is_whitespace() || c == '_' || c == '{')
}

/// One parsed limit question, with the point kept in a form we can reprint.
#[derive(Clone)]
pub(super) struct LimInfo {
    pub(super) var: char,
    pub(super) point: LimitPoint,
    pub(super) side: LimitSide,
    pub(super) body: String,
    // A point like `pi/2`, kept as written: `point` then holds a
    // placeholder that is never read, because `point_text` and the
    // irrational-point path in `plan` go first.
    pub(super) point_expr: Option<Expr>,
    pub(super) point_written: String,
}

impl LimInfo {
    fn point_text(&self) -> String {
        if self.point_expr.is_some() {
            return self.point_written.clone();
        }
        match self.point {
            LimitPoint::Finite(at) => rat_text(at),
            LimitPoint::PositiveInfinity => "inf".to_string(),
            LimitPoint::NegativeInfinity => "-inf".to_string(),
        }
    }

    fn side_text(&self) -> &'static str {
        match self.side {
            LimitSide::Both => "",
            LimitSide::Right => "+",
            LimitSide::Left => "-",
        }
    }
}

/// Prints one limit in the plain form the checker reads.
pub(super) fn lim_text(info: &LimInfo, body: &str) -> String {
    format!(
        "lim_{{{}->{}{}}} {}",
        info.var,
        info.point_text(),
        info.side_text(),
        body
    )
}

/// The index of the `}` closing the brace that `text` starts inside.
fn matching_brace(text: &str) -> Option<usize> {
    let mut depth = 1i32;
    for (index, c) in text.char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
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

/// Parses one limit text (no surrounding `=`), or None when it is not one.
pub(super) fn parse_lim(text: &str) -> Option<LimInfo> {
    let text = text.trim();
    let rest = if let Some(r) = text.strip_prefix("\\lim") {
        r
    } else if text.len() >= 3 && text[..3].eq_ignore_ascii_case("lim") {
        &text[3..]
    } else {
        return None;
    };
    let rest = rest.trim_start();
    let (target, body) = if let Some(braced) = rest.strip_prefix('_') {
        let braced = braced.trim_start();
        if let Some(inner) = braced.strip_prefix('{') {
            let close = matching_brace(inner)?;
            (inner[..close].trim(), inner[close + 1..].trim())
        } else {
            let end = braced.find(char::is_whitespace).unwrap_or(braced.len());
            (braced[..end].trim(), braced[end..].trim())
        }
    } else {
        let end = rest.find(char::is_whitespace).unwrap_or(rest.len());
        (rest[..end].trim(), rest[end..].trim())
    };
    if body.is_empty() {
        return None;
    }
    match parse_limit_target(target) {
        Ok((var, point, side)) => Some(LimInfo {
            var,
            point,
            side,
            body: body.to_string(),
            point_expr: None,
            point_written: String::new(),
        }),
        Err(_) => {
            let (var, side, point_written, expr) = parse_written_target(target)?;
            Some(LimInfo {
                var,
                point: LimitPoint::Finite(Rational::ZERO),
                side,
                body: body.to_string(),
                point_expr: Some(expr),
                point_written,
            })
        }
    }
}

/// A limit target the checker cannot place on the rationals, with
/// the point kept as written: `x->pi/2`, `t->e+`.
fn parse_written_target(target: &str) -> Option<(char, LimitSide, String, Expr)> {
    let (var_part, rest) = target.split_once("->")?;
    let var_part = var_part.trim();
    if var_part.chars().count() != 1 {
        return None;
    }
    let var = var_part.chars().next().filter(|c| c.is_ascii_alphabetic())?;
    let rest = rest.trim();
    let (point_text, side) = if let Some(p) = rest.strip_suffix('+') {
        (p.trim(), LimitSide::Right)
    } else if let Some(p) = rest.strip_suffix('-') {
        (p.trim(), LimitSide::Left)
    } else {
        (rest, LimitSide::Both)
    };
    if point_text.is_empty() {
        return None;
    }
    let expr = parse(point_text).ok()?;
    const_value(&expr)?;
    Some((var, side, point_text.to_string(), expr))
}

/// An exact constant the way it is written: `pi/2` for `(1/2)pi`.
pub(super) fn const_text(value: &crate::math::ExactConst) -> String {
    let text = value.text();
    parse_var(&text, 'x').ok().and_then(|read| render_expr(&read)).unwrap_or(text)
}

/// The plain text of one decided limit value.
pub(super) fn limit_value_text(value: &LimitValue) -> String {
    match value {
        LimitValue::Finite(at) => rat_text(*at),
        LimitValue::Constant(c) => const_text(c),
        LimitValue::Symbolic(s) => tidy_symbolic(s.as_str()),
        LimitValue::PositiveInfinity => "inf".to_string(),
        LimitValue::NegativeInfinity => "-inf".to_string(),
        LimitValue::DoesNotExist => "DNE".to_string(),
    }
}

/// Evaluator text reads `2*x` and `-1*sin(x)` and `1/2/(sqrt(x))`;
/// a textbook writes `2x`, `-sin(x)` and `1/(2 sqrt(x))`.
fn tidy_symbolic(text: &str) -> String {
    let text = text.replace("-1*", "-");
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    for (at, c) in chars.iter().enumerate() {
        if *c == '*'
            && at > 0
            && chars[at - 1].is_ascii_digit()
            && chars.get(at + 1).is_some_and(|n| n.is_ascii_alphabetic())
        {
            continue;
        }
        out.push(*c);
    }
    // One power needs no brackets under a line: `-1/(x^2)`.
    if let Some((top, foot)) = out.split_once("/(") {
        if let Some(power) = foot.strip_suffix(')').filter(|f| f.chars().all(|c| c.is_ascii_alphanumeric() || c == '^')) {
            return format!("{top}/{power}");
        }
    }
    // Untangle a chain of number divisions over one factor.
    let parts = split_top_slashes(&out);
    if parts.len() > 2 && parts[..parts.len() - 1].iter().all(|p| p.trim().chars().all(|c| c.is_ascii_digit() || matches!(c, '-' | '.' | '+'))) {
        let head = parts[0].trim();
        let tail: Vec<String> = parts[1..]
            .iter()
            .map(|p| strip_outer_parens(p.trim()).to_string())
            .collect();
        return format!("{head}/({})", tail.join(" "));
    }
    out
}

/// Split on slashes that sit outside any brackets.
fn split_top_slashes(text: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    for (at, c) in text.char_indices() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            '/' if depth == 0 => {
                parts.push(text[start..at].to_string());
                start = at + 1;
            }
            _ => {}
        }
    }
    parts.push(text[start..].to_string());
    parts
}

/// How many nodes an expression has, stopping early past `cap`.
pub(super) fn node_count(expr: &Expr, cap: usize) -> usize {
    let mut count = 0usize;
    let mut stack = vec![expr];
    while let Some(node) = stack.pop() {
        count += 1;
        if count > cap {
            return count;
        }
        match node {
            Expr::Neg(a) | Expr::Abs(a) | Expr::Sqrt(a) | Expr::Angle(a, _) => stack.push(a),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Exp(a, b) => {
                stack.push(a);
                stack.push(b);
            }
            Expr::Pow(a, _) => stack.push(a),
            Expr::Log { base, arg } => {
                stack.push(base);
                stack.push(arg);
            }
            Expr::Sin(a)
            | Expr::Cos(a)
            | Expr::Tan(a)
            | Expr::Sec(a)
            | Expr::Csc(a)
            | Expr::Cot(a)
            | Expr::Asin(a)
            | Expr::Acos(a)
            | Expr::Atan(a) => stack.push(a),
            Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => {}
        }
    }
    count
}

/// Folding constructors: the small arithmetic simplifications a textbook
/// line shows, so derivatives and antiderivatives print tidily.
pub(super) fn num(value: Rational) -> Expr {
    Expr::Number(value)
}

pub(super) fn mk_neg(expr: Expr) -> Expr {
    match expr {
        Expr::Number(v) => match v.negated() {
            Some(n) => num(n),
            None => Expr::Neg(Box::new(num(v))),
        },
        Expr::Neg(inner) => *inner,
        other => Expr::Neg(Box::new(other)),
    }
}

pub(super) fn mk_add(a: Expr, b: Expr) -> Expr {
    if let (Expr::Number(x), Expr::Number(y)) = (&a, &b) {
        if let Some(sum) = x.plus(*y) {
            return num(sum);
        }
    }
    if a == num(Rational::ZERO) {
        return b;
    }
    if b == num(Rational::ZERO) {
        return a;
    }
    if let Expr::Number(v) = b {
        if v.numer() < 0 {
            return mk_sub(a, num(v.abs_value().unwrap_or(v)));
        }
        return Expr::Add(Box::new(a), Box::new(num(v)));
    }
    if let Some(size) = below_zero(&b) {
        return mk_sub(a, size);
    }
    Expr::Add(Box::new(a), Box::new(b))
}

pub(super) fn mk_sub(a: Expr, b: Expr) -> Expr {
    if let (Expr::Number(x), Expr::Number(y)) = (&a, &b) {
        if let Some(diff) = x.minus(*y) {
            return num(diff);
        }
    }
    if b == num(Rational::ZERO) {
        return a;
    }
    if a == num(Rational::ZERO) {
        return mk_neg(b);
    }
    if a == b {
        return num(Rational::ZERO);
    }
    if let Expr::Number(v) = b {
        if v.numer() < 0 {
            return mk_add(a, num(v.abs_value().unwrap_or(v)));
        }
        return Expr::Sub(Box::new(a), Box::new(num(v)));
    }
    if let Some(size) = below_zero(&b) {
        return mk_add(a, size);
    }
    Expr::Sub(Box::new(a), Box::new(b))
}

/// `2x` for `-2x` and `5/x` for `-5/x`: a term that is taken away, as what
/// is taken away. Nothing for one that is added.
fn below_zero(term: &Expr) -> Option<Expr> {
    match term {
        Expr::Neg(inner) => Some((**inner).clone()),
        Expr::Mul(..) => {
            let (coeff, rest) = coeff_of(term);
            (coeff.numer() < 0).then(|| Some(with_coeff(coeff.negated()?, rest)))?
        }
        Expr::Div(top, bottom) => match &**top {
            Expr::Number(v) if v.numer() < 0 => Some(Expr::Div(Box::new(num(v.negated()?)), bottom.clone())),
            top => below_zero(top).map(|size| Expr::Div(Box::new(size), bottom.clone())),
        },
        _ => None,
    }
}

/// The number coefficient of a product, with what is left of it.
fn coeff_of(expr: &Expr) -> (Rational, Option<Expr>) {
    match expr {
        Expr::Number(v) => (*v, None),
        Expr::Neg(inner) => {
            let (c, rest) = coeff_of(inner);
            (c.negated().unwrap_or(c), rest)
        }
        Expr::Mul(a, b) => {
            let (ca, ra) = coeff_of(a);
            let (cb, rb) = coeff_of(b);
            let coeff = ca.times(cb).unwrap_or(ca);
            let rest = match (ra, rb) {
                (None, None) => None,
                (Some(r), None) | (None, Some(r)) => Some(r),
                (Some(x), Some(y)) => Some(Expr::Mul(Box::new(x), Box::new(y))),
            };
            (coeff, rest)
        }
        _ => (Rational::ONE, Some(expr.clone())),
    }
}

/// `coeff` times `rest`, folded.
fn with_coeff(coeff: Rational, rest: Option<Expr>) -> Expr {
    match rest {
        None => num(coeff),
        Some(r) => {
            if coeff.is_zero() {
                num(Rational::ZERO)
            } else if coeff == Rational::ONE {
                r
            } else if coeff == Rational::from_int(-1) {
                mk_neg(r)
            } else {
                Expr::Mul(Box::new(num(coeff)), Box::new(r))
            }
        }
    }
}

pub(super) fn mk_mul(a: Expr, b: Expr) -> Expr {
    let (ca, ra) = coeff_of(&a);
    let (cb, rb) = coeff_of(&b);
    let Some(coeff) = ca.times(cb) else {
        return Expr::Mul(Box::new(a), Box::new(b));
    };
    let rest = match (ra, rb) {
        (None, None) => None,
        (Some(r), None) | (None, Some(r)) => Some(r),
        (Some(x), Some(y)) => Some(Expr::Mul(Box::new(x), Box::new(y))),
    };
    with_coeff(coeff, rest)
}

pub(super) fn mk_div(a: Expr, b: Expr) -> Expr {
    if b == num(Rational::ONE) {
        return a;
    }
    if a == num(Rational::ZERO) {
        return num(Rational::ZERO);
    }
    if let (Expr::Number(x), Expr::Number(y)) = (&a, &b) {
        if !y.is_zero() {
            if let Some(q) = x.over(*y) {
                return num(q);
            }
        }
    }
    if let Expr::Number(d) = &b {
        if !d.is_zero() {
            let (c, rest) = coeff_of(&a);
            if let Some(q) = c.over(*d) {
                return with_coeff(q, rest);
            }
        }
    }
    Expr::Div(Box::new(a), Box::new(b))
}

pub(super) fn mk_pow(base: Expr, k: i32) -> Expr {
    if k == 0 {
        return num(Rational::ONE);
    }
    if k == 1 {
        return base;
    }
    if let Expr::Number(v) = &base {
        if let Some(p) = v.pow(k) {
            return num(p);
        }
    }
    if let Expr::Pow(inner, m) = &base {
        if let Some(total) = m.checked_mul(k) {
            return mk_pow((**inner).clone(), total);
        }
    }
    Expr::Pow(Box::new(base), k)
}

/// Prints an expression the way a textbook line shows it: `x^3/3 + x`,
/// `e^(2x)/2`, `ln(|x|)`. None past a sane depth.
pub(super) fn render_expr(expr: &Expr) -> Option<String> {
    render_inner(expr, 0)
}

fn render_inner(expr: &Expr, depth: usize) -> Option<String> {
    if depth > 90 {
        return None;
    }
    if let Expr::Div(top, bottom) = expr {
        if **bottom == num(Rational::ONE) {
            return render_inner(top, depth + 1);
        }
    }
    if matches!(expr, Expr::Mul(..)) {
        if let (Rational::ONE, Some(rest @ (Expr::Add(..) | Expr::Sub(..)))) = coeff_of(expr) {
            return render_sum(&rest, depth);
        }
    }
    match expr {
        Expr::Add(..) | Expr::Sub(..) => render_sum(expr, depth),
        Expr::Mul(..) | Expr::Div(..) | Expr::Neg(_) => render_product(expr, depth),
        Expr::Pow(_, k) if *k < 0 => render_product(expr, depth),
        _ => render_factor(expr, depth),
    }
}

/// The signed terms of a sum, left to right.
fn sum_terms<'a>(expr: &'a Expr, negated: bool, out: &mut Vec<(bool, &'a Expr)>, depth: usize) {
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
        Expr::Neg(inner) => sum_terms(inner, !negated, out, depth + 1),
        other => out.push((negated, other)),
    }
}

fn render_sum(expr: &Expr, depth: usize) -> Option<String> {
    let mut terms = Vec::new();
    sum_terms(expr, false, &mut terms, depth);
    if terms.is_empty() {
        return Some("0".to_string());
    }
    let mut out = String::new();
    for (index, (negated, term)) in terms.iter().enumerate() {
        let body = render_product(term, depth + 1)?;
        if *negated {
            if index == 0 {
                out.push('-');
            } else {
                out.push_str(" - ");
            }
        } else if index > 0 {
            out.push_str(" + ");
        }
        out.push_str(&body);
    }
    Some(out)
}

/// Gathers a product into a coefficient and numerator and denominator
/// factors. `numerator` selects which list plain factors land in.
fn gather_product(
    expr: &Expr,
    coeff: &mut Rational,
    numerator: &mut Vec<Expr>,
    denominator: &mut Vec<Expr>,
    in_numerator: bool,
    depth: usize,
) -> bool {
    if depth > 90 {
        return false;
    }
    match expr {
        Expr::Number(v) => {
            let next = if in_numerator {
                coeff.times(*v)
            } else {
                if v.is_zero() {
                    return false;
                }
                coeff.over(*v)
            };
            match next {
                Some(c) => {
                    *coeff = c;
                    true
                }
                None => false,
            }
        }
        Expr::Neg(inner) => match coeff.negated() {
            Some(c) => {
                *coeff = c;
                gather_product(inner, coeff, numerator, denominator, in_numerator, depth + 1)
            }
            None => false,
        },
        Expr::Mul(a, b) => {
            gather_product(a, coeff, numerator, denominator, in_numerator, depth + 1)
                && gather_product(b, coeff, numerator, denominator, in_numerator, depth + 1)
        }
        Expr::Div(a, b) => {
            gather_product(a, coeff, numerator, denominator, in_numerator, depth + 1)
                && gather_product(b, coeff, numerator, denominator, !in_numerator, depth + 1)
        }
        Expr::Pow(base, k) if *k < 0 => {
            let flipped = Expr::Pow(base.clone(), k.saturating_neg());
            if in_numerator {
                denominator.push(flipped);
            } else {
                numerator.push(flipped);
            }
            true
        }
        Expr::Pow(_, 0) => true,
        other => {
            if in_numerator {
                numerator.push(other.clone());
            } else {
                denominator.push(other.clone());
            }
            true
        }
    }
}

fn render_product(expr: &Expr, depth: usize) -> Option<String> {
    let mut coeff = Rational::ONE;
    let mut numerator: Vec<Expr> = Vec::new();
    let mut denominator: Vec<Expr> = Vec::new();
    if !gather_product(expr, &mut coeff, &mut numerator, &mut denominator, true, depth) {
        return None;
    }
    if coeff.is_zero() {
        return Some("0".to_string());
    }
    let negative = coeff.numer() < 0;
    let mag = coeff.abs_value()?;
    let mut num_parts = Vec::new();
    for factor in &numerator {
        num_parts.push(render_factor(factor, depth + 1)?);
    }
    let num_join = side_by_side(&num_parts);
    let mut den_parts = Vec::new();
    for factor in &denominator {
        den_parts.push(render_factor(factor, depth + 1)?);
    }
    let body = if den_parts.is_empty() {
        if num_parts.is_empty() {
            rat_text(mag)
        } else if mag == Rational::ONE {
            num_join
        } else if mag.numer() == 1 && mag.denom() > 1 {
            format!("{num_join}/{}", mag.denom())
        } else if mag.denom() == 1 {
            after_number(&mag.numer().to_string(), &num_join)
        } else {
            after_number(&format!("({}/{})", mag.numer(), mag.denom()), &num_join)
        }
    } else {
        let num_base = if num_parts.is_empty() {
            "1".to_string()
        } else {
            num_join
        };
        // A fraction in front goes over and under the line it stands by:
        // `sin(x)/(2x)`, `3/(2e^x)`, rather than `sin(x)/2/x`.
        let num_text = match (mag.numer(), num_parts.is_empty()) {
            (1, _) => num_base,
            (n, true) => n.to_string(),
            (n, false) => after_number(&n.to_string(), &num_base),
        };
        let den_extra = (mag.denom() != 1).then(|| mag.denom());
        let den_inner = side_by_side(&den_parts);
        let den_text = match den_extra {
            Some(d) => format!("({})", after_number(&d.to_string(), &den_inner)),
            None if den_parts.len() == 1 => den_inner,
            None => format!("({den_inner})"),
        };
        format!("{num_text}/{den_text}")
    };
    Some(if negative { format!("-{body}") } else { body })
}

/// Factors as they are written next to each other: `(x - 3)(x + 3)`,
/// `x e^x`, and `2*3^x` where a gap would read as one number.
fn side_by_side(parts: &[String]) -> String {
    let mut out = String::new();
    for part in parts {
        if out.ends_with(')') && out.starts_with('(') && part.starts_with('(') {
            out.push_str(part);
            continue;
        }
        if !out.is_empty() {
            out.push(if part.starts_with(|c: char| c.is_ascii_digit()) { '*' } else { ' ' });
        }
        out.push_str(part);
    }
    out
}

/// A number in front of what it multiplies: `2x`, `3(x + 1)`, `2 sin(x)`.
fn after_number(number: &str, rest: &str) -> String {
    let mut letters = rest.chars();
    match (letters.next(), letters.next()) {
        (Some(first), _) if first.is_ascii_digit() => format!("{number}*{rest}"),
        (Some(first), Some(second)) if first.is_alphabetic() && second.is_alphabetic() => format!("{number} {rest}"),
        _ => format!("{number}{rest}"),
    }
}

fn render_factor(expr: &Expr, depth: usize) -> Option<String> {
    if depth > 90 {
        return None;
    }
    match expr {
        Expr::Add(..) | Expr::Sub(..) => Some(format!("({})", render_sum(expr, depth + 1)?)),
        Expr::Mul(..) | Expr::Div(..) | Expr::Neg(_) => render_product(expr, depth + 1),
        Expr::Pow(_, k) if *k < 0 => render_product(expr, depth + 1),
        _ => render_atom(expr, depth + 1),
    }
}

fn is_atom_base(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::X
            | Expr::Pi
            | Expr::E
            | Expr::Number(_)
            | Expr::Sqrt(_)
            | Expr::Abs(_)
            | Expr::Log { .. }
            | Expr::Sin(_)
            | Expr::Cos(_)
            | Expr::Tan(_)
            | Expr::Sec(_)
            | Expr::Csc(_)
            | Expr::Cot(_)
            | Expr::Asin(_)
            | Expr::Acos(_)
            | Expr::Atan(_)
            | Expr::Angle(..)
    )
}

fn render_atom(expr: &Expr, depth: usize) -> Option<String> {
    if depth > 90 {
        return None;
    }
    let call = |name: &str, arg: &Expr, depth: usize| -> Option<String> {
        Some(format!("{name}({})", render_inner(arg, depth + 1)?))
    };
    match expr {
        Expr::Number(v) => Some(rat_text(*v)),
        Expr::X => Some("x".to_string()),
        Expr::Pi => Some("pi".to_string()),
        Expr::E => Some("e".to_string()),
        Expr::Neg(inner) => Some(format!("-{}", render_factor(inner, depth + 1)?)),
        Expr::Add(..) | Expr::Sub(..) => render_sum(expr, depth + 1),
        Expr::Mul(..) | Expr::Div(..) => render_product(expr, depth + 1),
        Expr::Pow(base, k) => {
            if *k == 0 {
                return Some("1".to_string());
            }
            if *k == 1 {
                return render_factor(base, depth + 1);
            }
            let base_text = if is_atom_base(base)
                && !matches!(&**base, Expr::Number(v) if v.numer() < 0)
            {
                render_atom(base, depth + 1)?
            } else {
                format!("({})", render_inner(base, depth + 1)?)
            };
            Some(format!("{base_text}^{k}"))
        }
        Expr::Exp(base, exp) => {
            let base_text = if matches!(**base, Expr::E) {
                "e".to_string()
            } else if is_atom_base(base)
                && !matches!(&**base, Expr::Number(v) if v.numer() < 0)
            {
                render_atom(base, depth + 1)?
            } else {
                format!("({})", render_inner(base, depth + 1)?)
            };
            let plain = matches!(&**exp, Expr::X | Expr::Pi | Expr::E)
                || matches!(&**exp, Expr::Number(v) if v.denom() == 1 && v.numer() >= 0);
            let exp_text = if plain {
                render_inner(exp, depth + 1)?
            } else {
                format!("({})", render_inner(exp, depth + 1)?)
            };
            Some(format!("{base_text}^{exp_text}"))
        }
        Expr::Sqrt(arg) => call("sqrt", arg, depth),
        Expr::Abs(arg) => Some(format!("|{}|", render_inner(arg, depth + 1)?)),
        Expr::Log { base, arg } => {
            if matches!(**base, Expr::E) {
                call("ln", arg, depth)
            } else {
                let base_text = if is_atom_base(base) {
                    render_atom(base, depth + 1)?
                } else {
                    format!("({})", render_inner(base, depth + 1)?)
                };
                Some(format!("log_{base_text}({})", render_inner(arg, depth + 1)?))
            }
        }
        Expr::Sin(arg) => call("sin", arg, depth),
        Expr::Cos(arg) => call("cos", arg, depth),
        Expr::Tan(arg) => call("tan", arg, depth),
        Expr::Sec(arg) => call("sec", arg, depth),
        Expr::Csc(arg) => call("csc", arg, depth),
        Expr::Cot(arg) => call("cot", arg, depth),
        Expr::Asin(arg) => call("asin", arg, depth),
        Expr::Acos(arg) => call("acos", arg, depth),
        Expr::Atan(arg) => call("arctan", arg, depth),
        Expr::Angle(arg, unit) => {
            let suffix = match unit {
                AngleUnit::Radians => " rad",
                AngleUnit::Degrees => " deg",
            };
            Some(format!("{}{suffix}", render_inner(arg, depth + 1)?))
        }
    }
}

/// The polynomial behind an expression, when it is one.
pub(super) fn poly_of_expr(expr: &Expr) -> Option<Polynomial> {
    Polynomial::from_expr(expr).ok()
}

/// An expression for a polynomial, folded term by term.
pub(super) fn poly_to_expr(poly: &Polynomial) -> Expr {
    let mut out = num(Rational::ZERO);
    for power in (0..=poly.degree().unwrap_or(0)).rev() {
        let coeff = poly.coeff(power);
        if coeff.is_zero() {
            continue;
        }
        let term = if power == 0 {
            num(coeff)
        } else {
            mk_mul(num(coeff), mk_pow(Expr::X, power as i32))
        };
        out = mk_add(out, term);
    }
    out
}

/// The linear polynomial `x - at`.
pub(super) fn linear_poly(at: Rational) -> Polynomial {
    Polynomial::trimmed(vec![at.negated().unwrap_or(Rational::ZERO), Rational::ONE])
}

/// How many times `(x - at)` divides `poly`, with the quotient left.
pub(super) fn strip_factor(poly: &Polynomial, at: Rational) -> (usize, Polynomial) {
    let linear = linear_poly(at);
    let mut count = 0usize;
    let mut rest = poly.clone();
    loop {
        match rest.div_rem(&linear) {
            Ok((quotient, remainder)) if remainder.is_zero() && !rest.is_zero() => {
                rest = quotient;
                count += 1;
            }
            _ => break,
        }
    }
    (count, rest)
}

/// `(x - at)` divided out `k` times, when it divides that often.
fn divide_out(poly: &Polynomial, at: Rational, k: usize) -> Option<Polynomial> {
    let linear = linear_poly(at);
    let mut rest = poly.clone();
    for _ in 0..k {
        let (quotient, remainder) = rest.div_rem(&linear).ok()?;
        if !remainder.is_zero() {
            return None;
        }
        rest = quotient;
    }
    Some(rest)
}

/// `poly` written factored over `(x - at)`, as a textbook writes it.
pub(super) fn factored_text(poly: &Polynomial, at: Rational) -> String {
    if poly.is_zero() {
        return "0".to_string();
    }
    let (count, quotient) = strip_factor(poly, at);
    if count == 0 {
        return render_poly_of(poly);
    }
    let linear = render_poly_of(&linear_poly(at));
    let factor = match (at.is_zero(), count) {
        (true, 1) => linear,
        (true, _) => format!("{linear}^{count}"),
        (false, 1) => format!("({linear})"),
        (false, _) => format!("({linear})^{count}"),
    };
    // The number every term shares goes in front: `2(x - 2)(x + 2)`.
    let degree = quotient.degree().unwrap_or(0);
    let whole: Option<Vec<i128>> = (0..=degree).map(|p| (quotient.coeff(p).denom() == 1).then(|| quotient.coeff(p).numer())).collect();
    let shared = match whole {
        Some(parts) if degree > 0 => parts.iter().fold(0, |a: i128, b| gcd(a, *b)),
        Some(parts) => parts[0],
        None if degree == 0 => return format!("({}){factor}", rat_text(quotient.coeff(0))),
        None => 1,
    };
    let rest = Rational::new(1, shared).and_then(|by| quotient.mul(&Polynomial::constant(by)).ok()).unwrap_or(quotient);
    let mut parts = Vec::new();
    if !rest.is_constant() {
        let text = render_poly_of(&rest);
        let alone = (0..degree).all(|p| rest.coeff(p).is_zero());
        parts.push(if alone { text } else { format!("({text})") });
    }
    let first = parts.first().is_some_and(|text| !text.starts_with('('));
    parts.insert(if first { 1 } else { 0 }, factor);
    let product = side_by_side(&parts);
    match shared {
        1 => product,
        -1 => format!("-{product}"),
        n => after_number(&n.to_string(), &product),
    }
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.unsigned_abs(), b.unsigned_abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    i128::try_from(a).unwrap_or(i128::MAX)
}

/// A polynomial printed with the insight lane's own spelling.
pub(super) fn render_poly_of(poly: &Polynomial) -> String {
    let coeffs: Vec<Rational> = (0..=poly.degree().unwrap_or(0))
        .map(|power| poly.coeff(power))
        .collect();
    crate::insight::render_poly(&coeffs)
}

/// The exact value of `expr` at `x = at`, when it has one.
pub(super) fn const_at(expr: &Expr, at: Rational) -> Option<crate::math::ExactConst> {
    const_value(&subst_x(expr, &num(at)))
}

/// The rational value of `expr` at `x = at`, when it has one.
pub(super) fn rat_at(expr: &Expr, at: Rational) -> Option<Rational> {
    subst_x(expr, &num(at)).constant()
}

/// Whether a constant is exactly zero.
pub(super) fn const_is_zero(expr: &Expr, at: Rational) -> bool {
    const_at(expr, at).is_some_and(|c| c.text() == "0")
}

/// The derivative of an expression in `x`, for the forms a first calculus
/// course differentiates. None outside them.
pub(super) fn diff_expr(expr: &Expr, depth: usize) -> Option<Expr> {
    if depth > 80 {
        return None;
    }
    let d = |e: &Expr| diff_expr(e, depth + 1);
    match expr {
        Expr::Number(_) | Expr::Pi | Expr::E => Some(num(Rational::ZERO)),
        Expr::X => Some(num(Rational::ONE)),
        Expr::Neg(inner) => Some(mk_neg(d(inner)?)),
        Expr::Add(a, b) => Some(mk_add(d(a)?, d(b)?)),
        Expr::Sub(a, b) => Some(mk_sub(d(a)?, d(b)?)),
        Expr::Mul(a, b) => Some(mk_add(mk_mul(d(a)?, (**b).clone()), mk_mul((**a).clone(), d(b)?))),
        Expr::Div(a, b) => {
            let numerator = mk_sub(
                mk_mul(d(a)?, (**b).clone()),
                mk_mul((**a).clone(), d(b)?),
            );
            Some(mk_div(numerator, mk_pow((**b).clone(), 2)))
        }
        Expr::Pow(base, k) => {
            if *k == 0 {
                return Some(num(Rational::ZERO));
            }
            Some(mk_mul(
                mk_mul(num(Rational::from_int(i128::from(*k))), mk_pow((**base).clone(), k - 1)),
                d(base)?,
            ))
        }
        Expr::Exp(base, exp) => {
            if matches!(**base, Expr::E) {
                Some(mk_mul(expr.clone(), d(exp)?))
            } else if let Some(c) = base.constant() {
                if c == Rational::ONE {
                    Some(num(Rational::ZERO))
                } else if c.numer() > 0 {
                    let log_base = Expr::Log {
                        base: Box::new(Expr::E),
                        arg: Box::new(num(c)),
                    };
                    Some(mk_mul(mk_mul((*expr).clone(), log_base), d(exp)?))
                } else {
                    None
                }
            } else {
                None
            }
        }
        Expr::Sqrt(arg) => Some(mk_div(d(arg)?, mk_mul(num(Rational::from_int(2)), expr.clone()))),
        Expr::Log { base, arg } => {
            if matches!(**base, Expr::E) {
                Some(mk_div(d(arg)?, (**arg).clone()))
            } else if let Some(c) = base.constant() {
                if c.numer() <= 0 || c == Rational::ONE {
                    return None;
                }
                let log_base = Expr::Log {
                    base: Box::new(Expr::E),
                    arg: Box::new(num(c)),
                };
                Some(mk_div(d(arg)?, mk_mul((**arg).clone(), log_base)))
            } else {
                None
            }
        }
        Expr::Sin(arg) => Some(mk_mul(Expr::Cos(arg.clone()), d(arg)?)),
        Expr::Cos(arg) => Some(mk_neg(mk_mul(Expr::Sin(arg.clone()), d(arg)?))),
        Expr::Tan(arg) => Some(mk_div(d(arg)?, mk_pow(Expr::Cos(arg.clone()), 2))),
        Expr::Sec(arg) => Some(mk_mul(
            mk_mul(Expr::Sec(arg.clone()), Expr::Tan(arg.clone())),
            d(arg)?,
        )),
        Expr::Csc(arg) => Some(mk_neg(mk_mul(
            mk_mul(Expr::Csc(arg.clone()), Expr::Cot(arg.clone())),
            d(arg)?,
        ))),
        Expr::Cot(arg) => Some(mk_neg(mk_div(d(arg)?, mk_pow(Expr::Sin(arg.clone()), 2)))),
        Expr::Asin(arg) => Some(mk_div(
            d(arg)?,
            Expr::Sqrt(Box::new(mk_sub(num(Rational::ONE), mk_pow((**arg).clone(), 2)))),
        )),
        Expr::Acos(arg) => Some(mk_neg(mk_div(
            d(arg)?,
            Expr::Sqrt(Box::new(mk_sub(num(Rational::ONE), mk_pow((**arg).clone(), 2)))),
        ))),
        Expr::Atan(arg) => Some(mk_div(
            d(arg)?,
            mk_add(num(Rational::ONE), mk_pow((**arg).clone(), 2)),
        )),
        Expr::Angle(inner, _) => d(inner),
        Expr::Abs(_) => None,
    }
}

/// Whether an expression contains an absolute value.
fn contains_abs(expr: &Expr, depth: usize) -> bool {
    if depth > 90 {
        return false;
    }
    match expr {
        Expr::Abs(_) => true,
        Expr::Neg(a) | Expr::Sqrt(a) | Expr::Angle(a, _) => contains_abs(a, depth + 1),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) | Expr::Exp(a, b) => {
            contains_abs(a, depth + 1) || contains_abs(b, depth + 1)
        }
        Expr::Pow(a, _) => contains_abs(a, depth + 1),
        Expr::Log { base, arg } => contains_abs(base, depth + 1) || contains_abs(arg, depth + 1),
        Expr::Sin(a)
        | Expr::Cos(a)
        | Expr::Tan(a)
        | Expr::Sec(a)
        | Expr::Csc(a)
        | Expr::Cot(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a) => contains_abs(a, depth + 1),
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
    }
}

/// The sign of `inner` near `at` on one side, when it keeps one sign there.
fn sign_near(inner: &Expr, at: Rational, left: bool) -> Option<i32> {
    if let Some(poly) = poly_of_expr(inner) {
        if poly.is_zero() {
            return None;
        }
        let (count, quotient) = strip_factor(&poly, at);
        let value = quotient.evaluate(at)?;
        let sign = value.numer().signum() as i32;
        if sign == 0 {
            return None;
        }
        return Some(if left && count % 2 == 1 { -sign } else { sign });
    }
    if let Some(value) = rat_at(inner, at) {
        let sign = value.numer().signum() as i32;
        if sign != 0 {
            return Some(sign);
        }
    }
    for step in [1000i128, 100, 10] {
        let delta = Rational::ONE.over(Rational::from_int(step))?;
        let point = if left {
            at.minus(delta)?
        } else {
            at.plus(delta)?
        };
        if let Some(value) = rat_at(inner, point) {
            let sign = value.numer().signum() as i32;
            if sign != 0 {
                return Some(sign);
            }
        }
    }
    None
}

/// Every absolute value rewritten for one side of `at`.
fn rewrite_abs(expr: &Expr, at: Rational, left: bool, depth: usize) -> Option<Expr> {
    if depth > 90 {
        return None;
    }
    let r = |e: &Expr| rewrite_abs(e, at, left, depth + 1);
    match expr {
        Expr::Abs(inner) => {
            let sign = sign_near(inner, at, left)?;
            let inner = r(inner)?;
            Some(if sign > 0 { inner } else { mk_neg(inner) })
        }
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => Some(expr.clone()),
        Expr::Neg(a) => Some(mk_neg(r(a)?)),
        Expr::Add(a, b) => Some(Expr::Add(Box::new(r(a)?), Box::new(r(b)?))),
        Expr::Sub(a, b) => Some(Expr::Sub(Box::new(r(a)?), Box::new(r(b)?))),
        Expr::Mul(a, b) => Some(Expr::Mul(Box::new(r(a)?), Box::new(r(b)?))),
        Expr::Div(a, b) => Some(Expr::Div(Box::new(r(a)?), Box::new(r(b)?))),
        Expr::Pow(a, k) => Some(Expr::Pow(Box::new(r(a)?), *k)),
        Expr::Exp(a, b) => Some(Expr::Exp(Box::new(r(a)?), Box::new(r(b)?))),
        Expr::Sqrt(a) => Some(Expr::Sqrt(Box::new(r(a)?))),
        Expr::Log { base, arg } => Some(Expr::Log {
            base: Box::new(r(base)?),
            arg: Box::new(r(arg)?),
        }),
        Expr::Sin(a) => Some(Expr::Sin(Box::new(r(a)?))),
        Expr::Cos(a) => Some(Expr::Cos(Box::new(r(a)?))),
        Expr::Tan(a) => Some(Expr::Tan(Box::new(r(a)?))),
        Expr::Sec(a) => Some(Expr::Sec(Box::new(r(a)?))),
        Expr::Csc(a) => Some(Expr::Csc(Box::new(r(a)?))),
        Expr::Cot(a) => Some(Expr::Cot(Box::new(r(a)?))),
        Expr::Asin(a) => Some(Expr::Asin(Box::new(r(a)?))),
        Expr::Acos(a) => Some(Expr::Acos(Box::new(r(a)?))),
        Expr::Atan(a) => Some(Expr::Atan(Box::new(r(a)?))),
        Expr::Angle(a, u) => Some(Expr::Angle(Box::new(r(a)?), *u)),
    }
}

fn peel_coeff_div(expr: &Expr) -> Option<(Rational, Expr, Expr)> {
    match expr {
        Expr::Div(n, d) => {
            let (coeff, rest) = coeff_of(n);
            Some((coeff, rest.unwrap_or_else(|| num(Rational::ONE)), (**d).clone()))
        }
        Expr::Neg(inner) => peel_coeff_div(inner).map(|(c, n, d)| {
            (c.negated().unwrap_or(c), n, d)
        }),
        Expr::Mul(..) => {
            let (coeff, rest) = coeff_of(expr);
            let rest = rest?;
            // A product with no number to take out is not a quotient.
            if matches!(rest, Expr::Mul(..)) {
                return None;
            }
            let (inner_coeff, n, d) = peel_coeff_div(&rest)?;
            Some((coeff.times(inner_coeff)?, n, d))
        }
        _ => None,
    }
}

/// One L'Hopital step: differentiate top and bottom, when both go to 0.
/// `(a/b)/(c/d)` flattened to `(a d)/(b c)`, so the next step can
/// read the top and bottom apart.
fn simp_div(e: &Expr) -> Expr {
    fn gather(e: &Expr, top: bool, num: &mut Vec<Expr>, den: &mut Vec<Expr>) {
        match e {
            Expr::Div(a, b) => {
                gather(a, top, num, den);
                gather(b, !top, num, den);
            }
            Expr::Mul(a, b) => {
                gather(a, top, num, den);
                gather(b, top, num, den);
            }
            other => {
                if top {
                    num.push(other.clone());
                } else {
                    den.push(other.clone());
                }
            }
        }
    }
    let mut nums: Vec<Expr> = Vec::new();
    let mut dens: Vec<Expr> = Vec::new();
    gather(e, true, &mut nums, &mut dens);
    let fold = |fs: Vec<Expr>| {
        fs.into_iter()
            .reduce(mk_mul)
            .unwrap_or_else(|| num(Rational::ONE))
    };
    mk_div(fold(nums), fold(dens))
}

/// `1/x - 1/sin(x)` over one denominator: `(sin(x) - x)/(x sin(x))`.
fn common_denominator(e: &Expr) -> Option<Expr> {
    fn as_div(e: &Expr) -> (Expr, Expr) {
        match e {
            Expr::Div(a, b) => ((**a).clone(), (**b).clone()),
            other => (other.clone(), num(Rational::ONE)),
        }
    }
    let Expr::Sub(a, b) = e else { return None };
    let (n1, d1) = as_div(a);
    let (n2, d2) = as_div(b);
    if d1 == d2 {
        return None;
    }
    let top = mk_sub(mk_mul(n1, d2.clone()), mk_mul(n2, d1.clone()));
    Some(simp_div(&mk_div(top, mk_mul(d1, d2))))
}

fn lhopital_next(expr: &Expr, at: Rational) -> Option<Expr> {
    let (coeff, top, bottom) = peel_coeff_div(expr)?;
    if !const_is_zero(&top, at) || !const_is_zero(&bottom, at) {
        return None;
    }
    let top_d = diff_expr(&top, 0)?;
    let bottom_d = diff_expr(&bottom, 0)?;
    if bottom_d == num(Rational::ZERO) {
        return None;
    }
    Some(mk_mul(num(coeff), simp_div(&mk_div(top_d, bottom_d))))
}

/// `x^k ln(x)` at 0 as `ln(x)/(1/x^k)`, with `k`.
fn log_over_power(expr: &Expr, at: Rational) -> Option<(String, i32)> {
    let (coeff, rest) = coeff_of(expr);
    let Expr::Mul(a, b) = rest? else { return None };
    let (power, log) = if matches!(*a, Expr::Log { .. }) { (b, a) } else { (a, b) };
    let k = match *power {
        Expr::X => 1,
        Expr::Pow(base, k) if k > 0 && *base == Expr::X => k,
        _ => return None,
    };
    let natural = matches!(&*log, Expr::Log { base, arg } if **base == Expr::E && **arg == Expr::X);
    if !at.is_zero() || coeff != Rational::ONE || !natural {
        return None;
    }
    let under = render_expr(&mk_div(num(Rational::ONE), mk_pow(Expr::X, k)))?;
    Some((format!("ln(x)/({under})"), k))
}

/// `sqrt(x^2 + 1)/x` at an end of the line, divided through by the power
/// of `x` that the top and the bottom both grow like.
fn divided_root(expr: &Expr, leftward: bool) -> Option<(String, String)> {
    let Expr::Div(top, bottom) = expr else { return None };
    let (root, other, over) = match (&**top, &**bottom) {
        (Expr::Sqrt(root), other) => (root, other, true),
        (other, Expr::Sqrt(root)) => (root, other, false),
        _ => return None,
    };
    let (inside, other) = (poly_of_expr(root)?, poly_of_expr(other)?);
    let n = other.degree()?;
    if n == 0 || inside.degree()? != 2 * n || is_monomial(&inside) {
        return None;
    }
    let root = Expr::Sqrt(Box::new(divided_poly_expr(&inside, 2 * n)));
    // The root is never negative, so x^n changes its sign on the left.
    let root = if leftward && n % 2 == 1 { mk_neg(root) } else { root };
    let other = divided_poly_expr(&other, n);
    let whole = if over { mk_div(root, other) } else { mk_div(other, root) };
    let power = render_expr(&mk_pow(Expr::X, n as i32))?;
    let why = if leftward && n % 2 == 1 {
        format!("Divide top and bottom by {power}. For x < 0, sqrt(x^{}) = -{power}.", 2 * n)
    } else {
        format!("Divide top and bottom by {power}.")
    };
    Some((render_expr(&whole)?, why))
}

/// `x/e^x` for `x e^(-x)`.
fn exponential_under(expr: &Expr) -> Option<(Expr, String)> {
    let (coeff, rest) = coeff_of(expr);
    let Expr::Mul(a, b) = rest? else { return None };
    let falling = |e: &Expr| -> Option<Expr> {
        let Expr::Exp(base, power) = e else { return None };
        let up = below_zero(power)?;
        (**base == Expr::E).then(|| Expr::Exp(base.clone(), Box::new(up)))
    };
    let (other, down, up) = match (falling(&a), falling(&b)) {
        (Some(up), None) => (*b, *a, up),
        (None, Some(up)) => (*a, *b, up),
        _ => return None,
    };
    Some((mk_div(mk_mul(num(coeff), other), up), format!("Write {} underneath.", render_expr(&down)?)))
}

/// The squeeze reason, when a bounded sine or cosine meets a factor
/// going to 0.
fn squeeze_why(expr: &Expr, info: &LimInfo) -> Option<String> {
    let mut factors = Vec::new();
    let over;
    match expr {
        Expr::Div(top, bottom) => {
            crate::math::flatten_mul(top, &mut factors);
            over = Expr::Div(Box::new(num(Rational::ONE)), bottom.clone());
            factors.push(&over);
        }
        _ => crate::math::flatten_mul(expr, &mut factors),
    }
    for (index, factor) in factors.iter().enumerate() {
        let wave = match factor {
            Expr::Pow(base, _) => &**base,
            _ => factor,
        };
        if !matches!(wave, Expr::Sin(_) | Expr::Cos(_)) {
            continue;
        }
        let rest: Vec<Expr> = factors
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != index)
            .map(|(_, f)| (*f).clone())
            .collect();
        if rest.is_empty() {
            continue;
        }
        let rest = render_expr(&crate::math::rebuild_mul(&rest))?;
        if decided_text(info, &rest).is_some_and(|value| value == "0") {
            let rest = retell_body(&rest, info);
            let wave = retell_body(&render_expr(wave)?, info);
            return Some(format!("{wave} stays between -1 and 1, and {rest} goes to 0."));
        }
    }
    None
}

/// The decided value of one limit text, as plain text.
fn decided_text(info: &LimInfo, body: &str) -> Option<String> {
    let claim = format!("{} = 0", lim_text(info, &retell_body(body, info)));
    let decided = limit_claim(&claim).ok()?;
    Some(limit_value_text(&decided.actual))
}

/// The left and right values of a body at a finite point.
fn side_texts(info: &LimInfo, body: &str) -> Option<(String, String)> {
    let mut left = info.clone();
    left.side = LimitSide::Left;
    let mut right = info.clone();
    right.side = LimitSide::Right;
    Some((decided_text(&left, body)?, decided_text(&right, body)?))
}

/// The standard-limit finish for one body, when it matches a form a
/// student is taught to name: an intermediate body (if the form needs
/// rewriting), why for showing it, and why for the last step.
fn standard_finish(
    expr: &Expr,
    at: Rational,
    actual: &LimitValue,
) -> Option<(Option<String>, String, String)> {
    let LimitValue::Finite(value) = actual else {
        return None;
    };
    let (coeff, top, bottom) = peel_coeff_div(expr)?;
    // sin(u) over a multiple of u.
    {
        let (top_coeff, arg) = match &top {
            Expr::Sin(g) => (Rational::ONE, (**g).clone()),
            other => {
                let (c, rest) = coeff_of(other);
                match rest {
                    Some(Expr::Sin(g)) => (c, *g),
                    _ => (Rational::ZERO, Expr::X),
                }
            }
        };
        if top_coeff != Rational::ZERO {
            let arg_poly = poly_of_expr(&arg);
            let den_poly = poly_of_expr(&bottom);
            if let (Some(arg_poly), Some(den_poly)) = (arg_poly, den_poly) {
                let arg_slope = arg_poly.coeff(1);
                let den_slope = den_poly.coeff(1);
                let straight = arg_poly.degree() == Some(1)
                    && den_poly.degree() == Some(1)
                    && arg_poly.evaluate(at) == Some(Rational::ZERO)
                    && den_poly.evaluate(at) == Some(Rational::ZERO)
                    && !arg_slope.is_zero()
                    && !den_slope.is_zero();
                if straight {
                    let factor = coeff
                        .times(top_coeff)?
                        .times(arg_slope)?
                        .over(den_slope)?;
                    if factor == *value {
                        let arg_text = render_expr(&arg)?;
                        let same_form = coeff == Rational::ONE
                            && top_coeff == Rational::ONE
                            && den_poly.coeff(0) == arg_poly.coeff(0)
                            && den_slope == arg_slope;
                        let why_final = "The limit of sin(u)/u is 1.".to_string();
                        if same_form {
                            return Some((None, String::new(), why_final));
                        }
                        let prefix = if factor.denom() == 1 {
                            rat_text(factor)
                        } else {
                            format!("({})", rat_text(factor))
                        };
                        let under = if arg == Expr::X { arg_text.clone() } else { format!("({arg_text})") };
                        let body = format!("{prefix}(sin({arg_text})/{under})");
                        let why_first = if arg == Expr::X {
                            "Pull the constant out.".to_string()
                        } else {
                            format!("Let u = {arg_text}.")
                        };
                        return Some((Some(body), why_first, why_final));
                    }
                }
            }
        }
    }
    if at != Rational::ZERO || coeff != Rational::ONE {
        return None;
    }
    // (e^x - 1)/x.
    let exp_match = matches!(
        &top,
        Expr::Sub(a, b)
            if matches!(&**a, Expr::Exp(base, exp) if matches!(&**base, Expr::E) && matches!(&**exp, Expr::X))
                && **b == num(Rational::ONE)
    ) && matches!(bottom, Expr::X);
    if exp_match && *value == Rational::ONE {
        return Some((
            None,
            String::new(),
            "The limit of (e^x - 1)/x is 1.".to_string(),
        ));
    }
    // ln(1 + x)/x.
    let ln_match = matches!(
        &top,
        Expr::Log { base, arg }
            if matches!(&**base, Expr::E)
                && (matches!(&**arg, Expr::Add(a, b) if **a == num(Rational::ONE) && matches!(&**b, Expr::X))
                    || matches!(&**arg, Expr::Add(a, b) if matches!(&**a, Expr::X) && **b == num(Rational::ONE)))
    ) && matches!(bottom, Expr::X);
    if ln_match && *value == Rational::ONE {
        return Some((
            None,
            String::new(),
            "The limit of ln(1+x)/x is 1.".to_string(),
        ));
    }
    None
}

/// One side's `P + B*sqrt(L)` shape, with its conjugate beside it.
fn sqrt_pattern(side: &Expr) -> Option<(Polynomial, i32, Polynomial, Expr)> {
    let mut terms = Vec::new();
    sum_terms(side, false, &mut terms, 0);
    let mut found: Option<(i32, Expr, Polynomial)> = None;
    let mut rest = num(Rational::ZERO);
    for (negated, term) in terms {
        let (coeff, root) = match term {
            Expr::Sqrt(l) => (Rational::ONE, Some((**l).clone())),
            other => {
                let (c, r) = coeff_of(other);
                match r {
                    Some(Expr::Sqrt(l)) => (c, Some(*l)),
                    _ => (c, None),
                }
            }
        };
        let mut consumed = false;
        if let Some(radicand) = root {
            if coeff == Rational::ONE || coeff == Rational::from_int(-1) {
                if found.is_some() || radicand == num(Rational::ZERO) {
                    return None;
                }
                let l_poly = poly_of_expr(&radicand)?;
                if l_poly.is_zero() {
                    return None;
                }
                let sign = if negated { -1 } else { 1 };
                let coeff_sign = if coeff.numer() < 0 { -1 } else { 1 };
                found = Some((sign * coeff_sign, radicand, l_poly));
                consumed = true;
            }
        }
        if !consumed {
            rest = if negated {
                mk_sub(rest, (*term).clone())
            } else {
                mk_add(rest, (*term).clone())
            };
        }
    }
    let (b_sign, radicand, l_poly) = found?;
    let p_poly = poly_of_expr(&rest)?;
    if p_poly.is_zero() {
        return None;
    }
    let p_expr = poly_to_expr(&p_poly);
    let conj = if b_sign > 0 {
        mk_sub(Expr::Sqrt(Box::new(radicand)), p_expr)
    } else {
        mk_add(p_expr, Expr::Sqrt(Box::new(radicand)))
    };
    Some((p_poly, b_sign, l_poly, conj))
}

/// Multiplying through by the conjugate: the multiplied-out body, the
/// simplified body after cancelling, and why for the simplification.
fn conjugate_transform(expr: &Expr, at: Rational) -> Option<(String, String, String)> {
    let (negated, div) = match expr {
        Expr::Neg(inner) => (true, &**inner),
        other => (false, other),
    };
    let Expr::Div(top, bottom) = div else {
        return None;
    };
    let top_poly = poly_of_expr(top);
    let bottom_poly = poly_of_expr(bottom);
    let build = |rationalize_top: bool,
                 p_poly: Polynomial,
                 b_sign: i32,
                 l_poly: Polynomial,
                 conj: Expr,
                 other_poly: Polynomial|
     -> Option<(String, String, String)> {
        let squared = p_poly.pow(2).ok()?;
        let rational = if b_sign > 0 {
            l_poly.sub(&squared).ok()?
        } else {
            squared.sub(&l_poly).ok()?
        };
        if rational.is_zero() {
            return None;
        }
        let multiplied = Expr::Div(
            Box::new(Expr::Mul(top.clone(), Box::new(conj.clone()))),
            Box::new(Expr::Mul(bottom.clone(), Box::new(conj.clone()))),
        );
        let (mult_r, _) = strip_factor(&rational, at);
        let (mult_o, _) = strip_factor(&other_poly, at);
        let common = mult_r.min(mult_o);
        let r_red = divide_out(&rational, at, common)?;
        let o_red = divide_out(&other_poly, at, common)?;
        let simplified = if rationalize_top {
            Expr::Div(
                Box::new(poly_to_expr(&r_red)),
                Box::new(Expr::Mul(
                    Box::new(poly_to_expr(&o_red)),
                    Box::new(conj),
                )),
            )
        } else {
            Expr::Div(
                Box::new(Expr::Mul(
                    Box::new(poly_to_expr(&o_red)),
                    Box::new(conj),
                )),
                Box::new(poly_to_expr(&r_red)),
            )
        };
        let wrap = |e: Expr| if negated { mk_neg(e) } else { e };
        let why2 = if common > 0 {
            cancel_why(at, common)
        } else {
            "Simplify.".to_string()
        };
        Some((
            render_expr(&wrap(multiplied))?,
            render_expr(&wrap(simplified))?,
            why2,
        ))
    };
    if let Some(other) = &bottom_poly {
        if let Some((p, b, l, conj)) = sqrt_pattern(top) {
            return build(true, p, b, l, conj, other.clone());
        }
    }
    if let Some(other) = &top_poly {
        if let Some((p, b, l, conj)) = sqrt_pattern(bottom) {
            return build(false, p, b, l, conj, other.clone());
        }
    }
    None
}

/// Why for cancelling a shared factor.
fn cancel_why(at: Rational, count: usize) -> String {
    let factor = render_poly_of(&linear_poly(at));
    if count == 1 {
        format!("Cancel {factor}.")
    } else {
        format!("Cancel ({factor})^{count}.")
    }
}

/// One polynomial divided through by `x^k`, as an expression.
fn divided_poly_expr(poly: &Polynomial, k: usize) -> Expr {
    let mut out = num(Rational::ZERO);
    for power in (0..=poly.degree().unwrap_or(0)).rev() {
        let coeff = poly.coeff(power);
        if coeff.is_zero() {
            continue;
        }
        let shift = power as i32 - k as i32;
        let term = if shift == 0 {
            num(coeff)
        } else if power > k {
            mk_mul(num(coeff), mk_pow(Expr::X, shift))
        } else {
            mk_div(num(coeff), mk_pow(Expr::X, -shift))
        };
        out = mk_add(out, term);
    }
    out
}

/// Whether a polynomial has exactly one nonzero term.
fn is_monomial(poly: &Polynomial) -> bool {
    (0..=poly.degree().unwrap_or(0))
        .filter(|p| !poly.coeff(*p).is_zero())
        .count()
        == 1
}

/// Whether putting the point in already gives the decided value.
fn eval_matches(expr: &Expr, at: Rational, actual: &LimitValue) -> bool {
    let sub = subst_x(expr, &num(at));
    match actual {
        LimitValue::Finite(r) => {
            sub.constant().as_ref() == Some(r)
                || const_value(&sub).is_some_and(|c| c.text() == rat_text(*r))
        }
        LimitValue::Constant(c) => const_value(&sub).is_some_and(|v| v.text() == c.text()),
        _ => false,
    }
}

fn put_in_why(at: Rational, var: char) -> String {
    format!("Put in {} = {}.", var, rat_text(at))
}

/// A body worked in `x`, written back in the writer's letter.
fn retell_body(text: &str, info: &LimInfo) -> String {
    if info.var == 'x' {
        text.to_string()
    } else {
        substitute_var(text, 'x', &info.var.to_string())
    }
}

/// The lone `x` in a step's words takes the writer's letter,
/// including the `x` of `du/dx`.
fn retell_words(text: &str, var: char) -> String {
    if var == 'x' {
        return text.to_string();
    }
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    for (i, &c) in chars.iter().enumerate() {
        let after_dx = i > 1 && chars[i - 1] == 'd' && chars[i - 2] == '/';
        let lone = c == 'x'
            && !chars.get(i + 1).is_some_and(|n| n.is_alphabetic())
            && (!(i > 0 && chars[i - 1].is_alphabetic()) || after_dx);
        out.push(if lone { var } else { c });
    }
    out
}

fn cont_step(body: &str, why: &str) -> Step {
    Step {
        line: format!("= {body}"),
        why: why.to_string(),
    }
}

/// Whether text is a sum on the outside: `x + 2`, not `(x + 2)/x`.
pub(super) fn bare_sum(text: &str) -> bool {
    let mut depth = 0i32;
    text.char_indices().any(|(i, c)| {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            _ => {}
        }
        depth == 0 && i > 0 && (text[i..].starts_with(" + ") || text[i..].starts_with(" - "))
    })
}

/// A sum in brackets, so a limit in front is of all of it.
fn bracketed(body: &str) -> String {
    if bare_sum(body) { format!("({body})") } else { body.to_string() }
}

fn cont_lim_step(info: &LimInfo, body: &str, why: &str) -> Step {
    let body = bracketed(&retell_body(body, info));
    Step {
        line: format!("= {}", lim_text(info, &body)),
        why: retell_words(why, info.var),
    }
}

fn full_final_step(first: &LimInfo, answer: &str, why: &str) -> Step {
    Step {
        line: format!("{} = {}", lim_text(first, &first.body), answer),
        why: why.to_string(),
    }
}

/// The finishing step for a pole: the sides decide it.
fn pole_step(first: &LimInfo, info: &LimInfo, body: &str, actual: &LimitValue) -> Step {
    let answer = limit_value_text(actual);
    let why = match info.side {
        LimitSide::Both => match side_texts(info, body) {
            Some((left, right)) if left != right => {
                format!("Left side is {left} and right side is {right}.")
            }
            _ if answer.starts_with('-') => "It goes to -inf on both sides.".to_string(),
            _ => "It grows without bound on both sides.".to_string(),
        },
        LimitSide::Right => {
            if answer.starts_with('-') {
                "It goes to -inf from the right.".to_string()
            } else {
                "It grows without bound from the right.".to_string()
            }
        }
        LimitSide::Left => {
            if answer.starts_with('-') {
                "It goes to -inf from the left.".to_string()
            } else {
                "It grows without bound from the left.".to_string()
            }
        }
    };
    full_final_step(first, &answer, &why)
}

/// The finishing step for a logarithm blowing up at a point, when the
/// body is one (times a constant).
fn log_pole_step(first: &LimInfo, info: &LimInfo, expr: &Expr, at: Rational, actual: &LimitValue) -> Option<Step> {
    if !matches!(actual, LimitValue::NegativeInfinity) {
        return None;
    }
    let (_, rest) = coeff_of(expr);
    let Expr::Log { base, arg } = rest? else {
        return None;
    };
    if !matches!(&*base, Expr::E) || !const_is_zero(&arg, at) {
        return None;
    }
    let ok = match info.side {
        LimitSide::Both => {
            sign_near(&arg, at, false) == Some(1) && sign_near(&arg, at, true) == Some(1)
        }
        LimitSide::Right => sign_near(&arg, at, false) == Some(1),
        LimitSide::Left => sign_near(&arg, at, true) == Some(1),
    };
    if !ok {
        return None;
    }
    let arg_text = retell_body(&render_expr(&arg)?, info);
    let why = match info.side {
        LimitSide::Both => format!("ln({arg_text}) goes to -inf on both sides."),
        LimitSide::Right => format!("ln({arg_text}) goes to -inf from the right."),
        LimitSide::Left => format!("ln({arg_text}) goes to -inf from the left."),
    };
    Some(full_final_step(first, "-inf", &why))
}

/// The `(1 + c/x)^x` standard limit, when the body is that form.
fn euler_pow_why(expr: &Expr, actual: &LimitValue) -> Option<String> {
    let Expr::Exp(base, exp) = expr else {
        return None;
    };
    if !matches!(&**exp, Expr::X) {
        return None;
    }
    let mut terms = Vec::new();
    sum_terms(base, false, &mut terms, 0);
    let mut has_one = false;
    let mut found = false;
    for (negated, term) in terms {
        if !negated && *term == num(Rational::ONE) {
            has_one = true;
            continue;
        }
        let is_c_over_x = match term {
            Expr::Div(n, d) => matches!(&**n, Expr::Number(_)) && matches!(&**d, Expr::X),
            other => {
                let (_, rest) = coeff_of(other);
                matches!(&rest, Some(Expr::Pow(b, -1)) if matches!(&**b, Expr::X))
            }
        };
        if is_c_over_x && !negated {
            found = true;
        }
    }
    if !has_one || !found {
        return None;
    }
    match actual {
        LimitValue::Constant(c) => Some(format!("The limit that defines {}.", c.text())),
        _ => None,
    }
}

/// The governing limit of a page: the first limit written, the current
/// one the working has reached, and whether the question ends in `=`.
fn reconstruct(page: &[&str]) -> Option<(LimInfo, LimInfo, bool)> {
    let index = page.len() - 1;
    let line = page.get(index)?.trim();
    if let Some(content) = line.strip_prefix('=') {
        let content = content.trim();
        if content.is_empty() {
            return None;
        }
        let segs = split_top_eq(content);
        let last = segs[segs.len() - 1];
        if !is_lim_start(last) {
            return None;
        }
        let cur = parse_lim(last)?;
        let mut first = cur.clone();
        let mut trailing = false;
        let mut j = index;
        while j > 0 {
            j -= 1;
            let above = page[j].trim();
            if above.starts_with('=') {
                continue;
            }
            if is_lim_start(above) {
                let asegs = split_top_eq(above);
                if let Some(info) = parse_lim(asegs[0]) {
                    first = info;
                    trailing = asegs.len() > 1 && asegs[asegs.len() - 1].is_empty();
                }
            }
            break;
        }
        return Some((first, cur, trailing));
    }
    if !is_lim_start(line) {
        return None;
    }
    let segs = split_top_eq(line);
    let first = parse_lim(segs[0])?;
    if segs.len() == 1 {
        return Some((first.clone(), first, false));
    }
    let last = segs[segs.len() - 1];
    if last.is_empty() {
        return Some((first.clone(), first, true));
    }
    if is_lim_start(last) {
        let cur = parse_lim(last)?;
        return Some((first, cur, false));
    }
    None
}

/// A limit at a point like `pi/2`, kept as written: put the point
/// in, or take a L'Hôpital step, as the body needs.
fn irrational_steps(page: &[&str], first: &LimInfo, cur: &LimInfo) -> Option<Vec<Step>> {
    if cur.var != 'x' && names_var(&cur.body, 'x') {
        return None;
    }
    let body_x = if cur.var == 'x' {
        cur.body.clone()
    } else {
        substitute_var(&cur.body, cur.var, "x")
    };
    let mut expr = parse_var(&body_x, 'x').ok()?;
    let point = cur.point_expr.clone()?;
    let mut steps: Vec<Step> = Vec::new();
    let mut finished = false;
    for _ in 0..4 {
        if let Some(value) = const_value(&subst_x(&expr, &point)) {
            let why = format!("Put in {} = {}.", cur.var, cur.point_written);
            steps.push(cont_step(&value.text(), &why));
            finished = true;
            break;
        }
        let Expr::Div(top, bottom) = &expr else { return None };
        let top = (**top).clone();
        let bottom = (**bottom).clone();
        if const_value(&subst_x(&top, &point))?.text() != "0"
            || const_value(&subst_x(&bottom, &point))?.text() != "0"
        {
            return None;
        }
        let next = simp_div(&mk_div(diff_expr(&top, 0)?, diff_expr(&bottom, 0)?));
        let next_text = render_expr(&next)?;
        steps.push(cont_lim_step(cur, &next_text, "L'Hôpital's rule."));
        expr = next;
    }
    if !finished || steps.is_empty() {
        return None;
    }
    if page.len() > 1 {
        if let Some(first_step) = steps.first_mut() {
            if let Some(rest) = first_step.line.strip_prefix("= ") {
                first_step.line = format!("{} = {}", lim_text(first, &first.body), rest);
            }
        }
    }
    Some(steps)
}

/// The inside of a text wrapped in one pair of brackets, or the
/// text itself when it is not.
fn strip_outer_parens(text: &str) -> &str {
    let inner = match text.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
        Some(inner) => inner,
        None => return text,
    };
    let mut depth = 0i32;
    for (i, c) in inner.char_indices() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => {
                depth -= 1;
                if depth < 0 {
                    let _ = i;
                    return text;
                }
            }
            _ => {}
        }
    }
    if depth == 0 { inner } else { text }
}

/// `(f(step) - f0)/step` split at its top-level minus.
fn split_top_minus(text: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    for (i, c) in text.char_indices() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            '-' if depth == 0 && i > 0 => return Some((&text[..i], &text[i + 1..])),
            _ => {}
        }
    }
    None
}

/// A difference quotient worked out loud: expand the top, cancel
/// the step, then put the step to zero. The expanded lines stand
/// only when the checker proves each one; the one-line answer
/// stands behind them either way.
fn difference_quotient_steps(
    page: &[&str],
    first: &LimInfo,
    cur: &LimInfo,
    actual: &LimitValue,
) -> Option<Vec<Step>> {
    if cur.var == 'x' {
        return None;
    }
    if !matches!(cur.point, LimitPoint::Finite(at) if at.is_zero()) {
        return None;
    }
    let step = cur.var;
    let compact: String = cur.body.chars().filter(|c| !c.is_whitespace()).collect();
    let inner = compact.strip_suffix(&format!("/{step}"))?;
    let inner = strip_outer_parens(inner);
    let (f_step, f0) = split_top_minus(inner)?;
    let single = match actual {
        LimitValue::Constant(_) => None,
        _ => Some(full_final_step(
            first,
            &limit_value_text(actual),
            &difference_quotient_why(cur),
        )),
    };
    let multi = polynomial_dq_steps(cur, f_step, f0, step)
        .or_else(|| conjugate_dq_steps(cur, step));
    if let Some(multi) = &multi {
        if super::holds(page, multi) {
            return Some(multi.clone());
        }
    }
    match single {
        Some(single) => Some(vec![single]),
        None => multi,
    }
}

/// The expanded, cancelled and put-in lines for a polynomial
/// difference quotient, over a number or over `x`.
fn polynomial_dq_steps(cur: &LimInfo, f_step: &str, f0: &str, step: char) -> Option<Vec<Step>> {
    let dq_lim = |body: &str, why: &str| Step {
        line: format!("= {}", lim_text(cur, &bracketed(body))),
        why: retell_words(why, step),
    };
    let dq_end = |body: &str, why: &str| Step {
        line: format!("= {body}"),
        why: retell_words(why, step),
    };
    // Over a number: `((2+h)^2 - 4)/h`.
    if let Some(c) = parse_var(f0, 'x').ok().and_then(|e| e.constant()) {
        if !(step != 'x' && names_var(f_step, 'x')) {
            let f_step_x = substitute_var(f_step, step, "x");
            let poly_step = parse_var(&f_step_x, 'x').ok().and_then(|e| Polynomial::from_expr(&e).ok());
            if let Some(poly_step) = poly_step {
                if poly_step.evaluate(Rational::ZERO) == Some(c) {
                    let expanded = poly_step.sub(&Polynomial::constant(c)).ok()?;
                    if !expanded.is_zero() {
                        let linear =
                            Polynomial::trimmed(vec![Rational::ZERO, Rational::ONE]);
                        let (quotient, rem) = expanded.div_rem(&linear).ok()?;
                        if rem.is_zero() {
                            let back = |text: String| substitute_var(&text, 'x', &step.to_string());
                            let expanded_text = back(render_poly_of(&expanded));
                            let cancelled_text = back(render_poly_of(&quotient));
                            let value = quotient.coeff(0);
                            return Some(vec![
                                dq_lim(
                                    &format!("({expanded_text})/{step}"),
                                    "Expand.",
                                ),
                                dq_lim(&cancelled_text, &cancel_why(Rational::ZERO, 1)),
                                dq_end(&rat_text(value), &put_in_why(Rational::ZERO, step)),
                            ]);
                        }
                    }
                }
            }
        }
    }
    // Over `x`: `(f(x+h) - f(x))/h`, expanded by the binomial sums.
    let f0_poly = Polynomial::from_expr(&parse_var(f0, 'x').ok()?).ok()?;
    let expected = substitute_var(f0, 'x', &format!("(x+{step})"));
    let squash = |s: &str| s.chars().filter(|c| !c.is_whitespace()).collect::<String>();
    if squash(&expected) != squash(f_step) {
        return None;
    }
    let degree = f0_poly.degree()?;
    if degree == 0 || degree > 8 {
        return None;
    }
    let x_poly = Polynomial::trimmed(vec![Rational::ZERO, Rational::ONE]);
    let mut coeffs: Vec<Polynomial> = Vec::new();
    for i in 1..=degree {
        let mut sum = Polynomial::constant(Rational::ZERO);
        for k in i..=degree {
            let fk = f0_poly.coeff(k);
            if fk.is_zero() {
                continue;
            }
            let binom = Rational::from_int(binomial(k, i));
            let scaled = fk.times(binom).unwrap_or(Rational::ZERO);
            let term = x_poly
                .pow((k - i) as u32)
                .ok()?
                .mul(&Polynomial::constant(scaled))
                .ok()?;
            sum = sum.add(&term).ok()?;
        }
        coeffs.push(sum);
    }
    fn dq_terms(coeffs: &[Polynomial], step: char, cancelled: bool) -> String {
        let mut out = String::new();
        for (idx, coeff) in coeffs.iter().enumerate() {
            let power = idx + 1 - usize::from(cancelled);
            let base = render_poly_of(coeff);
            let part = if power == 0 {
                base
            } else if base == "1" {
                if power == 1 {
                    step.to_string()
                } else {
                    format!("{step}^{power}")
                }
            } else if power == 1 {
                format!("{base} {step}")
            } else {
                format!("{base} {step}^{power}")
            };
            if out.is_empty() {
                out = part;
            } else if let Some(rest) = part.strip_prefix('-') {
                out = format!("{out} - {rest}");
            } else {
                out = format!("{out} + {part}");
            }
        }
        out
    }
    let value_text = render_poly_of(&coeffs[0]);
    Some(vec![
        dq_lim(
            &format!("({})/{step}", dq_terms(&coeffs, step, false)),
            "Expand.",
        ),
        dq_lim(&dq_terms(&coeffs, step, true), &cancel_why(Rational::ZERO, 1)),
        dq_end(&value_text, &put_in_why(Rational::ZERO, step)),
    ])
}

/// A numeric root difference quotient through its conjugate line.
fn conjugate_dq_steps(cur: &LimInfo, step: char) -> Option<Vec<Step>> {
    if names_var(&cur.body, 'x') || !cur.body.contains("sqrt") {
        return None;
    }
    let body_x = substitute_var(&cur.body, step, "x");
    let expr = parse_var(&body_x, 'x').ok()?;
    let (multiplied, simplified, why2) = conjugate_transform(&expr, Rational::ZERO)?;
    let back = |text: &str| substitute_var(text, 'x', &step.to_string());
    let text = back(&simplified);
    let simplified_expr = parse_var(&simplified, 'x').ok()?;
    let value = rat_at(&simplified_expr, Rational::ZERO)?;
    let mut steps = vec![Step {
        line: format!("= {}", lim_text(cur, &back(&multiplied))),
        why: "Multiply top and bottom by the conjugate.".to_string(),
    }];
    if text != back(&multiplied) {
        steps.push(Step {
            line: format!("= {}", lim_text(cur, &text)),
            why: retell_words(&why2, step),
        });
    }
    steps.push(Step {
        line: format!("= {}", rat_text(value)),
        why: put_in_why(Rational::ZERO, step),
    });
    Some(steps)
}

fn binomial(n: usize, k: usize) -> i128 {
    let mut out: i128 = 1;
    for i in 0..k {
        out = out * (n - i) as i128 / (i as i128 + 1);
    }
    out
}

/// The true move for a difference quotient `(f(x+h) - f(x))/h`, named
/// for the function in it. Expanding a power is honest; multiplying
/// out says nothing for sine.
fn difference_quotient_why(info: &LimInfo) -> String {
    let compact: String = info.body.chars().filter(|c| !c.is_whitespace()).collect();
    let v = info.var;
    let has = |needle: &str| compact.contains(needle);
    if has(&format!("sin(x+{v})-sin(x)")) {
        format!("Use sin(x+{v}) = sin(x)cos({v}) + cos(x)sin({v}).")
    } else if has(&format!("cos(x+{v})-cos(x)")) {
        format!("Use cos(x+{v}) = cos(x)cos({v}) - sin(x)sin({v}).")
    } else if has(&format!("sqrt(x+{v})-sqrt(x)")) {
        format!("Multiply by the conjugate, cancel {v}, then put {v} = 0.")
    } else if has(&format!("1/(x+{v})-1/x")) {
        format!("Put over a common denominator, cancel {v}, then put {v} = 0.")
    } else if has(&format!("e^(x+{v})-e^x")) {
        format!("Use e^(x+{v}) = e^x e^{v}.")
    } else if has(&format!("ln(x+{v})-ln(x)")) {
        format!("Use ln(x+{v}) - ln(x) = ln((x+{v})/x).")
    } else if has(&format!("(x+{v})^")) {
        format!("Expand, cancel {v}, then put {v} = 0.")
    } else if info.body.contains("sqrt") {
        format!("Multiply by the conjugate, cancel {v}, then put {v} = 0.")
    } else {
        format!("Expand, cancel {v}, then put {v} = 0.")
    }
}

/// The derivative answer for a quotient `(f(x+h) - f(x))/h`, worked
/// out from the `f(x)` half of the body as written.
fn difference_quotient_answer(info: &LimInfo) -> Option<String> {
    let compact: String = info.body.chars().filter(|c| !c.is_whitespace()).collect();
    let mut body = compact.strip_suffix(&format!("/{}", info.var)).unwrap_or(&compact).to_string();
    if body.starts_with('(') && body.ends_with(')') {
        body = body[1..body.len() - 1].to_string();
    }
    let mut depth = 0i32;
    let mut split_at = None;
    for (index, c) in body.char_indices() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            '-' if depth == 0 && index > 0 => {
                split_at = Some(index);
                break;
            }
            _ => {}
        }
    }
    let f_text = &body[split_at? + 1..];
    let f_expr = parse_var(f_text, 'x').ok()?;
    let derived = diff_expr(&f_expr, 0)?;
    render_expr(&derived)
}

/// Whether `expr` is `(1 + x)^(1/x)` at 0, the limit that defines e.
fn is_defining_e(expr: &Expr, at: &Rational) -> bool {
    if !at.is_zero() {
        return false;
    }
    let Expr::Exp(base, exp) = expr else {
        return false;
    };
    let one = num(Rational::ONE);
    let base_ok = matches!(&**base, Expr::Add(a, b) if (**a == one && **b == Expr::X) || (**b == one && **a == Expr::X));
    let exp_ok = matches!(&**exp, Expr::Div(a, b) if **a == one && **b == Expr::X)
        || matches!(&**exp, Expr::Pow(b, -1) if **b == Expr::X);
    base_ok && exp_ok
}

/// The steps from the last line of `page` to the answer.
pub(super) fn plan(page: &[&str], _wrong: Option<&str>) -> Option<Vec<Step>> {
    if page.is_empty() {
        return None;
    }
    let (first, cur, trailing) = reconstruct(page)?;
    if cur.body.len() > 160 || first.body.len() > 160 {
        return None;
    }
    if cur.point_expr.is_some() {
        return irrational_steps(page, &first, &cur);
    }
    let claim = format!("{} = 0", lim_text(&cur, &cur.body));
    // Reading the decided value through a `= 0` claim fails for some
    // difference quotients (cosine among them) even though the checker
    // decides the true claim. For those, work out the derivative
    // ourselves and let the checker confirm that claim instead; the
    // finished line is still proved as a whole below.
    let actual = match limit_claim(&claim) {
        Ok(decided) => decided.actual,
        Err(_) => {
            let answer = difference_quotient_answer(&cur)?;
            let retry = format!("{} = {answer}", lim_text(&cur, &cur.body));
            limit_claim(&retry).ok()?.actual
        }
    };
    // A difference quotient that can be worked out loud, line by
    // line, when the checker proves each line; otherwise the
    // one-line answer below stands.
    if let Some(steps) = difference_quotient_steps(page, &first, &cur, &actual) {
        return Some(steps);
    }
    // A difference quotient: the checker decides it only as a whole
    // claim, so the finished line is the one step. The words say the
    // move that is actually true for this body: no intermediate line
    // of these is one the checker proves.
    if let LimitValue::Symbolic(symbolic) = &actual {
        let tidy = tidy_symbolic(symbolic.as_str());
        let answer = parse_var(&tidy, 'x').ok().and_then(|read| render_expr(&read)).unwrap_or(tidy);
        let why = difference_quotient_why(&cur);
        let line = format!("{} = {}", lim_text(&first, &first.body), answer);
        return Some(vec![Step { line, why }]);
    }
    if cur.var != 'x' && names_var(&cur.body, 'x') {
        // Two letters move at once here, and renaming the limit
        // letter to `x` would fold them into one.
        return None;
    }
    let body_x = crate::math::substitute_var(&cur.body, cur.var, "x");
    let mut expr = parse_var(&body_x, 'x').ok()?;
    if node_count(&expr, 260) > 260 {
        return None;
    }
    let final_text = limit_value_text(&actual);
    let mut steps: Vec<Step> = Vec::new();
    let mut body_text = body_x;
    let mut finished = false;
    for _ in 0..8 {
        if finished {
            break;
        }
        match cur.point {
            LimitPoint::Finite(at) => {
                if eval_matches(&expr, at, &actual) {
                    steps.push(cont_step(&final_text, &put_in_why(at, cur.var)));
                    finished = true;
                    break;
                }
                if let Some(why) = squeeze_why(&expr, &cur) {
                    steps.push(cont_step(&final_text, &why));
                    finished = true;
                    break;
                }
                // `(1 + x)^(1/x)` at 0: the limit that defines e. No
                // algebra step proves it; the words name it.
                if is_defining_e(&expr, &at) && matches!(actual, LimitValue::Constant(_)) {
                    steps.push(cont_step(&final_text, "The limit that defines e."));
                    finished = true;
                    break;
                }
                // `x^x` from the right: take logs, and `x ln(x)` goes
                // to 0. The logged line itself is not one the checker
                // proves, so it stays in the words.
                if at.is_zero()
                    && cur.side == LimitSide::Right
                    && matches!(&expr, Expr::Exp(a, b) if **a == Expr::X && **b == Expr::X)
                    && matches!(actual, LimitValue::Finite(_))
                {
                    steps.push(cont_step(
                        &final_text,
                        &retell_words("Take logs: x ln(x) goes to 0.", cur.var),
                    ));
                    finished = true;
                    break;
                }
                if let Some((middle, why_first, why_final)) =
                    standard_finish(&expr, at, &actual)
                {
                    if let Some(body) = middle {
                        steps.push(cont_lim_step(&cur, &body, &why_first));
                    }
                    steps.push(cont_step(&final_text, &retell_words(&why_final, cur.var)));
                    finished = true;
                    break;
                }
                if contains_abs(&expr, 0) {
                    match cur.side {
                        LimitSide::Both => {
                            let left = rewrite_abs(&expr, at, true, 0);
                            let right = rewrite_abs(&expr, at, false, 0);
                            if let (Some(left_expr), Some(right_expr)) = (&left, &right) {
                                let left_text = render_expr(left_expr)?;
                                let right_text = render_expr(right_expr)?;
                                let sides = side_texts(&cur, &body_text);
                                let _ = (&left_text, &right_text);
                                if let Some((lt, rt)) = sides {
                                    if lt != rt {
                                        let why = format!(
                                            "Left side is {lt} and right side is {rt}."
                                        );
                                        steps.push(full_final_step(&first, "DNE", &why));
                                        finished = true;
                                        break;
                                    }
                                }
                                expr = right_expr.clone();
                                body_text = render_expr(&expr)?;
                                continue;
                            }
                        }
                        LimitSide::Right | LimitSide::Left => {
                            let left = cur.side == LimitSide::Left;
                            if let Some(rewritten) = rewrite_abs(&expr, at, left, 0) {
                                let new_text = render_expr(&rewritten)?;
                                if new_text != body_text {
                                    let why = abs_why(&expr, at, left);
                                    steps.push(cont_lim_step(&cur, &new_text, &why));
                                    expr = rewritten;
                                    body_text = new_text;
                                    continue;
                                }
                            }
                        }
                    }
                }
                if let Some((multiplied, simplified, why2)) = conjugate_transform(&expr, at) {
                    steps.push(cont_lim_step(
                        &cur,
                        &multiplied,
                        "Multiply top and bottom by the conjugate.",
                    ));
                    if simplified != multiplied {
                        steps.push(cont_lim_step(&cur, &simplified, &why2));
                    }
                    expr = parse_var(&simplified, 'x').ok()?;
                    body_text = simplified;
                    continue;
                }
                if let Ok(function) = RationalFunction::from_expr(&expr) {
                    let top = function.numerator.clone();
                    let bottom = function.denominator.clone();
                    if bottom.evaluate(at) != Some(Rational::ZERO) {
                        return None;
                    }
                    let (mult_top, _) = strip_factor(&top, at);
                    let (mult_bottom, _) = strip_factor(&bottom, at);
                    let common = mult_top.min(mult_bottom);
                    if common > 0 {
                        let (_, quot_top) = strip_factor(&top, at);
                        let (_, quot_bottom) = strip_factor(&bottom, at);
                        let worth_factoring =
                            !quot_top.is_constant() || !quot_bottom.is_constant();
                        if worth_factoring {
                            let factored = frac_text(
                                &factored_text(&top, at),
                                &factored_text(&bottom, at),
                            );
                            if factored != body_text {
                                // A fraction inside the top or bottom went when it was
                                // read as one fraction.
                                let nested = body_text.matches('/').count() > 1;
                                steps.push(cont_lim_step(&cur, &factored, if nested { "Put over a common denominator." } else { "Factor." }));
                                body_text = factored;
                            }
                        }
                        let top_red = divide_out(&top, at, common)?;
                        let bottom_red = divide_out(&bottom, at, common)?;
                        let reduced = mk_div(poly_to_expr(&top_red), poly_to_expr(&bottom_red));
                        let reduced_text = render_expr(&reduced)?;
                        if reduced_text != body_text {
                            steps.push(cont_lim_step(&cur, &reduced_text, &cancel_why(at, common)));
                            body_text = reduced_text;
                        }
                        expr = reduced;
                        continue;
                    }
                    steps.push(pole_step(&first, &cur, &body_text, &actual));
                    finished = true;
                    break;
                }
                if let Some(step) = log_pole_step(&first, &cur, &expr, at, &actual) {
                    steps.push(step);
                    finished = true;
                    break;
                }
                // 0 times -inf: the power goes underneath, and then the
                // rule for quotients reaches it.
                if let Some((quotient, k)) = log_over_power(&expr, at) {
                    let after = mk_div(mk_pow(Expr::X, k), num(Rational::from_int(i128::from(-k))));
                    let after_text = render_expr(&after)?;
                    steps.push(cont_lim_step(&cur, &quotient, &format!("Put {} underneath.", render_expr(&mk_pow(Expr::X, k))?)));
                    steps.push(cont_lim_step(&cur, &after_text, "L'Hôpital's rule, then simplify."));
                    expr = after;
                    body_text = after_text;
                    continue;
                }
                if let (Expr::Sin(_) | Expr::Cos(_), LimitValue::DoesNotExist) = (&expr, &actual) {
                    let why = format!("{} keeps swinging between -1 and 1.", render_expr(&expr)?);
                    steps.push(full_final_step(&first, "DNE", &why));
                    finished = true;
                    break;
                }
                if let Some(combined) = common_denominator(&expr) {
                    let combined_text = render_expr(&combined)?;
                    steps.push(cont_lim_step(
                        &cur,
                        &combined_text,
                        "Put over a common denominator.",
                    ));
                    expr = combined;
                    body_text = combined_text;
                    continue;
                }
                if let Some(next) = lhopital_next(&expr, at) {
                    let next_text = render_expr(&next)?;
                    steps.push(cont_lim_step(&cur, &next_text, "L'Hôpital's rule."));
                    expr = next;
                    body_text = next_text;
                    continue;
                }
                if cur.side == LimitSide::Both {
                    if let Some((lt, rt)) = side_texts(&cur, &body_text) {
                        if lt != rt {
                            let why = format!("Left side is {lt} and right side is {rt}.");
                            steps.push(full_final_step(&first, "DNE", &why));
                            finished = true;
                            break;
                        }
                    }
                    if matches!(actual, LimitValue::Finite(_) | LimitValue::Constant(_)) {
                        let why = format!("Both sides give {final_text}.");
                        steps.push(cont_step(&final_text, &why));
                        finished = true;
                        break;
                    }
                }
                return None;
            }
            LimitPoint::PositiveInfinity | LimitPoint::NegativeInfinity => {
                if let Ok(function) = RationalFunction::from_expr(&expr) {
                    let top = function.numerator.clone();
                    let bottom = function.denominator.clone();
                    if top.is_zero() {
                        steps.push(cont_step("0", "The top is 0."));
                        finished = true;
                        break;
                    }
                    let deg_top = top.degree().unwrap_or(0);
                    let deg_bottom = bottom.degree().unwrap_or(0);
                    let highest = deg_bottom;
                    let mut divided = false;
                    if highest >= 1 && !(is_monomial(&top) && is_monomial(&bottom)) {
                        let divided_expr = mk_div(
                            divided_poly_expr(&top, highest),
                            divided_poly_expr(&bottom, highest),
                        );
                        let divided_text = render_expr(&divided_expr)?;
                        if divided_text != body_text {
                            let why = if highest == 1 {
                                "Divide top and bottom by x.".to_string()
                            } else {
                                format!("Divide top and bottom by x^{highest}.")
                            };
                            steps.push(cont_lim_step(&cur, &divided_text, &why));
                            let _ = &divided_expr;
                            body_text = divided_text;
                            divided = true;
                        }
                    }
                    match &actual {
                        LimitValue::Finite(_) | LimitValue::Constant(_) => {
                            let why = if divided {
                                "The fraction terms go to 0."
                            } else if deg_top < deg_bottom {
                                "The bottom grows faster."
                            } else {
                                "Only the leading terms matter."
                            };
                            steps.push(cont_step(&final_text, why));
                        }
                        LimitValue::PositiveInfinity | LimitValue::NegativeInfinity => {
                            let why = if matches!(actual, LimitValue::PositiveInfinity) {
                                "It grows without bound."
                            } else {
                                "It goes to -inf."
                            };
                            steps.push(Step {
                                line: format!("{} = {}", lim_text(&cur, &body_text), final_text),
                                why: why.to_string(),
                            });
                        }
                        _ => return None,
                    }
                    finished = true;
                    break;
                }
                if let Some(why) = squeeze_why(&expr, &cur) {
                    steps.push(cont_step(&final_text, &why));
                    finished = true;
                    break;
                }
                if let Some(why) = euler_pow_why(&expr, &actual) {
                    steps.push(cont_step(&final_text, &why));
                    finished = true;
                    break;
                }
                if let Some(step) = infinity_pattern_step(&first, &cur, &expr, &actual) {
                    steps.push(step);
                    finished = true;
                    break;
                }
                // A root minus a polynomial at an end, like
                // `sqrt(x^2+x) - x`: the conjugate line is not one the
                // checker proves, so the words carry it and the one
                // finished step is shown.
                if let Expr::Sub(top, _) = &expr {
                    if let Expr::Sqrt(radicand) = &**top {
                        if let Some(poly) = poly_of_expr(radicand) {
                            if let Some(degree) = poly.degree().filter(|d| *d >= 2 && *d % 2 == 0) {
                                if matches!(actual, LimitValue::Finite(_)) {
                                    let power = render_expr(&mk_pow(Expr::X, (degree / 2) as i32))
                                        .unwrap_or_else(|| "x".to_string());
                                    let why = format!("Multiply by the conjugate, then divide by {power}.");
                                    steps.push(cont_step(&final_text, &retell_words(&why, cur.var)));
                                    finished = true;
                                    break;
                                }
                            }
                        }
                    }
                }
                if let Some((body, why)) = divided_root(&expr, matches!(cur.point, LimitPoint::NegativeInfinity)) {
                    steps.push(cont_lim_step(&cur, &body, &why));
                    steps.push(cont_step(&final_text, "The fraction terms go to 0."));
                    finished = true;
                    break;
                }
                // `x e^(-x)`: the exponential goes underneath, where the
                // rule for quotients reaches it.
                if let Some((quotient, why)) = exponential_under(&expr) {
                    let quotient_text = render_expr(&quotient)?;
                    steps.push(cont_lim_step(&cur, &quotient_text, &why));
                    expr = quotient;
                    body_text = quotient_text;
                    continue;
                }
                if let Some((_, top, bottom)) = peel_coeff_div(&expr) {
                    if top.constant().is_some()
                        && final_text == "0"
                        && render_expr(&bottom).and_then(|text| decided_text(&cur, &text)).is_some_and(|t| t.ends_with("inf"))
                    {
                        steps.push(cont_step("0", "The bottom grows without bound."));
                        finished = true;
                        break;
                    }
                }
                if let Some((coeff, top, bottom)) = peel_coeff_div(&expr) {
                    let top_text = render_expr(&top);
                    let bottom_text = render_expr(&bottom);
                    if let (Some(top_text), Some(bottom_text)) = (top_text, bottom_text) {
                        let top_inf = decided_text(&cur, &top_text)
                            .is_some_and(|t| t.ends_with("inf"));
                        let bottom_inf = decided_text(&cur, &bottom_text)
                            .is_some_and(|t| t.ends_with("inf"));
                        if top_inf && bottom_inf {
                            let next = mk_mul(
                                num(coeff),
                                simp_div(&mk_div(diff_expr(&top, 0)?, diff_expr(&bottom, 0)?)),
                            );
                            let next_text = render_expr(&next)?;
                            steps.push(cont_lim_step(&cur, &next_text, "L'Hôpital's rule."));
                            expr = next;
                            body_text = next_text;
                            continue;
                        }
                    }
                }
                return None;
            }
        }
    }
    if !finished || steps.is_empty() || steps.len() > 14 {
        return None;
    }
    // A question written with a trailing `=` takes full lines first,
    // because a continuation after it has nothing to continue.
    let told = |steps: &[Step]| super::holds(page, steps);
    if trailing || !told(&steps) {
        if let Some(first_step) = steps.first_mut() {
            if let Some(content) = first_step.line.strip_prefix("= ") {
                let content = content.to_string();
                first_step.line =
                    format!("{} = {}", lim_text(&first, &first.body), content);
            }
        }
    }
    Some(steps)
}

/// Why for writing an absolute value without bars on one side.
fn abs_why(expr: &Expr, at: Rational, left: bool) -> String {
    let inner = first_abs_expr(expr, 0);
    let inner_text = inner.and_then(render_expr).unwrap_or_default();
    let sign = inner.and_then(|i| sign_near(i, at, left)).unwrap_or(1);
    let signed = if sign > 0 {
        inner_text.clone()
    } else if inner_text.contains(" + ") || inner_text.contains(" - ") {
        format!("-({inner_text})")
    } else {
        format!("-{inner_text}")
    };
    let compare = if left { "<" } else { ">" };
    format!("For x {compare} {}, |{inner_text}| = {signed}.", rat_text(at))
}

/// The first absolute value's inside, when there is one.
fn first_abs_expr(expr: &Expr, depth: usize) -> Option<&Expr> {
    if depth > 90 {
        return None;
    }
    match expr {
        Expr::Abs(inner) => Some(inner),
        Expr::Neg(a) | Expr::Sqrt(a) | Expr::Angle(a, _) => first_abs_expr(a, depth + 1),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) | Expr::Exp(a, b) => {
            first_abs_expr(a, depth + 1).or_else(|| first_abs_expr(b, depth + 1))
        }
        Expr::Pow(a, _) => first_abs_expr(a, depth + 1),
        Expr::Log { base, arg } => {
            first_abs_expr(base, depth + 1).or_else(|| first_abs_expr(arg, depth + 1))
        }
        Expr::Sin(a)
        | Expr::Cos(a)
        | Expr::Tan(a)
        | Expr::Sec(a)
        | Expr::Csc(a)
        | Expr::Cot(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a) => first_abs_expr(a, depth + 1),
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => None,
    }
}

/// A numerator over a denominator, parenthesised as a line needs.
fn frac_text(top: &str, bottom: &str) -> String {
    if bottom == "1" {
        return top.to_string();
    }
    let wrap_top = |s: &str| {
        if bare_sum(s) {
            format!("({s})")
        } else {
            s.to_string()
        }
    };
    // The bottom needs brackets around anything a reader would group
    // after the slash: a sum, a product, or factors side by side.
    let mut depth = 0i32;
    let mut wrap_bottom = false;
    for (i, c) in bottom.chars().enumerate() {
        match c {
            '(' => {
                if depth == 0 && i > 0 {
                    wrap_bottom = true;
                }
                depth += 1;
            }
            ')' => depth -= 1,
            '*' | '/' | '+' => {
                if depth == 0 {
                    wrap_bottom = true;
                }
            }
            '-' if depth == 0 && i > 0 => {
                wrap_bottom = true;
            }
            _ => {}
        }
    }
    let bottom_text = if wrap_bottom {
        format!("({bottom})")
    } else {
        bottom.to_string()
    };
    format!("{}/{bottom_text}", wrap_top(top))
}

/// Infinity patterns with a named reason: an exponential of a line, a
/// logarithm of a line, arctan, or a sine of a vanishing term.
fn infinity_pattern_step(
    first: &LimInfo,
    info: &LimInfo,
    expr: &Expr,
    actual: &LimitValue,
) -> Option<Step> {
    let positive_end = matches!(info.point, LimitPoint::PositiveInfinity);
    let affine = |e: &Expr| -> Option<Rational> {
        let p = poly_of_expr(e)?;
        if p.degree() == Some(1) {
            Some(p.coeff(1))
        } else {
            None
        }
    };
    // Exponential of a line.
    {
        let exp_shape: Option<(Rational, Expr)> = match expr {
            Expr::Exp(base, arg) if matches!(&**base, Expr::E) => {
                Some((Rational::ONE, (**arg).clone()))
            }
            Expr::Exp(base, arg) => base
                .constant()
                .filter(|c| c.numer() > 0 && *c != Rational::ONE)
                .map(|c| (c, (**arg).clone())),
            other => match coeff_of(other).1 {
                Some(Expr::Exp(base, arg)) if matches!(&*base, Expr::E) => {
                    Some((Rational::ONE, *arg))
                }
                _ => None,
            },
        };
        if let Some((base_value, arg)) = &exp_shape {
            if let Some(slope) = affine(arg) {
                if !slope.is_zero() {
                    let grows = if *base_value == Rational::ONE {
                        (slope.numer() > 0) == positive_end
                    } else {
                        ((base_value.numer() > base_value.denom()) == (slope.numer() > 0))
                            == positive_end
                    };
                    let whole = render_expr(expr)?;
                    if grows && matches!(actual, LimitValue::PositiveInfinity) {
                        return Some(full_final_step(first, "inf", "It grows without bound."));
                    }
                    if !grows
                        && matches!(actual, LimitValue::Finite(r) if *r == Rational::ZERO)
                    {
                        let why = if positive_end {
                            format!("{whole} goes to 0 as x grows.")
                        } else {
                            format!("{whole} goes to 0 as x goes to -inf.")
                        };
                        return Some(cont_step("0", &retell_words(&why, info.var)));
                    }
                }
            }
        }
    }
    // Logarithm of a line, or arctan of a line.
    {
        let (_, rest) = coeff_of(expr);
        match &rest {
            Some(Expr::Log { base, arg }) if matches!(&**base, Expr::E) => {
                if let Some(slope) = affine(arg) {
                    let grows = (slope.numer() > 0) == positive_end;
                    if grows && matches!(actual, LimitValue::PositiveInfinity) {
                        return Some(full_final_step(first, "inf", "It grows without bound."));
                    }
                }
            }
            Some(Expr::Atan(arg)) => {
                if let Some(slope) = affine(arg) {
                    let inner_text = render_expr(arg)?;
                    let to_pos = (slope.numer() > 0) == positive_end;
                    let end = if to_pos { "pi/2" } else { "-pi/2" };
                    let way = if positive_end { "x grows" } else { "x goes to -inf" };
                    let why = format!("arctan({inner_text}) goes to {end} as {way}.");
                    return Some(cont_step(&limit_value_text(actual), &retell_words(&why, info.var)));
                }
            }
            Some(Expr::Sin(arg)) | Some(Expr::Cos(arg)) => {
                if let Expr::Div(top, bottom) = &**arg {
                    if let (Some(tp), Some(bp)) = (poly_of_expr(top), poly_of_expr(bottom)) {
                        if tp.degree().unwrap_or(0) < bp.degree().unwrap_or(0)
                            && matches!(actual, LimitValue::Finite(r) if *r == Rational::ZERO)
                        {
                            let inner_text = render_expr(arg)?;
                            return Some(cont_step("0", &retell_words(&format!("{inner_text} goes to 0."), info.var)));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    None
}
