use super::*;
use std::collections::HashMap;

/// The verdict for one subscripted line (`x_1 = ...`, `L_4 = ...`).
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq)]
pub enum SubscriptVerdict {
    /// The line supplies a value or a recurrence; it is context.
    Context,
    Right {
        used: Vec<usize>,
    },
    /// The next iterate, rounded to the places written.
    Rounded,
    Wrong {
        counterexample: Counterexample,
        used: Vec<usize>,
    },
}

/// One defined function, as the subscript lane uses it.
struct Func {
    expr: Expr,
    at: usize,
}

/// What a page says with subscripted names: starting values, a Newton
/// recurrence and its exact iterates, an evaluable recurrence or Riemann
/// sum, and the exact value such a name stands for. Verdicts are computed
/// once, in page order, so a later line is judged against the true
/// sequence even when an earlier iterate is wrong.
pub struct SubscriptScope {
    verdicts: HashMap<usize, SubscriptVerdict>,
}

type SubName = (char, String);

/// A bare definition `f(x) = ...`: the name, its parameter letter and
/// the body as written.
fn bare_definition(line: &str) -> Option<(char, char, String)> {
    let (left, right) = split_exact_equality(line.trim())?;
    let chars: Vec<char> = left.chars().filter(|c| !c.is_whitespace()).collect();
    if chars.len() != 4 || chars[1] != '(' || chars[3] != ')' {
        return None;
    }
    let (name, param) = (chars[0], chars[2]);
    if !name.is_ascii_alphabetic()
        || name == 'x'
        || name == 'e'
        || !param.is_ascii_alphabetic()
        || param.eq_ignore_ascii_case(&'e')
    {
        return None;
    }
    let body = right.trim();
    if body.is_empty() {
        return None;
    }
    Some((name, param.to_ascii_lowercase(), body.to_string()))
}

fn plain_name(base: char, index: &str) -> String {
    format!("{base}_{index}")
}

fn braced_name(base: char, index: &str) -> String {
    format!("{base}_{{{index}}}")
}

pub(crate) fn is_subscript_name(text: &str) -> bool {
    parse_subscript_name(text).is_some()
}

/// A name like `x_1`, `L_4` or `x_{10}`: one letter, an underscore, and a
/// short index. Anything longer is not a subscript this lane reads.
fn parse_subscript_name(text: &str) -> Option<SubName> {
    let text = text.trim();
    let mut chars = text.chars();
    let base = chars.next()?;
    if !base.is_ascii_alphabetic() || base == 'e' {
        return None;
    }
    if chars.next() != Some('_') {
        return None;
    }
    let rest: String = chars.collect();
    let index = if let Some(inner) = rest.strip_prefix('{') {
        inner.strip_suffix('}')?
    } else {
        &rest
    };
    if index.is_empty() || index.len() > 3 || !index.chars().all(|c| c.is_ascii_alphanumeric()) {
        return None;
    }
    Some((base, index.to_string()))
}

fn numeric_index(index: &str) -> Option<i64> {
    if !index.is_empty() && index.chars().all(|c| c.is_ascii_digit()) {
        index.parse().ok()
    } else {
        None
    }
}

/// Compact text with spaces gone, primes plain, and braced subscripts
/// written plainly, for pattern matching.
fn normalize(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let chars: Vec<char> = text.chars().collect();
    let mut at = 0;
    while at < chars.len() {
        let c = chars[at];
        if c.is_whitespace() {
            at += 1;
        } else if c == '′' {
            out.push('\'');
            at += 1;
        } else if c == '_' && chars.get(at + 1) == Some(&'{') {
            out.push('_');
            at += 2;
            while at < chars.len() && chars[at] != '}' {
                out.push(chars[at]);
                at += 1;
            }
            at += 1;
        } else {
            out.push(c);
            at += 1;
        }
    }
    out
}

fn strip_outer_parens(text: &str) -> &str {
    let mut text = text;
    while text.len() >= 2 && text.starts_with('(') && text.ends_with(')') {
        let mut depth = 0i32;
        let mut wraps = true;
        for (i, c) in text.char_indices() {
            match c {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 && i + 1 < text.len() {
                        wraps = false;
                    }
                }
                _ => {}
            }
        }
        if !wraps || depth != 0 {
            break;
        }
        text = &text[1..text.len() - 1];
    }
    text
}

fn numbers_counterexample(expected: &ExactConst, claimed: &ExactConst) -> Option<Counterexample> {
    Some(Counterexample::numbers(
        expected.as_rational()?,
        claimed.as_rational()?,
    ))
}

struct Builder {
    funcs: HashMap<char, Func>,
    conflicted: Vec<char>,
    assigns: HashMap<SubName, usize>,
    values: HashMap<SubName, ExactConst>,
    /// Iterates as rounded on the page, which the next one may start from.
    rounded: HashMap<SubName, ExactConst>,
    verdicts: HashMap<usize, SubscriptVerdict>,
    /// Bases that already have a recurrence written with subscripts or
    /// function calls on the page.
    recurred: Vec<char>,
    /// Bases numbered by Newton's method.
    iterated: Vec<char>,
}

impl Builder {
    fn func(&self, name: char) -> Option<&Func> {
        if self.conflicted.contains(&name) {
            None
        } else {
            self.funcs.get(&name)
        }
    }

    /// The exact value an expression stands for once known subscript
    /// values and defined-function calls at exact points are substituted.
    fn evaluate(&self, rhs: &str) -> Option<ExactConst> {
        let mut text = normalize(rhs);
        // Known subscript values first, so calls like `f(x_0)` read.
        let mut names: Vec<SubName> = self.values.keys().cloned().collect();
        names.sort_by_key(|(base, index)| {
            std::cmp::Reverse(plain_name(*base, index).len() + braced_name(*base, index).len())
        });
        for name in names {
            let Some(value) = self.values.get(&name) else {
                continue;
            };
            for written in [plain_name(name.0, &name.1), braced_name(name.0, &name.1)] {
                text = replace_bounded(&text, &written, &format!("({})", value.text()));
            }
        }
        for _ in 0..64 {
            let Some(call) = self.first_call(&text) else {
                break;
            };
            let (start, end, name, order, arg) = call;
            let func = self.func(name)?;
            let arg_expr = parse(&arg).ok()?;
            if arg_expr.names_x() {
                return None;
            }
            let mut body = func.expr.clone();
            for _ in 0..order {
                body = diff_expr(&body)?;
            }
            let value = const_value(&subst_x(&body, &arg_expr))?;
            let mut next = String::with_capacity(text.len());
            next.push_str(&text[..start]);
            next.push_str(&format!("({})", value.text()));
            next.push_str(&text[end..]);
            text = next;
        }
        if self.first_call(&text).is_some() {
            return None;
        }
        let expr = parse(&text).ok()?;
        if expr.names_x() {
            return None;
        }
        const_value(&expr)
    }

    /// The first defined-function call in the text: byte span, name,
    /// derivative order, and the argument as written.
    fn first_call(&self, text: &str) -> Option<(usize, usize, char, u8, String)> {
        let chars: Vec<(usize, char)> = text.char_indices().collect();
        let mut at = 0;
        while at < chars.len() {
            let (byte_at, c) = chars[at];
            let prev_ok = at == 0
                || !chars[at - 1].1.is_ascii_alphanumeric()
                    && chars[at - 1].1 != '_'
                    && chars[at - 1].1 != '\'';
            if prev_ok && self.func(c).is_some() {
                let mut next = at + 1;
                let mut order = 0u8;
                while chars.get(next).is_some_and(|&(_, p)| p == '\'') {
                    order += 1;
                    next += 1;
                }
                if order <= 2 && chars.get(next).is_some_and(|&(_, p)| p == '(') {
                    let open = chars[next].0;
                    let mut depth = 0i32;
                    let mut scan = next;
                    let mut close = None;
                    while scan < chars.len() {
                        match chars[scan].1 {
                            '(' => depth += 1,
                            ')' => {
                                depth -= 1;
                                if depth == 0 {
                                    close = Some(chars[scan].0);
                                    break;
                                }
                            }
                            _ => {}
                        }
                        scan += 1;
                    }
                    let close = close?;
                    let arg = text[open + 1..close].trim().to_string();
                    return Some((byte_at, close + 1, c, order, arg));
                }
            }
            at += 1;
        }
        None
    }

    /// Whether the text mentions a known subscript name or a call of a
    /// defined function.
    fn mentions(&self, rhs: &str) -> bool {
        let text = normalize(rhs);
        for (base, index) in self.assigns.keys() {
            if text.contains(&plain_name(*base, index))
                || text.contains(&braced_name(*base, index))
            {
                return true;
            }
        }
        if self.funcs.keys().any(|name| text.contains(&format!("{name}("))) {
            return true;
        }
        // Any subscript-shaped token, even one never assigned on the page.
        let chars: Vec<char> = text.chars().collect();
        chars.windows(3).any(|w| {
            w[0].is_ascii_alphabetic() && w[1] == '_' && w[2].is_ascii_alphanumeric()
        })
    }

    /// One Newton step from an exact starting value.
    fn newton_step(&self, func: &Func, from: &ExactConst) -> Option<ExactConst> {
        let at = Expr::Number(from.as_rational()?);
        let slope = diff_expr(&func.expr)?;
        let value = const_value(&subst_x(&func.expr, &at))?;
        let deriv = const_value(&subst_x(&slope, &at))?;
        if deriv.is_zero() {
            return None;
        }
        from.sub(&value.div(&deriv)?)
    }

    /// Whether `claimed` is one Newton step on from the iterate `prev`, or
    /// from that iterate as the page rounded it, to the places written.
    fn newton_rounds(&self, func: &Func, prev: &SubName, claimed: &str) -> bool {
        let starts = [self.values.get(prev), self.rounded.get(prev)];
        starts.into_iter().flatten().filter_map(ExactConst::as_rational).any(|from| rounds_on(func, from, claimed))
    }

    /// The Newton pattern for this line, if it is written: the proved
    /// update, or a near miss with the sign flipped, the quotient
    /// swapped, or the wrong previous iterate. `Some(true)` is the
    /// update, `Some(false)` a near miss.
    fn newton_pattern(&self, base: char, index: &str, rhs: &str) -> Option<bool> {
        let step = numeric_index(index)?;
        if step < 1 {
            return None;
        }
        let prev = plain_name(base, &((step - 1).to_string()));
        let compact = normalize(rhs);
        let compact = strip_outer_parens(&compact).to_string();
        let quotient = |fname: char| format!("{fname}({prev})/{fname}'({prev})");
        // A defined function, or any letter called on the previous
        // iterate: the update's form is the claim either way.
        let mut fnames: Vec<char> = self.funcs.keys().copied().collect();
        {
            let chars: Vec<char> = compact.chars().collect();
            for pair in chars.windows(2) {
                if pair[1] == '(' && pair[0].is_ascii_alphabetic() && !fnames.contains(&pair[0]) {
                    fnames.push(pair[0]);
                }
            }
        }
        for fname in &fnames {
            let update = format!("{prev}-{}", quotient(*fname));
            let wrapped = format!("{prev}-({})", quotient(*fname));
            if compact == update || compact == wrapped {
                return Some(true);
            }
            let flipped = format!("{prev}+{}", quotient(*fname));
            let swapped = format!("{prev}-{fname}'({prev})/{fname}({prev})");
            if compact == flipped || compact == swapped {
                return Some(false);
            }
        }
        // The wrong previous iterate named throughout.
        for (other_base, other_index) in self.assigns.keys() {
            if *other_base != base {
                continue;
            }
            let Some(other_step) = numeric_index(other_index) else {
                continue;
            };
            if other_step == step - 1 || other_step == step {
                continue;
            }
            let wrong_prev = plain_name(base, other_index);
            for fname in &fnames {
                if compact
                    == format!("{wrong_prev}-{fname}({wrong_prev})/{fname}'({wrong_prev})")
                {
                    return Some(false);
                }
            }
        }
        None
    }

}

/// Whether `claimed` is the Newton step on from `from`, to the places written.
fn rounds_on(func: &Func, from: Rational, claimed: &str) -> bool {
    let Some(slope) = diff_expr(&func.expr) else {
        return false;
    };
    let from = Expr::Number(from);
    let next = Expr::Sub(
        Box::new(from.clone()),
        Box::new(Expr::Div(Box::new(subst_x(&func.expr, &from)), Box::new(subst_x(&slope, &from)))),
    );
    super::definite::expr_rounds_to(&next, claimed)
}

fn replace_bounded(text: &str, find: &str, replacement: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find(find) {
        let before_ok = at == 0
            || !rest[..at]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
        let after = &rest[at + find.len()..];
        let after_ok = !after
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
        out.push_str(&rest[..at]);
        if before_ok && after_ok {
            out.push_str(replacement);
        } else {
            out.push_str(find);
        }
        rest = after;
    }
    out.push_str(rest);
    out
}

/// A Riemann sum as written: an optional factor times a sum of calls
/// `f(a) + f(b) + ...` of one defined function at exact points.
struct RiemannShape {
    factor: Rational,
    points: Vec<Rational>,
    fname: char,
}

fn rational_of(text: &str) -> Option<Rational> {
    let expr = parse(text).ok()?;
    if expr.names_x() {
        return None;
    }
    expr.constant()
}

fn riemann_shape(builder: &Builder, rhs: &str) -> Option<RiemannShape> {
    let text = strip_outer_parens(&normalize(rhs)).to_string();
    let (factor, sum) = if text.starts_with('(') {
        // `<factor>(<sum>)` or `<factor>*(<sum>)`.
        let mut depth = 0i32;
        let mut close = None;
        for (i, c) in text.char_indices() {
            match c {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        close = Some(i);
                        break;
                    }
                }
                _ => {}
            }
        }
        let close = close?;
        let factor = rational_of(&text[1..close])?;
        let rest = text[close + 1..].strip_prefix('*').unwrap_or(&text[close + 1..]);
        (factor, rest.to_string())
    } else if let Some((head, tail)) = text.split_once("*(") {
        (rational_of(head)?, format!("({tail}"))
    } else {
        (Rational::ONE, text.clone())
    };
    let sum = strip_outer_parens(&sum).to_string();
    if sum.is_empty() {
        return None;
    }
    // Split the sum at its top-level plus signs.
    let mut parts: Vec<String> = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (i, c) in sum.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            '+' if depth == 0 => {
                parts.push(sum[start..i].to_string());
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(sum[start..].to_string());
    let mut points = Vec::new();
    let mut fname: Option<char> = None;
    for part in &parts {
        let chars: Vec<char> = part.chars().collect();
        if chars.len() < 4 || chars[1] != '(' || chars[chars.len() - 1] != ')' {
            return None;
        }
        let name = chars[0];
        builder.func(name)?;
        match fname {
            None => fname = Some(name),
            Some(other) if other != name => return None,
            _ => {}
        }
        // The argument as written, between the outer parentheses.
        let open = part.find('(')?;
        let arg = &part[open + 1..part.len() - 1];
        points.push(rational_of(arg)?);
    }
    Some(RiemannShape {
        factor,
        points,
        fname: fname?,
    })
}

/// The common difference of an arithmetic progression, if it is one
/// with at least two points.
fn spacing(points: &[Rational]) -> Option<Rational> {
    if points.len() < 2 {
        return None;
    }
    let step = points[1].minus(points[0])?;
    if step.is_zero() {
        return None;
    }
    for pair in points.windows(2) {
        if pair[1].minus(pair[0])? != step {
            return None;
        }
    }
    Some(step)
}

impl Builder {
    /// Judge one subscript line against everything registered so far,
    /// updating the values the following lines read.
    fn line(&mut self, at: usize, base: char, index: &str, rhs: &str) {
        let name = (base, index.to_string());
        let mentioned = self.mentions(rhs);
        if mentioned {
            // The Newton update, or a near miss of it, is judged as a
            // pattern even when no starting value is known yet.
            if let Some(step) = numeric_index(index) {
                if step >= 1 {
                    match self.newton_pattern(base, index, rhs) {
                        Some(true) => {
                            let mut used = Vec::new();
                            if let Some(prev_at) = self
                                .assigns
                                .get(&(base, (step - 1).to_string()))
                                .copied()
                            {
                                used.push(prev_at);
                            }
                            if let Some(prev_value) =
                                self.values.get(&(base, (step - 1).to_string())).cloned()
                            {
                                if let Some(func) = self.single_func() {
                                    if let Some(value) = self.newton_step(func, &prev_value) {
                                        self.values.insert(name.clone(), value);
                                    }
                                }
                            }
                            self.verdicts.insert(at, SubscriptVerdict::Right { used });
                            return;
                        }
                        Some(false) => {
                            self.verdicts.insert(
                                at,
                                SubscriptVerdict::Wrong {
                                    counterexample: Counterexample::identity(Rational::ZERO),
                                    used: Vec::new(),
                                },
                            );
                            return;
                        }
                        None => {}
                    }
                }
            }
            // A Riemann sum whose points, count and factor are written:
            // the spacing must be the factor, and the count the index.
            if matches!(base, 'L' | 'R' | 'M') {
                if let (Some(want), Some(shape)) =
                    (numeric_index(index), riemann_shape(self, rhs))
                {
                    if let Some(step) = spacing(&shape.points) {
                        let used = self
                            .func(shape.fname)
                            .map(|func| vec![func.at])
                            .unwrap_or_default();
                        if shape.points.len() as i64 == want && shape.factor == step {
                            if let Some(value) = self.evaluate(rhs) {
                                self.values.insert(name.clone(), value);
                            }
                            self.verdicts.insert(at, SubscriptVerdict::Right { used });
                        } else {
                            self.verdicts.insert(
                                at,
                                SubscriptVerdict::Wrong {
                                    counterexample: Counterexample::x(
                                        shape.points[0],
                                    ),
                                    used,
                                },
                            );
                        }
                        if !self.recurred.contains(&base) {
                            self.recurred.push(base);
                        }
                        return;
                    }
                }
            }
            // Any other evaluable recurrence is a definition: its value
            // is registered, and the line itself is context.
            if let Some(value) = self.evaluate(rhs) {
                self.values.insert(name, value);
            }
            if !self.recurred.contains(&base) {
                self.recurred.push(base);
            }
            self.verdicts.insert(at, SubscriptVerdict::Context);
            return;
        }
        // A plain exact value.
        let claimed = parse(rhs).ok().and_then(|expr| {
            if expr.names_x() {
                None
            } else {
                const_value(&expr)
            }
        });
        let Some(claimed) = claimed else {
            return;
        };
        // A Newton iterate: judged against the true sequence from the
        // starting value, so a wrong iterate does not poison the next.
        if let Some(step) = numeric_index(index) {
            if step >= 1 && self.iterated.contains(&base) {
                let prev_name = (base, (step - 1).to_string());
                if let Some(prev_value) = self.values.get(&prev_name).cloned() {
                    if let Some(func) = self.single_func() {
                        let expected = self.newton_step(func, &prev_value);
                        let rounds = expected.as_ref() != Some(&claimed) && self.newton_rounds(func, &prev_name, rhs);
                        if let Some(expected) = expected {
                            let used = vec![func.at];
                            if expected == claimed {
                                self.verdicts.insert(at, SubscriptVerdict::Right { used });
                            } else if rounds {
                                self.rounded.insert(name.clone(), claimed);
                                self.verdicts.insert(at, SubscriptVerdict::Rounded);
                            } else if let Some(counterexample) =
                                numbers_counterexample(&expected, &claimed)
                            {
                                self.verdicts.insert(
                                    at,
                                    SubscriptVerdict::Wrong {
                                        counterexample,
                                        used,
                                    },
                                );
                            }
                            self.values.insert(name, expected);
                            return;
                        }
                        if rounds {
                            self.values.insert(name, claimed);
                            self.verdicts.insert(at, SubscriptVerdict::Rounded);
                            return;
                        }
                    }
                }
            }
        }
        // The value of a sum or recurrence written above under this name.
        if self.recurred.contains(&base) {
            if let Some(expected) = self.values.get(&name).cloned() {
                let used = self.assigns.get(&name).copied().map(|u| vec![u]).unwrap_or_default();
                if expected == claimed {
                    self.verdicts.insert(at, SubscriptVerdict::Right { used });
                } else if let Some(counterexample) =
                    numbers_counterexample(&expected, &claimed)
                {
                    self.verdicts.insert(
                        at,
                        SubscriptVerdict::Wrong {
                            counterexample,
                            used,
                        },
                    );
                }
                return;
            }
        }
        self.values.entry(name).or_insert(claimed);
        // A starting value is context only where this lane is the one
        // the page is using: a defined function to iterate or sum over,
        // a recurrence for this letter already written, or the page's
        // first line. Elsewhere the sequence lane keeps its say.
        if at == 0 || !self.funcs.is_empty() || self.recurred.contains(&base) {
            self.verdicts.insert(at, SubscriptVerdict::Context);
        }
    }

    /// The letters numbered by Newton's method on this page: its update is
    /// written, or one number is the step on from those before it. Points of
    /// a partition, of a table or two roots are numbered in the same way.
    fn newton_letters(&self, lines: &[&str]) -> Vec<char> {
        let mut out = Vec::new();
        let mut stated: HashMap<(char, i64), &str> = HashMap::new();
        for line in lines {
            let Some((left, right)) = split_exact_equality(line.trim()) else { continue };
            let Some((base, index)) = parse_subscript_name(left) else { continue };
            if self.newton_pattern(base, &index, right).is_some() {
                out.push(base);
            }
            if let Some(step) = numeric_index(&index) {
                stated.entry((base, step)).or_insert(right.trim());
            }
        }
        let Some(func) = self.single_func() else { return out };
        let number = |text: &str| parse(text).ok().filter(|expr| !expr.names_x()).and_then(|expr| const_value(&expr));
        let steps_on = |(base, first): (char, i64)| -> Option<()> {
            let mut value = number(stated.get(&(base, first))?)?;
            for step in first + 1..first + 8 {
                let next = self.newton_step(func, &value);
                let said = stated.get(&(base, step));
                let claimed = said.and_then(|text| number(text)).filter(|claimed| *claimed != value);
                let rounds = |text: &&str| text.contains('.') && value.as_rational().is_some_and(|from| rounds_on(func, from, text));
                if claimed.is_some() && (claimed == next || said.is_some_and(rounds)) {
                    return Some(());
                }
                value = next.or(claimed).filter(|next| *next != value)?;
            }
            None
        };
        // Numbers an equal way apart are a partition, whatever they meet.
        let evenly = |(base, first): (char, i64)| -> Option<bool> {
            let [a, b, c] = [first, first + 1, first + 2].map(|at| stated.get(&(base, at)).and_then(|text| number(text)));
            let (a, b, c) = (a?, b?, c?);
            Some(b.sub(&a)? == c.sub(&b)?)
        };
        for name in stated.keys() {
            if !out.contains(&name.0) && steps_on(*name).is_some() && evenly(*name) != Some(true) {
                out.push(name.0);
            }
        }
        out
    }

    fn single_func(&self) -> Option<&Func> {
        if self.funcs.len() == 1 && self.conflicted.is_empty() {
            self.funcs.values().next()
        } else {
            None
        }
    }
}

impl SubscriptScope {
    pub fn new(lines: &[&str]) -> Self {
        let mut builder = Builder {
            funcs: HashMap::new(),
            conflicted: Vec::new(),
            assigns: HashMap::new(),
            values: HashMap::new(),
            rounded: HashMap::new(),
            verdicts: HashMap::new(),
            recurred: Vec::new(),
            iterated: Vec::new(),
        };
        for (at, line) in lines.iter().enumerate() {
            if line.trim().len() > 8192 {
                continue;
            }
            if let Some((name, param, body)) = bare_definition(line) {
                if let Ok(expr) = parse_var(&body, param) {
                    match builder.funcs.get(&name) {
                        None => {
                            builder.funcs.insert(name, Func { expr, at });
                        }
                        Some(existing) if existing.expr != expr => {
                            builder.conflicted.push(name);
                        }
                        _ => {}
                    }
                }
            }
            if let Some((left, _)) = split_exact_equality(line.trim()) {
                if let Some(parsed) = parse_subscript_name(left) {
                    builder.assigns.entry(parsed).or_insert(at);
                }
            }
        }
        builder.iterated = builder.newton_letters(lines);
        for (at, line) in lines.iter().enumerate() {
            if line.trim().len() > 8192 {
                continue;
            }
            let Some((left, right)) = split_exact_equality(line.trim()) else {
                continue;
            };
            let Some((base, index)) = parse_subscript_name(left) else {
                continue;
            };
            builder.line(at, base, &index, right.trim());
        }
        SubscriptScope {
            verdicts: builder.verdicts,
        }
    }

    pub fn claims_at(&self, at: usize) -> bool {
        self.verdicts.contains_key(&at)
    }

    pub fn check_at(&self, at: usize) -> Result<SubscriptVerdict, StepError> {
        self.verdicts
            .get(&at)
            .cloned()
            .ok_or(StepError::UnsupportedGiven)
    }
}
