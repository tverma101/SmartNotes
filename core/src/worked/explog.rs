//! Equations with an exponential or a logarithm, one move to a line:
//! `3e^(2x) - 5 = 10`, `ln(x - 1) = 2`, `2x ln(x) + x = 0`.
//!
//! The unknown is uncovered from the outside in. When it stands in more than
//! one place the equation is first written as factors equal to zero, or as a
//! quadratic in `e^x`.

use super::derivative::{dressed as written, factored_candidate, factors_of};
use super::Step;
use crate::insight::{poly_of, quad_roots, rat_text, split_eq, side_text, Side};
use crate::math::{parse, substitute_var, Expr, Polynomial, Rational};

/// A number on the far side of the equation: exact, or in closed form.
#[derive(Clone, Debug, PartialEq)]
enum Value {
    Exact(Rational),
    /// Its text, and whether that is a sum that needs brackets to be used.
    Closed(String, bool),
}

impl Value {
    fn text(&self) -> String {
        match self {
            Value::Exact(r) => rat_text(*r),
            Value::Closed(text, _) => text.clone(),
        }
    }

    fn plus(&self, by: Rational) -> Option<Value> {
        Some(match self {
            Value::Exact(r) => Value::Exact(r.plus(by)?),
            _ if by.is_zero() => self.clone(),
            Value::Closed(text, _) => {
                let sign = if by.numer() < 0 { '-' } else { '+' };
                Value::Closed(format!("{text} {sign} {}", rat_text(size(by)?)), true)
            }
        })
    }

    /// `k - self`.
    fn taken_from(&self, k: Rational) -> Option<Value> {
        Some(match self {
            Value::Exact(r) => Value::Exact(k.minus(*r)?),
            _ if k.is_zero() => self.over(Rational::ONE.negated()?)?,
            Value::Closed(text, true) => Value::Closed(format!("{} - ({text})", rat_text(k)), true),
            Value::Closed(text, false) => Value::Closed(
                match text.strip_prefix('-') {
                    Some(text) => format!("{} + {text}", rat_text(k)),
                    None => format!("{} - {text}", rat_text(k)),
                },
                true,
            ),
        })
    }

    fn over(&self, by: Rational) -> Option<Value> {
        Some(match self {
            Value::Exact(r) => Value::Exact(r.over(by)?),
            _ if by == Rational::ONE => self.clone(),
            Value::Closed(text, sum) => {
                // `-ln(2)` over `-2` is `ln(2)/2`.
                let (minus, text) = if *sum { (false, format!("({text})")) } else { text.strip_prefix('-').map_or((false, text.clone()), |t| (true, t.to_string())) };
                let inside = text;
                let up = size(Rational::ONE.over(by)?)?;
                let sign = if (by.numer() < 0) != minus { "-" } else { "" };
                Value::Closed(
                    match (up.numer(), up.denom()) {
                        (1, 1) => format!("{sign}{inside}"),
                        (1, d) => format!("{sign}{inside}/{d}"),
                        (n, 1) => format!("{sign}{n}{inside}"),
                        (n, d) => format!("{sign}{n}{inside}/{d}"),
                    },
                    false,
                )
            }
        })
    }
}

fn size(r: Rational) -> Option<Rational> {
    if r.numer() < 0 { r.negated() } else { Some(r) }
}

/// The expression as a writer would put it, with `(3/20)x` as `3x/20`.
fn dressed(e: &Expr) -> String {
    let text = written(e);
    let mut out = String::with_capacity(text.len());
    let mut rest = text.as_str();
    while let Some(at) = rest.find('(') {
        let tail = &rest[at + 1..];
        let fraction = tail.split_once(")x").and_then(|(inside, after)| {
            let (top, bottom) = inside.split_once('/')?;
            let digits = |s: &str| !s.is_empty() && s.chars().all(|c| c.is_ascii_digit());
            (digits(top) && digits(bottom) && !after.starts_with('^')).then(|| (if top == "1" { "" } else { top }, bottom, after))
        });
        out.push_str(&rest[..at]);
        match fraction {
            Some((top, bottom, after)) => {
                out.push_str(&format!("{top}x/{bottom}"));
                rest = after;
            }
            None => {
                out.push('(');
                rest = tail;
            }
        }
    }
    out.push_str(rest);
    out
}

/// The one letter the equation is in, leaving out `e` and the names.
fn unknown(line: &str) -> Option<char> {
    let mut letters = line.split(|c: char| !c.is_alphabetic()).filter(|w| !matches!(*w, "ln" | "log" | "sqrt" | "e")).flat_map(str::chars).filter(|c| *c != 'e');
    let first = letters.next().filter(char::is_ascii_alphabetic)?;
    letters.all(|c| c == first).then_some(first)
}

/// The steps that solve `line`.
pub(super) fn plan(line: &str) -> Option<Vec<Step>> {
    if !line.contains("ln") && !line.contains("log") && !line.contains('^') {
        return None;
    }
    let letter = unknown(line)?;
    let eq = split_eq(line)?;
    let side = |side| parse(&substitute_var(side_text(line, eq, side).trim(), letter, "x")).ok();
    let (left, right) = (side(Side::Left)?, side(Side::Right)?);
    let named = |text: &str| substitute_var(text, 'x', &letter.to_string());
    let finish = |steps: Vec<Step>| Some(steps.into_iter().map(|s| Step::new(named(&s.line), super::algebra::named_words(&s.why, letter))).collect());
    let same = match (&left, &right) {
        (Expr::Exp(a, up), Expr::Exp(b, down)) if a == b && up.names_x() && down.names_x() => {
            Some((up, down, format!("Equal powers of {} have equal exponents.", dressed(a))))
        }
        (Expr::Log { base: a, arg: up }, Expr::Log { base: b, arg: down }) if a == b => Some((up, down, "Equal logarithms are of equal numbers.".to_string())),
        _ => None,
    };
    if let Some((up, down, why)) = same {
        let line = format!("{} = {}", dressed(up), dressed(down));
        let mut steps = vec![Step::new(line.clone(), why)];
        steps.extend(super::algebra::plain(&line).unwrap_or_default());
        return finish(steps);
    }
    let (left, right) = if left.names_x() { (left, right) } else { (right, left) };
    if !left.has_special() || !left.names_x() || right.names_x() {
        return None;
    }
    let mut steps = Vec::new();
    let value = Value::Exact(right.constant()?);
    let answers = solve(&left, value, &mut steps)?;
    if answers.len() > 1 || steps.is_empty() {
        steps.push(Step::new(joined(&answers.iter().map(|a| format!("x = {}", a.text())).collect::<Vec<_>>()), "Solve each one."));
    }
    finish(steps)
}

fn joined(parts: &[String]) -> String {
    parts.join(" or ")
}

/// Works `left = value` down to its answers. One answer is written as the
/// last step; several are handed back for the caller to write.
fn solve(left: &Expr, value: Value, steps: &mut Vec<Step>) -> Option<Vec<Value>> {
    if let (0, Value::Exact(_), false) = (powers_used(left), &value, matches!(left, Expr::X)) {
        let mut more = super::algebra::plain(&format!("{} = {}", dressed(left), value.text()))?;
        let last = more.pop()?;
        let answers: Vec<Value> = last.line.split(" or ").map(stated).collect::<Option<_>>()?;
        steps.extend(more);
        if answers.len() == 1 {
            steps.push(last);
        }
        return Some(answers);
    }
    if places(left) == 1 {
        let mut direct = Vec::new();
        if let Some(answer) = uncover(left, value.clone(), &mut direct) {
            steps.extend(direct);
            return Some(vec![answer]);
        }
        // `ln(x^2) = 0`: a square is left, with two roots.
        let (inner, value) = opened(left, value, steps)?;
        return solve(&inner, value, steps);
    }
    if value == Value::Exact(Rational::ZERO) {
        if let Expr::Div(top, _) = left {
            steps.push(Step::new(format!("{} = 0", dressed(top)), "A fraction is zero when its top is."));
            if places(top) == 1 {
                return uncover(top, value, steps).map(|answer| vec![answer]);
            }
            return product(top, steps);
        }
    }
    if let Some(answers) = quadratic(left, &value, steps) {
        return Some(answers);
    }
    if value == Value::Exact(Rational::ZERO) && powers_used(left) == 2 {
        let held = steps.len();
        if let Some(answers) = balanced(left, steps) {
            return Some(answers);
        }
        steps.truncate(held);
    }
    if value == Value::Exact(Rational::ZERO) { product(left, steps) } else { None }
}

/// Undoes the outside until only a polynomial is left.
fn opened(left: &Expr, value: Value, steps: &mut Vec<Step>) -> Option<(Expr, Value)> {
    let (mut left, mut value) = (left.clone(), value);
    while powers_used(&left) > 0 {
        let (inner, next, why) = undo(&left, &value)?;
        steps.push(Step::new(format!("{} = {}", dressed(&inner), next.text()), why));
        (left, value) = (inner, next);
    }
    matches!(value, Value::Exact(_)).then_some((left, value))
}

/// The value a line `x = a` states.
fn stated(line: &str) -> Option<Value> {
    let text = line.trim().strip_prefix("x = ")?;
    let sum = text.trim_start_matches('-').contains([' ']);
    Some(parse(text).ok()?.constant().map_or_else(|| Value::Closed(text.to_string(), sum), Value::Exact))
}

/// `2e^(2x) - 6e^(-x) = 0`: two exponentials become one by a division.
fn balanced(left: &Expr, steps: &mut Vec<Step>) -> Option<Vec<Value>> {
    let Expr::Sub(a, b) = left else { return None };
    let split = |e: &Expr| match e {
        Expr::Mul(k, power) => Some((k.constant()?, power.as_ref().clone())),
        power => Some((Rational::ONE, power.clone())),
    };
    let ((front, first), (back, second)) = (split(a)?, split(b)?);
    let (Expr::Exp(base, up), Expr::Exp(other, down)) = (&first, &second) else { return None };
    if **base != Expr::E || base != other {
        return None;
    }
    steps.push(Step::new(format!("{} = {}", dressed(a), dressed(b)), format!("Add {} to both sides.", dressed(b))));
    let apart = Polynomial::from_expr(&Expr::Sub(up.clone(), down.clone())).ok()?;
    let power = format!("e^({})", super::limit::render_poly_of(&apart));
    let ratio = back.over(front)?;
    let by = Expr::Mul(Box::new(Expr::Number(front)), Box::new(second.clone()));
    let by = if front == Rational::ONE { dressed(&second) } else { dressed(&by) };
    steps.push(Step::new(format!("{power} = {}", rat_text(ratio)), format!("Divide both sides by {by}.")));
    solve(&parse(&power).ok()?, Value::Exact(ratio), steps)
}

/// Factors equal to zero, each solved by itself.
fn product(left: &Expr, steps: &mut Vec<Step>) -> Option<Vec<Value>> {
    let whole = match left {
        Expr::Mul(..) => left.clone(),
        _ => {
            let whole = factored_candidate(left)?;
            steps.push(Step::new(format!("{} = 0", dressed(&whole)), "Factor."));
            whole
        }
    };
    let mut never = None;
    let mut open: Vec<Expr> = Vec::new();
    for factor in factors_of(&whole) {
        let factor = match factor {
            Expr::Pow(base, n) if n > 0 => *base,
            other => other,
        };
        match &factor {
            _ if !factor.names_x() => {}
            Expr::Exp(..) => never = Some(dressed(&factor)),
            _ if open.contains(&factor) => {}
            _ => open.push(factor),
        }
    }
    // `x ln(x) = 0` has no answer at 0: the logarithm has no value there.
    let zero = Value::Exact(Rational::ZERO);
    let mut dropped = None;
    let mut solved: Vec<(Expr, Vec<Value>)> = Vec::new();
    for factor in open {
        let answers = solve(&factor, zero.clone(), &mut Vec::new())?;
        let kept: Vec<Value> = answers.iter().filter(|a| !outside(left, a)).cloned().collect();
        match (kept.is_empty(), answers.first()) {
            (true, Some(first)) => dropped = Some(first.text()),
            _ => solved.push((factor, kept)),
        }
    }
    if solved.is_empty() || solved.len() > 3 {
        return None;
    }
    let why = match (&dropped, &never, solved.len()) {
        (Some(at), ..) => format!("The logarithm has no value at x = {at}, so that factor gives no answer."),
        (None, Some(never), 1) => format!("{never} is never zero, so the other factor is."),
        (None, Some(never), _) => format!("One of the factors must be zero, and {never} never is."),
        (None, None, _) => "One of the factors must be zero.".to_string(),
    };
    steps.push(Step::new(joined(&solved.iter().map(|(f, _)| format!("{} = 0", dressed(f))).collect::<Vec<_>>()), why));
    if let [(only, _)] = &solved[..] {
        return solve(only, zero, steps);
    }
    // The steps of one factor would leave the others out, so each is worked
    // to its answer and only the answers are written.
    let mut answers = Vec::new();
    for answer in solved.into_iter().flat_map(|(_, kept)| kept) {
        if !answers.contains(&answer) {
            answers.push(answer);
        }
    }
    if let [only] = &answers[..] {
        steps.push(Step::new(format!("x = {}", only.text()), "Solve each one."));
    }
    (!answers.is_empty()).then_some(answers)
}

/// Whether a logarithm in `e` has no value at the answer.
fn outside(e: &Expr, at: &Value) -> bool {
    let Value::Exact(at) = at else { return false };
    let mut found = false;
    walk(e, &mut |part| {
        if let Expr::Log { arg, .. } = part {
            let inside = substitute_var(&dressed(arg), 'x', &format!("({})", rat_text(*at)));
            found |= parse(&inside).ok().and_then(|e| e.constant()).is_some_and(|v| v.numer() <= 0);
        }
    });
    found
}

/// `e^(2x) - 3e^x + 2 = 0`, through `(e^x - 1)(e^x - 2) = 0`.
fn quadratic(left: &Expr, value: &Value, steps: &mut Vec<Step>) -> Option<Vec<Value>> {
    let Value::Exact(far) = value else { return None };
    let mut powers: Vec<Expr> = Vec::new();
    walk(left, &mut |part| {
        if matches!(part, Expr::Exp(..) | Expr::Log { .. }) && !powers.contains(part) {
            powers.push(part.clone());
        }
    });
    // The unit is the smaller power, and the other is its square.
    let (unit, square) = match &powers[..] {
        [one @ Expr::Log { .. }] => (one.clone(), None),
        [a @ Expr::Exp(base, up), b @ Expr::Exp(other, down)] if base == other => {
            let rate = |e: &Expr| poly_of(e).filter(|p| p.len() == 2 && p[0].is_zero()).map(|p| p[1]);
            let (p, q) = (rate(up)?, rate(down)?);
            let two = Rational::from_int(2);
            if q.times(two)? == p {
                (b.clone(), Some(a.clone()))
            } else if p.times(two)? == q {
                (a.clone(), Some(b.clone()))
            } else {
                return None;
            }
        }
        _ => return None,
    };
    let plain = swap(left, &unit, square.as_ref());
    let poly = poly_of(&plain)?;
    if poly.len() != 3 || places(&plain) != powers_used(left) {
        return None;
    }
    let mut p = poly;
    p[0] = p[0].minus(*far)?;
    let (low, high) = quad_roots(&p)?;
    let name = dressed(&unit);
    if !far.is_zero() {
        let moved = Expr::Sub(Box::new(left.clone()), Box::new(Expr::Number(*far)));
        steps.push(Step::new(format!("{} = 0", dressed(&moved)), "Bring everything to one side."));
    }
    if low.denom() != 1 || high.denom() != 1 {
        return None;
    }
    let front = match p[2] {
        a if a == Rational::ONE => String::new(),
        a => rat_text(a),
    };
    let factor = |r: Rational| -> Option<String> {
        Some(match r.numer() {
            0 => name.clone(),
            n if n < 0 => format!("({name} + {})", rat_text(size(r)?)),
            _ => format!("({name} - {})", rat_text(r)),
        })
    };
    let line = if low == high { format!("{front}{}^2 = 0", factor(low)?) } else { format!("{front}{}{} = 0", factor(low)?, factor(high)?) };
    steps.push(Step::new(line, format!("Factor, with {name} as the unknown.")));
    let grows = matches!(unit, Expr::Exp(..));
    let mut roots = vec![low, high];
    roots.dedup();
    let kept: Vec<Rational> = roots.iter().copied().filter(|r| !grows || r.numer() > 0).collect();
    let why = if kept.len() < roots.len() { format!("One of the factors must be zero, and {name} is always above 0.") } else { "One of the factors must be zero.".to_string() };
    steps.push(Step::new(joined(&kept.iter().map(|r| format!("{name} = {}", rat_text(*r))).collect::<Vec<_>>()), why));
    if let [only] = kept[..] {
        return uncover(&unit, Value::Exact(only), steps).map(|answer| vec![answer]);
    }
    kept.into_iter().map(|r| uncover(&unit, Value::Exact(r), &mut Vec::new())).collect()
}

/// How many exponentials and logarithms the expression is written with.
fn powers_used(e: &Expr) -> usize {
    let mut n = 0;
    walk(e, &mut |part| n += usize::from(matches!(part, Expr::Exp(..) | Expr::Log { .. })));
    n
}

/// `e` with `unit` written as `x`, and its square as `x^2`.
fn swap(e: &Expr, unit: &Expr, square: Option<&Expr>) -> Expr {
    if e == unit {
        return Expr::X;
    }
    if Some(e) == square {
        return Expr::Pow(Box::new(Expr::X), 2);
    }
    let go = |e: &Expr| Box::new(swap(e, unit, square));
    match e {
        Expr::Neg(a) => Expr::Neg(go(a)),
        Expr::Add(a, b) => Expr::Add(go(a), go(b)),
        Expr::Sub(a, b) => Expr::Sub(go(a), go(b)),
        Expr::Mul(a, b) => Expr::Mul(go(a), go(b)),
        Expr::Pow(a, n) => Expr::Pow(go(a), *n),
        // A bare `x` beside the logarithm is not the unit.
        Expr::X => Expr::Sqrt(Box::new(Expr::X)),
        other => other.clone(),
    }
}

/// How many times the unknown is written.
fn places(e: &Expr) -> usize {
    let mut n = 0;
    walk(e, &mut |part| n += usize::from(matches!(part, Expr::X)));
    n
}

fn walk(e: &Expr, see: &mut impl FnMut(&Expr)) {
    see(e);
    match e {
        Expr::Neg(a) | Expr::Pow(a, _) | Expr::Sqrt(a) | Expr::Abs(a) => walk(a, see),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) | Expr::Exp(a, b) => {
            walk(a, see);
            walk(b, see);
        }
        Expr::Log { base, arg } => {
            walk(base, see);
            walk(arg, see);
        }
        // Nothing here solves through a trig function: two places refuses it.
        Expr::Number(_) | Expr::Pi | Expr::E | Expr::X => {}
        _ => {
            see(&Expr::X);
            see(&Expr::X);
        }
    }
}

/// Undoes what was done to the one `x` in `left`, from the outside in.
fn uncover(left: &Expr, value: Value, steps: &mut Vec<Step>) -> Option<Value> {
    let (mut left, mut value) = (left.clone(), value);
    for _ in 0..12 {
        if left == Expr::X {
            return Some(value);
        }
        let (inner, next, why) = undo(&left, &value)?;
        steps.push(Step::new(format!("{} = {}", dressed(&inner), next.text()), why));
        (left, value) = (inner, next);
    }
    None
}

/// One move: what is left of `left`, the other side after it, and its words.
fn undo(left: &Expr, value: &Value) -> Option<(Expr, Value, String)> {
    let constant = |e: &Expr| if e.names_x() { None } else { e.constant() };
    Some(match left {
        Expr::X => return None,
        Expr::Neg(a) => ((**a).clone(), value.over(Rational::ONE.negated()?)?, "Multiply both sides by -1.".to_string()),
        Expr::Add(a, b) => {
            let (kept, gone) = if let Some(k) = constant(b) { (a, k) } else { (b, constant(a)?) };
            ((**kept).clone(), value.plus(gone.negated()?)?, taken(gone)?)
        }
        Expr::Sub(a, b) => {
            if let Some(k) = constant(b) {
                ((**a).clone(), value.plus(k)?, taken(k.negated()?)?)
            } else {
                // `1 - ln(x) = 0` is `ln(x) = 1`, in one move.
                let k = constant(a)?;
                let why = if *value == Value::Exact(Rational::ZERO) {
                    format!("Add {} to both sides.", dressed(b))
                } else {
                    format!("Move {} to one side and the rest to the other.", dressed(b))
                };
                ((**b).clone(), value.taken_from(k)?, why)
            }
        }
        Expr::Mul(a, b) => {
            let (kept, k) = if let Some(k) = constant(a) { (b, k) } else { (a, constant(b)?) };
            ((**kept).clone(), value.over(k)?, divided(k))
        }
        Expr::Div(a, b) => {
            let k = constant(b)?;
            ((**a).clone(), value.over(Rational::ONE.over(k)?)?, format!("Multiply both sides by {}.", rat_text(k)))
        }
        // Only zero squares to zero; any other square has two roots.
        Expr::Pow(a, n) if *n > 0 && *value == Value::Exact(Rational::ZERO) => ((**a).clone(), value.clone(), "Only zero has a power that is zero.".to_string()),
        Expr::Log { base, arg } => {
            let up = value.text();
            let boxed = if up.chars().all(|c| c.is_ascii_digit()) { up.clone() } else { format!("({up})") };
            let (value, why) = match &**base {
                Expr::E => (
                    match &value {
                        Value::Exact(r) if r.is_zero() => Value::Exact(Rational::ONE),
                        Value::Exact(r) if *r == Rational::ONE => Value::Closed("e".into(), false),
                        _ => Value::Closed(format!("e^{boxed}"), false),
                    },
                    "Raise e to both sides to undo ln.".to_string(),
                ),
                base => {
                    let b = base.constant()?;
                    let Value::Exact(r) = *value else { return None };
                    let whole = (r.denom() == 1).then(|| i32::try_from(r.numer()).ok()).flatten();
                    let value = match whole {
                        Some(n) => Value::Exact(b.pow(n)?),
                        None => Value::Closed(format!("{}^{boxed}", rat_text(b)), false),
                    };
                    (value, format!("Raise {} to both sides to undo the logarithm.", rat_text(b)))
                }
            };
            ((**arg).clone(), value, why)
        }
        Expr::Exp(base, up) => {
            let Value::Exact(r) = *value else { return None };
            if r.numer() <= 0 {
                return None;
            }
            match &**base {
                Expr::E => {
                    let (value, why) = match (r.numer(), r.denom()) {
                        (1, 1) => (Value::Exact(Rational::ZERO), "Take ln of both sides.".to_string()),
                        (1, n) => (Value::Closed(format!("-ln({n})"), false), format!("Take ln of both sides: ln(1/{n}) is -ln({n}).")),
                        _ => (Value::Closed(format!("ln({})", rat_text(r)), false), "Take ln of both sides.".to_string()),
                    };
                    ((**up).clone(), value, why)
                }
                base => {
                    let b = base.constant()?;
                    let whole = (-12..=24).find(|n| b.pow(*n) == Some(r));
                    match whole {
                        Some(n) => {
                            let (b, n) = (rat_text(b), rat_text(Rational::from_int(n.into())));
                            ((**up).clone(), Value::Exact(Rational::from_int(n.parse().ok()?)), format!("{} is {b} to the power {n}.", rat_text(r)))
                        }
                        None => (
                            (**up).clone(),
                            Value::Closed(format!("ln({})/ln({})", rat_text(r), rat_text(b)), false),
                            format!("Take ln of both sides and divide by ln({}).", rat_text(b)),
                        ),
                    }
                }
            }
        }
        _ => return None,
    })
}

/// What taking `c` away from both sides is called.
fn taken(c: Rational) -> Option<String> {
    let text = rat_text(size(c)?);
    Some(if c.numer() < 0 { format!("Add {text} to both sides.") } else { format!("Subtract {text} from both sides.") })
}

fn divided(k: Rational) -> String {
    if k.numer().unsigned_abs() == 1 && k.denom() != 1 {
        format!("Multiply both sides by {}.", Rational::ONE.over(k).map(rat_text).unwrap_or_default())
    } else {
        format!("Divide both sides by {}.", rat_text(k))
    }
}
