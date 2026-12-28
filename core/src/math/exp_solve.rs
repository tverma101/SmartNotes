//! Equations with an exponential or a logarithm, solved by factoring:
//! `(1-x)e^(-x) = 0`, `2x ln(x) + x = 0`, `e^(2x) = 9`.
//!
//! Every root is kept exact, as a polynomial's roots or as a closed value
//! such as `e^(-1/2)`. Two lines are compared by those roots. A written root
//! is called wrong only when interval arithmetic proves it is none of the
//! true ones; anything else stays grey.

use super::definite::{expr_rounds_to, misses, span, valueless, Span};
use super::exp_log::{
    constant_log_text, exp_written_defined_at, exp_written_everywhere, polynomial_text, symbolic_as_rational, symbolic_form, ExpAtom, LogAtom, LogScalar, Symbolic, Term,
};
use super::*;

/// The exact roots of one line.
struct Roots {
    /// Its real roots are the roots that a polynomial gives.
    poly: Polynomial,
    /// The others, as closed values.
    exact: Vec<Expr>,
    /// Decimals written as a root, as the line has them.
    decimals: Vec<String>,
}

impl Roots {
    fn none() -> Self {
        Roots { poly: Polynomial::constant(Rational::ONE), exact: Vec::new(), decimals: Vec::new() }
    }

    fn join(&mut self, other: Roots) -> Option<()> {
        self.poly = self.poly.mul(&other.poly).ok()?;
        for root in other.exact {
            self.add(root);
        }
        self.decimals.extend(other.decimals);
        Some(())
    }

    fn add(&mut self, root: Expr) {
        if !self.exact.iter().any(|seen| same(seen, &root)) {
            self.exact.push(root);
        }
    }
}

fn special(line: &str) -> bool {
    line.contains("ln") || line.contains("log") || line.contains('e') || line.contains("^x") || line.contains("^(")
}

/// Whether the line is an equation with an exponential, a logarithm or a root that still has its
/// one unknown to solve for, rather than a relation or a given value.
pub(crate) fn solves_alone(line: &str) -> bool {
    (special(line) || line.contains("sqrt"))
        && split_exact_equality(line).is_some_and(|(l, r)| ![l, r].iter().any(|side| side.trim().chars().count() == 1 && side.trim().chars().all(char::is_alphabetic)))
        && one_letter(line).is_some_and(|line| solve(&line).is_some())
}

/// Whether this lane has an answer for the step.
pub(crate) fn solves(previous: &str, current: &str) -> bool {
    (special(previous) || previous.contains("sqrt"))
        && match (one_letter(previous), one_letter(current)) {
            (Some(a), Some(b)) => matches!(check(&a, &b), Some(Step::Right | Step::Wrong { .. } | Step::Unsupported(StepError::IncompleteSolutions | StepError::ExtraSolutions | StepError::Rounded))),
            _ => false,
        }
}

/// The line with its unknown written `x`, or None when it has more than one.
fn one_letter(line: &str) -> Option<String> {
    let name = |word: &str| matches!(word, "ln" | "log" | "or" | "sqrt" | "pi");
    let mut unknown = None;
    for c in line.split(|c: char| !c.is_alphabetic()).filter(|word| !name(word)).flat_map(str::chars).filter(|c| *c != 'e') {
        if !c.is_ascii_alphabetic() || unknown.is_some_and(|seen| seen != c) {
            return None;
        }
        unknown = Some(c);
    }
    let Some(letter) = unknown.filter(|letter| *letter != 'x') else { return Some(line.to_string()) };
    let mut out = String::with_capacity(line.len());
    for piece in line.split_inclusive(|c: char| !c.is_alphabetic()) {
        let word = piece.trim_end_matches(|c: char| !c.is_alphabetic());
        if name(word) {
            out.push_str(piece);
        } else {
            out.extend(piece.chars().map(|c| if c == letter { 'x' } else { c }));
        }
    }
    Some(out)
}

/// Judges `current` against `previous` by their roots, or None when either
/// line is not an equation this lane solves.
pub(super) fn check(previous: &str, current: &str) -> Option<Step> {
    // A written root, as in `x = sqrt(3)` under `x^2 = 2`, is tried exactly.
    if current.contains("sqrt") || current.contains("^(") {
        if let Some(step) = written_roots(previous, current) {
            return Some(step);
        }
    }
    if !special(previous) && !special(current) && !previous.contains("sqrt") {
        return None;
    }
    weigh(previous, current)
}

/// `x = 1 or x = 1 + sqrt(2) or x = 1 - sqrt(2)` under a polynomial
/// equation of any degree: each written root is tried by its least
/// polynomial, and their number is compared with the number of real roots.
fn written_roots(previous: &str, current: &str) -> Option<Step> {
    let before = solve(previous).filter(|roots| roots.exact.is_empty() && roots.decimals.is_empty() && !roots.poly.is_constant())?;
    let mut seen: Vec<Span> = Vec::new();
    for piece in split_disjunction(current).ok()? {
        let (left, right) = split_exact_equality(piece)?;
        let written = match (parse(left).ok()?, parse(right).ok()?) {
            (Expr::X, value) | (value, Expr::X) => value,
            _ => return None,
        };
        let here = span(&written, Span::at(0.0))?;
        // A polynomial the written value is a zero of.
        let least = match quadratic_number(&written) {
            Some((a, b, _)) if b.is_zero() => Polynomial::trimmed(vec![a.negated()?, Rational::ONE]),
            Some((a, b, n)) => {
                let norm = a.times(a)?.minus(b.times(b)?.times(Rational::from_int(n))?)?;
                Polynomial::trimmed(vec![norm, a.times(Rational::from_int(-2))?, Rational::ONE])
            }
            None => {
                let (front, inside, root) = whole_root(&written)?;
                let power = (0..root).try_fold(Rational::ONE, |out, _| out.times(front))?.times(inside)?;
                let mut least = vec![Rational::ZERO; root as usize + 1];
                (least[0], least[root as usize]) = (power.negated()?, Rational::ONE);
                Polynomial::trimmed(least)
            }
        };
        if before.poly.div_rem(&least).ok()?.1.is_zero() {
            // `4^(1/6)` is `2^(1/3)` again.
            if seen.iter().all(|other| other.apart(here)) {
                seen.push(here);
            }
        } else if quadratic_number(&written).is_none() && !misses(&before.poly, here) {
            return None;
        } else {
            return Some(Step::Wrong {
                counterexample: Counterexample::quadratic(AlgebraicEvidence::Root { at: crate::insight::render_nice(&written)?, missing: false }),
            });
        }
    }
    Some(if before.poly.real_roots().ok()? == seen.len() { Step::Right } else { Step::Unsupported(StepError::IncompleteSolutions) })
}

/// `3*2^(1/3)/2` as `(3/2, 2, 3)`: a number times a third or higher root.
fn whole_root(e: &Expr) -> Option<(Rational, Rational, u32)> {
    match e {
        Expr::Neg(a) => whole_root(a).and_then(|(k, c, n)| Some((k.negated()?, c, n))),
        Expr::Mul(a, b) => match (a.constant(), b.constant()) {
            (Some(by), _) => whole_root(b).and_then(|(k, c, n)| Some((k.times(by)?, c, n))),
            (_, Some(by)) => whole_root(a).and_then(|(k, c, n)| Some((k.times(by)?, c, n))),
            _ => None,
        },
        Expr::Div(a, b) => {
            let by = b.constant().filter(|by| !by.is_zero())?;
            whole_root(a).and_then(|(k, c, n)| Some((k.over(by)?, c, n)))
        }
        Expr::Exp(base, by) => {
            let (base, by) = (base.constant().filter(|c| c.numer() > 0)?, by.constant()?);
            let (times, root) = (by.numer(), u32::try_from(by.denom()).ok().filter(|n| (2..=8).contains(n))?);
            let power = (0..u32::try_from(times.unsigned_abs()).ok().filter(|n| (1..=8).contains(n))?).try_fold(Rational::ONE, |out, _| out.times(base))?;
            Some((Rational::ONE, if times < 0 { Rational::ONE.over(power)? } else { power }, root))
        }
        _ => None,
    }
}

/// Every real answer of an equation in one letter, as closed values, or None
/// when one of them has no closed value here.
pub(crate) fn closed_roots(line: &str) -> Option<Vec<Expr>> {
    let Roots { poly, exact, decimals } = solve(&one_letter(line)?)?;
    let mut out = real_numbers(&poly)?;
    out.extend(exact);
    decimals.is_empty().then_some(out)
}

/// A closed value as `a + b sqrt(n)`, with `n` free of squares.
fn quadratic_number(e: &Expr) -> Option<(Rational, Rational, i128)> {
    let plain = |a: Rational| (a, Rational::ZERO, 1);
    let both = |a: &Expr, b: &Expr| Some((quadratic_number(a)?, quadratic_number(b)?));
    let field = |p: (Rational, Rational, i128), q: (Rational, Rational, i128)| {
        if p.1.is_zero() { Some(q.2) } else { (q.1.is_zero() || p.2 == q.2).then_some(p.2) }
    };
    let tidy = |a: Rational, b: Rational, n: i128| if b.is_zero() { plain(a) } else { (a, b, n) };
    let times = |p: (Rational, Rational, i128), q: (Rational, Rational, i128)| {
        let n = field(p, q)?;
        let a = p.0.times(q.0)?.plus(p.1.times(q.1)?.times(Rational::from_int(n))?)?;
        Some(tidy(a, p.0.times(q.1)?.plus(p.1.times(q.0)?)?, n))
    };
    match e {
        Expr::Number(value) => Some(plain(*value)),
        Expr::Neg(a) => times(plain(Rational::from_int(-1)), quadratic_number(a)?),
        Expr::Add(a, b) => {
            let (p, q) = both(a, b)?;
            Some(tidy(p.0.plus(q.0)?, p.1.plus(q.1)?, field(p, q)?))
        }
        Expr::Sub(a, b) => {
            let (p, q) = both(a, b)?;
            Some(tidy(p.0.minus(q.0)?, p.1.minus(q.1)?, field(p, q)?))
        }
        Expr::Mul(a, b) => both(a, b).and_then(|(p, q)| times(p, q)),
        Expr::Div(a, b) => {
            let (p, q) = both(a, b)?;
            // Over the norm, which is zero only when `q` is.
            let norm = q.0.times(q.0)?.minus(q.1.times(q.1)?.times(Rational::from_int(q.2))?)?;
            times(p, (q.0.over(norm)?, q.1.negated()?.over(norm)?, q.2))
        }
        Expr::Pow(a, by) => {
            let base = quadratic_number(a)?;
            (0..u32::try_from(*by).ok().filter(|by| (1..=8).contains(by))?).try_fold(plain(Rational::ONE), |out, _| times(out, base))
        }
        Expr::Sqrt(a) => {
            let inside = a.constant().filter(|v| v.numer() >= 0)?;
            let mut rest = inside.numer().checked_mul(inside.denom()).filter(|n| *n <= 100_000_000)?;
            let (mut out, mut k) = (1i128, 2i128);
            while k * k <= rest {
                if rest % (k * k) == 0 {
                    rest /= k * k;
                    out *= k;
                } else {
                    k += 1;
                }
            }
            let front = Rational::new(out, inside.denom())?;
            Some(match rest {
                0 => plain(Rational::ZERO),
                1 => plain(front),
                n => (Rational::ZERO, front, n),
            })
        }
        _ => None,
    }
}

fn weigh(previous: &str, current: &str) -> Option<Step> {
    let before = solve(previous)?;
    let rooted = |after: &Roots| before.exact.is_empty() && after.exact.iter().any(Expr::contains_sqrt);
    let Some(after) = solve(current).filter(|after| !rooted(after)) else {
        // With the exponential gone, the rest is a polynomial's business.
        if !before.exact.is_empty() || before.poly.is_constant() {
            return None;
        }
        return match check::check_step_as_written(&format!("{} = 0", polynomial_text(&before.poly)), current) {
            Step::Unsupported(_) => None,
            step => Some(step),
        };
    };
    let value = |e: &Expr| span(e, Span::at(0.0));

    // A root the line above does not have.
    let shared = before.poly.gcd_poly(&after.poly).ok()?;
    let extra = after.poly.div_exact(&shared).ok()?;
    if extra.real_roots().ok()? > 0 {
        let far = |at: Rational| {
            let here = value(&Expr::Number(at));
            before.exact.iter().all(|root| matches!((here, value(root)), (Some(a), Some(b)) if a.apart(b)))
        };
        let Some(at) = rational_roots(&extra).ok()?.into_iter().find(|at| far(*at)) else {
            // Both sides squared, as in `4x^2 = x^2 + 1`: every root is kept
            // and more have come in.
            let kept = |root: &Expr| nothing(&put(&polynomial_expr(&after.poly), root, false));
            if pending(current) && extra.real_roots().ok()? > before.exact.len() && before.poly.div_exact(&shared).ok()?.real_roots().ok()? == 0 && before.exact.iter().all(kept) {
                return Some(Step::Unsupported(StepError::ExtraSolutions));
            }
            return Some(Step::Unsupported(StepError::NoCounterexample));
        };
        // A root of the line above that is certainly gone.
        let lost = |root: &Expr| value(root).is_some_and(|here| misses(&after.poly, here) && after.exact.iter().all(|seen| value(seen).is_some_and(|seen| seen.apart(here))));
        let kept = before.poly.div_exact(&shared).ok()?.real_roots().ok()? == 0 && !before.exact.iter().any(lost);
        if pending(current) && kept && comes_in(previous, current, &Expr::Number(at)) {
            // `x = 0 or ln(x) = 0` under `x ln(x) = 0`, and two logarithms
            // joined into one: a root still to be thrown out, not an answer.
            return Some(Step::Unsupported(StepError::ExtraSolutions));
        }
        if after.decimals.iter().any(|text| before.exact.iter().any(|root| expr_rounds_to(root, text))) {
            return Some(Step::Unsupported(StepError::Rounded));
        }
        return Some(Step::Wrong {
            counterexample: Counterexample::quadratic(AlgebraicEvidence::Point { at: Surd::of_rational(at), missing: false }),
        });
    }
    let mut unsure = false;
    for root in &after.exact {
        if before.exact.iter().any(|seen| same(seen, root)) {
            continue;
        }
        let here = value(root)?;
        let apart = misses(&before.poly, here) && before.exact.iter().all(|seen| value(seen).is_some_and(|seen| seen.apart(here)));
        if !apart {
            unsure = true;
            continue;
        }
        return Some(Step::Wrong {
            counterexample: Counterexample::quadratic(AlgebraicEvidence::Root { at: crate::insight::render_nice(root)?, missing: false }),
        });
    }
    if unsure {
        return Some(Step::Unsupported(StepError::NoCounterexample));
    }
    // A line with no root at all has none of them.
    if after.exact.is_empty() && after.poly.real_roots().ok()? == 0 {
        let Some(gone) = real_numbers(&before.poly)?.into_iter().chain(before.exact).next() else { return Some(Step::Right) };
        return Some(Step::Wrong {
            counterexample: Counterexample::quadratic(match gone.constant() {
                Some(at) => AlgebraicEvidence::Point { at: Surd::of_rational(at), missing: true },
                None => AlgebraicEvidence::Root { at: constant_log_text(&gone).or_else(|| crate::insight::render_nice(&gone))?, missing: true },
            }),
        });
    }
    let missing = before.poly.div_exact(&shared).ok()?.real_roots().ok()? > 0
        || before.exact.iter().any(|root| !after.exact.iter().any(|seen| same(seen, root)));
    Some(if missing { Step::Unsupported(StepError::IncompleteSolutions) } else { Step::Right })
}

/// Whether the line still has an equation to solve, not only answers.
fn pending(line: &str) -> bool {
    split_disjunction(line).is_ok_and(|pieces| {
        pieces.iter().any(|piece| split_exact_equality(piece).is_some_and(|(l, r)| l.trim() != "x" && r.trim() != "x"))
    })
}

/// Whether every root of `current` solves `previous` or came in by a step that
/// may add one.
pub(super) fn all_come_in(previous: &str, current: &str) -> bool {
    let Ok(LineSet::Equation(list)) = parse_relation_line(current) else { return false };
    !list.everything && real_numbers(&list.roots).is_some_and(|roots| roots.iter().all(|at| comes_in(previous, current, at)))
}

/// Whether the one equation in `previous` has no value at `at`, as after
/// clearing a fraction or joining logarithms, or holds there with another sign
/// on one of its square roots, as after squaring. Squaring leaves fewer roots:
/// `sqrt(x) = 3` under `2sqrt(x) = -6` only lost a sign. Unsure is yes.
fn comes_in(previous: &str, current: &str, at: &Expr) -> bool {
    let Some((Ok(l), Ok(r))) = split_exact_equality(previous).map(|(l, r)| (parse(l), parse(r))) else { return false };
    let Some([at, _]) = values(at, 0.0, false).and_then(|values| values.first().copied()) else { return true };
    let squared = square_roots(current) < square_roots(previous);
    let (Some(l), Some(r)) = (values(&l, at, squared), values(&r, at, squared)) else { return true };
    l.iter().any(|l| r.iter().any(|r| {
        (l[0] - r[0]).hypot(l[1] - r[1]) <= 1e-6 * (1.0 + l[0].hypot(l[1]) + r[0].hypot(r[1]))
    }))
}

/// How many different square roots a line writes.
fn square_roots(line: &str) -> usize {
    let mut found: Vec<&str> = line.split("sqrt").skip(1).map(|rest| {
        let mut depth = 0;
        let end = rest.find(|c| {
            depth += i32::from(c == '(') - i32::from(c == ')');
            depth <= 0
        });
        &rest[..end.unwrap_or(rest.len())]
    }).collect();
    found.sort_unstable();
    found.dedup();
    found.len()
}

/// The value `expr` has at `x = at`, or with `signs` every value as its square
/// roots and bars take either sign, as complex numbers so that the root of a
/// negative is one too, or None where it has none or too many.
fn values(expr: &Expr, at: f64, signs: bool) -> Option<Vec<[f64; 2]>> {
    let times = |a: [f64; 2], b: [f64; 2]| [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
    let under = |a: [f64; 2]| {
        let size = a[0].hypot(a[1]);
        (size > 1e-12).then(|| [a[0] / size / size, -a[1] / size / size])
    };
    let real = |v: &[f64; 2]| (v[1] == 0.0).then_some(v[0]);
    let each = |a: &Expr, f: &dyn Fn([f64; 2]) -> Option<[f64; 2]>| values(a, at, signs)?.into_iter().map(f).collect::<Option<Vec<_>>>();
    let both = |a: &Expr, b: &Expr, f: &dyn Fn([f64; 2], [f64; 2]) -> Option<[f64; 2]>| {
        let (a, b) = (values(a, at, signs)?, values(b, at, signs)?);
        a.iter().flat_map(|a| b.iter().map(|b| f(*a, *b))).collect::<Option<Vec<_>>>()
    };
    let signed = |values: Vec<[f64; 2]>| values.into_iter().flat_map(|v| [Some(v), signs.then_some([-v[0], -v[1]])]).flatten().collect::<Vec<_>>();
    match expr {
        Expr::Number(value) => Some(vec![[value.numer() as f64 / value.denom() as f64, 0.0]]),
        Expr::X => Some(vec![[at, 0.0]]),
        Expr::E => Some(vec![[std::f64::consts::E, 0.0]]),
        Expr::Pi => Some(vec![[std::f64::consts::PI, 0.0]]),
        Expr::Neg(a) => each(a, &|v| Some([-v[0], -v[1]])),
        Expr::Add(a, b) => both(a, b, &|a, b| Some([a[0] + b[0], a[1] + b[1]])),
        Expr::Sub(a, b) => both(a, b, &|a, b| Some([a[0] - b[0], a[1] - b[1]])),
        Expr::Mul(a, b) => both(a, b, &|a, b| Some(times(a, b))),
        Expr::Div(a, b) => both(a, b, &|a, b| Some(times(a, under(b)?))),
        Expr::Pow(a, by) if by.unsigned_abs() <= 64 => each(a, &|v| {
            let v = if *by > 0 { v } else { under(v)? };
            Some((0..by.unsigned_abs()).fold([1.0, 0.0], |out, _| times(out, v)))
        }),
        Expr::Sqrt(a) => each(a, &|v| {
            let v = real(&v)?;
            Some(if v < 0.0 { [0.0, (-v).sqrt()] } else { [v.sqrt(), 0.0] })
        })
        .map(signed),
        Expr::Abs(a) => each(a, &|v| real(&v).map(|_| v)).map(signed),
        Expr::Log { base, arg } => both(base, arg, &|base, arg| {
            let (base, arg) = (real(&base)?, real(&arg)?);
            (base > 0.0 && base != 1.0 && arg > 1e-12).then(|| [arg.ln() / base.ln(), 0.0])
        }),
        Expr::Exp(base, by) => both(base, by, &|base, by| Some([real(&base).filter(|v| *v > 0.0)?.powf(real(&by)?), 0.0])),
        _ => None,
    }
    .filter(|values| values.len() <= 64 && values.iter().flatten().all(|v| v.is_finite()))
}

/// Whether two closed values are proven equal.
fn same(a: &Expr, b: &Expr) -> bool {
    if let (Some(a), Some(b)) = (quadratic_number(a), quadratic_number(b)) {
        return a == b;
    }
    symbolic_form(&Expr::Sub(Box::new(a.clone()), Box::new(b.clone()))).is_ok_and(|d| d.terms.is_empty())
}

fn solve(line: &str) -> Option<Roots> {
    let mut out = Roots::none();
    for piece in split_disjunction(line).ok()? {
        let (left, right) = split_exact_equality(piece)?;
        let (l, r) = (powers(&parse(left).ok()?), powers(&parse(right).ok()?));
        // `ln|x|` folds to `ln(x)` below, which would drop its negative root.
        if l.contains_abs() || r.contains_abs() {
            return None;
        }
        let solved = match (&l, &r) {
            (Expr::X, value) if !value.names_x() => stated(value, right)?,
            (value, Expr::X) if !value.names_x() => stated(value, left)?,
            _ if l.names_x() || r.names_x() => equation(&l, &r)?,
            _ => return None,
        };
        out.join(solved)?;
    }
    out.poly = out.poly.squarefree().ok()?;
    Some(out)
}

/// `x = value`.
fn stated(value: &Expr, text: &str) -> Option<Roots> {
    let mut out = Roots::none();
    // A root of a number, such as `sqrt(3)`, has no symbolic form, but it
    // can still be told apart from the true ones.
    let form = symbolic_form(value).ok();
    if form.is_none() && !value.contains_sqrt() {
        return None;
    }
    match form.and_then(|form| symbolic_as_rational(&form)) {
        Some(number) => {
            out.poly = Polynomial::from_expr(&Expr::Sub(Box::new(Expr::X), Box::new(Expr::Number(constant(&number)?)))).ok()?;
            if text.contains('.') {
                out.decimals.push(text.trim().to_string());
            }
        }
        None => {
            span(value, Span::at(0.0))?;
            out.exact.push(value.clone());
        }
    }
    Some(out)
}

/// `sqrt(e)` and `sqrt(e^3)` as powers of `e`.
fn powers(expr: &Expr) -> Expr {
    let boxed = |e: &Expr| Box::new(powers(e));
    match expr {
        Expr::Sqrt(inner) => {
            let half = |by: Expr| Expr::Exp(Box::new(Expr::E), Box::new(Expr::Div(Box::new(by), Box::new(Expr::Number(Rational::from_int(2))))));
            match inner.as_ref() {
                Expr::E => half(Expr::Number(Rational::ONE)),
                Expr::Pow(base, by) if **base == Expr::E => half(Expr::Number(Rational::from_int(i128::from(*by)))),
                Expr::Exp(base, by) if **base == Expr::E => half((**by).clone()),
                _ => expr.clone(),
            }
        }
        Expr::Neg(a) => Expr::Neg(boxed(a)),
        Expr::Add(a, b) => Expr::Add(boxed(a), boxed(b)),
        Expr::Sub(a, b) => Expr::Sub(boxed(a), boxed(b)),
        Expr::Mul(a, b) => Expr::Mul(boxed(a), boxed(b)),
        Expr::Div(a, b) => Expr::Div(boxed(a), boxed(b)),
        _ => expr.clone(),
    }
}

fn equation(left: &Expr, right: &Expr) -> Option<Roots> {
    let zero = |e: &Expr| e.constant().is_some_and(Rational::is_zero);
    // `e^(x^2 - 1) = 1` exactly where the power is zero.
    if let (Expr::Exp(base, by), Some(Rational::ONE)) = if left.names_x() { (left, right.constant()) } else { (right, left.constant()) } {
        if **base == Expr::E && !by.has_hidden_domain() {
            if let Ok(poly) = Polynomial::from_expr(by) {
                return Some(Roots { poly, ..Roots::none() });
            }
        }
    }
    let whole = Expr::Sub(Box::new(left.clone()), Box::new(right.clone()));
    if whole.contains_sqrt() {
        return radical(&whole);
    }
    let mut factors = Vec::new();
    match (zero(left), zero(right)) {
        (_, true) => top_factors(left, &mut factors),
        (true, _) => top_factors(right, &mut factors),
        _ => factors.push(whole.clone()),
    }
    let mut found = Roots::none();
    for factor in &factors {
        found.join(factor_roots(factor)?)?;
    }
    // A zero of one factor is a root only where the whole line has a value.
    let poly = found.poly.squarefree().ok()?;
    let masked = mask(&whole).map(|(masked, _)| masked);
    let everywhere = masked.as_ref().and_then(exp_written_everywhere);
    let poly = if everywhere == Some(true) || poly.real_roots().ok()? == 0 {
        poly
    } else {
        let mut kept = poly.clone();
        for root in real_numbers(&poly)? {
            let Some(at) = root.constant() else {
                // An irrational root leaves with its twin, so it must stay.
                span(&whole, span(&root, Span::at(0.0))?)?;
                continue;
            };
            let here = match (&masked, everywhere) {
                (Some(masked), Some(_)) => exp_written_defined_at(masked, at),
                // A square root below the line: its value there says it.
                _ => {
                    let point = Span::at(at.numer() as f64 / at.denom() as f64);
                    let point = if at.denom() == 1 { point } else { span(&Expr::Number(at), Span::at(0.0))? };
                    match span(&whole, point) {
                        Some(_) => true,
                        None if valueless(&whole, point) => false,
                        None => return None,
                    }
                }
            };
            if !here {
                kept = kept.div_exact(&Polynomial::trimmed(vec![at.negated()?, Rational::ONE])).ok()?;
            }
        }
        kept
    };
    for root in &found.exact {
        span(&whole, span(root, Span::at(0.0))?)?;
    }
    Some(Roots { poly, ..found })
}

/// `(a + b s)/d`, with `s` the one square root the line is written with.
#[derive(Clone)]
struct WithRoot {
    a: Polynomial,
    b: Polynomial,
    d: Polynomial,
}

/// `expr` as `(a + b sqrt(u))/d`, written `(a, b, d, u)` in lowest terms, when it
/// has at most one square root. With none, `u` is zero.
pub(crate) fn one_root(expr: &Expr) -> Option<(Polynomial, Polynomial, Polynomial, Polynomial)> {
    let mut under = None;
    let WithRoot { a, b, d } = with_root(expr, &mut under)?;
    let shared = a.gcd_poly(&b).ok()?.gcd_poly(&d).ok()?;
    Some((a.div_exact(&shared).ok()?, b.div_exact(&shared).ok()?, d.div_exact(&shared).ok()?, under.unwrap_or_else(|| Polynomial::constant(Rational::ZERO))))
}

/// Reads `expr` over `s = sqrt(u)`, finding `u` on the way.
fn with_root(expr: &Expr, under: &mut Option<Polynomial>) -> Option<WithRoot> {
    let zero = || Polynomial::constant(Rational::ZERO);
    let one = || Polynomial::constant(Rational::ONE);
    let times = |p: WithRoot, q: WithRoot, under: &Option<Polynomial>| -> Option<WithRoot> {
        let both = p.b.mul(&q.b).ok()?;
        let square = if both.is_zero() { zero() } else { both.mul(under.as_ref()?).ok()? };
        Some(WithRoot {
            a: p.a.mul(&q.a).ok()?.add(&square).ok()?,
            b: p.a.mul(&q.b).ok()?.add(&p.b.mul(&q.a).ok()?).ok()?,
            d: p.d.mul(&q.d).ok()?,
        })
    };
    let sum = |p: WithRoot, q: WithRoot| -> Option<WithRoot> {
        if p.d == q.d {
            return Some(WithRoot { a: p.a.add(&q.a).ok()?, b: p.b.add(&q.b).ok()?, d: p.d });
        }
        Some(WithRoot {
            a: p.a.mul(&q.d).ok()?.add(&q.a.mul(&p.d).ok()?).ok()?,
            b: p.b.mul(&q.d).ok()?.add(&q.b.mul(&p.d).ok()?).ok()?,
            d: p.d.mul(&q.d).ok()?,
        })
    };
    let minus = |p: WithRoot| -> Option<WithRoot> {
        let less = Polynomial::constant(Rational::from_int(-1));
        Some(WithRoot { a: p.a.mul(&less).ok()?, b: p.b.mul(&less).ok()?, d: p.d })
    };
    match expr {
        Expr::Number(value) => Some(WithRoot { a: Polynomial::constant(*value), b: zero(), d: one() }),
        Expr::X => Some(WithRoot { a: Polynomial::trimmed(vec![Rational::ZERO, Rational::ONE]), b: zero(), d: one() }),
        Expr::Neg(a) => minus(with_root(a, under)?),
        Expr::Add(a, b) => {
            let (p, q) = (with_root(a, under)?, with_root(b, under)?);
            sum(p, q)
        }
        Expr::Sub(a, b) => {
            let (p, q) = (with_root(a, under)?, with_root(b, under)?);
            sum(p, minus(q)?)
        }
        Expr::Mul(a, b) => {
            let (p, q) = (with_root(a, under)?, with_root(b, under)?);
            times(p, q, under)
        }
        Expr::Div(a, b) => {
            let (p, q) = (with_root(a, under)?, with_root(b, under)?);
            // Over `c + e s`, through `c - e s`.
            let turned = if q.b.is_zero() {
                WithRoot { a: q.d, b: zero(), d: q.a }
            } else if q.a.is_zero() {
                WithRoot { a: zero(), b: q.d, d: q.b.mul(under.as_ref()?).ok()? }
            } else {
                let norm = q.a.mul(&q.a).ok()?.sub(&q.b.mul(&q.b).ok()?.mul(under.as_ref()?).ok()?).ok()?;
                let less = q.d.mul(&Polynomial::constant(Rational::from_int(-1))).ok()?;
                WithRoot { a: q.a.mul(&q.d).ok()?, b: q.b.mul(&less).ok()?, d: norm }
            };
            if turned.d.is_zero() {
                return None;
            }
            times(p, turned, under)
        }
        Expr::Pow(a, by) => {
            let p = with_root(a, under)?;
            (0..u32::try_from(*by).ok().filter(|by| (1..=6).contains(by))?)
                .try_fold(WithRoot { a: one(), b: zero(), d: one() }, |out, _| times(out, p.clone(), under))
        }
        Expr::Sqrt(inside) => {
            let u = Polynomial::from_expr(inside).ok()?;
            match under {
                None => *under = Some(u),
                Some(seen) if *seen == u => {}
                Some(_) => return None,
            }
            Some(WithRoot { a: zero(), b: one(), d: one() })
        }
        _ => None,
    }
}

/// The roots of an equation with one square root in it. Squaring gives the
/// ones it may have; each is kept or thrown out by the line as it is written.
fn radical(whole: &Expr) -> Option<Roots> {
    let mut under = None;
    let WithRoot { a, b, .. } = with_root(whole, &mut under)?;
    let under = under?;
    // A zero of both parts is a root wherever the line has a value. The rest
    // solve `a = -b s` or its twin `a = b s`, told apart by their signs.
    let shared = if b.is_zero() { a.clone() } else if a.is_zero() { b.clone() } else { a.gcd_poly(&b).ok()? };
    let (a, b) = (a.div_exact(&shared).ok()?, b.div_exact(&shared).ok()?);
    let norm = a.mul(&a).ok()?.sub(&b.mul(&b).ok()?.mul(&under).ok()?).ok()?;
    // Below the line the root is there once more, and comes out on its own.
    let own = norm.gcd_poly(&under).ok()?;
    let norm = norm.div_exact(&own).ok()?;
    let mut out = Roots::none();
    for (poly, sure) in [(shared, true), (own, false), (norm, false)] {
        for at in real_numbers(&poly)? {
            // Where the root itself is zero the line is plain arithmetic.
            if nothing(&put(&polynomial_expr(&under), &at, false)) {
                if nothing(&put(whole, &at, true)) {
                    out.add(at);
                }
                continue;
            }
            let here = span(&at, Span::at(0.0))?;
            if span(whole, here).is_none() {
                if valueless(whole, here) {
                    continue;
                }
                return None;
            }
            let root = sure || {
                let s = Expr::Sqrt(Box::new(polynomial_expr(&under)));
                let part = |sign: i128| {
                    let b = Expr::Mul(Box::new(Expr::Number(Rational::from_int(sign))), Box::new(polynomial_expr(&b)));
                    let sum = Expr::Add(Box::new(polynomial_expr(&a)), Box::new(Expr::Mul(Box::new(b), Box::new(s.clone()))));
                    span(&sum, here).map(|v| v.apart(Span::at(0.0)))
                };
                match (part(1)?, part(-1)?) {
                    (true, _) => false,
                    (false, true) => true,
                    (false, false) => return None,
                }
            };
            if root {
                out.add(at);
            }
        }
    }
    // Whole again where every root of a polynomial was kept.
    let (plain, exact): (Vec<Expr>, Vec<Expr>) = std::mem::take(&mut out.exact).into_iter().partition(|at| at.constant().is_some());
    out.poly = polynomial_from_roots(&plain.iter().filter_map(Expr::constant).collect::<Vec<_>>()).ok()?;
    let mut left = exact;
    while let Some(at) = left.pop() {
        let (p, q, n) = quadratic_number(&at)?;
        let twin = (p, q.negated()?, n);
        match left.iter().position(|other| quadratic_number(other) == Some(twin)) {
            Some(other) => {
                left.remove(other);
                let size = p.times(p)?.minus(q.times(q)?.times(Rational::from_int(n))?)?;
                out.poly = out.poly.mul(&Polynomial::trimmed(vec![size, p.times(Rational::from_int(-2))?, Rational::ONE])).ok()?;
            }
            None => out.exact.push(at),
        }
    }
    Some(out)
}

/// Whether a closed value is exactly zero.
fn nothing(value: &Expr) -> bool {
    quadratic_number(value).is_some_and(|(a, b, _)| a.is_zero() && b.is_zero())
}

/// `expr` at the point `at`, with its square root, if it is zero there, gone.
fn put(expr: &Expr, at: &Expr, rootless: bool) -> Expr {
    let go = |e: &Expr| Box::new(put(e, at, rootless));
    match expr {
        Expr::X => at.clone(),
        Expr::Sqrt(_) if rootless => Expr::Number(Rational::ZERO),
        Expr::Neg(a) => Expr::Neg(go(a)),
        Expr::Add(a, b) => Expr::Add(go(a), go(b)),
        Expr::Sub(a, b) => Expr::Sub(go(a), go(b)),
        Expr::Mul(a, b) => Expr::Mul(go(a), go(b)),
        Expr::Div(a, b) => Expr::Div(go(a), go(b)),
        Expr::Pow(a, by) => Expr::Pow(go(a), *by),
        _ => expr.clone(),
    }
}

fn polynomial_expr(poly: &Polynomial) -> Expr {
    (0..=poly.degree().unwrap_or(0)).rev().fold(Expr::Number(Rational::ZERO), |sum, power| {
        Expr::Add(Box::new(Expr::Mul(Box::new(sum), Box::new(Expr::X))), Box::new(Expr::Number(poly.coeff(power))))
    })
}

/// The real roots of a polynomial that is linear and quadratic factors over
/// the rationals, or one like `x^3 - 2`, as closed values.
fn real_numbers(poly: &Polynomial) -> Option<Vec<Expr>> {
    if poly.degree().unwrap_or(0) == 0 {
        return (!poly.is_zero()).then(Vec::new);
    }
    let mut rest = poly.squarefree().ok()?;
    let mut out = Vec::new();
    for at in rational_roots(&rest).ok()? {
        rest = rest.div_exact(&Polynomial::trimmed(vec![at.negated()?, Rational::ONE])).ok()?;
        out.push(Expr::Number(at));
    }
    if rest.real_roots().ok()? == 0 {
        return Some(out);
    }
    let top = rest.degree()?;
    if (3..=8).contains(&top) && (1..top).all(|d| rest.coeff(d).is_zero()) {
        let power = rest.coeff(0).negated()?.over(rest.coeff(top))?;
        let size = if power.numer() < 0 { power.negated()? } else { power };
        let by = Rational::new(1, i128::try_from(top).ok()?)?;
        let root = Expr::Exp(Box::new(Expr::Number(size)), Box::new(Expr::Number(by)));
        if top % 2 == 0 || power.numer() > 0 {
            out.push(root.clone());
        }
        if top % 2 == 0 || power.numer() < 0 {
            out.push(Expr::Neg(Box::new(root)));
        }
        return Some(out);
    }
    if top != 2 {
        return None;
    }
    let (a, b, c) = (rest.coeff(2), rest.coeff(1), rest.coeff(0));
    let disc = b.times(b)?.minus(Rational::from_int(4).times(a)?.times(c)?)?;
    let twice = a.times(Rational::from_int(2))?;
    for sign in [1, -1] {
        let root = Expr::Mul(Box::new(Expr::Number(Rational::from_int(sign).over(twice)?)), Box::new(Expr::Sqrt(Box::new(Expr::Number(disc)))));
        out.push(Expr::Add(Box::new(Expr::Number(b.negated()?.over(twice)?)), Box::new(root)));
    }
    Some(out)
}

/// The factors whose zeros are the zeros of `expr` where it is defined.
fn top_factors(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Neg(a) => top_factors(a, out),
        Expr::Mul(a, b) => {
            top_factors(a, out);
            top_factors(b, out);
        }
        Expr::Div(a, _) => top_factors(a, out),
        Expr::Pow(a, by) if *by > 0 => top_factors(a, out),
        _ if expr.constant().is_some_and(|c| !c.is_zero()) => {}
        _ => out.push(expr.clone()),
    }
}

/// Reads every `e^(m p(x))` with one shared `p` of degree two or more as
/// `e^(m x)`. That keeps the algebra and the zeros of the coefficients, but
/// not the meaning of `e^(p) = 3`; the flag says so.
fn mask(expr: &Expr) -> Option<(Expr, bool)> {
    fn collect(expr: &Expr, curved: &mut Vec<Polynomial>, straight: &mut bool) -> Option<()> {
        match expr {
            Expr::Exp(base, by) => {
                if !by.names_x() {
                    return Some(());
                }
                let p = Polynomial::from_expr(by).ok()?;
                if p.degree().unwrap_or(0) < 2 {
                    *straight = true;
                } else if **base == Expr::E && !by.has_hidden_domain() {
                    curved.push(p);
                } else {
                    return None;
                }
            }
            Expr::Neg(a) | Expr::Pow(a, _) | Expr::Sqrt(a) | Expr::Abs(a) => collect(a, curved, straight)?,
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
                collect(a, curved, straight)?;
                collect(b, curved, straight)?;
            }
            Expr::Log { arg, .. } => collect(arg, curved, straight)?,
            Expr::Number(_) | Expr::X | Expr::E | Expr::Pi => {}
            _ => return None,
        }
        Some(())
    }
    let (mut curved, mut straight) = (Vec::new(), false);
    collect(expr, &mut curved, &mut straight)?;
    let Some(first) = curved.first().cloned() else { return Some((expr.clone(), false)) };
    if straight {
        return None;
    }
    fn rewrite(expr: &Expr, shared: &Polynomial) -> Option<Expr> {
        let go = |e: &Expr| rewrite(e, shared).map(Box::new);
        Some(match expr {
            Expr::Exp(_, by) if by.names_x() => {
                let p = Polynomial::from_expr(by).ok()?;
                let times = p.leading().over(shared.leading())?;
                if !p.sub(&shared.mul(&Polynomial::constant(times)).ok()?).ok()?.is_zero() {
                    return None;
                }
                Expr::Exp(Box::new(Expr::E), Box::new(Expr::Mul(Box::new(Expr::Number(times)), Box::new(Expr::X))))
            }
            Expr::Neg(a) => Expr::Neg(go(a)?),
            Expr::Pow(a, by) => Expr::Pow(go(a)?, *by),
            Expr::Add(a, b) => Expr::Add(go(a)?, go(b)?),
            Expr::Sub(a, b) => Expr::Sub(go(a)?, go(b)?),
            Expr::Mul(a, b) => Expr::Mul(go(a)?, go(b)?),
            Expr::Div(a, b) => Expr::Div(go(a)?, go(b)?),
            Expr::Number(_) | Expr::X | Expr::E => expr.clone(),
            _ if !expr.names_x() => expr.clone(),
            Expr::Log { arg, .. } if !arg.contains_e() => expr.clone(),
            _ => return None,
        })
    }
    Some((rewrite(expr, &first)?, true))
}

/// `2x = e^3`: one root, from terms with no power of `x` but the first.
fn linear(form: &Symbolic) -> Option<Roots> {
    let (mut slope, mut shift) = (Expr::Number(Rational::ZERO), Expr::Number(Rational::ZERO));
    for term in &form.terms {
        if !term.coeff.denominator.is_constant() || term.coeff.numerator.degree().unwrap_or(0) > 1 {
            return None;
        }
        let mut value = Expr::Number(Rational::ONE.over(term.coeff.denominator.coeff(0))?);
        if let Some(exp) = &term.exp {
            if !exp.slope.rational.is_zero() || !exp.slope.logs.is_empty() {
                return None;
            }
            value = Expr::Mul(Box::new(value), Box::new(Expr::Exp(Box::new(Expr::E), Box::new(scalar(&exp.constant)))));
        }
        for (atom, by) in &term.logs {
            let LogAtom::Constant(key) = atom else { return None };
            value = Expr::Mul(Box::new(value), Box::new(Expr::Pow(Box::new(natural(key.value())), *by)));
        }
        for (power, sum) in [(1, &mut slope), (0, &mut shift)] {
            let weight = term.coeff.numerator.coeff(power);
            if !weight.is_zero() {
                *sum = Expr::Add(Box::new(sum.clone()), Box::new(Expr::Mul(Box::new(Expr::Number(weight)), Box::new(value.clone()))));
            }
        }
    }
    if symbolic_form(&slope).ok()?.terms.is_empty() {
        return None;
    }
    stated(&tidy(Expr::Neg(Box::new(Expr::Div(Box::new(shift), Box::new(slope)))))?, "")
}

fn natural(value: Rational) -> Expr {
    Expr::Log { base: Box::new(Expr::E), arg: Box::new(Expr::Number(value)) }
}

/// The zeros of one factor, before the whole line's domain is applied.
fn factor_roots(factor: &Expr) -> Option<Roots> {
    let (masked, hidden) = mask(factor)?;
    let form = symbolic_form(&masked).ok()?;
    let first = form.terms.first()?;
    let mut out = Roots::none();
    if let [only] = form.terms.as_slice() {
        out.poly = only.coeff.numerator.clone();
        for (atom, power) in &only.logs {
            if let (LogAtom::Variable { num, den }, true) = (atom, *power > 0) {
                out.poly = out.poly.mul(&num.sub(den).ok()?).ok()?;
            }
        }
        return Some(out);
    }
    if let Some(root) = linear(&form).filter(|_| !hidden) {
        return Some(root);
    }
    // Terms that share one polynomial factor: what is left has constants
    // before each exponential or logarithm.
    let mut weights = Vec::new();
    for term in &form.terms {
        weights.push(constant(&term.coeff.div(&first.coeff).ok()?)?);
    }
    out.poly = first.coeff.numerator.clone();
    if form.terms.iter().all(|t| t.logs.is_empty()) {
        if let Some(roots) = powers_of_e(&form, &weights, hidden)? {
            out.exact.extend(roots.exact);
            out.poly = out.poly.mul(&roots.poly).ok()?;
        }
        return Some(out);
    }
    if form.terms.iter().any(|t| t.exp != first.exp) {
        return None;
    }
    let roots = powers_of_log(&form.terms, &weights)?;
    out.exact.extend(roots.exact);
    out.poly = out.poly.mul(&roots.poly).ok()?;
    Some(out)
}

/// The number a rational function is, with any common factor cancelled.
fn constant(function: &RationalFunction) -> Option<Rational> {
    let ratio = function.numerator.leading().over(function.denominator.leading())?;
    let scaled = function.denominator.mul(&Polynomial::constant(ratio)).ok()?;
    function.numerator.sub(&scaled).ok()?.is_zero().then_some(ratio)
}

/// Solves `c0 + c1 e^(a x) + ... = 0`. Some(None) when it has no root.
fn powers_of_e(form: &Symbolic, weights: &[Rational], hidden: bool) -> Option<Option<Roots>> {
    let zero = || LogScalar { rational: Rational::ZERO, logs: Vec::new() };
    let atom = |term: &Term| term.exp.clone().unwrap_or(ExpAtom { slope: zero(), constant: zero() });
    // Terms of one sign never cancel.
    if weights.iter().all(|w| w.numer() > 0) {
        return Some(None);
    }
    if hidden {
        return None;
    }
    let mut out = Roots::none();
    if let [one, other] = form.terms.as_slice() {
        // a e^u = b e^v, so (u - v) = ln(b/a).
        let (u, v) = (atom(one), atom(other));
        let ratio = weights[1].negated()?;
        let less = |a: &LogScalar, b: &LogScalar| Expr::Sub(Box::new(scalar(a)), Box::new(scalar(b)));
        let top = Expr::Sub(
            Box::new(natural(ratio)),
            Box::new(less(&u.constant, &v.constant)),
        );
        out.join(stated(&tidy(Expr::Div(Box::new(top), Box::new(less(&u.slope, &v.slope))))?, "")?)?;
        return Some(Some(out));
    }
    // A polynomial in e^(a x).
    let mut slopes = Vec::new();
    for term in &form.terms {
        let atom = atom(term);
        if !atom.constant.logs.is_empty() || !atom.constant.rational.is_zero() || !atom.slope.logs.is_empty() {
            return None;
        }
        slopes.push(atom.slope.rational);
    }
    let least = slopes.iter().copied().reduce(|a, b| if b.minus(a).is_some_and(|d| d.numer() < 0) { b } else { a })?;
    let above: Vec<Rational> = slopes.iter().map(|s| s.minus(least)).collect::<Option<_>>()?;
    let step = above.iter().copied().filter(|s| !s.is_zero()).reduce(|a, b| if b.minus(a).is_some_and(|d| d.numer() < 0) { b } else { a })?;
    let mut poly = Polynomial::constant(Rational::ZERO);
    for (above, weight) in above.iter().zip(weights) {
        let power = above.over(step)?;
        if power.denom() != 1 || power.numer() > 8 {
            return None;
        }
        poly = poly.add(&Polynomial::monomial(power.numer() as usize, *weight).ok()?).ok()?;
    }
    let RootSet::Finite(values) = rational_root_set(&poly).ok()? else { return None };
    for value in values.into_iter().filter(|v| v.numer() > 0) {
        let log = natural(value);
        out.join(stated(&tidy(Expr::Div(Box::new(log), Box::new(Expr::Number(step))))?, "")?)?;
    }
    Some(Some(out))
}

/// Solves `c0 + c1 ln(u) + c2 ln(u)^2 + ... = 0`, and `ln(u) + ln(v) = c`.
fn powers_of_log(terms: &[Term], weights: &[Rational]) -> Option<Roots> {
    let mut atoms: Vec<(Polynomial, Polynomial, Rational)> = Vec::new();
    let mut by_power: Vec<(usize, Expr, Rational)> = Vec::new();
    for (term, weight) in terms.iter().zip(weights) {
        let (mut power, mut value) = (0, Expr::Number(*weight));
        for (atom, by) in &term.logs {
            match atom {
                LogAtom::Variable { num, den } if power == 0 && *by > 0 => {
                    power = *by as usize;
                    if !atoms.iter().any(|(n, d, _)| n == num && d == den) {
                        atoms.push((num.clone(), den.clone(), *weight));
                    }
                }
                LogAtom::Variable { .. } => return None,
                LogAtom::Constant(key) => value = Expr::Mul(Box::new(value), Box::new(Expr::Pow(Box::new(natural(key.value())), *by))),
            }
        }
        by_power.push((power, value, *weight));
    }
    let sum = |power: usize| {
        by_power.iter().filter(|(p, ..)| *p == power).fold(Expr::Number(Rational::ZERO), |sum, (_, v, _)| Expr::Add(Box::new(sum), Box::new(v.clone())))
    };
    let mut out = Roots::none();
    let (num, den, lead) = atoms.first().cloned()?;
    let over = |top: Expr, by: Rational| tidy(Expr::Neg(Box::new(Expr::Div(Box::new(top), Box::new(Expr::Number(by))))));
    let mut logs: Vec<Expr> = Vec::new();
    let (mut num, mut den) = (num, den);
    if by_power.iter().all(|(power, ..)| *power <= 1) {
        // a ln(u) + b ln(v) is one logarithm when b/a is whole.
        for (n, d, weight) in &atoms[1..] {
            let by = weight.over(lead)?;
            let size = u32::try_from(by.numer().unsigned_abs()).ok().filter(|size| by.denom() == 1 && *size <= 4)?;
            let (up, down) = if by.numer() > 0 { (n, d) } else { (d, n) };
            num = num.mul(&up.pow(size).ok()?).ok()?;
            den = den.mul(&down.pow(size).ok()?).ok()?;
        }
        logs.push(match atoms.as_slice() {
            [_] => tidy(Expr::Neg(Box::new(Expr::Div(Box::new(sum(0)), Box::new(sum(1))))))?,
            _ => over(sum(0), lead)?,
        });
    } else if atoms.len() == 1 {
        let mut poly = Polynomial::constant(Rational::ZERO);
        for (power, value, _) in &by_power {
            poly = poly.add(&Polynomial::monomial(*power, value.constant()?).ok()?).ok()?;
        }
        let RootSet::Finite(values) = rational_root_set(&poly).ok()? else { return None };
        logs.extend(values.into_iter().map(Expr::Number));
    } else {
        return None;
    }
    for log in logs {
        // num/den = e^log.
        let value = tidy(Expr::Exp(Box::new(Expr::E), Box::new(log)))?;
        if let Expr::Number(value) = value {
            let found = num.sub(&den.mul(&Polynomial::constant(value)).ok()?).ok()?;
            if found.is_zero() {
                return None;
            }
            out.poly = out.poly.mul(&found).ok()?;
            continue;
        }
        if num.degree() != Some(1) || !den.is_constant() {
            return None;
        }
        let top = Expr::Sub(Box::new(Expr::Mul(Box::new(Expr::Number(den.coeff(0))), Box::new(value))), Box::new(Expr::Number(num.coeff(0))));
        out.join(stated(&Expr::Div(Box::new(top), Box::new(Expr::Number(num.coeff(1)))), "")?)?;
    }
    Some(out)
}

/// A closed value, or its number when it is rational.
fn tidy(expr: Expr) -> Option<Expr> {
    let form = symbolic_form(&expr).ok()?;
    Some(symbolic_as_rational(&form).and_then(|r| constant(&r)).map_or(expr, Expr::Number))
}

fn scalar(value: &LogScalar) -> Expr {
    value.logs.iter().fold(Expr::Number(value.rational), |sum, (key, by)| {
        let log = natural(key.value());
        Expr::Add(Box::new(sum), Box::new(Expr::Mul(Box::new(Expr::Number(*by)), Box::new(log))))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equations_with_an_exponential_or_a_logarithm_are_solved_exactly() {
        for (line, answer) in [
            ("(1-x)e^(-x) = 0", "x=1"),
            ("2x e^x + x^2 e^x = 0", "x=0 or x=-2"),
            ("e^(-x^2) - 2x^2 e^(-x^2) = 0", "x=1/sqrt(2) or x=-1/sqrt(2)"),
            ("ln(x) + 1 = 0", "x=1/e"),
            ("2x ln(x) + x = 0", "x=e^(-1/2)"),
            ("2x ln(x) + x = 0", "x=1/sqrt(e)"),
            ("ln(x)^2 - ln(x) = 0", "x=1 or x=e"),
            ("(1-ln(x))/x^2 = 0", "x=e"),
            ("ln(x) + ln(x-1) = ln(2)", "x=2"),
            ("ln(2x) = 3", "x=e^3/2"),
            ("e^(2x) - 3e^x + 2 = 0", "x=0 or x=ln(2)"),
            ("3e^(2x) = 12", "x=ln(2)"),
            ("2^x = 5", "x=ln(5)/ln(2)"),
            ("2^x = 5", "x=log_2(5)"),
            ("e^(x^2-1) = 1", "x^2-1=0"),
            ("e^(3k) = 4", "3k=ln(4)"),
            ("100e^(0.05t) = 200", "t=20ln(2)"),
        ] {
            assert_eq!(check_step(line, answer), Step::Right, "{line} gives {answer}");
        }
        // A wrong twin of each kind, red at a root the equation lacks.
        for (line, answer) in [
            ("(1-x)e^(-x) = 0", "x=-1"),
            ("2x e^x + x^2 e^x = 0", "x=0 or x=2"),
            ("ln(x) + 1 = 0", "x=e"),
            ("ln(x) + 1 = 0", "ln(x) = 1"),
            ("2x ln(x) + x = 0", "x=e^(1/2)"),
            // ln(0) is undefined, so zero is no root although x is a factor.
            ("2x ln(x) + x = 0", "x=0 or x=e^(-1/2)"),
            ("e^x = 5", "x=ln(6)"),
            ("e^x = -1", "x=0"),
            ("2^x = 3", "x=2"),
        ] {
            assert!(matches!(check_step(line, answer), Step::Wrong { .. }), "{line} does not give {answer}");
        }
        for (line, answer, error) in [
            ("2x e^x + x^2 e^x = 0", "x=0", StepError::IncompleteSolutions),
            ("e^x = 5", "x=1.609", StepError::Rounded),
            // One of these roots is still to be thrown out.
            ("x ln(x) = 0", "x=0 or ln(x)=0", StepError::ExtraSolutions),
            ("ln(x)+ln(x-3) = ln(4)", "ln(x(x-3)) = ln(4)", StepError::ExtraSolutions),
        ] {
            assert_eq!(check_step(line, answer), Step::Unsupported(error));
        }
        // `0^0` has no value, and `e^(x^2) = 3` is outside this lane.
        for (line, answer) in [("e^(x+0^0) = e^3", "x=2"), ("e^(x^2) = 3", "x=1"), ("e^x = x + 2", "x=1")] {
            assert!(matches!(check_step(line, answer), Step::Unsupported(_)), "{line}");
        }
    }
}
