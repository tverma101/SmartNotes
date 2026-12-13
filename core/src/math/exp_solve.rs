//! Equations with an exponential or a logarithm, solved by factoring:
//! `(1-x)e^(-x) = 0`, `2x ln(x) + x = 0`, `e^(2x) = 9`.
//!
//! Every root is kept exact, as a polynomial's roots or as a closed value
//! such as `e^(-1/2)`. Two lines are compared by those roots. A written root
//! is called wrong only when interval arithmetic proves it is none of the
//! true ones; anything else stays grey.

use super::definite::{expr_rounds_to, misses, span, Span};
use super::exp_log::{
    exp_written_defined_at, exp_written_everywhere, polynomial_text, symbolic_as_rational, symbolic_form, ExpAtom, LogAtom, LogScalar, Symbolic, Term,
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

/// Whether the line is an equation with an exponential or a logarithm that still has its one
/// unknown to solve for, rather than a relation or a given value.
pub(crate) fn solves_alone(line: &str) -> bool {
    special(line)
        && split_exact_equality(line).is_some_and(|(l, r)| ![l, r].iter().any(|side| side.trim().chars().count() == 1 && side.trim().chars().all(char::is_alphabetic)))
        && one_letter(line).is_some_and(|line| solve(&line).is_some())
}

/// Whether this lane has an answer for the step.
pub(crate) fn solves(previous: &str, current: &str) -> bool {
    special(previous)
        && match (one_letter(previous), one_letter(current)) {
            (Some(a), Some(b)) => matches!(check(&a, &b), Some(Step::Right | Step::Wrong { .. } | Step::Unsupported(StepError::IncompleteSolutions | StepError::Rounded))),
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
    if !special(previous) && !special(current) {
        return None;
    }
    let before = solve(previous)?;
    let Some(after) = solve(current) else {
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
            return Some(Step::Unsupported(StepError::NoCounterexample));
        };
        if after.decimals.iter().any(|text| before.exact.iter().any(|root| expr_rounds_to(root, text))) {
            return Some(Step::Unsupported(StepError::Rounded));
        }
        return Some(Step::Wrong {
            counterexample: Counterexample::quadratic(AlgebraicEvidence::Point { at: Surd::of_rational(at), missing: false }),
        });
    }
    for root in &after.exact {
        if before.exact.iter().any(|seen| same(seen, root)) {
            continue;
        }
        let here = value(root)?;
        let apart = misses(&before.poly, here) && before.exact.iter().all(|seen| value(seen).is_some_and(|seen| seen.apart(here)));
        if !apart {
            return Some(Step::Unsupported(StepError::NoCounterexample));
        }
        return Some(Step::Wrong {
            counterexample: Counterexample::quadratic(AlgebraicEvidence::Root { at: crate::insight::render_nice(root)? }),
        });
    }
    let missing = before.poly.div_exact(&shared).ok()?.real_roots().ok()? > 0
        || before.exact.iter().any(|root| !after.exact.iter().any(|seen| same(seen, root)));
    Some(if missing { Step::Unsupported(StepError::IncompleteSolutions) } else { Step::Right })
}

/// Whether two closed values are proven equal.
fn same(a: &Expr, b: &Expr) -> bool {
    symbolic_form(&Expr::Sub(Box::new(a.clone()), Box::new(b.clone()))).is_ok_and(|d| d.terms.is_empty())
}

fn solve(line: &str) -> Option<Roots> {
    let mut out = Roots::none();
    for piece in split_disjunction(line).ok()? {
        let (left, right) = split_exact_equality(piece)?;
        let (l, r) = (powers(&parse(left).ok()?), powers(&parse(right).ok()?));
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
    match symbolic_as_rational(&symbolic_form(value).ok()?) {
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
    let whole = Expr::Sub(Box::new(left.clone()), Box::new(right.clone()));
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
    let (masked, _) = mask(&whole)?;
    let everywhere = exp_written_everywhere(&masked)?;
    let poly = found.poly.squarefree().ok()?;
    let poly = if everywhere || poly.real_roots().ok()? == 0 {
        poly
    } else {
        let RootSet::Finite(roots) = rational_root_set(&poly).ok()? else { return None };
        let kept: Vec<Rational> = roots.into_iter().filter(|at| exp_written_defined_at(&masked, *at)).collect();
        polynomial_from_roots(&kept).ok()?
    };
    for root in &found.exact {
        span(&whole, span(root, Span::at(0.0))?)?;
    }
    Some(Roots { poly, ..found })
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
        ] {
            assert_eq!(check_step(line, answer), Step::Unsupported(error));
        }
        // `0^0` has no value, and `e^(x^2) = 3` is outside this lane.
        for (line, answer) in [("e^(x+0^0) = e^3", "x=2"), ("e^(x^2) = 3", "x=1"), ("e^x = x + 2", "x=1")] {
            assert!(matches!(check_step(line, answer), Step::Unsupported(_)), "{line}");
        }
    }
}
