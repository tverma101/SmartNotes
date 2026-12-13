//! Equations in one letter: linear ones, and quadratics with real answers.

use super::Step;
use crate::insight::{coeff, degree, expand_side, gcd128, norm, poly_of, pscale, psub, quad_roots, rat_text, render_poly, side_text, split_eq, Poly, Side};
use crate::math::{no_value_at, parse, rational_roots, substitute_var, Polynomial, Rational, RationalFunction};

/// The steps from the last line of `page` to the answer.
pub(super) fn plan(page: &[&str], _wrong: Option<&str>) -> Option<Vec<Step>> {
    let last = page.last()?.trim();
    if let Some(steps) = super::explog::plan(last) {
        return Some(steps);
    }
    let letter = letter_of(last)?;
    let asked = substitute_var(last, letter, "x");
    let steps = if asked.contains(" or ") { branches(&asked)? } else { plain(&asked)? };
    let named = |s: &str| substitute_var(s, 'x', &letter.to_string());
    Some(steps.into_iter().map(|s| Step::new(named(&s.line), named_words(&s.why, letter))).collect())
}

/// The steps of an equation in `x` with no exponential or logarithm.
pub(super) fn plain(line: &str) -> Option<Vec<Step>> {
    equation(line).or_else(|| higher(line)).or_else(|| lone_power(line)).or_else(|| fractions(line)).or_else(|| super::root::plan(line))
}

/// The one letter an equation is in.
fn letter_of(line: &str) -> Option<char> {
    if let Some(letter) = crate::math::sole_letter(&[line]) {
        return Some(letter);
    }
    let words: Vec<&str> = line.split(|c: char| !c.is_alphabetic()).filter(|w| !matches!(*w, "" | "or" | "sqrt")).collect();
    (!words.is_empty() && words.iter().all(|w| *w == "x")).then_some('x')
}

/// The letter in a step's words, which are written about `x`.
pub(super) fn named_words(why: &str, letter: char) -> String {
    let mut out = String::with_capacity(why.len());
    let chars: Vec<char> = why.chars().collect();
    for (i, &c) in chars.iter().enumerate() {
        let lone = c == 'x' && !chars.get(i + 1).is_some_and(|n| n.is_alphabetic()) && !(i > 0 && chars[i - 1].is_alphabetic());
        out.push(if lone { letter } else { c });
    }
    out
}

/// Both sides of an equation as polynomials in `x`.
fn sides(line: &str) -> Option<(Poly, Poly)> {
    let eq = split_eq(line)?;
    let poly = |side| parse(side_text(line, eq, side)).ok().and_then(|e| poly_of(&e));
    Some((poly(Side::Left)?, poly(Side::Right)?))
}

fn shown(left: &Poly, right: &Poly) -> String {
    format!("{} = {}", render_poly(left), render_poly(right))
}

fn number(c: Rational) -> Poly {
    if c.is_zero() { Vec::new() } else { vec![c] }
}

fn power(c: Rational, d: usize) -> Poly {
    let mut p = vec![Rational::ZERO; d + 1];
    p[d] = c;
    p
}

fn positive(c: Rational) -> Option<Rational> {
    if c.numer() < 0 { c.negated() } else { Some(c) }
}

/// What taking `c x^d` away from both sides is called.
fn moved(c: Rational, d: usize) -> Option<String> {
    let text = render_poly(&power(positive(c)?, d));
    Some(if c.numer() < 0 { format!("Add {text} to both sides.") } else { format!("Subtract {text} from both sides.") })
}

/// `A = 0 or B = 0`, each branch linear, down to `x = a or x = b`.
fn branches(line: &str) -> Option<Vec<Step>> {
    let mut answers = Vec::new();
    for part in line.split(" or ") {
        let (l, r) = sides(part)?;
        let p = psub(&l, &r)?;
        if degree(&p) != Some(1) {
            return None;
        }
        answers.push(format!("x = {}", rat_text(coeff(&p, 0).negated()?.over(coeff(&p, 1))?)));
    }
    let solved = answers.join(" or ");
    (norm(&solved) != norm(line)).then(|| vec![Step::new(solved, "Solve each one.")])
}

/// `x^3 - 2x = 0` and up: every rational root is a factor, and what is left
/// is a number, a square that is never zero, or a quadratic to solve.
fn higher(line: &str) -> Option<Vec<Step>> {
    let (l, r) = sides(line)?;
    let p = psub(&l, &r)?;
    if !(3..=8).contains(&degree(&p)?) {
        return None;
    }
    let mut rest = Polynomial::trimmed(p.clone());
    let mut found = rational_roots(&rest).ok()?;
    found.sort_by(|a, b| (a.numer() * b.denom()).cmp(&(b.numer() * a.denom())));
    found.dedup();
    // `x` in front, then the factors from the left along the number line.
    let mut front = String::new();
    let mut product = String::new();
    for at in &found {
        let (written, _) = factor(*at)?;
        let mut times = 0;
        loop {
            let (next, over) = rest.div_rem(&Polynomial::trimmed(written.clone())).ok()?;
            if !over.is_zero() {
                break;
            }
            rest = next;
            times += 1;
        }
        let power = if times > 1 { format!("^{times}") } else { String::new() };
        if at.is_zero() {
            front = format!("x{power}");
        } else {
            product.push_str(&format!("({}){power}", render_poly(&written)));
        }
    }
    if found.is_empty() {
        return None;
    }
    let top = rest.degree().unwrap_or(0);
    if top > 0 {
        // `x(4x^2 - 8)` is `4x(x^2 - 2)`.
        let parts: Vec<Rational> = (0..=top).map(|d| rest.coeff(d)).collect();
        if parts.iter().all(|c| c.denom() == 1) {
            let shared = parts.iter().fold(0, |g, c| gcd128(g, c.numer())) * parts[top].numer().signum();
            if shared != 0 && shared != 1 {
                rest = rest.mul(&Polynomial::constant(Rational::new(1, shared)?)).ok()?;
                front = format!("{}{front}", if shared == -1 { "-".into() } else { shared.to_string() });
            }
        }
        product.push_str(&format!("({})", super::limit::render_poly_of(&rest)));
    } else if rest.coeff(0) != Rational::ONE {
        let lead = rat_text(rest.coeff(0));
        front = format!("{}{front}", if lead == "-1" { "-" } else { &lead });
    }
    let mut steps = Vec::new();
    if !factored_to_zero(line) {
        if !r.iter().all(|c| c.is_zero()) {
            steps.push(Step::new(format!("{} = 0", render_poly(&p)), "Bring everything to one side."));
        }
        steps.push(Step::new(format!("{front}{product} = 0"), "Factor."));
    }
    let mut answers: Vec<String> = found.iter().map(|at| format!("x = {}", rat_text(*at))).collect();
    let mut why = "One of the factors must be zero.".to_string();
    match top {
        0 => {}
        2 => {
            let line = format!("{} = 0", super::limit::render_poly_of(&rest));
            let (a, b, c) = (rest.coeff(2), rest.coeff(1), rest.coeff(0));
            let disc = b.times(b)?.minus(Rational::from_int(4).times(a)?.times(c)?)?;
            if disc.numer() < 0 {
                why = format!("One of the factors must be zero, and {} never is.", super::limit::render_poly_of(&rest));
            } else {
                steps.push(Step::new(format!("{} or {line}", answers.join(" or ")), why));
                answers.push(equation(&line)?.pop()?.line);
                why = "Solve each one.".into();
            }
        }
        _ => return None,
    }
    steps.push(Step::new(answers.join(" or "), why));
    Some(steps)
}

/// `2x^3 - 500 = 0`: get the power alone and take its root.
fn lone_power(line: &str) -> Option<Vec<Step>> {
    let (l, r) = sides(line)?;
    let p = psub(&l, &r)?;
    let top = degree(&p).filter(|top| (3..=8).contains(top))?;
    if (1..top).any(|d| !coeff(&p, d).is_zero()) || coeff(&p, 0).is_zero() {
        return None;
    }
    let (a, c) = (coeff(&p, top), coeff(&p, 0).negated()?);
    let (a, c) = if a.numer() < 0 { (a.negated()?, c.negated()?) } else { (a, c) };
    let mut steps = Vec::new();
    let alone = shown(&power(a, top), &number(c));
    if norm(&alone) != norm(line) {
        steps.push(Step::new(alone, "Get the power alone."));
    }
    let c = c.over(a)?;
    if a != Rational::ONE {
        steps.push(Step::new(format!("x^{top} = {}", rat_text(c)), format!("Divide both sides by {}.", rat_text(a))));
    }
    if top % 2 == 0 && c.numer() < 0 {
        return None;
    }
    // Whole powers come out: `250^(1/3)` is `5*2^(1/3)`.
    let whole_part = |mut n: i128| {
        let (mut out, mut k) = (1i128, 2i128);
        while k < 200 && k.checked_pow(top as u32).is_some_and(|whole| whole <= n) {
            let whole = k.pow(top as u32);
            while n % whole == 0 {
                (n, out) = (n / whole, out * k);
            }
            k += 1;
        }
        (n, out)
    };
    let c_size = positive(c)?;
    let ((over, over_out), (under, under_out)) = (whole_part(c_size.numer()), whole_part(c_size.denom()));
    let inside = Rational::from_int(over).over(Rational::from_int(under))?;
    let out = Rational::from_int(over_out).over(Rational::from_int(under_out))?;
    let base = if inside.denom() == 1 { rat_text(inside) } else { format!("({})", rat_text(inside)) };
    let root = if inside == Rational::ONE {
        rat_text(out)
    } else if out == Rational::ONE {
        format!("{base}^(1/{top})")
    } else { format!("{}*{base}^(1/{top})", rat_text(out)) };
    let name = match top {
        3 => "cube root".to_string(),
        4 => "fourth root".to_string(),
        5 => "fifth root".to_string(),
        _ => format!("{top}th root"),
    };
    steps.push(if top % 2 == 0 {
        Step::new(format!("x = {root} or x = -{root}"), format!("Take the {name} of both sides, and its opposite."))
    } else {
        Step::new(format!("x = {}{root}", if c.numer() < 0 { "-" } else { "" }), format!("Take the {name} of both sides."))
    });
    Some(steps)
}

/// `3/(x + 1) = 2`, with the letter in a denominator: both sides are
/// multiplied clear of it, and a root the equation has no value at is left out.
fn fractions(line: &str) -> Option<Vec<Step>> {
    let eq = split_eq(line)?;
    let side = |side| parse(side_text(line, eq, side)).ok();
    let (l, r) = (side(Side::Left)?, side(Side::Right)?);
    if [&l, &r].iter().any(|e| e.has_special()) {
        return None;
    }
    let (left, right) = (RationalFunction::from_expr(&l).ok()?, RationalFunction::from_expr(&r).ok()?);
    let shared = left.denominator.gcd_poly(&right.denominator).ok()?;
    let mut clear = left.denominator.mul(&right.denominator.div_exact(&shared).ok()?).ok()?;
    let top = clear.degree().filter(|d| *d > 0)?;
    if clear.coeff(top).numer() < 0 {
        clear = clear.mul(&Polynomial::constant(Rational::ONE.negated()?)).ok()?;
    }
    let times = |f: &RationalFunction| -> Option<Poly> {
        let whole = f.numerator.mul(&clear.div_exact(&f.denominator).ok()?).ok()?;
        (0..=whole.degree().unwrap_or(0)).map(|d| Some(whole.coeff(d))).collect::<Option<Poly>>().map(|p| if p.iter().all(|c| c.is_zero()) { Poly::new() } else { p })
    };
    let cleared = shown(&times(&left)?, &times(&right)?);
    let by = super::limit::render_poly_of(&clear);
    let mut steps = vec![Step::new(cleared.clone(), format!("Multiply both sides by {by}."))];
    if let Some(more) = equation(&cleared).or_else(|| higher(&cleared)).or_else(|| lone_power(&cleared)) {
        steps.extend(more);
    }
    let last = steps.last_mut()?;
    let outside = |piece: &str| {
        piece.split_once('=').and_then(|(_, v)| parse(v.trim()).ok()).is_some_and(|v| !v.names_x() && (no_value_at(&l, &v) || no_value_at(&r, &v)))
    };
    let (out, kept): (Vec<&str>, Vec<&str>) = last.line.split(" or ").partition(|piece| outside(piece));
    if !out.is_empty() {
        let why = format!("{} The equation has no value at {}.", last.why, out.join(" or "));
        let line = kept.join(" or ");
        *last = Step::new(line, why);
    }
    (!last.line.is_empty()).then_some(steps)
}

fn equation(line: &str) -> Option<Vec<Step>> {
    let eq = split_eq(line)?;
    let (mut left, mut right) = sides(line)?;
    let top = degree(&psub(&left, &right)?)?;
    if !(1..=2).contains(&top) {
        return None;
    }
    // Already `x = 4`.
    if left == power(Rational::ONE, 1) && degree(&right).unwrap_or(0) == 0 {
        return None;
    }
    let mut steps = Vec::new();
    if line.contains('(') {
        // Spread first, so the like terms can be seen before they are collected.
        let spread = format!("{} = {}", expand_side(side_text(line, eq, Side::Left))?, expand_side(side_text(line, eq, Side::Right))?);
        if top == 1 || !factored_to_zero(line) {
            steps.push(Step::new(spread, "Multiply out the brackets."));
        }
    }
    let lcm = [&left, &right].into_iter().flatten().try_fold(1i128, |m, c| {
        let d = c.denom();
        (m / gcd128(m, d)).checked_mul(d).filter(|m| *m <= 360)
    })?;
    if lcm > 1 {
        if top == 1 && lone_fraction(&left, &right) {
            // `x/3 = 4`: one multiplication answers it.
            let k = Rational::from_int(lcm);
            (left, right) = (pscale(&left, k)?, pscale(&right, k)?);
            steps.push(Step::new(shown(&left, &right), format!("Multiply both sides by {lcm}.")));
            return finish_linear(steps, left, right);
        }
        collect(&mut steps, line, &left, &right);
        let k = Rational::from_int(lcm);
        (left, right) = (pscale(&left, k)?, pscale(&right, k)?);
        steps.push(Step::new(shown(&left, &right), format!("Multiply both sides by {lcm}.")));
    } else if !(top == 2 && factored_to_zero(line)) {
        collect(&mut steps, line, &left, &right);
    }
    // The line as written needs no step that only says it again.
    while steps.first().is_some_and(|s| norm(&s.line) == norm(line)) {
        steps.remove(0);
    }
    if top == 1 { finish_linear(steps, left, right) } else { finish_quadratic(steps, left, right, line) }
}

/// Collects like terms, when there are any: the same terms in another order
/// are not a step.
fn collect(steps: &mut Vec<Step>, line: &str, left: &Poly, right: &Poly) {
    let before = steps.last().map_or(line, |s| s.line.as_str());
    let after = shown(left, right);
    let terms = |s: &str| {
        let mut depth = 0i32;
        let mut count = 1;
        for (i, c) in s.trim().char_indices() {
            match c {
                '(' => depth += 1,
                ')' => depth -= 1,
                '+' | '-' | '=' if depth == 0 && i > 0 => count += 1,
                _ => {}
            }
        }
        count
    };
    if terms(&after) < terms(before) {
        steps.push(Step::new(after, "Collect like terms."));
    }
}

/// `x/3 = 4` and the like, where the only fraction is on the letter.
fn lone_fraction(left: &Poly, right: &Poly) -> bool {
    coeff(left, 0).is_zero() && degree(right).unwrap_or(0) == 0 && coeff(right, 0).denom() == 1
}

/// From collected sides to `x = ...`, one move to a line.
fn finish_linear(mut steps: Vec<Step>, mut left: Poly, mut right: Poly) -> Option<Vec<Step>> {
    // Keep the letter where there is more of it already: on the right only
    // when it is missing from the left.
    if coeff(&left, 1).is_zero() {
        (left, right) = (right, left);
        steps.push(Step::new(shown(&left, &right), "Swap the two sides."));
    }
    let many = coeff(&right, 1);
    if !many.is_zero() {
        let gone = power(many, 1);
        (left, right) = (psub(&left, &gone)?, psub(&right, &gone)?);
        steps.push(Step::new(shown(&left, &right), moved(many, 1)?));
    }
    let extra = coeff(&left, 0);
    // `3 - 2x = 0` is `2x = 3`, in one move.
    if !extra.is_zero() && coeff(&left, 1).numer() < 0 && right.iter().all(|c| c.is_zero()) {
        let turned = power(coeff(&left, 1).negated()?, 1);
        let why = format!("Add {} to both sides.", render_poly(&turned));
        (left, right) = (turned, number(extra));
        steps.push(Step::new(shown(&left, &right), why));
    } else if !extra.is_zero() {
        (left, right) = (psub(&left, &number(extra))?, psub(&right, &number(extra))?);
        steps.push(Step::new(shown(&left, &right), moved(extra, 0)?));
    }
    let a = coeff(&left, 1);
    if a != Rational::ONE {
        let why = if a == Rational::ONE.negated()? {
            "Multiply both sides by -1.".to_string()
        } else if a.numer().abs() == 1 {
            format!("Multiply both sides by {}.", rat_text(Rational::ONE.over(a)?))
        } else {
            format!("Divide both sides by {}.", rat_text(a))
        };
        steps.push(Step::new(format!("x = {}", rat_text(coeff(&right, 0).over(a)?)), why));
    }
    Some(steps)
}

/// Whether one side is zero and the other is written as factors already.
fn factored_to_zero(line: &str) -> bool {
    let Some(eq) = split_eq(line) else { return false };
    let zero = |side| side_text(line, eq, side).trim() == "0";
    let product = |side| {
        let mut depth = 0i32;
        let mut sum = false;
        let text = side_text(line, eq, side).trim();
        for (i, c) in text.char_indices() {
            match c {
                '(' => depth += 1,
                ')' => depth -= 1,
                '+' | '-' if depth == 0 && i > 0 => sum = true,
                _ => {}
            }
        }
        text.contains('(') && !sum
    };
    zero(Side::Right) && product(Side::Left) || zero(Side::Left) && product(Side::Right)
}

/// `(2x - 1)` for a root of `1/2`, and the 2 it was multiplied by.
fn factor(root: Rational) -> Option<(Poly, Rational)> {
    let q = Rational::from_int(root.denom());
    Some((vec![Rational::from_int(root.numer()).negated()?, q], q))
}

fn finish_quadratic(mut steps: Vec<Step>, left: Poly, right: Poly, line: &str) -> Option<Vec<Step>> {
    let mut p = psub(&left, &right)?;
    let swapped = coeff(&p, 2).numer() < 0 && !right.iter().all(|c| c.is_zero());
    if swapped {
        // Keep the square positive: move the left side over instead.
        p = psub(&right, &left)?;
    }
    let (a, b, c) = (coeff(&p, 2), coeff(&p, 1), coeff(&p, 0));
    if b.is_zero() && !factored_to_zero(line) {
        return pure_square(steps, left, right);
    }
    let Some((low, high)) = quad_roots(&p) else {
        return if swapped { by_formula(steps, &right, &left, [a, b, c], true) } else { by_formula(steps, &left, &right, [a, b, c], false) };
    };
    if !factored_to_zero(line) {
        if !right.iter().all(|c| c.is_zero()) {
            steps.push(Step::new(format!("{} = 0", render_poly(&p)), "Bring everything to one side."));
        }
        let ((f, m), (g, n)) = (factor(low)?, factor(high)?);
        let lead = a.over(m.times(n)?)?;
        let front = if lead == Rational::ONE {
            String::new()
        } else if lead == Rational::ONE.negated()? {
            "-".into()
        } else if lead.denom() == 1 {
            rat_text(lead)
        } else {
            return None;
        };
        let written = |f: &Poly| if coeff(f, 0).is_zero() { render_poly(f) } else { format!("({})", render_poly(f)) };
        let product = if low == high {
            if coeff(&f, 0).is_zero() { format!("{front}x^2 = 0") } else { format!("{front}{}^2 = 0", written(&f)) }
        } else if coeff(&g, 0).is_zero() {
            format!("{front}{}{} = 0", written(&g), written(&f))
        } else {
            format!("{front}{}{} = 0", written(&f), written(&g))
        };
        steps.push(Step::new(product, "Factor."));
    }
    if low == high {
        steps.push(Step::new(format!("x = {}", rat_text(low)), "The factor must be zero."));
        return Some(steps);
    }
    let zero = |r: Rational| factor(r).map(|(f, _)| format!("{} = 0", render_poly(&f)));
    steps.push(Step::new(format!("{} or {}", zero(low)?, zero(high)?), "One of the factors must be zero."));
    steps.push(Step::new(format!("x = {} or x = {}", rat_text(low), rat_text(high)), "Solve each one."));
    Some(steps)
}

/// `a x^2 + c = d`: get the square alone and take both roots.
fn pure_square(mut steps: Vec<Step>, left: Poly, right: Poly) -> Option<Vec<Step>> {
    let (mut l, mut r) = (left, right);
    if coeff(&l, 2).is_zero() {
        (l, r) = (r, l);
        steps.push(Step::new(shown(&l, &r), "Swap the two sides."));
    }
    let many = coeff(&r, 2);
    let less = coeff(&l, 2);
    if less.minus(many)?.numer() < 0 && (r.iter().all(|c| c.is_zero()) || !many.is_zero()) {
        // Move the smaller square, so what is left is positive.
        (l, r) = (psub(&r, &power(less, 2))?, psub(&l, &power(less, 2))?);
        steps.push(Step::new(shown(&l, &r), moved(less, 2)?));
    } else if !many.is_zero() {
        (l, r) = (psub(&l, &power(many, 2))?, psub(&r, &power(many, 2))?);
        steps.push(Step::new(shown(&l, &r), moved(many, 2)?));
    }
    let extra = coeff(&l, 0);
    if !extra.is_zero() {
        (l, r) = (psub(&l, &number(extra))?, psub(&r, &number(extra))?);
        steps.push(Step::new(shown(&l, &r), moved(extra, 0)?));
    }
    // An `x` on each side would not be a pure square.
    if !coeff(&l, 1).is_zero() || !coeff(&r, 1).is_zero() {
        return None;
    }
    let a = coeff(&l, 2);
    let square = coeff(&r, 0).over(a)?;
    if a != Rational::ONE {
        steps.push(Step::new(format!("x^2 = {}", rat_text(square)), format!("Divide both sides by {}.", rat_text(a))));
    }
    if square.numer() < 0 {
        return None;
    }
    if square.is_zero() {
        steps.push(Step::new("x = 0", "Only zero squares to zero."));
        return Some(steps);
    }
    let root = root_text(square)?;
    steps.push(Step::new(format!("x = {root} or x = -{root}"), "Take both square roots."));
    Some(steps)
}

/// The largest whole number whose square divides `n`, and what is left.
fn square_out(n: i128) -> (i128, i128) {
    let (mut out, mut rest, mut k) = (1i128, n, 2i128);
    while k * k <= rest && k < 2000 {
        while rest % (k * k) == 0 {
            rest /= k * k;
            out *= k;
        }
        k += 1;
    }
    (out, rest)
}

/// `sqrt(c)`, tidied: `3`, `2sqrt(3)`, `sqrt(6)/2`.
fn root_text(c: Rational) -> Option<String> {
    let (n, d) = (c.numer(), c.denom());
    let (out, inside) = square_out(n.checked_mul(d)?);
    let front = Rational::new(out, d)?;
    Some(surd(front, inside))
}

/// `front * sqrt(inside)`, for a positive `front`.
fn surd(front: Rational, inside: i128) -> String {
    if inside == 1 {
        return rat_text(front);
    }
    let top = if front.numer() == 1 { format!("sqrt({inside})") } else { format!("{}sqrt({inside})", front.numer()) };
    if front.denom() == 1 { top } else { format!("{top}/{}", front.denom()) }
}

/// The formula, for real answers that do not factor.
fn by_formula(mut steps: Vec<Step>, left: &Poly, right: &Poly, [a, b, c]: [Rational; 3], moved: bool) -> Option<Vec<Step>> {
    let p = psub(left, right)?;
    if moved || !right.iter().all(|c| c.is_zero()) {
        steps.push(Step::new(format!("{} = 0", render_poly(&p)), "Bring everything to one side."));
    }
    let disc = b.times(b)?.minus(Rational::from_int(4).times(a)?.times(c)?)?;
    if disc.numer() <= 0 || [a, b, c].iter().any(|c| c.denom() != 1) {
        return None;
    }
    let (bottom, back) = (a.times(Rational::from_int(2))?, b.negated()?);
    let raw = |sign: char| format!("x = ({} {sign} sqrt({}))/{}", rat_text(back), disc.numer(), rat_text(bottom));
    steps.push(Step::new(format!("{} or {}", raw('+'), raw('-')), "Use the quadratic formula."));
    let (out, inside) = square_out(disc.numer());
    // Take the common factor out of the top and the bottom.
    let k = gcd128(gcd128(back.numer(), out), bottom.numer());
    let (back, out, bottom) = (back.numer() / k, out / k, bottom.numer() / k);
    let (back, bottom) = if bottom < 0 { (-back, -bottom) } else { (back, bottom) };
    let root = surd(Rational::from_int(out), inside);
    let tidy = |sign: char| {
        let top = if back == 0 { format!("{}{root}", if sign == '-' { "-" } else { "" }) } else { format!("{back} {sign} {root}") };
        if bottom == 1 { format!("x = {top}") } else { format!("x = ({top})/{bottom}") }
    };
    steps.push(Step::new(format!("{} or {}", tidy('+'), tidy('-')), "Simplify."));
    Some(steps)
}

/// The one move that takes `previous` to `line`, in words.
pub(super) fn why(previous: &str, line: &str) -> Option<String> {
    let letter = letter_of(previous)?;
    let (before, after) = (substitute_var(previous.trim(), letter, "x"), substitute_var(line.trim(), letter, "x"));
    if !after.contains(" or ") && !before.contains(" or ") {
        let ((pl, pr), (cl, cr)) = (sides(&before)?, sides(&after)?);
        if (&pl, &pr) == (&cl, &cr) {
            let brackets = |s: &str| s.matches('(').count();
            let word = match brackets(&before).cmp(&brackets(&after)) {
                std::cmp::Ordering::Greater => "Multiply out the brackets.",
                std::cmp::Ordering::Less => "Factor.",
                std::cmp::Ordering::Equal => "Collect like terms.",
            };
            return Some(word.into());
        }
        if (&pl, &pr) == (&cr, &cl) {
            return Some("Swap the two sides.".into());
        }
        // One thing taken from, or added to, both sides.
        let (gone, gone_right) = (psub(&pl, &cl)?, psub(&pr, &cr)?);
        if gone == gone_right {
            let d = degree(&gone)?;
            if gone.iter().filter(|c| !c.is_zero()).count() == 1 {
                return Some(named_words(&moved(coeff(&gone, d), d)?, letter));
            }
        }
        // One number multiplying or dividing both sides.
        let d = degree(&cl).or_else(|| degree(&cr))?;
        let by = if coeff(&pl, d).is_zero() { coeff(&cr, d).over(coeff(&pr, d))? } else { coeff(&cl, d).over(coeff(&pl, d))? };
        if !by.is_zero() && pscale(&pl, by)? == cl && pscale(&pr, by)? == cr {
            let over = Rational::ONE.over(by)?;
            return Some(if by.numer().abs() == 1 && by.denom() != 1 {
                format!("Divide both sides by {}.", rat_text(over))
            } else {
                format!("Multiply both sides by {}.", rat_text(by))
            });
        }
        return None;
    }
    if before.contains(" or ") {
        return Some("Solve each one.".into());
    }
    let squared = sides(&before).is_some_and(|(l, r)| coeff(&l, 1).is_zero() && coeff(&r, 1).is_zero());
    Some(if factored_to_zero(&before) { "One of the factors must be zero." } else if squared { "Take both square roots." } else { return None }.into())
}
