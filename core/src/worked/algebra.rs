//! Equations in one letter: linear ones, and quadratics with real answers.

use super::Step;
use crate::insight::{coeff, degree, expand_side, gcd128, norm, poly_of, pscale, psub, quad_roots, rat_text, render_poly, side_text, split_eq, Poly, Side};
use crate::math::{parse, substitute_var, Rational};

/// The steps from the last line of `page` to the answer.
pub(super) fn plan(page: &[&str], _wrong: Option<&str>) -> Option<Vec<Step>> {
    let last = page.last()?.trim();
    let letter = letter_of(last)?;
    let asked = substitute_var(last, letter, "x");
    let steps = if asked.contains(" or ") { branches(&asked)? } else { equation(&asked)? };
    let named = |s: &str| substitute_var(s, 'x', &letter.to_string());
    Some(steps.into_iter().map(|s| Step::new(named(&s.line), named_words(&s.why, letter))).collect())
}

/// The one letter an equation is in.
fn letter_of(line: &str) -> Option<char> {
    if let Some(letter) = crate::math::sole_letter(&[line]) {
        return Some(letter);
    }
    let words: Vec<&str> = line.split(|c: char| !c.is_alphabetic()).filter(|w| !matches!(*w, "" | "or")).collect();
    (!words.is_empty() && words.iter().all(|w| *w == "x")).then_some('x')
}

/// The letter in a step's words, which are written about `x`.
fn named_words(why: &str, letter: char) -> String {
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
    if !extra.is_zero() {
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
    let p = psub(&left, &right)?;
    let (a, b, c) = (coeff(&p, 2), coeff(&p, 1), coeff(&p, 0));
    if b.is_zero() && !factored_to_zero(line) {
        return pure_square(steps, left, right);
    }
    let Some((low, high)) = quad_roots(&p) else {
        return by_formula(steps, &left, &right, [a, b, c]);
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
    if !many.is_zero() {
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
fn by_formula(mut steps: Vec<Step>, left: &Poly, right: &Poly, [a, b, c]: [Rational; 3]) -> Option<Vec<Step>> {
    let p = psub(left, right)?;
    if !right.iter().all(|c| c.is_zero()) {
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
