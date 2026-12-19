//! The exact right side a wrong calculus claim should have written.
//!
//! This is a candidate generator, never a judge: a correction is handed back
//! to `check_step`, and only a proved one is returned. The generator works on
//! the parsed expression with the chain, product and quotient rules, then
//! prints a simplified form. A form it cannot differentiate or print simply
//! yields nothing, so it can only add an answer the checker already proves.

use super::*;

/// The proved corrected line for a wrong derivative or indefinite-integral
/// claim, or None when no candidate is proved.
pub fn proved_correction(current: &str) -> Option<String> {
    if !matches!(check_step(current, current), Step::Wrong { .. }) {
        return None;
    }
    let (left, right) = split_exact_equality(current.trim())?;
    let sides = candidates(left, right)?;
    let at = current.rfind('=')? + 1;
    let prefix = current[..at].trim_end();
    sides.into_iter().find_map(|side| {
        let fixed = format!("{prefix} {side}");
        matches!(check_step(&fixed, &fixed), Step::Right).then_some(fixed)
    })
}

/// Candidate right sides, prettiest first. The caller proves each one.
fn candidates(left: &str, right: &str) -> Option<Vec<String>> {
    if let Some((variable, body)) = super::derivative::derivative_parts(left) {
        if variable != 'x' {
            return None;
        }
        let body = parse(body.trim()).ok()?;
        let exact = simplify(differentiate(&body));
        return Some(vec![print(&exact, true), print(&exact, false)]);
    }
    let body = super::integrals::antiderivative_left(left)?;
    let function = super::integrals::rational_integrand(body.trim()).ok()?;
    let primitive = super::integrals::monomial_primitive(&function).ok()?;
    let (_, family) = super::integrals::strip_family(right);
    let mut text = primitive.text();
    if family {
        text.push_str(" + C");
    }
    Some(vec![text])
}

/// The first derivative of `e` with respect to `x`.
fn differentiate(e: &Expr) -> Expr {
    use Expr::*;
    match e {
        Number(_) | Pi | E | Angle(..) => Number(Rational::ZERO),
        X => Number(Rational::ONE),
        Neg(u) => Neg(Box::new(differentiate(u))),
        Add(a, b) => Add(Box::new(differentiate(a)), Box::new(differentiate(b))),
        Sub(a, b) => Sub(Box::new(differentiate(a)), Box::new(differentiate(b))),
        Mul(a, b) => Add(
            Box::new(Mul(Box::new(differentiate(a)), b.clone())),
            Box::new(Mul(a.clone(), Box::new(differentiate(b)))),
        ),
        Div(a, b) => Div(
            Box::new(Sub(
                Box::new(Mul(Box::new(differentiate(a)), b.clone())),
                Box::new(Mul(a.clone(), Box::new(differentiate(b)))),
            )),
            Box::new(Pow(b.clone(), 2)),
        ),
        Pow(u, n) => Mul(
            Box::new(Mul(
                Box::new(Number(Rational::from_int(i128::from(*n)))),
                Box::new(Pow(u.clone(), n - 1)),
            )),
            Box::new(differentiate(u)),
        ),
        Exp(u, v) => {
            let du = differentiate(u);
            let dv = differentiate(v);
            let ln_u = Log {
                base: Box::new(E),
                arg: u.clone(),
            };
            if !depends_on_x(u) {
                Mul(
                    Box::new(Mul(Box::new(e.clone()), Box::new(ln_u))),
                    Box::new(dv),
                )
            } else if !depends_on_x(v) {
                Mul(
                    Box::new(Mul(Box::new(e.clone()), Box::new(ln_u))),
                    Box::new(du),
                )
            } else {
                Mul(
                    Box::new(e.clone()),
                    Box::new(Add(
                        Box::new(Mul(Box::new(dv), Box::new(ln_u))),
                        Box::new(Div(Box::new(Mul(v.clone(), Box::new(du))), u.clone())),
                    )),
                )
            }
        }
        Sqrt(u) => Div(
            Box::new(differentiate(u)),
            Box::new(Mul(
                Box::new(Number(Rational::from_int(2))),
                Box::new(Sqrt(u.clone())),
            )),
        ),
        Log { base, arg } => {
            let darg = differentiate(arg);
            if !depends_on_x(base) {
                return Div(
                    Box::new(darg),
                    Box::new(Mul(
                        arg.clone(),
                        Box::new(Log {
                            base: Box::new(E),
                            arg: base.clone(),
                        }),
                    )),
                );
            }
            let dbase = differentiate(base);
            let ln_arg = Log {
                base: Box::new(E),
                arg: arg.clone(),
            };
            let ln_base = Log {
                base: Box::new(E),
                arg: base.clone(),
            };
            Div(
                Box::new(Sub(
                    Box::new(Mul(
                        Box::new(darg),
                        Box::new(Div(Box::new(ln_base.clone()), arg.clone())),
                    )),
                    Box::new(Mul(
                        Box::new(ln_arg),
                        Box::new(Div(Box::new(dbase), base.clone())),
                    )),
                )),
                Box::new(Pow(Box::new(ln_base), 2)),
            )
        }
        Sin(u) => Mul(Box::new(Cos(u.clone())), Box::new(differentiate(u))),
        Cos(u) => Neg(Box::new(Mul(
            Box::new(Sin(u.clone())),
            Box::new(differentiate(u)),
        ))),
        Tan(u) => Mul(
            Box::new(Pow(Box::new(Sec(u.clone())), 2)),
            Box::new(differentiate(u)),
        ),
        Sec(u) => Mul(
            Box::new(Mul(Box::new(Sec(u.clone())), Box::new(Tan(u.clone())))),
            Box::new(differentiate(u)),
        ),
        Csc(u) => Neg(Box::new(Mul(
            Box::new(Mul(Box::new(Csc(u.clone())), Box::new(Cot(u.clone())))),
            Box::new(differentiate(u)),
        ))),
        Cot(u) => Neg(Box::new(Mul(
            Box::new(Pow(Box::new(Csc(u.clone())), 2)),
            Box::new(differentiate(u)),
        ))),
        Asin(u) => Div(
            Box::new(differentiate(u)),
            Box::new(Sqrt(Box::new(Sub(
                Box::new(Number(Rational::ONE)),
                Box::new(Pow(u.clone(), 2)),
            )))),
        ),
        Acos(u) => Neg(Box::new(Div(
            Box::new(differentiate(u)),
            Box::new(Sqrt(Box::new(Sub(
                Box::new(Number(Rational::ONE)),
                Box::new(Pow(u.clone(), 2)),
            )))),
        ))),
        Atan(u) => Div(
            Box::new(differentiate(u)),
            Box::new(Add(
                Box::new(Number(Rational::ONE)),
                Box::new(Pow(u.clone(), 2)),
            )),
        ),
    }
}

/// Whether the expression mentions the variable at all.
fn depends_on_x(e: &Expr) -> bool {
    match e {
        Expr::X => true,
        Expr::Number(_) | Expr::Pi | Expr::E => false,
        Expr::Neg(a)
        | Expr::Sqrt(a)
        | Expr::Sin(a)
        | Expr::Cos(a)
        | Expr::Tan(a)
        | Expr::Sec(a)
        | Expr::Csc(a)
        | Expr::Cot(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a)
        | Expr::Angle(a, _)
        | Expr::Pow(a, _) => depends_on_x(a),
        Expr::Add(a, b)
        | Expr::Sub(a, b)
        | Expr::Mul(a, b)
        | Expr::Div(a, b)
        | Expr::Exp(a, b) => depends_on_x(a) || depends_on_x(b),
        Expr::Log { base, arg } => depends_on_x(base) || depends_on_x(arg),
    }
}

/// Light normalization: fold numbers, drop neutral terms and factors, and
/// keep a numeric coefficient first. It only has to make the printed side
/// readable; the checker decides whether it is right.
fn simplify(e: Expr) -> Expr {
    match e {
        Expr::Neg(a) => {
            let a = simplify(*a);
            match a {
                Expr::Number(v) => Expr::Number(v.negated().unwrap_or(v)),
                Expr::Neg(b) => *b,
                Expr::Mul(m, rest) => match *m {
                    Expr::Number(v) => mul(Expr::Number(v.negated().unwrap_or(v)), *rest),
                    other => Expr::Neg(Box::new(mul(other, *rest))),
                },
                other => Expr::Neg(Box::new(other)),
            }
        }
        Expr::Add(a, b) => add(simplify(*a), simplify(*b)),
        Expr::Sub(a, b) => sub(simplify(*a), simplify(*b)),
        Expr::Mul(a, b) => mul(simplify(*a), simplify(*b)),
        Expr::Div(a, b) => div(simplify(*a), simplify(*b)),
        Expr::Pow(u, n) => {
            let u = simplify(*u);
            match n {
                0 => Expr::Number(Rational::ONE),
                1 => u,
                _ => Expr::Pow(Box::new(u), n),
            }
        }
        Expr::Exp(u, v) => Expr::Exp(Box::new(simplify(*u)), Box::new(simplify(*v))),
        Expr::Sqrt(u) => Expr::Sqrt(Box::new(simplify(*u))),
        Expr::Log { base, arg } => {
            let base = simplify(*base);
            let arg = simplify(*arg);
            if base == Expr::E && arg == Expr::E {
                return Expr::Number(Rational::ONE);
            }
            Expr::Log {
                base: Box::new(base),
                arg: Box::new(arg),
            }
        }
        Expr::Sin(u) => Expr::Sin(Box::new(simplify(*u))),
        Expr::Cos(u) => Expr::Cos(Box::new(simplify(*u))),
        Expr::Tan(u) => Expr::Tan(Box::new(simplify(*u))),
        Expr::Sec(u) => Expr::Sec(Box::new(simplify(*u))),
        Expr::Csc(u) => Expr::Csc(Box::new(simplify(*u))),
        Expr::Cot(u) => Expr::Cot(Box::new(simplify(*u))),
        Expr::Asin(u) => Expr::Asin(Box::new(simplify(*u))),
        Expr::Acos(u) => Expr::Acos(Box::new(simplify(*u))),
        Expr::Atan(u) => Expr::Atan(Box::new(simplify(*u))),
        Expr::Angle(u, unit) => Expr::Angle(Box::new(simplify(*u)), unit),
        other => other,
    }
}

fn add(a: Expr, b: Expr) -> Expr {
    match (a, b) {
        (Expr::Number(x), Expr::Number(y)) => Expr::Number(x.plus(y).unwrap_or(x)),
        (a, Expr::Number(y)) if y.is_zero() => a,
        (Expr::Number(x), b) if x.is_zero() => b,
        (a, Expr::Number(y)) if y.numer() < 0 => sub(a, Expr::Number(y.negated().unwrap_or(y))),
        (a, Expr::Neg(b)) => sub(a, *b),
        (a, b) => Expr::Add(Box::new(a), Box::new(b)),
    }
}

fn sub(a: Expr, b: Expr) -> Expr {
    if a == b {
        return Expr::Number(Rational::ZERO);
    }
    match (a, b) {
        (Expr::Number(x), Expr::Number(y)) => Expr::Number(x.minus(y).unwrap_or(x)),
        (a, Expr::Number(y)) if y.is_zero() => a,
        (Expr::Number(x), b) if x.is_zero() => simplify(Expr::Neg(Box::new(b))),
        (a, b) => Expr::Sub(Box::new(a), Box::new(b)),
    }
}

fn mul(a: Expr, b: Expr) -> Expr {
    match (a, b) {
        (Expr::Number(x), _) if x.is_zero() => Expr::Number(x),
        (_, Expr::Number(y)) if y.is_zero() => Expr::Number(y),
        (Expr::Number(x), Expr::Number(y)) => Expr::Number(x.times(y).unwrap_or(x)),
        (Expr::Number(x), b) if x == Rational::ONE => b,
        (a, Expr::Number(y)) if y == Rational::ONE => a,
        (a, Expr::Number(y)) => mul(Expr::Number(y), a),
        (Expr::Number(x), Expr::Mul(m, rest)) => match *m {
            Expr::Number(y) => mul(Expr::Number(x.times(y).unwrap_or(x)), *rest),
            other => Expr::Mul(Box::new(Expr::Number(x)), Box::new(mul(other, *rest))),
        },
        (Expr::Neg(a), b) => simplify(Expr::Neg(Box::new(mul(*a, b)))),
        (a, Expr::Neg(b)) => simplify(Expr::Neg(Box::new(mul(a, *b)))),
        (a, b) => Expr::Mul(Box::new(a), Box::new(b)),
    }
}

fn div(a: Expr, b: Expr) -> Expr {
    match (a, b) {
        (a, Expr::Number(y)) if y == Rational::ONE => a,
        (Expr::Number(x), _) if x.is_zero() => Expr::Number(x),
        (Expr::Number(x), Expr::Number(y)) => match x.over(y) {
            Some(v) => Expr::Number(v),
            None => Expr::Div(Box::new(Expr::Number(x)), Box::new(Expr::Number(y))),
        },
        (a, b) => Expr::Div(Box::new(a), Box::new(b)),
    }
}

/// The written form of a number, the way a student types it.
fn rational_text(v: Rational) -> String {
    if v.denom() == 1 {
        v.numer().to_string()
    } else {
        format!("{}/{}", v.numer(), v.denom())
    }
}

/// Print an expression. With `implicit`, a numeric factor is written against
/// the next one (`2x`); without it every product is spelled with `*`.
fn print(e: &Expr, implicit: bool) -> String {
    render(e, 0, implicit)
}

fn render(e: &Expr, min: u8, implicit: bool) -> String {
    let (text, prec) = match e {
        Expr::Number(v) => (
            rational_text(*v),
            if v.numer() < 0 { 1 } else { 4 },
        ),
        Expr::X => ("x".to_string(), 4),
        Expr::Pi => ("pi".to_string(), 4),
        Expr::E => ("e".to_string(), 4),
        Expr::Angle(value, unit) => {
            let suffix = match unit {
                AngleUnit::Degrees => "°",
                AngleUnit::Radians => " rad",
            };
            (format!("{}{suffix}", render(value, 4, implicit)), 4)
        }
        Expr::Neg(a) => (format!("-{}", render(a, 3, implicit)), 1),
        Expr::Add(a, b) => (
            format!("{} + {}", render(a, 1, implicit), render(b, 1, implicit)),
            1,
        ),
        Expr::Sub(a, b) => (
            format!("{} - {}", render(a, 1, implicit), render(b, 2, implicit)),
            1,
        ),
        Expr::Mul(..) => {
            let mut factors = Vec::new();
            flatten(e, &mut factors);
            let parts: Vec<String> = factors.iter().map(|f| render(f, 3, implicit)).collect();
            (join(&parts, implicit), 2)
        }
        Expr::Div(a, b) => (
            format!("{}/{}", render(a, 2, implicit), render(b, 3, implicit)),
            2,
        ),
        Expr::Pow(u, n) => {
            let exponent = if *n < 0 {
                format!("({n})")
            } else {
                n.to_string()
            };
            (format!("{}^{exponent}", render(u, 3, implicit)), 3)
        }
        Expr::Exp(u, v) => {
            let exponent = render(v, 0, implicit);
            let exponent = if atom(v) {
                exponent
            } else {
                format!("({exponent})")
            };
            (format!("{}^{exponent}", render(u, 3, implicit)), 3)
        }
        Expr::Sqrt(u) => (format!("sqrt({})", render(u, 0, implicit)), 4),
        Expr::Log { base, arg } => {
            if **base == Expr::E {
                (format!("ln({})", render(arg, 0, implicit)), 4)
            } else {
                (
                    format!(
                        "log_{}({})",
                        render(base, 4, implicit),
                        render(arg, 0, implicit)
                    ),
                    4,
                )
            }
        }
        Expr::Sin(u) => (format!("sin({})", render(u, 0, implicit)), 4),
        Expr::Cos(u) => (format!("cos({})", render(u, 0, implicit)), 4),
        Expr::Tan(u) => (format!("tan({})", render(u, 0, implicit)), 4),
        Expr::Sec(u) => (format!("sec({})", render(u, 0, implicit)), 4),
        Expr::Csc(u) => (format!("csc({})", render(u, 0, implicit)), 4),
        Expr::Cot(u) => (format!("cot({})", render(u, 0, implicit)), 4),
        Expr::Asin(u) => (format!("asin({})", render(u, 0, implicit)), 4),
        Expr::Acos(u) => (format!("acos({})", render(u, 0, implicit)), 4),
        Expr::Atan(u) => (format!("atan({})", render(u, 0, implicit)), 4),
    };
    if prec < min {
        format!("({text})")
    } else {
        text
    }
}

/// A single token, so an exponent needs no parentheses.
fn atom(e: &Expr) -> bool {
    match e {
        Expr::Number(v) => v.denom() == 1 && v.numer() >= 0,
        Expr::X | Expr::Pi | Expr::E => true,
        _ => false,
    }
}

fn flatten<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Mul(a, b) = e {
        flatten(a, out);
        flatten(b, out);
    } else {
        out.push(e);
    }
}

/// Join product factors. Implicitly, only a bare integer can sit against the
/// next factor (`2x`, `2cos(x)`); anything else keeps a space so a power or a
/// fraction never changes meaning.
fn join(parts: &[String], implicit: bool) -> String {
    let mut out = String::new();
    for (i, part) in parts.iter().enumerate() {
        if i > 0 {
            let prev = &parts[i - 1];
            let tight = implicit
                && prev.chars().all(|c| c.is_ascii_digit())
                && part
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphabetic() || c == '(' || c == 'π');
            out.push_str(if tight { "" } else { " " });
        }
        out.push_str(part);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn correction(line: &str) -> Option<String> {
        proved_correction(line)
    }

    #[test]
    fn chain_rule_claims_get_their_exact_derivative() {
        assert_eq!(
            correction("d/dx (e^(2x)) = e^(2x)").as_deref(),
            Some("d/dx (e^(2x)) = 2e^(2x)")
        );
        assert_eq!(
            correction("d/dx (sin(2x)) = cos(2x)").as_deref(),
            Some("d/dx (sin(2x)) = 2cos(2x)")
        );
    }

    #[test]
    fn product_rule_claims_get_both_terms() {
        assert_eq!(
            correction("d/dx (x^2 sin(x)) = 2x cos(x)").as_deref(),
            Some("d/dx (x^2 sin(x)) = 2x sin(x) + x^2 cos(x)")
        );
    }

    #[test]
    fn antiderivative_claims_keep_their_family_constant() {
        assert_eq!(
            correction("int x dx = x^2 + C").as_deref(),
            Some("int x dx = x^2/2 + C")
        );
        assert_eq!(
            correction("int x^2 dx = x^3").as_deref(),
            Some("int x^2 dx = x^3/3")
        );
    }

    #[test]
    fn a_claim_that_is_right_or_unsupported_gets_no_correction() {
        assert_eq!(correction("d/dx (x^2) = 2x"), None);
        assert_eq!(correction("int sin(x) dx = cos(x)"), None);
        assert_eq!(correction("2x + 6 = 15"), None);
    }
}
