use super::*;
use std::collections::{HashMap, HashSet};

/// The verdict for one line judged against the functions a box defines.
/// `used` lists the defining lines the verdict depended on, so a wrong
/// verdict is never shown while one of them is still grey.
#[derive(Clone, Debug, PartialEq)]
#[allow(clippy::large_enum_variant)]
pub enum FunctionVerdict {
    Right {
        used: Vec<usize>,
    },
    Recovered {
        used: Vec<usize>,
    },
    Wrong {
        counterexample: Counterexample,
        used: Vec<usize>,
    },
    Carried {
        root: usize,
        counterexample: Counterexample,
        used: Vec<usize>,
    },
    /// The line itself defines a function; it is context, never a claim.
    Context,
    Derivative {
        domain: DerivativeDomain,
        used: Vec<usize>,
    },
    /// True, but written in a form that is undefined at one more point.
    DomainOnly {
        evidence: Box<TrigEvidence>,
        used: Vec<usize>,
    },
    Limit {
        claim: LimitClaim,
        used: Vec<usize>,
    },
}

const MAX_FUNCTION_LINE: usize = 8192;
const MAX_RENDER: usize = 4096;
const MAX_CHAIN_STEPS: usize = 128;

#[derive(Clone, Debug)]
struct IntegralDef {
    integrand: String,
    /// Where it starts. `F` exists only where nothing breaks from here.
    from: String,
    diff_var: char,
}

#[derive(Clone, Debug)]
struct FuncDef {
    param: char,
    body: String,
    at: usize,
    integral: Option<IntegralDef>,
    // The closed interval the page defines this function on
    // (`f(x) = ... on [0, 2]`, or a following `on [0, 2]` line), when
    // exactly one is stated for it.
    domain: Option<(Rational, Rational)>,
}

#[derive(Clone, Debug)]
struct DerivStmt {
    body: String,
    at: usize,
}

/// How one limit body stands against a claimed value or a previous body:
/// proved equal in a punctured neighbourhood, proved different at a
/// named point, or not decided by the exact checks we allow here.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug)]
enum LimitStep {
    Equal,
    Differ(Counterexample),
    Grey,
}

#[derive(Clone, Debug)]
#[allow(clippy::large_enum_variant)]
enum LimitCont {
    Verdict(FunctionVerdict),
    Grey,
}

#[derive(Clone, Debug)]
struct PointDeriv {
    name: char,
    order: u8,
    point: Rational,
    rhs: String,
    at: usize,
    // True when the point was written as a derivative token (`f'(3)`,
    // `dy/dx|_{x=1}`); a point only said in words (`at x = 1, dy/dx = ...`)
    // is false, until the page itself says tangent or normal.
    explicit: bool,
}

#[derive(Clone, Debug)]
struct IvP {
    deriv_body: String,
    deriv_at: usize,
    deriv_param: char,
    // The second derivative given above it (`f''(x) = 6x`), and its line.
    // The first one is then a step to be checked.
    second: Option<(String, usize)>,
    points: Vec<(Rational, String, usize)>,
    final_at: Option<usize>,
    final_body: String,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum DerivArg {
    Symbolic(char),
    Point(Rational),
    Bare,
}

#[derive(Clone, Copy, Debug, PartialEq)]
struct DerivLhs {
    name: char,
    order: u8,
    arg: DerivArg,
}

#[derive(Clone, Debug)]
enum LineShape {
    CallDef {
        name: char,
        param: char,
        body: String,
    },
    BareDef {
        name: char,
        body: String,
    },
    PointCall {
        name: char,
        point: Rational,
        rhs: String,
    },
    Deriv {
        lhs: DerivLhs,
        rhs: String,
    },
    // `f'(x) = 3x^2 - 3 = 0`: a derivative claim chained to a value.
    DerivChain {
        lhs: DerivLhs,
        mid: String,
        tail: String,
    },
    // `v(t) = s'(t)`, `a(t) = v'(t) = 6t - 12`, `v = dh/dt = 40 - 10t`: a
    // new name for a named function's derivative, with an optional value
    // chained after it.
    AliasDeriv {
        name: char,
        param: Option<char>,
        source_name: char,
        source_order: u8,
        source_var: Option<char>,
        expr: Option<String>,
    },
    // `y = u^3, u = 2x + 1`: two plain definitions on one line.
    CommaDefs {
        parts: Vec<(String, String)>,
    },
    // `f''(1) = 6 > 0`: a derivative value at a point, compared.
    DerivCompare {
        name: char,
        order: u8,
        point: Rational,
        middle: Option<String>,
        op: &'static str,
        threshold: String,
        flipped: bool,
    },
    Other,
}

/// The functions one box defines, from bare statements (`f(x) = ...`,
/// `y = ...` once a later line differentiates it) rather than only from
/// `given` lines. Claims are expanded with the givens lane's expansion
/// and handed to the existing derivative, limit, integral, identity and
/// equation lanes; this module adds no differentiator of its own.
pub struct FunctionScope {
    lines: Vec<String>,
    shapes: Vec<LineShape>,
    defs: HashMap<char, FuncDef>,
    def_errors: HashMap<usize, StepError>,
    deriv_stmts: HashMap<(char, u8), DerivStmt>,
    point_derivs: Vec<PointDeriv>,
    ivps: HashMap<char, IvP>,
    ivp_premise_ats: HashSet<usize>,
    conflicted: HashSet<char>,
    tangent_fix: Option<(char, Rational, usize)>,
    linearisation_ats: HashSet<usize>,
    // Linearisation lines whose point is read from their own body
    // (`L(x) = f(2) + f'(2)(x - 2)`), with the stored body rewritten to
    // the values it stands for.
    linearisation_points: HashMap<usize, (char, Rational)>,
    // Numeric linearisation lines (`L(x) = 2 + (x - 4)/4 at x = 4`),
    // judged against the page's one other definition.
    numeric_linearisations: HashSet<usize>,
    chain_line: Vec<bool>,
    has_function: bool,
    // The page says tangent or normal somewhere in words.
    tangent_word: bool,
    // Names defined as another function's derivative (`v(t) = s'(t)`).
    alias_names: HashSet<char>,
    // Limit-definition pages (`f'(x) = lim ...` then `= lim ...` lines):
    // each continuation line's verdict.
    limit_conts: HashMap<usize, LimitCont>,
}

/// One more use of a function's name on the page, from line `at` on.
struct NameUse {
    at: usize,
    name: char,
    /// Whether it is surely another function.
    clear: bool,
}

/// The functions of a page whose names are used again, found going down it
/// once. Each scope is the page as it stands at one line: what was said of a
/// name before its new use is left out, and a name whose new use is not
/// clear says nothing.
#[derive(Default)]
pub struct NameUses {
    names: Vec<Option<char>>,
    uses: Vec<NameUse>,
}

impl NameUses {
    /// What `lines` state from line `at` on, where that line uses a name
    /// again. `scope` is the one down to it, and `written` the line itself
    /// where it is left out of `lines` as the set-up of other work.
    pub fn go_on(&mut self, scope: &FunctionScope, lines: &[&str], at: usize, written: &str) -> Option<FunctionScope> {
        let used = match classify_line(written.trim()) {
            LineShape::BareDef { name, body } if lines[at].is_empty() && scope.defs.get(&name).is_some_and(|def| def.at < at && def.body != body) => {
                vec![NameUse { at, name, clear: false }]
            }
            // `f(x) = x^2 + 1` once more, after other work under `f`.
            LineShape::CallDef { name, body, .. } | LineShape::BareDef { name, body }
                if scope.defs.get(&name).is_some_and(|def| def.at < at && def.body != body)
                    && scope.used_again(at).is_empty()
                    && self.uses.iter().any(|used| used.clear && used.name == name && lines[..used.at].iter().any(|line| line.trim() == written.trim())) =>
            {
                scope.once_more(at, name, &body)
            }
            _ => scope.used_again(at),
        };
        if used.is_empty() {
            return None;
        }
        if self.uses.is_empty() {
            self.names = scope.named_lines();
        }
        self.uses.extend(used);
        Some(self.scope(lines, at))
    }

    /// What `lines`, the page or the first part of it, state at line `at`.
    pub fn scope(&self, lines: &[&str], at: usize) -> FunctionScope {
        let uses = || self.uses.iter().filter(|used| used.at <= at);
        let gone = |line: usize| {
            self.names.get(line).copied().flatten().is_some_and(|name| uses().any(|used| used.clear && used.name == name && line < used.at))
        };
        let left: Vec<&str> = lines.iter().enumerate().map(|(line, text)| if gone(line) { "" } else { *text }).collect();
        let mut scope = FunctionScope::stated(&left);
        for used in uses() {
            if used.clear {
                scope.conflicted.remove(&used.name);
            } else {
                scope.conflicted.insert(used.name);
            }
        }
        scope
    }
}

/// Whether two functions are written alike but for a number added last, as
/// `x^5 + 2` and `x^5 + 5` are. No working turns one into the other.
fn other_constant(old: &str, new: &str) -> bool {
    let head = |text: &str| {
        let text: String = compact(text).into_iter().collect();
        let rest = text.trim_end_matches(|c: char| c.is_ascii_digit());
        rest.strip_suffix(['+', '-']).filter(|_| rest != text).map_or(text.clone(), String::from)
    };
    head(old) == head(new)
}

fn valid_name(c: char) -> bool {
    c.is_ascii_alphabetic() && c != 'x' && c != 'e'
}

fn valid_param(c: char) -> bool {
    c.is_ascii_alphabetic() && !c.eq_ignore_ascii_case(&'e')
}

fn compact(text: &str) -> Vec<char> {
    text.chars().filter(|c| !c.is_whitespace()).collect()
}

fn rational_value(text: &str) -> Option<Rational> {
    let text = text.trim();
    if text.is_empty() || text.len() > 128 {
        return None;
    }
    let expr = parse(text).ok()?;
    if expr.names_x() {
        return None;
    }
    expr.constant()
}

fn format_rational(value: Rational) -> String {
    if value.denom() == 1 {
        value.numer().to_string()
    } else {
        format!("{}/{}", value.numer(), value.denom())
    }
}

fn parse_call_lhs(lhs: &str) -> Option<(char, char)> {
    let chars = compact(lhs);
    if chars.len() != 4 || chars[1] != '(' || chars[3] != ')' {
        return None;
    }
    let name = chars[0];
    let param = chars[2];
    if !valid_name(name) || !valid_param(param) {
        return None;
    }
    Some((name, param.to_ascii_lowercase()))
}

fn parse_bare_lhs(lhs: &str) -> Option<char> {
    let chars = compact(lhs);
    if chars.len() == 1 && valid_name(chars[0]) {
        Some(chars[0])
    } else {
        None
    }
}

fn parse_point_call_lhs(lhs: &str) -> Option<(char, Rational)> {
    let chars = compact(lhs);
    if chars.len() < 4 || !valid_name(chars[0]) || chars[1] != '(' || chars[chars.len() - 1] != ')'
    {
        return None;
    }
    let inner: String = chars[2..chars.len() - 1].iter().collect();
    let point = rational_value(&inner)?;
    Some((chars[0], point))
}

fn parse_leibniz(chars: &[char]) -> Option<DerivLhs> {
    // `dy/dx`, `dA/dx`, `d^2y/dx^2` (also `^{2}` spellings).
    let mut at = 1usize;
    let mut order = 1u8;
    if chars.get(at) == Some(&'^') {
        if chars.get(at + 1) == Some(&'2') {
            order = 2;
            at += 2;
        } else if chars.get(at + 1) == Some(&'(')
            && chars.get(at + 2) == Some(&'2')
            && chars.get(at + 3) == Some(&')')
        {
            order = 2;
            at += 4;
        } else {
            return None;
        }
    }
    let name = *chars.get(at)?;
    if !valid_name(name) || name == 'd' {
        return None;
    }
    at += 1;
    if chars.get(at) != Some(&'/') || chars.get(at + 1) != Some(&'d') {
        return None;
    }
    at += 2;
    let var = *chars.get(at)?;
    if !valid_param(var) {
        return None;
    }
    at += 1;
    if order == 2 {
        let tail: String = chars[at..].iter().collect();
        if tail != "^2" && tail != "^(2)" {
            return None;
        }
    } else if at != chars.len() {
        return None;
    }
    Some(DerivLhs {
        name,
        order,
        arg: DerivArg::Symbolic(var.to_ascii_lowercase()),
    })
}

/// A derivative token read at a point said after it (`dy/dx|_{x=1}`,
/// `f'(x)|_(2)`): the bar and its brace hold one letter and one number.
fn parse_deriv_lhs(lhs: &str) -> Option<DerivLhs> {
    let mut depth = 0i32;
    let mut bar = None;
    for (at, c) in lhs.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '|' if depth == 0 => {
                bar = Some(at);
                break;
            }
            _ => {}
        }
    }
    let Some(bar) = bar else {
        return parse_deriv_lhs_main(lhs);
    };
    let suffix = lhs[bar + 1..].trim();
    let suffix = suffix.strip_prefix('_').unwrap_or(suffix);
    let suffix = suffix
        .strip_prefix('{')
        .and_then(|s| s.strip_suffix('}'))
        .or_else(|| suffix.strip_prefix('(').and_then(|s| s.strip_suffix(')')))
        .unwrap_or(suffix);
    let (var_text, value_text) = suffix.split_once('=')?;
    let var_chars = compact(var_text);
    if var_chars.len() != 1 || !var_chars[0].is_ascii_alphabetic() {
        return None;
    }
    let var = var_chars[0].to_ascii_lowercase();
    let value = rational_value(value_text)?;
    let mut main = parse_deriv_lhs_main(&lhs[..bar])?;
    match main.arg {
        DerivArg::Symbolic(written) if written == var => main.arg = DerivArg::Point(value),
        DerivArg::Bare => main.arg = DerivArg::Point(value),
        _ => return None,
    }
    Some(main)
}

fn parse_deriv_lhs_main(lhs: &str) -> Option<DerivLhs> {
    let chars = compact(lhs);
    if chars.first() == Some(&'d') {
        // `d/dx` alone is the operator lane's, never a named derivative.
        if chars.get(1) == Some(&'/') {
            return None;
        }
        if let Some(leibniz) = parse_leibniz(&chars) {
            return Some(leibniz);
        }
    }
    let name = *chars.first()?;
    if !valid_name(name) {
        return None;
    }
    let mut at = 1usize;
    let mut order = 0u8;
    while matches!(chars.get(at), Some(&'\'') | Some(&'\u{2032}')) {
        order += 1;
        at += 1;
        if order > 3 {
            return None;
        }
    }
    if order == 0 {
        return None;
    }
    if at == chars.len() {
        return Some(DerivLhs {
            name,
            order,
            arg: DerivArg::Bare,
        });
    }
    if chars.get(at) != Some(&'(') || chars[chars.len() - 1] != ')' {
        return None;
    }
    let inner: String = chars[at + 1..chars.len() - 1].iter().collect();
    if inner.chars().count() == 1 {
        let param = inner.chars().next()?;
        if param.is_ascii_alphabetic() {
            if !valid_param(param) {
                return None;
            }
            return Some(DerivLhs {
                name,
                order,
                arg: DerivArg::Symbolic(param.to_ascii_lowercase()),
            });
        }
    }
    let point = rational_value(&inner)?;
    Some(DerivLhs {
        name,
        order,
        arg: DerivArg::Point(point),
    })
}

/// Parses `int_<lo>^<hi> <integrand> d<var>` (or the `∫` spelling) as an
/// integral definition whose upper bound is the function's parameter.
fn parse_integral_body(body: &str, param: char) -> Option<IntegralDef> {
    let body = body.trim();
    let rest = body
        .strip_prefix("int_")
        .or_else(|| body.strip_prefix("∫_"))
        .or_else(|| body.strip_prefix("int"))
        .or_else(|| body.strip_prefix('∫'))?;
    let rest = rest.trim();
    let split = rest.find(char::is_whitespace)?;
    let (bounds, tail) = rest.split_at(split);
    let (lo, hi) = bounds.split_once('^')?;
    let hi_chars = compact(hi);
    if hi_chars.len() != 1 || hi_chars[0].to_ascii_lowercase() != param {
        return None;
    }
    if standalone_letters(lo).contains(&param) {
        return None;
    }
    let tail = tail.trim();
    let (integrand, diff) = tail.rsplit_once(char::is_whitespace)?;
    let diff = diff.trim();
    let mut diff_chars = diff.chars();
    if diff_chars.next() != Some('d') {
        return None;
    }
    let var = diff_chars.next()?;
    if diff_chars.next().is_some() || !var.is_ascii_alphabetic() {
        return None;
    }
    let integrand = integrand.trim();
    if integrand.is_empty() {
        return None;
    }
    Some(IntegralDef {
        integrand: integrand.to_string(),
        from: lo.trim().trim_matches(|c| matches!(c, '{' | '}')).to_string(),
        diff_var: var.to_ascii_lowercase(),
    })
}

/// Splits a limit line into its target (`x->2`) and its tail, exactly as
/// the limit lane reads them, so an expanded body can be handed back.
fn limit_parts(text: &str) -> Option<(String, &str)> {
    let rest = super::limit::limit_rest(text)?;
    let mut rest = rest.trim_start();
    if let Some(after) = rest.strip_prefix('_') {
        rest = after.trim_start();
    }
    if let Some(after) = rest.strip_prefix('{') {
        let end = after.find('}')?;
        Some((after[..end].to_string(), &after[end + 1..]))
    } else {
        let end = rest.find(char::is_whitespace)?;
        Some((rest[..end].to_string(), &rest[end..]))
    }
}

fn standalone_letters(text: &str) -> Vec<char> {
    let mut out = Vec::new();
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut Vec<char>| {
        if word.chars().count() == 1 {
            out.push(word.chars().next().unwrap().to_ascii_lowercase());
        }
        word.clear();
    };
    for c in text.chars() {
        if c.is_ascii_alphabetic() {
            word.push(c);
        } else {
            flush(&mut word, &mut out);
        }
    }
    flush(&mut word, &mut out);
    out
}

fn contains_defined_call(text: &str, defs: &HashMap<char, FuncDef>) -> bool {
    let chars: Vec<char> = text.chars().collect();
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            if at - start == 1 && defs.contains_key(&chars[start]) {
                let mut next = at;
                while next < chars.len() && chars[next].is_whitespace() {
                    next += 1;
                }
                if chars.get(next) == Some(&'(') {
                    return true;
                }
            }
        } else {
            at += 1;
        }
    }
    false
}

/// Whether the text names a derivative of some other function, as the
/// right side of our claim must not (`dr/dt` belongs to related rates).
fn has_other_deriv_token(text: &str, name: char) -> bool {
    let chars: Vec<char> = text.chars().collect();
    let mut at = 0;
    while at < chars.len() {
        // Leibniz token `d<letter>/d` or `d^2<letter>/d`.
        if chars[at] == 'd' {
            let mut next = at + 1;
            if chars.get(next) == Some(&'^') {
                next += 1;
                if chars.get(next) == Some(&'2') {
                    next += 1;
                } else if chars.get(next) == Some(&'(') {
                    while next < chars.len() && chars[next] != ')' {
                        next += 1;
                    }
                    next += 1;
                }
            }
            if let Some(other) = chars.get(next).copied() {
                if other.is_ascii_alphabetic()
                    && chars.get(next + 1) == Some(&'/')
                    && chars.get(next + 2) == Some(&'d')
                    && other != name
                {
                    return true;
                }
            }
        }
        // Prime token `<letter>'`.
        if chars[at].is_ascii_alphabetic()
            && matches!(chars.get(at + 1), Some(&'\'') | Some(&'\u{2032}'))
            && chars[at] != name
        {
            return true;
        }
        at += 1;
    }
    false
}

fn standalone_y_count(text: &str) -> usize {
    standalone_letters(text)
        .iter()
        .filter(|c| **c == 'y')
        .count()
}

fn replace_y(text: &str, replacement: &str) -> String {
    let mut out = String::new();
    let mut word = String::new();
    for c in text.chars() {
        if c.is_ascii_alphabetic() {
            word.push(c);
        } else {
            if word == "y" {
                out.push('(');
                out.push_str(replacement);
                out.push(')');
            } else {
                out.push_str(&word);
            }
            word.clear();
            out.push(c);
        }
    }
    if word == "y" {
        out.push('(');
        out.push_str(replacement);
        out.push(')');
    } else {
        out.push_str(&word);
    }
    out
}

fn render_polynomial(poly: &Polynomial) -> Option<String> {
    let degree = poly.degree().unwrap_or(0);
    if degree > 32 {
        return None;
    }
    let mut terms: Vec<String> = Vec::new();
    for power in (0..=degree).rev() {
        let coeff = poly.coeff(power);
        if coeff.is_zero() {
            continue;
        }
        let coeff_text = if coeff.numer() < 0 {
            if coeff.denom() == 1 {
                (-coeff.numer()).to_string()
            } else {
                format!("{}/{}", -coeff.numer(), coeff.denom())
            }
        } else {
            format_rational(coeff)
        };
        let term = match power {
            0 => coeff_text,
            1 => {
                if coeff_text == "1" {
                    "x".to_string()
                } else {
                    format!("{coeff_text}*x")
                }
            }
            _ => {
                if coeff_text == "1" {
                    format!("x^{power}")
                } else {
                    format!("{coeff_text}*x^{power}")
                }
            }
        };
        terms.push(if coeff.numer() < 0 {
            format!("-{term}")
        } else {
            term
        });
    }
    if terms.is_empty() {
        return Some("0".to_string());
    }
    let mut out = terms.remove(0);
    for term in terms {
        if let Some(rest) = term.strip_prefix('-') {
            out.push_str(" - ");
            out.push_str(rest);
        } else {
            out.push_str(" + ");
            out.push_str(&term);
        }
    }
    if out.len() > MAX_RENDER {
        None
    } else {
        Some(out)
    }
}

fn render_rational(function: &RationalFunction) -> Option<String> {
    let numerator = render_polynomial(&function.numerator)?;
    if function.denominator.degree().unwrap_or(0) == 0
        && function.denominator.coeff(0) == Rational::ONE
    {
        return Some(numerator);
    }
    let denominator = render_polynomial(&function.denominator)?;
    let out = format!("({numerator})/({denominator})");
    if out.len() > MAX_RENDER {
        None
    } else {
        Some(out)
    }
}

/// The closed values of `x = a or x = b`.
fn stated_answers(line: &str) -> Option<Vec<Expr>> {
    let value = |piece: &str| split_exact_equality(piece).filter(|(l, _)| l.trim() == "x").and_then(|(_, r)| parse(r).ok()).filter(|e| !e.names_x());
    split_disjunction(line).ok()?.into_iter().map(value).collect()
}

/// Whether an expression is a product or a quotient in `x`, or a bracket
/// raised to a power, so that it could be multiplied out.
fn is_product(expr: &Expr) -> bool {
    let sum = |e: &Expr| matches!(e, Expr::Add(..) | Expr::Sub(..)) && e.names_x();
    match expr {
        Expr::Neg(a) | Expr::Pow(a, _) => sum(a) || is_product(a),
        Expr::Add(a, b) | Expr::Sub(a, b) => is_product(a) || is_product(b),
        Expr::Mul(a, b) | Expr::Div(a, b) => sum(a) || sum(b) || a.names_x() && b.names_x() || is_product(a) || is_product(b),
        _ => false,
    }
}

/// The sides of an equation, a nought on the left put on the right.
fn asked_sides(line: &str) -> Option<(&str, &str)> {
    let (left, right) = split_exact_equality(line)?;
    Some(if rational_value(left) == Some(Rational::ZERO) { (right, left) } else { (left, right) })
}

fn same_function(left: &str, right: &str) -> bool {
    let (Ok(left), Ok(right)) = (parse(left), parse(right)) else { return false };
    left == right || matches!(check_function_expressions(&left, &right), Ok(Step::Right))
}

/// Splits on the equals signs at the top level, for lines written as one
/// chain (`a = b = c`). A comparison, comma or colon at the top level, or
/// an unbalanced bracket, refuses the split.
fn split_top_equals(text: &str) -> Option<Vec<String>> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (at, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                depth -= 1;
                if depth < 0 {
                    return None;
                }
            }
            '=' if depth == 0 => {
                parts.push(text[start..at].trim().to_string());
                start = at + c.len_utf8();
            }
            '<' | '>' | '\u{2264}' | '\u{2265}' | ',' | ':' if depth == 0 => return None,
            _ => {}
        }
    }
    if depth != 0 {
        return None;
    }
    parts.push(text[start..].trim().to_string());
    if parts.iter().any(|part| part.is_empty()) {
        return None;
    }
    Some(parts)
}

/// Splits on the commas at the top level, for `y = u^3, u = 2x + 1`.
fn split_top_commas(text: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (at, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(text[start..at].trim().to_string());
                start = at + c.len_utf8();
            }
            _ => {}
        }
    }
    parts.push(text[start..].trim().to_string());
    parts
}

fn alias_source(rhs: &str) -> Option<(char, u8, Option<char>)> {
    let lhs = parse_deriv_lhs(rhs)?;
    match lhs.arg {
        DerivArg::Symbolic(var) => Some((lhs.name, lhs.order, Some(var))),
        DerivArg::Bare => Some((lhs.name, lhs.order, None)),
        DerivArg::Point(_) => None,
    }
}

fn alias_shape(
    name: char,
    param: Option<char>,
    source: (char, u8, Option<char>),
    expr: Option<String>,
) -> Option<LineShape> {
    let (source_name, source_order, source_var) = source;
    if source_name == name || source_order == 0 {
        return None;
    }
    if let (Some(written), Some(read)) = (param, source_var) {
        if written != read {
            return None;
        }
    }
    Some(LineShape::AliasDeriv {
        name,
        param,
        source_name,
        source_order,
        source_var,
        expr,
    })
}

/// `f''(1) = 6 > 0`, `f''(1) > 0`, `0 < f''(1)`: one comparison whose one
/// side is a derivative (or value) at a written point.
fn parse_deriv_compare(text: &str) -> Option<LineShape> {
    let chars: Vec<(usize, char)> = text.char_indices().collect();
    let mut depth = 0i32;
    let mut found: Option<(usize, usize, &'static str)> = None;
    let mut at = 0;
    while at < chars.len() {
        let (byte_at, c) = chars[at];
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '<' | '>' | '\u{2264}' | '\u{2265}' if depth == 0 => {
                if found.is_some() {
                    return None;
                }
                let (op, width): (&'static str, usize) = match c {
                    '<' if chars.get(at + 1).is_some_and(|&(_, n)| n == '=') => ("<=", 2),
                    '>' if chars.get(at + 1).is_some_and(|&(_, n)| n == '=') => (">=", 2),
                    '<' => ("<", 1),
                    '>' => (">", 1),
                    '\u{2264}' => ("<=", 1),
                    _ => (">=", 1),
                };
                let end = chars.get(at + width).map_or(text.len(), |&(b, _)| b);
                found = Some((byte_at, end, op));
                at += width;
                continue;
            }
            _ => {}
        }
        at += 1;
    }
    let (op_start, op_end, op) = found?;
    let left = text[..op_start].trim();
    let right = text[op_end..].trim();
    if left.is_empty() || right.is_empty() {
        return None;
    }
    // (name, order, point) for one side, with any value chained to it.
    let point_side = |side: &str| -> Option<(char, u8, Rational, Option<String>)> {
        if let Some((token, middle)) = split_exact_equality(side) {
            if let Some(lhs) = parse_deriv_lhs(token) {
                if let DerivArg::Point(point) = lhs.arg {
                    return Some((lhs.name, lhs.order, point, Some(middle.trim().to_string())));
                }
            }
            if let Some((name, point)) = parse_point_call_lhs(token) {
                return Some((name, 0, point, Some(middle.trim().to_string())));
            }
            return None;
        }
        if let Some(lhs) = parse_deriv_lhs(side) {
            if let DerivArg::Point(point) = lhs.arg {
                return Some((lhs.name, lhs.order, point, None));
            }
        }
        if let Some((name, point)) = parse_point_call_lhs(side) {
            return Some((name, 0, point, None));
        }
        None
    };
    if let Some((name, order, point, middle)) = point_side(left) {
        if split_top_equals(right).is_some_and(|parts| parts.len() > 1) {
            return None;
        }
        return Some(LineShape::DerivCompare {
            name,
            order,
            point,
            middle,
            op,
            threshold: right.to_string(),
            flipped: false,
        });
    }
    if let Some((name, order, point, middle)) = point_side(right) {
        if split_top_equals(left).is_some_and(|parts| parts.len() > 1) {
            return None;
        }
        return Some(LineShape::DerivCompare {
            name,
            order,
            point,
            middle,
            op,
            threshold: left.to_string(),
            flipped: true,
        });
    }
    None
}

/// `at x = 1, dy/dx = -1`: the rest of the line read as its own line, with
/// the point said before the comma carried onto the derivative.
fn classify_at_prefix(text: &str) -> Option<LineShape> {
    let trimmed = text.trim_start();
    let rest = trimmed.strip_prefix("at")?;
    if !rest.chars().next().is_some_and(|c| c.is_whitespace()) {
        return None;
    }
    let rest = rest.trim_start();
    let var = rest.chars().next()?;
    if !var.is_ascii_alphabetic() {
        return None;
    }
    let after = rest[var.len_utf8()..].trim_start();
    let after = after.strip_prefix('=')?.trim_start();
    // The point ends at the first top-level comma.
    let mut depth = 0i32;
    let mut comma = None;
    for (at, c) in after.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                comma = Some(at);
                break;
            }
            _ => {}
        }
    }
    let comma = comma?;
    let point = rational_value(&after[..comma])?;
    let inner = classify_line(after[comma + 1..].trim());
    match inner {
        LineShape::Deriv { lhs, rhs }
            if matches!(lhs.arg, DerivArg::Symbolic(w) if w == var.to_ascii_lowercase()) =>
        {
            Some(LineShape::Deriv {
                lhs: DerivLhs {
                    arg: DerivArg::Point(point),
                    ..lhs
                },
                rhs,
            })
        }
        LineShape::Deriv { .. } => Some(LineShape::Other),
        _ => None,
    }
}

fn classify_line(text: &str) -> LineShape {
    if text.len() > MAX_FUNCTION_LINE || text.starts_with("given") {
        return LineShape::Other;
    }
    if let Some(shape) = classify_at_prefix(text) {
        return shape;
    }
    if let Some(shape) = parse_deriv_compare(text) {
        return shape;
    }
    // Two plain definitions on one line.
    if text.contains(',') {
        let parts = split_top_commas(text);
        if parts.len() > 1 {
            let mut defs = Vec::new();
            let mut all = true;
            for part in &parts {
                match split_exact_equality(part)
                    .filter(|(left, right)| {
                        !right.trim_start().starts_with('{')
                            && (parse_call_lhs(left).is_some() || parse_bare_lhs(left).is_some())
                    }) {
                    Some((left, right)) => {
                        defs.push((left.trim().to_string(), right.trim().to_string()))
                    }
                    None => {
                        all = false;
                        break;
                    }
                }
            }
            if all {
                return LineShape::CommaDefs { parts: defs };
            }
        }
    }
    // A claim chained through two equals signs.
    if let Some(parts) = split_top_equals(text) {
        if parts.len() == 3 {
            let [left, mid, tail] = parts.as_slice() else {
                return LineShape::Other;
            };
            if !mid.starts_with('{') {
                // A plain name before a derivative token (`a(t) = v'(t) = ...`,
                // `v = dh/dt = ...`) is an alias for that derivative; a
                // derivative token before an expression (`f'(x) = ... = 0`)
                // is a chained claim.
                let named = parse_call_lhs(left)
                    .map(|(name, param)| (name, Some(param)))
                    .or_else(|| parse_bare_lhs(left).map(|name| (name, None)));
                if let Some((name, param)) = named {
                    if let Some(source) = alias_source(mid) {
                        if let Some(shape) =
                            alias_shape(name, param, source, Some(tail.clone()))
                        {
                            return shape;
                        }
                    }
                }
                if let Some(lhs) = parse_deriv_lhs(left) {
                    return LineShape::DerivChain {
                        lhs,
                        mid: mid.clone(),
                        tail: tail.clone(),
                    };
                }
            }
            return LineShape::Other;
        }
        if parts.len() > 3 {
            return LineShape::Other;
        }
    }
    let Some((left, right)) = split_exact_equality(text) else {
        return LineShape::Other;
    };
    if let Some((name, param)) = parse_call_lhs(left) {
        if right.trim_start().starts_with('{') {
            return LineShape::Other;
        }
        if let Some(source) = alias_source(right) {
            if let Some(shape) = alias_shape(name, Some(param), source, None) {
                return shape;
            }
        }
        return LineShape::CallDef {
            name,
            param,
            body: right.to_string(),
        };
    }
    if let Some(lhs) = parse_deriv_lhs(left) {
        return LineShape::Deriv {
            lhs,
            rhs: right.to_string(),
        };
    }
    if let Some((name, point)) = parse_point_call_lhs(left) {
        return LineShape::PointCall {
            name,
            point,
            rhs: right.to_string(),
        };
    }
    if let Some(name) = parse_bare_lhs(left) {
        if right.trim_start().starts_with('{') {
            return LineShape::Other;
        }
        if let Some(source) = alias_source(right) {
            if let Some(shape) = alias_shape(name, None, source, None) {
                return shape;
            }
        }
        return LineShape::BareDef {
            name,
            body: right.to_string(),
        };
    }
    LineShape::Other
}

/// The derivative variables a box writes for one name, from Leibniz lines.
fn deriv_vars_for(shapes: &[LineShape], name: char) -> Vec<char> {
    let mut out = Vec::new();
    let mut push = |var: char| {
        if !out.contains(&var) {
            out.push(var);
        }
    };
    for shape in shapes {
        match shape {
            LineShape::Deriv { lhs, .. } | LineShape::DerivChain { lhs, .. } => {
                if lhs.name == name {
                    if let DerivArg::Symbolic(var) = lhs.arg {
                        push(var);
                    }
                }
            }
            LineShape::AliasDeriv {
                source_name,
                source_var: Some(var),
                ..
            } if *source_name == name => {
                push(*var);
            }
            _ => {}
        }
    }
    out
}

/// The body a derivative alias stands for: the source body expanded,
/// differentiated the written number of times, and read in the alias's
/// own parameter letter. Only rational bodies qualify; anything else
/// stays unregistered and grey.
fn alias_deriv_body(
    defs: &HashMap<char, FuncDef>,
    source: char,
    order: u8,
    target: char,
) -> Option<String> {
    let source_def = defs.get(&source)?;
    if source_def.integral.is_some() || order == 0 || order > 4 {
        return None;
    }
    let mut definitions = HashMap::new();
    let mut params = HashMap::new();
    for (name, def) in defs {
        definitions.insert(*name, def.body.clone());
        params.insert(*name, def.param);
    }
    let expanded = super::givens::expand_calls(
        &source_def.body,
        &definitions,
        &params,
        &HashSet::new(),
    )
    .ok()?;
    let mut expanded_x = expanded;
    let mut seen: Vec<char> = Vec::new();
    for def in defs.values() {
        if def.param != 'x' && !seen.contains(&def.param) {
            seen.push(def.param);
            expanded_x = super::givens::rewrite_param_word(&expanded_x, def.param);
        }
    }
    let expr = parse(&expanded_x).ok()?;
    if expr.has_special() || expr.contains_trig() || expr.has_exp_log() {
        return None;
    }
    let mut current = RationalFunction::from_expr(&expr).ok()?;
    for _ in 0..order {
        current = current.derivative().ok()?;
    }
    let rendered = render_rational(&current)?;
    if target == 'x' {
        Some(rendered)
    } else {
        Some(super::givens::replace_param_word(
            &rendered,
            'x',
            &target.to_string(),
        ))
    }
}

fn infer_bare_param(body: &str, name: char, shapes: &[LineShape]) -> char {
    // `dA/dr` fixes the parameter outright.
    for var in deriv_vars_for(shapes, name) {
        // A Leibniz variable that the body actually uses wins; a bare
        // `A'` carries no variable and falls through to the body scan.
        if standalone_letters(body).contains(&var) {
            return var;
        }
    }
    let letters = standalone_letters(body);
    if letters.contains(&'x') {
        return 'x';
    }
    let mut others: Vec<char> = Vec::new();
    for letter in letters {
        if letter != 'e' && !others.contains(&letter) {
            others.push(letter);
        }
    }
    if others.len() == 1 {
        others[0]
    } else {
        'x'
    }
}

/// An exact number written without letters: `12`, `-3/4`, `pi/3`, `sqrt(2)`.
fn is_number(text: &str) -> bool {
    let text = text.trim();
    !text.is_empty()
        && text.len() <= 128
        && !text.contains(['=', '<', '>', ',', '{'])
        && text.chars().any(|c| c.is_ascii_digit() || c.is_alphabetic())
        && text
            .split(|c: char| !c.is_alphabetic())
            .filter(|word| !word.is_empty())
            .all(|word| matches!(word, "pi" | "π" | "e" | "sqrt" | "ln" | "sin" | "cos" | "tan" | "sec" | "csc" | "cot"))
}

/// `f(e) = e^2` or `f''(pi/2) = -1`: the function, how often it is
/// differentiated, the closed point and the closed value.
fn exact_call(text: &str) -> Option<(char, u8, &str, &str)> {
    let (call, claimed) = split_exact_equality(text)?;
    let call = call.trim();
    let name = call.chars().next().filter(char::is_ascii_alphabetic)?;
    let rest = call[1..].trim_start_matches('\'');
    let order = u8::try_from(call.len() - 1 - rest.len()).ok()?;
    let point = rest.strip_prefix('(')?.strip_suffix(')')?;
    let mut depth = 0i32;
    let one_pair = point.chars().all(|c| {
        depth += i32::from(c == '(') - i32::from(c == ')');
        depth >= 0
    });
    (one_pair && is_number(point) && is_number(claimed)).then_some((name, order, point, claimed.trim()))
}

impl FunctionScope {
    /// The value a letter is given on its own line, `x = 2`.
    fn stated_value(&self, at: usize, letter: char) -> Option<&str> {
        let (left, right) = split_exact_equality(self.lines.get(at)?)?;
        (left.trim().chars().eq([letter]) && is_number(right)).then(|| right.trim())
    }

    /// The nearest value of `letter` stated between a function and line
    /// `at`: the point a bare `dy/dx = 12` or `y = 8` then speaks of.
    fn standing_point(&self, at: usize, name: char) -> Option<(String, usize)> {
        let def = self.defs.get(&name)?;
        (def.at + 1..at).rev().find_map(|i| {
            [def.param, def.param.to_ascii_uppercase()]
                .into_iter()
                .find_map(|letter| Some((self.stated_value(i, letter)?.to_string(), i)))
        })
    }

    /// Whether the line only picks the point that a later bare value of the
    /// function or its derivative is read at. Once an equation has been
    /// solved above it, `x = 2` is an answer and stays with the algebra.
    fn has_explicit_point_deriv(&self) -> bool {
        self.point_derivs
            .iter()
            .any(|pd| pd.order == 1 && pd.explicit && self.defs.contains_key(&pd.name))
    }

    fn picks_point(&self, at: usize) -> bool {
        self.defs.values().any(|def| {
            def.at < at
                && self.stated_value(at, def.param).is_some()
                && (def.at + 1..at).all(|i| {
                    !matches!(self.shapes[i], LineShape::Other) || self.stated_value(i, def.param).is_some()
                })
                && (at + 1..self.shapes.len()).any(|i| match &self.shapes[i] {
                    LineShape::Deriv { lhs, rhs } => {
                        self.defs.get(&lhs.name).is_some_and(|d| d.at == def.at) && is_number(rhs)
                    }
                    LineShape::BareDef { name, body } => {
                        self.defs.get(name).is_some_and(|d| d.at == def.at) && is_number(body)
                    }
                    _ => false,
                })
        })
    }

    /// Whether a derivative was already written as a function, so that a
    /// bare number after it is a slope to solve for, not a second answer.
    fn stated_as_function(&self, at: usize, name: char, order: u8) -> bool {
        self.deriv_stmts.get(&(name, order)).is_some_and(|stmt| stmt.at < at && !is_number(&stmt.body))
    }

    /// A bare number for the function (`order` 0) or its derivative, read
    /// at the point stated above it.
    fn check_standing_value(&self, name: char, order: u8, point: &str, point_at: usize, claimed: &str) -> Result<FunctionVerdict, StepError> {
        self.check_conflict(name)?;
        let def = self.defs.get(&name).ok_or(StepError::UnknownGiven)?;
        let used = vec![def.at, point_at];
        if let (Some(at), Some(claimed)) = (rational_value(point), rational_value(claimed)) {
            let actual = match order {
                0 => self.eval_def_at(name, at),
                1 => self.true_deriv_value(name, at),
                _ => self.deriv_body_text(name, order, BodyMode::True).and_then(|body| self.eval_text_at(&body, at)),
            };
            if let Some(actual) = actual {
                return Ok(if actual == claimed {
                    FunctionVerdict::Right { used }
                } else {
                    FunctionVerdict::Wrong { counterexample: Counterexample::numbers(actual, claimed), used }
                });
            }
        }
        self.check_exact_value(name, order, point, claimed, used)
    }

    /// Puts the point into the function (`order` 0) or its derivative and
    /// lets the exact constant lanes compare the two numbers: angles, roots,
    /// `f(1) = 1/e`.
    fn check_exact_value(&self, name: char, order: u8, point: &str, claimed: &str, used: Vec<usize>) -> Result<FunctionVerdict, StepError> {
        self.check_conflict(name)?;
        let def = self.defs.get(&name).ok_or(StepError::UnknownGiven)?;
        // The integral may break before this point, which its integrand at
        // the point does not say.
        if def.integral.is_some() {
            return Err(StepError::UnsupportedGiven);
        }
        let body = match order {
            0 => self.expand_text(&def.body).ok(),
            _ => self.deriv_body_text(name, order, BodyMode::True),
        }
        .ok_or(StepError::UnsupportedGiven)?;
        let value = super::substitute_var(&body, 'x', &format!("({point})"));
        if value.len() > MAX_FUNCTION_LINE {
            return Err(StepError::UnsupportedGiven);
        }
        // `x^x` at `0`, or `x/|x|` in a slope there: folding could still give
        // a number where there is none.
        if !parse(&value).is_ok_and(|number| super::definite::has_value(&number)) {
            return Err(StepError::UnsupportedGiven);
        }
        if super::implicit::same_number(&value, claimed) {
            return Ok(FunctionVerdict::Right { used });
        }
        let exact = |text: &str| ExactConst::from_expr(&parse(text).ok()?);
        if let (Some(actual), Some(claimed)) = (exact(&value), exact(claimed)) {
            if actual.proved_ne(&claimed) {
                return Ok(FunctionVerdict::Wrong { counterexample: Counterexample::quadratic(AlgebraicEvidence::ConstantValues { left: actual.text(), right: claimed.text() }), used });
            }
        }
        let value = ChainValue::Expr(value);
        match continuation_claim(&value, &value, claimed, &ChainContext::new(&[])).0 {
            ChainVerdict::Right | ChainVerdict::DomainOnly(_) => Ok(FunctionVerdict::Right { used }),
            ChainVerdict::Wrong(counterexample) => Ok(FunctionVerdict::Wrong { counterexample, used }),
            ChainVerdict::Grey(_) => Err(StepError::UnsupportedGiven),
        }
    }

    pub fn new(lines: &[&str]) -> Self {
        Self::stated(lines).worked_out()
    }

    /// What the lines say of each function, enough to read off its letter
    /// and its body. The page's claims are judged by `worked_out` too.
    pub(crate) fn stated(lines: &[&str]) -> Self {
        let owned: Vec<String> = lines.iter().map(|line| line.trim().to_string()).collect();
        let mut given_names: HashSet<char> = HashSet::new();
        for line in &owned {
            if let Some(rest) = line.strip_prefix("given") {
                let word: String = rest
                    .trim_start()
                    .chars()
                    .take_while(|c| c.is_ascii_alphabetic())
                    .collect();
                let mut chars = word.chars();
                if let (Some(name), None) = (chars.next(), chars.next()) {
                    if name.is_ascii_alphabetic() && name != 'x' {
                        given_names.insert(name);
                    }
                }
            }
        }
        let shapes: Vec<LineShape> = owned.iter().map(|line| classify_line(line)).collect();

        let mut call_first: HashMap<char, usize> = HashMap::new();
        let mut bare_first: HashMap<char, usize> = HashMap::new();
        let mut deriv_token_names: HashSet<char> = HashSet::new();
        for (at, shape) in shapes.iter().enumerate() {
            match shape {
                LineShape::CallDef { name, .. } => {
                    call_first.entry(*name).or_insert(at);
                }
                LineShape::BareDef { name, .. } => {
                    bare_first.entry(*name).or_insert(at);
                }
                LineShape::Deriv { lhs, .. } | LineShape::DerivChain { lhs, .. } => {
                    deriv_token_names.insert(lhs.name);
                }
                LineShape::AliasDeriv {
                    name,
                    param,
                    source_name,
                    ..
                } => {
                    deriv_token_names.insert(*source_name);
                    if param.is_some() {
                        call_first.entry(*name).or_insert(at);
                    } else {
                        bare_first.entry(*name).or_insert(at);
                    }
                }
                LineShape::CommaDefs { parts } => {
                    for (left, _) in parts {
                        if let Some((name, _)) = parse_call_lhs(left) {
                            call_first.entry(name).or_insert(at);
                        } else if let Some(name) = parse_bare_lhs(left) {
                            bare_first.entry(name).or_insert(at);
                        }
                    }
                }
                _ => {}
            }
        }
        // A bare name the page differentiates only by naming its tangent
        // or normal (`y = x^2` then `tangent at x = 3: y = 6x - 9`) is a
        // definition here too.
        for line in &owned {
            if let Some((_, rest, _)) = parse_tangent_prefix(line) {
                let letters = standalone_letters(&rest);
                for name in bare_first.keys() {
                    if letters.contains(name) {
                        deriv_token_names.insert(*name);
                    }
                }
            }
        }

        // An initial value problem states the derivative and a value
        // before the function itself; that last statement is the claim
        // to judge, not a definition. A derivative stated before its
        // function without a value line is just a reordered derivation.
        let mut first_deriv1: HashMap<char, usize> = HashMap::new();
        for (at, shape) in shapes.iter().enumerate() {
            if let LineShape::Deriv { lhs, rhs } = shape {
                if lhs.order == 1
                    && matches!(lhs.arg, DerivArg::Symbolic(_) | DerivArg::Bare)
                    && rational_value(rhs) != Some(Rational::ZERO)
                {
                    first_deriv1.entry(lhs.name).or_insert(at);
                }
            }
        }
        let mut ivp_names: HashSet<char> = HashSet::new();
        for (name, call_at) in &call_first {
            let Some(deriv_at) = first_deriv1.get(name) else {
                continue;
            };
            if deriv_at >= call_at {
                continue;
            }
            let has_value = shapes.iter().enumerate().any(|(at, shape)| {
                at < *call_at
                    && matches!(shape, LineShape::PointCall { name: n, rhs, .. } if n == name && rational_value(rhs).is_some())
            });
            if has_value {
                ivp_names.insert(*name);
            }
        }

        let values = super::givens::unknown_values(lines);
        let mut defs: HashMap<char, FuncDef> = HashMap::new();
        for (name, at) in &call_first {
            if ivp_names.contains(name) || given_names.contains(name) || values[*at] {
                continue;
            }
            // A probability call (`E(X) = ...`) belongs to the
            // probability lane, never to a bare definition.
            if is_probability_claim(&owned[*at]) {
                continue;
            }
            if let LineShape::CallDef { param, body, .. } = &shapes[*at] {
                // `f(x) = ... on [0, 2]` defines the function on that
                // interval: the body is the part before it, and the
                // interval is remembered for absolute-extremum claims.
                let (stripped, domain) = super::worded::split_domain_suffix(body);
                let stripped_body = stripped.to_string();
                let integral = parse_integral_body(&stripped_body, *param);
                defs.insert(
                    *name,
                    FuncDef {
                        param: *param,
                        body: stripped_body,
                        at: *at,
                        integral,
                        domain,
                    },
                );
            }
            if let LineShape::CommaDefs { parts } = &shapes[*at] {
                for (left, body) in parts {
                    if let Some((part_name, param)) = parse_call_lhs(left) {
                        if part_name == *name && !defs.contains_key(name) {
                            defs.insert(
                                *name,
                                FuncDef {
                                    param,
                                    body: body.clone(),
                                    at: *at,
                                    integral: parse_integral_body(body, param),
                                    domain: None,
                                },
                            );
                        }
                    }
                }
            }
        }
        for (name, at) in &bare_first {
            if call_first.contains_key(name)
                || given_names.contains(name)
                || ivp_names.contains(name)
                || !deriv_token_names.contains(name)
            {
                continue;
            }
            if let LineShape::BareDef { body, .. } = &shapes[*at] {
                let param = infer_bare_param(body, *name, &shapes);
                defs.insert(
                    *name,
                    FuncDef {
                        param,
                        body: body.clone(),
                        at: *at,
                        integral: None,
                        domain: None,
                    },
                );
            }
            if let LineShape::CommaDefs { parts } = &shapes[*at] {
                for (left, body) in parts {
                    if let Some(part_name) = parse_bare_lhs(left) {
                        if part_name == *name && !defs.contains_key(name) {
                            let param = infer_bare_param(body, *name, &shapes);
                            defs.insert(
                                *name,
                                FuncDef {
                                    param,
                                    body: body.clone(),
                                    at: *at,
                                    integral: None,
                                    domain: None,
                                },
                            );
                        }
                    }
                }
            }
        }

        // A name defined as another function's derivative takes that
        // derivative's body, read in the new name's own parameter.
        // Sources may themselves be such names, so pass a few times.
        let mut alias_names: HashSet<char> = HashSet::new();
        for _pass in 0..4 {
            let mut changed = false;
            for (at, shape) in shapes.iter().enumerate() {
                let LineShape::AliasDeriv {
                    name,
                    param,
                    source_name,
                    source_order,
                    source_var,
                    ..
                } = shape
                else {
                    continue;
                };
                if defs.contains_key(name)
                    || given_names.contains(name)
                    || ivp_names.contains(name)
                {
                    continue;
                }
                let Some(source) = defs.get(source_name) else {
                    continue;
                };
                if let Some(written) = source_var {
                    if *written != source.param {
                        continue;
                    }
                }
                let target = param.or(*source_var).unwrap_or(source.param);
                if let Some(body) = alias_deriv_body(&defs, *source_name, *source_order, target)
                {
                    defs.insert(
                        *name,
                        FuncDef {
                            param: target,
                            body,
                            at,
                            integral: None,
                            domain: None,
                        },
                    );
                    alias_names.insert(*name);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        // A lone `on [a, b]` line after the definition states the same
        // domain, but only when the page defines exactly one function;
        // two different lone intervals, or one already stated on the
        // definition line, leave the domain undecided and unjudged.
        if defs.len() == 1 {
            let mut stated: Option<(Rational, Rational)> = None;
            let mut undecided = false;
            for (at, shape) in shapes.iter().enumerate() {
                if matches!(shape, LineShape::Other) {
                    if let Some(interval) = super::worded::domain_line_value(&owned[at]) {
                        match stated {
                            None => stated = Some(interval),
                            Some(held) if held == interval => {}
                            Some(_) => undecided = true,
                        }
                    }
                }
            }
            if !undecided {
                if let Some(interval) = stated {
                    if let Some(def) = defs.values_mut().next() {
                        match def.domain {
                            None => def.domain = Some(interval),
                            Some(held) if held != interval => def.domain = None,
                            _ => {}
                        }
                    }
                }
            }
        }

        let conflicted: HashSet<char> = defs
            .keys()
            .copied()
            .filter(|name| given_names.contains(name))
            .collect();

        let mut deriv_stmts: HashMap<(char, u8), DerivStmt> = HashMap::new();
        let mut point_derivs: Vec<PointDeriv> = Vec::new();
        let mut ivp_derivs: HashMap<char, (String, usize, char)> = HashMap::new();
        let mut given_seconds: HashMap<char, (String, usize)> = HashMap::new();
        for (at, shape) in shapes.iter().enumerate() {
            let (lhs, rhs) = match shape {
                LineShape::Deriv { lhs, rhs } => (lhs, rhs),
                LineShape::DerivChain { lhs, mid, .. } => (lhs, mid),
                _ => continue,
            };
            match lhs.arg {
                DerivArg::Point(point) => {
                    point_derivs.push(PointDeriv {
                        name: lhs.name,
                        order: lhs.order,
                        point,
                        rhs: rhs.clone(),
                        at,
                        explicit: !owned[at].trim_start().starts_with("at "),
                    });
                }
                DerivArg::Symbolic(_) | DerivArg::Bare => {
                    if rational_value(rhs) == Some(Rational::ZERO) {
                        continue;
                    }
                    let var = if let DerivArg::Symbolic(var) = lhs.arg {
                        var
                    } else {
                        defs.get(&lhs.name).map_or('x', |def| def.param)
                    };
                    if defs.contains_key(&lhs.name) {
                        deriv_stmts
                            .entry((lhs.name, lhs.order))
                            .or_insert_with(|| DerivStmt {
                                body: rhs.clone(),
                                at,
                            });
                    } else if given_names.contains(&lhs.name) {
                        continue;
                    } else if lhs.order == 2 {
                        given_seconds.entry(lhs.name).or_insert_with(|| (rhs.clone(), at));
                    } else if lhs.order == 1 {
                        ivp_derivs
                            .entry(lhs.name)
                            .or_insert_with(|| (rhs.clone(), at, var));
                    }
                }
            }
        }

        let mut ivps: HashMap<char, IvP> = HashMap::new();
        let mut ivp_premise_ats: HashSet<usize> = given_seconds
            .iter()
            .filter(|(name, (_, at))| ivp_derivs.get(name).is_none_or(|(_, first, _)| at < first))
            .map(|(_, (_, at))| *at)
            .collect();
        for (name, (body, at, var)) in &ivp_derivs {
            if !defs.contains_key(name) {
                let second = given_seconds.get(name).filter(|(_, above)| above < at).cloned();
                if second.is_none() {
                    ivp_premise_ats.insert(*at);
                }
                // `f'(0) = 1` before `f'(x)` is known is given too.
                ivp_premise_ats.extend(point_derivs.iter().filter(|pd| pd.name == *name && pd.at < *at).map(|pd| pd.at));
                ivps.insert(
                    *name,
                    IvP {
                        deriv_body: body.clone(),
                        deriv_at: *at,
                        deriv_param: *var,
                        second,
                        points: Vec::new(),
                        final_at: None,
                        final_body: String::new(),
                    },
                );
            }
        }
        for (at, shape) in shapes.iter().enumerate() {
            match shape {
                LineShape::PointCall { name, point, rhs } => {
                    if let Some(ivp) = ivps.get_mut(name) {
                        if rational_value(rhs).is_some() {
                            ivp.points.push((*point, rhs.clone(), at));
                            ivp_premise_ats.insert(at);
                        }
                    }
                }
                LineShape::CallDef { name, body, .. } => {
                    if let Some(ivp) = ivps.get_mut(name) {
                        if ivp.final_at.is_none() {
                            ivp.final_at = Some(at);
                            ivp.final_body = body.clone();
                        }
                    }
                }
                _ => {}
            }
        }

        let tangent_word = owned.iter().any(|line| {
            let lower = line.to_ascii_lowercase();
            lower.contains("tangent") || lower.contains("normal")
        });
        let mut scope = FunctionScope {
            lines: owned,
            shapes,
            defs,
            def_errors: HashMap::new(),
            deriv_stmts,
            point_derivs,
            ivps,
            ivp_premise_ats,
            conflicted,
            tangent_fix: None,
            linearisation_ats: HashSet::new(),
            linearisation_points: HashMap::new(),
            numeric_linearisations: HashSet::new(),
            chain_line: Vec::new(),
            has_function: false,
            tangent_word,
            alias_names,
            limit_conts: HashMap::new(),
        };
        scope.tangent_fix = scope.compute_tangent_fix();
        scope.linearisation_ats = scope.compute_linearisations();
        scope.numeric_linearisations = scope.compute_numeric_linearisations();
        scope.validate_definitions();
        scope
    }

    pub(crate) fn worked_out(mut self) -> Self {
        self.chain_line = self.compute_chain_lines();
        self.compute_limit_pages();
        self.has_function = !self.defs.is_empty() || !self.ivps.is_empty();
        self
    }

    fn definitions_map(&self) -> (HashMap<char, String>, HashMap<char, char>) {
        let mut definitions = HashMap::new();
        let mut params = HashMap::new();
        for (name, def) in &self.defs {
            definitions.insert(*name, def.body.clone());
            params.insert(*name, def.param);
        }
        (definitions, params)
    }

    fn expand_text(&self, text: &str) -> Result<String, StepError> {
        if text.len() > MAX_FUNCTION_LINE {
            return Err(StepError::GivenForm);
        }
        let (definitions, params) = self.definitions_map();
        let expanded = super::givens::expand_calls(text, &definitions, &params, &self.conflicted)?;
        Ok(self.rewrite_params(&expanded))
    }

    fn rewrite_params(&self, text: &str) -> String {
        let mut out = text.to_string();
        let mut seen: Vec<char> = Vec::new();
        for def in self.defs.values() {
            if def.param != 'x' && !seen.contains(&def.param) {
                seen.push(def.param);
                out = super::givens::rewrite_param_word(&out, def.param);
            }
        }
        out
    }

    fn validate_definitions(&mut self) {
        let (definitions, params) = self.definitions_map();
        let mut errors: HashMap<usize, StepError> = HashMap::new();
        for (name, def) in &self.defs {
            if self.conflicted.contains(name) {
                errors.insert(def.at, StepError::ConflictingGiven);
                continue;
            }
            let body = match &def.integral {
                Some(integral) => {
                    super::givens::rewrite_param_word(&integral.integrand, integral.diff_var)
                }
                None => def.body.clone(),
            };
            let expanded =
                super::givens::expand_calls(&body, &definitions, &params, &self.conflicted);
            let result = expanded.and_then(|text| {
                let rewritten = if def.param == 'x' {
                    text
                } else {
                    super::givens::rewrite_param_word(&text, def.param)
                };
                parse(&rewritten).map_err(StepError::Parse).map(|_| ())
            });
            if let Err(error) = result {
                errors.insert(def.at, error);
            }
        }
        for ivp in self.ivps.values() {
            let expanded = super::givens::expand_calls(
                &ivp.deriv_body,
                &definitions,
                &params,
                &self.conflicted,
            );
            if let Err(error) = expanded.and_then(|text| {
                let rewritten = if ivp.deriv_param == 'x' {
                    text
                } else {
                    super::givens::rewrite_param_word(&text, ivp.deriv_param)
                };
                parse(&rewritten).map_err(StepError::Parse).map(|_| ())
            }) {
                errors.entry(ivp.deriv_at).or_insert(error);
            }
        }
        self.def_errors = errors;
    }

    pub fn is_definition(&self, at: usize) -> bool {
        if self.ivp_premise_ats.contains(&at) {
            return true;
        }
        self.defs.values().any(|def| def.at == at)
    }

    pub fn definition_error(&self, at: usize) -> Option<StepError> {
        self.def_errors.get(&at).copied()
    }

    fn eval_text_at(&self, expanded: &str, point: Rational) -> Option<Rational> {
        if expanded.len() > MAX_FUNCTION_LINE {
            return None;
        }
        let substituted = super::givens::replace_param_word(expanded, 'x', &format_rational(point));
        if substituted.len() > 16384 {
            return None;
        }
        let expr = parse(&substituted).ok()?;
        if expr.names_x() {
            return None;
        }
        expr.constant()
    }

    fn eval_def_at(&self, name: char, point: Rational) -> Option<Rational> {
        let def = self.defs.get(&name)?;
        if def.integral.is_some() || self.conflicted.contains(&name) {
            return None;
        }
        let expanded = self.expand_text(&def.body).ok()?;
        self.eval_text_at(&expanded, point)
    }

    fn rational_of(&self, expanded: &str) -> Option<RationalFunction> {
        let expr = parse(expanded).ok()?;
        if expr.has_special() || expr.contains_trig() || expr.has_exp_log() {
            return None;
        }
        RationalFunction::from_expr(&expr).ok()
    }

    fn rf_defined_at(function: &RationalFunction, point: Rational) -> bool {
        if super::derivative::exact_value(function, point).is_none() {
            return false;
        }
        function
            .exclusions
            .iter()
            .all(|pole| pole.evaluate(point).is_none_or(|value| !value.is_zero()))
    }

    /// The exact derivative value from the rational derivative, when the
    /// body is rational. The outer `None` means the body is not rational;
    /// the inner `None` means the derivative is undefined at the point.
    fn deriv_value_rational(&self, name: char, point: Rational) -> Option<Option<Rational>> {
        let def = self.defs.get(&name)?;
        if def.integral.is_some() {
            return None;
        }
        let expanded = self.expand_text(&def.body).ok()?;
        let function = self.rational_of(&expanded)?;
        if !Self::rf_defined_at(&function, point) {
            return Some(None);
        }
        let derivative = function.derivative().ok()?;
        Some(super::derivative::exact_value(&derivative, point))
    }

    /// Whether the expanded integrand is unbroken from where the integral
    /// starts to `to`, both ends included.
    fn runs_to(&self, integral: &IntegralDef, expanded: &str, to: &str) -> bool {
        let in_x = super::givens::replace_param_word(expanded, integral.diff_var, "x");
        super::whole::whole_between(&[&in_x], &integral.from, to)
    }

    fn ftc_expected_text(&self, def: &FuncDef) -> Option<String> {
        let integral = def.integral.as_ref()?;
        let (definitions, params) = self.definitions_map();
        let expanded = super::givens::expand_calls(
            &integral.integrand,
            &definitions,
            &params,
            &self.conflicted,
        )
        .ok()?;
        if !self.runs_to(integral, &expanded, &integral.from) {
            return None;
        }
        let with_param =
            super::givens::replace_param_word(&expanded, integral.diff_var, &def.param.to_string());
        Some(self.rewrite_params(&with_param))
    }

    fn ftc_value_at(&self, def: &FuncDef, point: Rational) -> Option<Rational> {
        let integral = def.integral.as_ref()?;
        let (definitions, params) = self.definitions_map();
        let expanded = super::givens::expand_calls(
            &integral.integrand,
            &definitions,
            &params,
            &self.conflicted,
        )
        .ok()?;
        if !self.runs_to(integral, &expanded, &format_rational(point)) {
            return None;
        }
        let substituted = super::givens::replace_param_word(
            &expanded,
            integral.diff_var,
            &format_rational(point),
        );
        if substituted.len() > 16384 {
            return None;
        }
        let expr = parse(&substituted).ok()?;
        if expr.names_x() {
            // The integrand may still name the outer parameter.
            let rewritten = self.rewrite_params(&substituted);
            return self.eval_text_at(&rewritten, point);
        }
        expr.constant()
    }

    fn deriv_body_text(&self, name: char, order: u8, mode: BodyMode) -> Option<String> {
        let def = self.defs.get(&name)?;
        if self.conflicted.contains(&name) {
            return None;
        }
        if mode == BodyMode::Stated {
            let stmt = self.deriv_stmts.get(&(name, order))?;
            return self.expand_text(&stmt.body).ok();
        }
        if let Some(stmt) = self.deriv_stmts.get(&(name, order)) {
            if matches!(self.stmt_status(name, order), StmtStatus::Proven) {
                return self.expand_text(&stmt.body).ok();
            }
        }
        if order == 1 {
            if def.integral.is_some() {
                return self.ftc_expected_text(def);
            }
        } else if def.integral.is_some() {
            let expected = self.ftc_expected_text(def)?;
            let function = self.rational_of(&expected)?;
            let derivative = function.derivative().ok()?;
            return render_rational(&derivative);
        }
        let expanded = self.expand_text(&def.body).ok()?;
        let Some(mut function) = self.rational_of(&expanded) else {
            // Differentiated by rule, each step proved by the derivative lane.
            let mut body = expanded;
            for _ in 0..order {
                let next = crate::insight::render_nice(&super::derivative::diff_expr(&parse(&body).ok()?)?)?;
                if !matches!(self.judge_derivative(&body, &next), Ok(DerivativeCheck::Right { .. })) {
                    return None;
                }
                body = next;
            }
            return Some(body);
        };
        for _ in 0..order {
            function = function.derivative().ok()?;
        }
        render_rational(&function)
    }

    fn judge_derivative(
        &self,
        body_expanded: &str,
        rhs_expanded: &str,
    ) -> Result<DerivativeCheck, StepError> {
        let claim = format!("d/dx ({body_expanded}) = {rhs_expanded}");
        derivative_claim(&claim)
    }

    fn true_deriv_value(&self, name: char, point: Rational) -> Option<Rational> {
        let def = self.defs.get(&name)?;
        if def.integral.is_some() {
            return self.ftc_value_at(def, point);
        }
        if let Some(value) = self.deriv_value_rational(name, point) {
            return value;
        }
        if matches!(self.stmt_status(name, 1), StmtStatus::Proven) {
            let stmt = self.deriv_stmts.get(&(name, 1))?;
            let expanded = self.expand_text(&stmt.body).ok()?;
            if let Some(value) = self.eval_text_at(&expanded, point) {
                return Some(value);
            }
        }
        // The exact difference-quotient limit, through the limit lane.
        let body = self.expand_text(&def.body).ok()?;
        let at_value = self.eval_text_at(&body, point)?;
        let shifted =
            super::givens::replace_param_word(&body, 'x', &format!("{}+x", format_rational(point)));
        if shifted.len() > MAX_FUNCTION_LINE {
            return None;
        }
        let claim = format!(
            "lim_{{x->0}} (({shifted})-({}))/x = 0",
            format_rational(at_value)
        );
        let checked = limit_claim(&claim).ok()?;
        match checked.actual {
            LimitValue::Finite(value) => Some(value),
            _ => None,
        }
    }

    fn compute_tangent_fix(&self) -> Option<(char, Rational, usize)> {
        // A point written as a derivative token fixes the tangent on its
        // own. A point only said in words (`at x = 1, dy/dx = -1`) fixes
        // it only when the page says tangent or normal somewhere.
        let any_explicit = self
            .point_derivs
            .iter()
            .any(|pd| pd.order == 1 && pd.explicit && self.defs.contains_key(&pd.name));
        let mut found: Option<(char, Rational, usize)> = None;
        for pd in &self.point_derivs {
            if pd.order != 1 || !self.defs.contains_key(&pd.name) {
                continue;
            }
            if any_explicit && !pd.explicit {
                continue;
            }
            if !any_explicit && !pd.explicit && !self.tangent_word {
                continue;
            }
            match found {
                None => found = Some((pd.name, pd.point, pd.at)),
                Some((name, point, _)) => {
                    if name != pd.name || point != pd.point {
                        return None;
                    }
                }
            }
        }
        found
    }

    /// The page's tangent point as line `at` finds it: not that of a function
    /// left for another one, differentiated since. A line has no powers, so
    /// `x^2 + y^2 = 16` is no tangent either.
    fn tangent_fix_at(&self, at: usize) -> Option<(char, Rational, usize)> {
        if self.lines.get(at)?.contains(['^', '²']) {
            return None;
        }
        self.tangent_fix.filter(|(name, _, from)| {
            !self.defs.iter().any(|(other, def)| other != name && (from + 1..at).contains(&def.at) && self.sloped_between(def.at, at, *other))
        })
    }

    /// Lines that spell the linearisation out in numbers
    /// (`L(x) = 2 + (x - 4)/4 at x = 4`), marked so the scope lane
    /// judges them where they stand.
    pub fn compute_numeric_linearisations(&self) -> HashSet<usize> {
        self.lines
            .iter()
            .enumerate()
            .filter(|(_, line)| {
                super::worded::parse_numeric_linearisation(line.trim()).is_some()
            })
            .map(|(at, _)| at)
            .collect()
    }

    fn compute_linearisations(&mut self) -> HashSet<usize> {
        let mut out = HashSet::new();
        if let Some((fname, _, _)) = self.tangent_fix {
            for (at, shape) in self.shapes.iter().enumerate() {
                let LineShape::CallDef { name, body, .. } = shape else {
                    continue;
                };
                // `g(x) = 3x - 2` that is differentiated is a function itself.
                if *name == fname || self.deriv_stmts.keys().any(|(of, _)| of == name) {
                    continue;
                }
                let Some(def) = self.defs.get(name) else {
                    continue;
                };
                if def.at != at {
                    continue;
                }
                let Ok(expanded) = self.expand_text(body) else {
                    continue;
                };
                let Some(function) = self.rational_of(&expanded) else {
                    continue;
                };
                if function.numerator.degree().unwrap_or(0) <= 1
                    && function.denominator.degree().unwrap_or(0) == 0
                    && function.exclusions.is_empty()
                {
                    out.insert(at);
                }
            }
        }
        // The formula written out (`L(x) = f(2) + f'(2)(x - 2)`) needs no
        // separate point line: its own body fixes the point. The stored
        // body is then rewritten to the values it stands for, so later
        // statements about the new name read the same values.
        let mut rewrites: Vec<(usize, char, String)> = Vec::new();
        for (at, shape) in self.shapes.iter().enumerate() {
            let LineShape::CallDef { name, body, param } = shape else {
                continue;
            };
            if self.defs.get(name).is_none_or(|def| def.at != at) {
                continue;
            }
            let Some((fname, point)) = parse_linearisation_body(body) else {
                continue;
            };
            if fname == *name || !self.defs.contains_key(&fname) {
                continue;
            }
            let (Some(value), Some(slope)) = (
                self.eval_def_at(fname, point),
                self.true_deriv_value(fname, point),
            ) else {
                continue;
            };
            rewrites.push((
                at,
                *name,
                format!(
                    "({})+({})*(({param})-({}))",
                    format_rational(value),
                    format_rational(slope),
                    format_rational(point)
                ),
            ));
            self.linearisation_points.insert(at, (fname, point));
            out.insert(at);
        }
        for (at, name, body) in rewrites {
            if let Some(def) = self.defs.get_mut(&name) {
                if def.at == at {
                    def.body = body;
                }
            }
        }
        out
    }

    fn deriv_eq_info(&self, at: usize) -> Option<(char, u8)> {
        let (lhs, rhs) = match self.shapes.get(at)? {
            LineShape::Deriv { lhs, rhs } => (lhs, rhs),
            LineShape::DerivChain { lhs, tail, .. } => (lhs, tail),
            _ => return None,
        };
        if !self.defs.contains_key(&lhs.name) {
            return None;
        }
        if !matches!(lhs.arg, DerivArg::Symbolic(_) | DerivArg::Bare) {
            return None;
        }
        // `dy/dx = 0`, or `dy/dx = 12` under the derivative itself, asks
        // where the slope is that number. With a point stated above it, it
        // is the slope there instead.
        let asks = rational_value(rhs) == Some(Rational::ZERO)
            || (is_number(rhs)
                && self.stated_as_function(at, lhs.name, lhs.order)
                && self.standing_point(at, lhs.name).is_none());
        asks.then_some((lhs.name, lhs.order))
    }

    /// The number a `dy/dx = 12` line sets the derivative to.
    fn slope_asked(&self, at: usize) -> Option<&str> {
        match self.shapes.get(at)? {
            LineShape::Deriv { rhs, .. } if is_number(rhs) => Some(rhs.trim()),
            LineShape::DerivChain { tail, .. } if is_number(tail) => Some(tail.trim()),
            _ => None,
        }
    }

    /// `v(t) = 0` under a name defined as a derivative: it asks where
    /// that derivative is the written number, exactly as `dy/dx = 0`
    /// asks where the slope is nought.
    fn alias_eq_info(&self, at: usize) -> Option<(char, &str)> {
        match self.shapes.get(at)? {
            LineShape::CallDef { name, body, .. } | LineShape::BareDef { name, body } => {
                if self.alias_names.contains(name)
                    && rational_value(body).is_some()
                    && self.defs.contains_key(name)
                {
                    Some((*name, body.trim()))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn is_plain_equation_at(&self, at: usize) -> bool {
        let Some(text) = self.lines.get(at) else {
            return false;
        };
        if split_exact_equality(text).is_none() && !text.contains(" or ") {
            return false;
        }
        let text = self.rewrite_params(text);
        matches!(parse_relation_line(&text), Ok(LineSet::Equation(_))) || solves_alone(&text) || stated_answers(&text).is_some()
    }

    fn is_starter_at(&self, at: usize) -> bool {
        if at == 0 {
            return false;
        }
        let LineShape::Deriv { lhs, .. } = &self.shapes[at - 1] else {
            return false;
        };
        if !self.defs.contains_key(&lhs.name)
            || !matches!(lhs.arg, DerivArg::Symbolic(_) | DerivArg::Bare)
        {
            return false;
        }
        let Some((_, right)) = asked_sides(&self.lines[at]) else {
            return false;
        };
        if rational_value(right) != Some(Rational::ZERO) && !(is_number(right) && self.stated_as_function(at, lhs.name, lhs.order)) {
            return false;
        }
        for mode in [BodyMode::True, BodyMode::Stated] {
            let Some(body) = self.deriv_body_text(lhs.name, lhs.order, mode) else {
                continue;
            };
            let Ok(expanded) = self.expand_text(&self.lines[at]) else {
                continue;
            };
            let Some((left, _)) = asked_sides(&expanded) else {
                continue;
            };
            if same_function(left, &body) {
                return true;
            }
        }
        false
    }

    /// Whether the line asks where one of the page's functions, or a slope of
    /// one, is nought: `x^2 - 4x + 3 = 0` under `f(x) = x^2 - 4x + 3`, or where
    /// the function as written has another value. That is a new question,
    /// whatever was solved above it.
    pub fn asks_for_zero(&self, at: usize) -> bool {
        let written = |left: &str, right: &str| rational_value(right).is_some() && self.defs.values().any(|def| def.at < at && def.integral.is_none() && compact(left) == compact(&def.body));
        if self.lines[at].split_once('=').is_some_and(|(left, right)| !is_number(left) && written(left, right)) {
            return true;
        }
        let Ok(line) = self.expand_text(&self.lines[at]) else { return false };
        let Some((left, _)) = asked_sides(&line).filter(|(_, right)| rational_value(right) == Some(Rational::ZERO)) else { return false };
        self.defs.values().any(|def| def.at < at && def.integral.is_none())
            && self.defs.iter().filter(|(_, def)| def.at < at).any(|(name, _)| {
                (0..=2).filter_map(|order| self.deriv_body_text(*name, order, BodyMode::True)).any(|body| same_function(left, &body))
            })
    }

    /// Whether the line only says what the variable is, `x = 3 or x = -1`,
    /// `t = 2, 6` or `x = ±2`.
    pub fn is_answer(&self, at: usize) -> bool {
        let line = self.rewrite_params(&self.lines[at]);
        let mut pieces = line.split(" or ").flat_map(|piece| piece.split(','));
        let value = |piece: &str| piece.trim().strip_prefix('x').and_then(|rest| rest.trim_start().strip_prefix('=').map(str::to_string));
        let closed = |text: &str| !text.trim().is_empty() && !text.contains('=') && !standalone_letters(text).contains(&'x');
        pieces.next().and_then(value).is_some_and(|first| closed(&first)) && pieces.all(|piece| closed(&value(piece).unwrap_or_else(|| piece.to_string())))
    }

    /// Whether the line turns from an answer above it, `x = 2` on line `last`,
    /// past a value of a function to another equation. That `x = 2` solves it
    /// too says nothing.
    pub fn turns_away(&self, last: usize, at: usize) -> bool {
        let valued = |shape: &LineShape| matches!(shape, LineShape::PointCall { name, .. } if self.defs.contains_key(name));
        self.is_answer(last) && !self.is_answer(at) && !self.asks_for_zero(at) && self.shapes[last + 1..at].iter().any(valued)
            && asked_sides(&self.lines[at]).is_some_and(|(_, right)| rational_value(right) == Some(Rational::ZERO))
    }

    fn compute_chain_lines(&self) -> Vec<bool> {
        let mut out = vec![false; self.lines.len()];
        for at in 0..self.lines.len() {
            if self.deriv_eq_info(at).is_some()
                || self.alias_eq_info(at).is_some()
                || (self.is_plain_equation_at(at)
                    && (self.is_starter_at(at) || (at > 0 && out[at - 1] && !self.leaves_chain(at))))
            {
                out[at] = true;
            }
        }
        out
    }

    /// Whether the line under a solved slope asks about the function itself,
    /// or about another slope.
    fn leaves_chain(&self, at: usize) -> bool {
        self.asks_for_zero(at)
            && self.chain_stmt(at).and_then(|(name, order, _)| self.deriv_body_text(name, order, BodyMode::True)).is_some_and(|body| {
                asked_sides(&self.rewrite_params(&self.lines[at])).is_some_and(|(left, _)| !same_function(left, &body))
            })
    }

    pub fn is_chain_eq(&self, at: usize) -> bool {
        self.chain_line.get(at).copied().unwrap_or(false)
    }

    pub fn expanded_line_text(&self, at: usize) -> Option<String> {
        if let Some((name, order)) = self.deriv_eq_info(at) {
            let body = self.deriv_body_text(name, order, BodyMode::True)?;
            return Some(format!("{body} = {}", self.slope_asked(at).unwrap_or("0")));
        }
        if let Some((name, tail)) = self.alias_eq_info(at) {
            let body = self.deriv_body_text(name, 0, BodyMode::True)?;
            return Some(format!("{body} = {tail}"));
        }
        self.expand_text(self.lines.get(at)?).ok()
    }

    /// The line with a defined function substituted for its name, for the
    /// self-contained application lane: a bare leading name (`f is
    /// increasing on ...`) becomes its parenthesised body, and calls
    /// (`f(x) + 1 is ...`) expand. `None` when nothing changes, so the
    /// caller keeps the original verdict.
    pub fn application_line_text(&self, line: &str) -> Option<String> {
        let trimmed = line.trim();
        let first = trimmed.chars().next()?;
        if valid_name(first) && !self.conflicted.contains(&first) {
            if let Some(def) = self.defs.get(&first) {
                let rest = &trimmed[first.len_utf8()..];
                if rest.starts_with(" is ") || rest.starts_with(" has ") {
                    let body = super::givens::rewrite_param_word(&def.body, def.param);
                    return Some(format!("({body}){rest}"));
                }
            }
        }
        let expanded = self.expand_text(line).ok()?;
        (expanded != line).then_some(expanded)
    }

    /// The page's definitions as the worded judge reads them:
    /// conflicted names and linearisation lines are not subjects a
    /// worded claim can be about, so they are left out.
    fn worded_defs(&self) -> Vec<super::worded::WordedDef> {
        self.defs
            .iter()
            .filter(|(name, def)| {
                !self.conflicted.contains(name)
                    && !self.linearisation_ats.contains(&def.at)
                    && super::worded::parse_numeric_linearisation(&self.lines[def.at]).is_none()
            })
            .map(|(name, def)| super::worded::WordedDef {
                name: *name,
                // The long forms the worded judge builds are read in
                // `x`, so the body is rewritten to that variable here,
                // as `application_line_text` already does.
                body: super::givens::rewrite_param_word(&def.body, def.param),
                var: 'x',
                domain: def.domain,
            })
            .collect()
    }

    /// Judges a worded or shorthand application claim against this
    /// page's definitions, normalising it into a long form the
    /// application lane already reads. `None` when the line is not
    /// such a claim or its subject cannot be resolved on this page.
    pub fn worded_application(
        &self,
        line: &str,
    ) -> Option<Result<super::ApplicationCheck, StepError>> {
        let defs = self.worded_defs();
        super::worded::worded_application(line, &defs)
    }

    /// Whether `f(x) = -4` asks where a function given above has a value.
    pub fn asks_value(&self, at: usize) -> bool {
        matches!(self.shapes.get(at), Some(LineShape::CallDef { name, body, .. }) if is_number(body) && self.defs.get(name).is_some_and(|def| def.at < at))
    }

    /// Whether this line only states a definition's domain
    /// (`on [0, 2]`), so typed-box grouping carries it with the claim
    /// that needs it.
    pub fn is_domain_line(&self, at: usize) -> bool {
        matches!(self.shapes.get(at), Some(LineShape::Other))
            && super::worded::domain_line_value(&self.lines[at]).is_some()
    }

    /// A mean-value solve line (`c = 1`, `c = 1, c = -1`) following the
    /// ratio line `f'(c) = (f(b) - f(a))/(b - a)`. Each named point is
    /// judged on its own: strictly between the ends, with the exact
    /// derivative there equal to the average slope. One good point among
    /// several is enough for green; a point outside the ends or with a
    /// different exact slope is red. Anything unprovable stays `None`.
    pub fn mvt_c_verdict(
        &self,
        previous: &str,
        line: &str,
    ) -> Option<Result<FunctionVerdict, StepError>> {
        let (lhs, rhs) = previous.split_once('=')?;
        if !lhs.contains("(c)") {
            return None;
        }
        let name = lhs.chars().find(|c| c.is_ascii_alphabetic())?;
        if !valid_name(name) || self.conflicted.contains(&name) {
            return None;
        }
        let def = self.defs.get(&name)?;
        let (low, high) = parse_mvt_rhs(rhs, name)?;
        if low == high {
            return None;
        }
        let fa = self.eval_def_at(name, low)?;
        let fb = self.eval_def_at(name, high)?;
        let span = high.minus(low)?;
        let slope = fb.minus(fa)?.over(span)?;
        let body = self.deriv_body_text(name, 1, BodyMode::True)?;
        let (lo, hi) = if compare(low, high).ok() == Some(std::cmp::Ordering::Less) {
            (low, high)
        } else {
            (high, low)
        };
        let joined = line.replace(" or ", ", ");
        let mut values = Vec::new();
        for segment in joined.split(',') {
            let segment = segment.trim();
            let segment = segment
                .strip_prefix("c =")
                .or_else(|| segment.strip_prefix("c="))?;
            values.push(rational_value(segment.trim())?);
        }
        if values.is_empty() {
            return None;
        }
        let used = vec![def.at];
        for at in values {
            let actual = self.eval_text_at(&body, at)?;
            let inside = compare(lo, at).ok() == Some(std::cmp::Ordering::Less)
                && compare(at, hi).ok() == Some(std::cmp::Ordering::Less);
            if !inside || actual != slope {
                return Some(Ok(FunctionVerdict::Wrong {
                    counterexample: Counterexample::numbers(actual, slope),
                    used,
                }));
            }
        }
        Some(Ok(FunctionVerdict::Right { used }))
    }

    /// The equation a mean value line sets, `3x^2 - 1 = 3`, and the interval
    /// its answers must lie inside.
    fn mean_equation(&self, ratio: &str) -> Option<(String, Rational, Rational)> {
        let (lhs, rhs) = ratio.split_once('=')?;
        let name = parse_deriv_lhs(lhs).filter(|lhs| lhs.order == 1 && lhs.arg == DerivArg::Symbolic('c'))?.name;
        let (low, high) = parse_mvt_rhs(rhs.split('=').next()?, name)?;
        let slope = self.eval_def_at(name, high)?.minus(self.eval_def_at(name, low)?)?.over(high.minus(low)?)?;
        let (low, high) = if compare(low, high).ok()? == std::cmp::Ordering::Less { (low, high) } else { (high, low) };
        Some((format!("{} = {}", self.body_at(name, 1)?, format_rational(slope)), low, high))
    }

    /// Whether `line` opens a mean value page.
    pub(crate) fn is_mean_value(&self, line: &str) -> bool {
        self.mean_equation(line).is_some()
    }

    /// That equation in `c`, and the two ends as they are written.
    pub(crate) fn mean_value_equation(&self, ratio: &str) -> Option<(String, String, String)> {
        let (equation, low, high) = self.mean_equation(ratio)?;
        Some((crate::asked::out_of_x(&equation, 'c')?, format_rational(low), format_rational(high)))
    }

    /// Whether an answer of the equation lies inside the interval, or None
    /// when its value cannot be told from an end.
    fn inside(&self, root: &Expr, low: Rational, high: Rational) -> Option<bool> {
        use super::definite::{span, Span};
        let value = |e: &Expr| span(e, Span::at(0.0));
        let (at, low, high) = (value(root)?, value(&Expr::Number(low))?, value(&Expr::Number(high))?);
        (at.apart(low) && at.apart(high)).then(|| low.middle() < at.middle() && at.middle() < high.middle())
    }

    /// The answers of a mean value line that lie inside its interval.
    fn mean_value_roots(&self, ratio: &str) -> Option<Vec<Expr>> {
        let (equation, low, high) = self.mean_equation(ratio)?;
        let mut kept = Vec::new();
        for root in super::closed_roots(&equation)? {
            if self.inside(&root, low, high)? {
                kept.push(root);
            }
        }
        Some(kept)
    }

    /// Whether `c = ...` is inside the interval of the mean value line.
    pub(crate) fn mean_value_keeps(&self, ratio: &str, answer: &str) -> bool {
        let value = answer.split_once('=').and_then(|(_, value)| parse(value).ok());
        self.mean_equation(ratio).zip(value).and_then(|((_, low, high), value)| self.inside(&value, low, high)).unwrap_or(false)
    }

    /// Whether `line` gives just the answers inside the interval of the mean
    /// value line above it, out of all its equation has.
    pub(crate) fn mean_value_answer(&self, ratio: &str, line: &str) -> bool {
        let Some(inside) = self.mean_value_roots(ratio).filter(|inside| !inside.is_empty()) else { return false };
        let written: Option<Vec<String>> = inside.iter().map(|root| Some(format!("c = {}", crate::insight::render_nice(root)?))).collect();
        written.is_some_and(|written| check_step(&written.join(" or "), line) == Step::Right)
    }

    /// A line under a mean value line, as a step in solving it.
    pub(crate) fn mean_value_step(&self, ratio: &str, line: &str) -> Option<Step> {
        if super::sole_letter(&[line]) != Some('c') {
            return None;
        }
        if self.mean_value_answer(ratio, line) {
            return Some(Step::Right);
        }
        let step = check_step(&self.mean_value_equation(ratio)?.0, line);
        let answers = line.split(" or ").all(|part| part.trim_start().strip_prefix('c').is_some_and(|rest| rest.trim_start().starts_with('=')));
        Some(if answers && step == Step::Right { Step::Unsupported(StepError::ExtraSolutions) } else { step })
    }

    pub fn supplies_context(&self, at: usize, line: &str) -> bool {
        if !self.has_function {
            return false;
        }
        if self.is_chain_eq(at) {
            return true;
        }
        if parse_tangent_prefix(line.trim()).is_some() {
            return !self.defs.is_empty();
        }
        standalone_y_count(line) == 1
            && self.tangent_fix_at(at).is_some()
            && split_exact_equality(line.trim()).is_some()
    }

    fn rhs_names_param(&self, body: &str, param: char) -> bool {
        let Ok(expanded) = self.expand_text(body) else {
            return false;
        };
        match parse(&expanded) {
            Ok(expr) => expr.names_x(),
            Err(_) => standalone_letters(&expanded).contains(&param),
        }
    }

    fn identity_claimable(&self, text: &str) -> bool {
        let Some((left, right)) = split_exact_equality(text) else {
            return false;
        };
        let (Ok(left_expanded), Ok(right_expanded)) =
            (self.expand_text(left), self.expand_text(right))
        else {
            return false;
        };
        let (Ok(left_expr), Ok(right_expr)) = (parse(&left_expanded), parse(&right_expanded))
        else {
            return false;
        };
        if !left_expr.names_x() && !right_expr.names_x() {
            return true;
        }
        if left_expr == right_expr {
            return true;
        }
        self.rational_of(&left_expanded).is_some() && self.rational_of(&right_expanded).is_some()
    }

    pub fn claims_at(&self, at: usize, line: &str) -> bool {
        if !self.has_function || at >= self.lines.len() {
            return false;
        }
        let text = line.trim();
        if text.len() > MAX_FUNCTION_LINE {
            return false;
        }
        if is_application_claim(text)
            || is_unit_claim(text)
            || is_stats_claim(text)
            || is_sequence_claim(text)
            || is_polar_relation_line(text)
        {
            return false;
        }
        if text.starts_with("given") {
            return false;
        }
        if let Some((point, rest, _)) = parse_tangent_prefix(text) {
            return !self.defs.is_empty()
                && split_exact_equality(&rest).is_some()
                && (point.is_some() || self.tangent_fix.is_some());
        }
        if self.numeric_linearisations.contains(&at) {
            return true;
        }
        if self.linearisation_ats.contains(&at) || self.picks_point(at) {
            return true;
        }
        if self.limit_conts.contains_key(&at) || self.alias_eq_info(at).is_some() {
            return true;
        }
        match &self.shapes[at] {
            LineShape::CallDef { name, body, .. } => {
                if self.ivps.contains_key(name) {
                    return true;
                }
                let Some(def) = self.defs.get(name) else {
                    return false;
                };
                at != def.at && self.rhs_names_param(body, def.param)
            }
            LineShape::BareDef { name, body } => {
                if self.chain_line.get(at).copied().unwrap_or(false) {
                    return true;
                }
                let Some(def) = self.defs.get(name) else {
                    return false;
                };
                at != def.at
                    && (self.rhs_names_param(body, def.param)
                        || (is_number(body) && self.standing_point(at, *name).is_some()))
            }
            LineShape::DerivChain { lhs, mid, .. } => {
                !mid.trim_start().starts_with('{')
                    && !has_other_deriv_token(mid, lhs.name)
                    && self.defs.contains_key(&lhs.name)
                    && (!matches!(lhs.arg, DerivArg::Point(_)) || rational_value(mid).is_some())
            }
            LineShape::AliasDeriv { name, expr, .. } => {
                let Some(def) = self.defs.get(name) else {
                    return false;
                };
                expr.is_some() || at != def.at
            }
            LineShape::DerivCompare { name, .. } => self.defs.contains_key(name),
            LineShape::CommaDefs { .. } => false,
            LineShape::Deriv { lhs, rhs } => {
                if rhs.trim_start().starts_with('{') {
                    return false;
                }
                if has_other_deriv_token(rhs, lhs.name) {
                    return false;
                }
                if self.ivps.contains_key(&lhs.name) && !self.defs.contains_key(&lhs.name) {
                    return !self.ivp_premise_ats.contains(&at);
                }
                if !self.defs.contains_key(&lhs.name) {
                    return false;
                }
                if matches!(lhs.arg, DerivArg::Point(_)) {
                    return is_number(rhs);
                }
                true
            }
            LineShape::PointCall { name, rhs, .. } => {
                if self.ivp_premise_ats.contains(&at) {
                    return false;
                }
                self.defs.contains_key(name) && is_number(rhs)
                    || (self.defs.contains_key(name) || self.ivps.contains_key(name)) && rational_value(rhs).is_some()
            }
            LineShape::Other => {
                if self.chain_line.get(at).copied().unwrap_or(false) {
                    return true;
                }
                if is_limit(text) {
                    let Some((_, rest)) = limit_parts(text) else {
                        return false;
                    };
                    let Some((body, _)) = split_exact_equality(rest.trim()) else {
                        return false;
                    };
                    return contains_defined_call(body, &self.defs);
                }
                if is_derivative(text) {
                    let Some((left, right)) = split_exact_equality(text) else {
                        return false;
                    };
                    let Some((_, body)) = super::derivative::derivative_parts(left) else {
                        return false;
                    };
                    return contains_defined_call(body, &self.defs)
                        || contains_defined_call(right, &self.defs);
                }
                if standalone_y_count(text) == 1
                    && self.tangent_fix_at(at).is_some()
                    && (self.tangent_word || self.has_explicit_point_deriv())
                    && split_exact_equality(text).is_some()
                {
                    return true;
                }
                exact_call(text).is_some_and(|(name, ..)| self.defs.contains_key(&name))
                    || contains_defined_call(text, &self.defs) && self.identity_claimable(text)
            }
        }
    }

    /// A line written as one chain through two equals signs that this
    /// scope claims (`f'(x) = 3x^2 - 3 = 0`, `a(t) = v'(t) = 6t - 12`):
    /// the chain lane must not take it first.
    pub fn claims_chain_line(&self, at: usize, line: &str) -> bool {
        if !self.claims_at(at, line) {
            return false;
        }
        matches!(
            self.shapes.get(at),
            Some(LineShape::DerivChain { .. })
                | Some(LineShape::AliasDeriv { expr: Some(_), .. })
        )
    }

    /// A continuation line of a limit-definition page (`= lim ...`).
    pub fn claims_limit_continuation(&self, at: usize) -> bool {
        self.limit_conts.contains_key(&at)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum BodyMode {
    True,
    Stated,
}

#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq)]
enum StmtStatus {
    Proven,
    Wrong {
        at: usize,
        counterexample: Counterexample,
    },
    Unsupported,
}

/// `tangent at x = 3: <line>`, `normal at x = 3: <line>`, or either word
/// alone before a colon (`tangent: <line>`): the point said in words if
/// any, the rest of the line, and whether it asks for the normal.
fn parse_tangent_prefix(text: &str) -> Option<(Option<Rational>, String, bool)> {
    let lower = text.to_ascii_lowercase();
    let (word, normal) = if lower.starts_with("tangent") {
        ("tangent", false)
    } else if lower.starts_with("normal") {
        ("normal", true)
    } else {
        return None;
    };
    let after = &text[word.len()..];
    match after.chars().next() {
        Some(c) if c.is_whitespace() || c == ':' => {}
        _ => return None,
    }
    let after = after.trim_start();
    // `tangent line at x = ...:` names the same prefix with the noun
    // students add; it changes nothing about the point or the line.
    let after = match after.strip_prefix("line") {
        Some(rest)
            if rest
                .chars()
                .next()
                .is_none_or(|c| c.is_whitespace() || c == ':') =>
        {
            rest.trim_start()
        }
        _ => after,
    };
    if let Some(rest) = after.strip_prefix(':') {
        return Some((None, rest.trim().to_string(), normal));
    }
    let after_at = after.strip_prefix("at")?;
    if !after_at.chars().next().is_some_and(|c| c.is_whitespace()) {
        return None;
    }
    let after_at = after_at.trim_start();
    let colon = after_at.find(':')?;
    let (_, value) = after_at[..colon].split_once('=')?;
    let point = rational_value(value)?;
    Some((
        Some(point),
        after_at[colon + 1..].trim().to_string(),
        normal,
    ))
}

/// `f(2) + f'(2)(x - 2)` in either order: the function and the point its
/// linearisation stands at. The slope factor must be the written point
/// read back, or this is not the formula.
/// The body as written with this function's calls at exact points
/// replaced by the values they stand for (`f(2)` by `f(2)`'s value,
/// `f'(2)` by the true slope there). Anything else is left as written.
fn substitute_point_calls(body: &str, fname: char, scope: &FunctionScope) -> String {
    let chars: Vec<(usize, char)> = body.char_indices().collect();
    let mut out = String::new();
    let mut at = 0usize;
    let mut copied = 0usize;
    while at < chars.len() {
        let (byte_at, c) = chars[at];
        if c != fname {
            at += 1;
            continue;
        }
        let mut next = at + 1;
        let mut primes = 0u8;
        while chars.get(next).is_some_and(|&(_, p)| p == '\'' || p == '\u{2032}') {
            primes += 1;
            next += 1;
        }
        if chars.get(next).is_none_or(|&(_, p)| p != '(') {
            at = next;
            continue;
        }
        let open_byte = chars[next].0;
        let Some(close_byte) = body[open_byte..].find(')') else {
            at = next;
            continue;
        };
        let close_byte = open_byte + close_byte;
        let inner = &body[open_byte + 1..close_byte];
        let Some(point) = rational_value(inner.trim()) else {
            at = next;
            continue;
        };
        let replacement = match primes {
            0 => scope.eval_def_at(fname, point),
            1 => scope.true_deriv_value(fname, point),
            _ => None,
        };
        let Some(value) = replacement else {
            at = next;
            continue;
        };
        out.push_str(&body[copied..byte_at]);
        out.push_str(&format_rational(value));
        copied = close_byte + 1;
        at = next;
        while at < chars.len() && chars[at].0 < copied {
            at += 1;
        }
    }
    out.push_str(&body[copied..]);
    out
}

fn parse_linearisation_body(body: &str) -> Option<(char, Rational)> {
    let mut summands: Vec<String> = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (at, c) in body.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '+' if depth == 0 => {
                summands.push(body[start..at].trim().to_string());
                start = at + 1;
            }
            _ => {}
        }
    }
    summands.push(body[start..].trim().to_string());
    if summands.len() != 2 || summands.iter().any(|part| part.is_empty()) {
        return None;
    }
    for (value_at, slope_at) in [(0, 1), (1, 0)] {
        let Some((fname, point)) = parse_point_call_lhs(&summands[value_at]) else {
            continue;
        };
        let slope_text = summands[slope_at].trim();
        // The slope summand ends in one `(letter - point)` factor. What
        // stands before it is the slope: this function's first
        // derivative at a point, or a written number. Either way the
        // line has the linearisation shape and is judged as one, so a
        // wrong slope or a wrong shift point is red, not grey.
        if !slope_text.ends_with(')') {
            continue;
        }
        let mut open = None;
        let mut depth = 0i32;
        for (at, c) in slope_text.char_indices() {
            match c {
                '(' => {
                    if depth == 0 {
                        open = Some(at);
                    }
                    depth += 1;
                }
                ')' => depth -= 1,
                _ => {}
            }
        }
        let Some(open) = open else { continue };
        let inner = slope_text[open + 1..slope_text.len() - 1].trim();
        let Some((var_text, value_text)) = inner.split_once('-') else {
            continue;
        };
        let var_chars = compact(var_text);
        if var_chars.len() != 1 || !var_chars[0].is_ascii_alphabetic() {
            continue;
        }
        if rational_value(value_text).is_none() {
            continue;
        }
        let coeff = slope_text[..open].trim().trim_end_matches('*').trim();
        let primes = coeff
            .strip_prefix(fname)
            .map_or(0, |r| r.chars().take_while(|c| *c == '\'' || *c == '\u{2032}').count());
        if primes == 1 || rational_value(coeff).is_some() {
            return Some((fname, point));
        }
    }
    None
}

/// A polynomial in the free letter and the approach letter, for limit
/// bodies (`(2xh + h^2)/h`). Keys are (free power, approach power).
/// Degrees and term counts are capped like the two-variable lane's.
#[derive(Clone, Debug, PartialEq)]
struct Poly2 {
    terms: std::collections::BTreeMap<(u32, u32), Rational>,
}

const MAX_POLY2_DEGREE: u32 = 12;
const MAX_POLY2_TERMS: usize = 128;

impl Poly2 {
    fn zero() -> Self {
        Poly2 {
            terms: std::collections::BTreeMap::new(),
        }
    }

    fn constant(value: Rational) -> Self {
        let mut poly = Poly2::zero();
        if !value.is_zero() {
            poly.terms.insert((0, 0), value);
        }
        poly
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    fn negated(&self) -> Option<Self> {
        let mut terms = std::collections::BTreeMap::new();
        for (key, coeff) in &self.terms {
            terms.insert(*key, coeff.negated()?);
        }
        Some(Poly2 { terms })
    }

    fn add(&self, other: &Poly2) -> Option<Self> {
        let mut terms = self.terms.clone();
        for (key, coeff) in &other.terms {
            let next = match terms.get(key) {
                Some(existing) => existing.plus(*coeff)?,
                None => *coeff,
            };
            if next.is_zero() {
                terms.remove(key);
            } else {
                terms.insert(*key, next);
            }
        }
        if terms.len() > MAX_POLY2_TERMS {
            return None;
        }
        Some(Poly2 { terms })
    }

    fn sub(&self, other: &Poly2) -> Option<Self> {
        self.add(&other.negated()?)
    }

    fn mul(&self, other: &Poly2) -> Option<Self> {
        let mut terms: std::collections::BTreeMap<(u32, u32), Rational> =
            std::collections::BTreeMap::new();
        for ((f1, a1), c1) in &self.terms {
            for ((f2, a2), c2) in &other.terms {
                let key = (f1.checked_add(*f2)?, a1.checked_add(*a2)?);
                if key.0 > MAX_POLY2_DEGREE || key.1 > MAX_POLY2_DEGREE {
                    return None;
                }
                let product = c1.times(*c2)?;
                let next = match terms.get(&key) {
                    Some(existing) => existing.plus(product)?,
                    None => product,
                };
                if next.is_zero() {
                    terms.remove(&key);
                } else {
                    terms.insert(key, next);
                    if terms.len() > MAX_POLY2_TERMS {
                        return None;
                    }
                }
            }
        }
        Some(Poly2 { terms })
    }

    fn pow(&self, exponent: u32) -> Option<Self> {
        let mut out = Poly2::constant(Rational::ONE);
        for _ in 0..exponent {
            out = out.mul(self)?;
        }
        Some(out)
    }

    fn eval(&self, free: Rational, approach: Rational) -> Option<Rational> {
        let mut total = Rational::ZERO;
        for ((f_pow, a_pow), coeff) in &self.terms {
            let term = coeff
                .times(free.pow(*f_pow as i32)?)?
                .times(approach.pow(*a_pow as i32)?)?;
            total = total.plus(term)?;
        }
        Some(total)
    }

    /// The polynomial with the approach letter shifted by `point`, so
    /// the approach power reads the order of vanishing at the point.
    fn shifted(&self, point: Rational) -> Option<Self> {
        let base = Poly2 {
            terms: [(0, 0), (0, 1)]
                .into_iter()
                .map(|key| (key, if key.1 == 0 { point } else { Rational::ONE }))
                .filter(|(_, coeff)| !coeff.is_zero())
                .collect(),
        };
        let mut total = Poly2::zero();
        let mut powers: Vec<Poly2> = vec![Poly2::constant(Rational::ONE)];
        for (_, a_pow) in self.terms.keys() {
            while powers.len() <= *a_pow as usize {
                let next = powers.last()?.mul(&base)?;
                powers.push(next);
            }
        }
        for ((f_pow, a_pow), coeff) in &self.terms {
            let term = powers[*a_pow as usize]
                .mul(&Poly2 {
                    terms: [((*f_pow, 0), *coeff)].into_iter().collect(),
                })?;
            total = total.add(&term)?;
        }
        Some(total)
    }

    /// The lowest approach power left after shifting (the order of
    /// vanishing at the point); `None` for the zero polynomial.
    fn order_at(&self, point: Rational) -> Option<u32> {
        if self.is_zero() {
            return None;
        }
        self.shifted(point)?
            .terms
            .keys()
            .map(|key| key.1)
            .min()
    }
}

#[derive(Clone, Debug)]
struct Rat2 {
    num: Poly2,
    den: Poly2,
}

fn rat2_divide(top: &Rat2, bottom: &Rat2) -> Option<Rat2> {
    if bottom.num.is_zero() {
        return None;
    }
    Some(Rat2 {
        num: top.num.mul(&bottom.den)?,
        den: top.den.mul(&bottom.num)?,
    })
}

/// Reads a limit body in the free and approach letters only. Numbers,
/// the two letters, `+ - * / ^` and brackets; juxtaposition multiplies.
/// Anything else (another letter, a named constant, a negative power)
/// refuses, and the line stays grey.
fn parse_rat2(text: &str, free: char, approach: char) -> Option<Rat2> {
    struct Reader {
        chars: Vec<char>,
        at: usize,
        free: char,
        approach: char,
    }
    impl Reader {
        fn peek(&mut self) -> Option<char> {
            while self.chars.get(self.at).is_some_and(|c| *c == ' ' || *c == '\t') {
                self.at += 1;
            }
            self.chars.get(self.at).copied()
        }
        fn expr(&mut self, depth: u32) -> Option<Rat2> {
            if depth > 40 {
                return None;
            }
            let mut current = self.term(depth)?;
            loop {
                match self.peek() {
                    Some('+') => {
                        self.at += 1;
                        let next = self.term(depth)?;
                        let num = current.num.add(&next.num.mul(&current.den)?)?;
                        let den = current.den.mul(&next.den)?;
                        current = Rat2 { num, den };
                    }
                    Some('-') => {
                        self.at += 1;
                        let next = self.term(depth)?;
                        let neg_num = next.num.negated()?;
                        let num = current.num.add(&neg_num.mul(&current.den)?)?;
                        let den = current.den.mul(&next.den)?;
                        current = Rat2 { num, den };
                    }
                    _ => return Some(current),
                }
            }
        }
        fn term(&mut self, depth: u32) -> Option<Rat2> {
            let mut current = self.factor(depth)?;
            loop {
                match self.peek() {
                    Some('*') => {
                        self.at += 1;
                        let next = self.factor(depth)?;
                        current = multiply_rat2(&current, &next)?;
                    }
                    Some('/') => {
                        self.at += 1;
                        let next = self.factor(depth)?;
                        current = rat2_divide(&current, &next)?;
                    }
                    Some(c) if c.is_ascii_digit() || c.is_ascii_alphabetic() || c == '(' => {
                        let next = self.factor(depth)?;
                        current = multiply_rat2(&current, &next)?;
                    }
                    _ => return Some(current),
                }
            }
        }
        fn factor(&mut self, depth: u32) -> Option<Rat2> {
            let mut base = if self.peek() == Some('-') {
                self.at += 1;
                let inner = self.factor(depth + 1)?;
                Rat2 {
                    num: inner.num.negated()?,
                    den: inner.den,
                }
            } else {
                self.atom(depth)?
            };
            if self.peek() == Some('^') {
                self.at += 1;
                let exponent = self.exponent()?;
                base = Rat2 {
                    num: base.num.pow(exponent)?,
                    den: base.den.pow(exponent)?,
                };
            }
            Some(base)
        }
        fn exponent(&mut self) -> Option<u32> {
            let mut digits = String::new();
            while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                digits.push(self.chars[self.at]);
                self.at += 1;
            }
            let value: u32 = digits.parse().ok()?;
            if value > MAX_POLY2_DEGREE {
                return None;
            }
            Some(value)
        }
        fn atom(&mut self, depth: u32) -> Option<Rat2> {
            match self.peek()? {
                '(' => {
                    self.at += 1;
                    let inner = self.expr(depth + 1)?;
                    if self.peek() != Some(')') {
                        return None;
                    }
                    self.at += 1;
                    Some(inner)
                }
                c if c.is_ascii_digit() || c == '.' => {
                    let start = self.at;
                    while self.peek().is_some_and(|c| c.is_ascii_digit() || c == '.') {
                        self.at += 1;
                    }
                    if self.peek() == Some('/') {
                        self.at += 1;
                        while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                            self.at += 1;
                        }
                    }
                    let token: String = self.chars[start..self.at].iter().collect();
                    Some(Rat2 {
                        num: Poly2::constant(rational_value(&token)?),
                        den: Poly2::constant(Rational::ONE),
                    })
                }
                c if c.is_ascii_alphabetic() => {
                    self.at += 1;
                    let poly = if c == self.free {
                        Poly2 {
                            terms: [((1, 0), Rational::ONE)].into_iter().collect(),
                        }
                    } else if c == self.approach {
                        Poly2 {
                            terms: [((0, 1), Rational::ONE)].into_iter().collect(),
                        }
                    } else {
                        return None;
                    };
                    Some(Rat2 {
                        num: poly,
                        den: Poly2::constant(Rational::ONE),
                    })
                }
                _ => None,
            }
        }
    }
    if text.chars().count() > 1024 {
        return None;
    }
    let mut reader = Reader {
        chars: text.chars().collect(),
        at: 0,
        free,
        approach,
    };
    let out = reader.expr(0)?;
    if reader.at != reader.chars.len() {
        return None;
    }
    Some(out)
}

fn multiply_rat2(left: &Rat2, right: &Rat2) -> Option<Rat2> {
    Some(Rat2 {
        num: left.num.mul(&right.num)?,
        den: left.den.mul(&right.den)?,
    })
}

fn rat2_eval(value: &Rat2, free: Rational, approach: Rational) -> Option<Rational> {
    let den = value.den.eval(free, approach)?;
    if den.is_zero() {
        return None;
    }
    value.num.eval(free, approach)?.over(den)
}

fn limit_grid_points(point: Rational) -> Vec<Rational> {
    [1, -1, 2, -2, 3, -3, 4, -4]
        .into_iter()
        .filter_map(|delta| point.plus(Rational::from_int(delta)))
        .collect()
}

/// Two limit bodies are the same step when they agree wherever both are
/// defined near the point, with neither denominator vanishing to a
/// higher order there than its own removed factor accounts for.
fn limit_bodies_equal(
    first: &str,
    second: &str,
    approach: char,
    point: Rational,
) -> LimitStep {
    let (Some(one), Some(two)) = (parse_rat2(first, 'x', approach), parse_rat2(second, 'x', approach)) else {
        return LimitStep::Grey;
    };
    if one.den.is_zero() || two.den.is_zero() {
        return LimitStep::Grey;
    }
    let Some(cross) = one
        .num
        .mul(&two.den)
        .and_then(|left| two.num.mul(&one.den).and_then(|right| left.sub(&right)))
    else {
        return LimitStep::Grey;
    };
    // Denominators must not vanish at the point beyond a factor of the
    // approach distance itself, which the punctured limit ignores.
    let clean = |den: &Poly2| -> bool {
        den.order_at(point).is_some_and(|order| {
            den.shifted(point).is_some_and(|shifted| {
                shifted
                    .terms
                    .iter()
                    .filter(|(key, _)| key.1 == order)
                    .any(|(_, coeff)| !coeff.is_zero())
            })
        })
    };
    if cross.is_zero() && clean(&one.den) && clean(&two.den) {
        return LimitStep::Equal;
    }
    for free in [0, 1, -1, 2, -2, 3, -3, 4] {
        for near in limit_grid_points(point) {
            if let (Some(a), Some(b)) = (
                rat2_eval(&one, Rational::from_int(free), near),
                rat2_eval(&two, Rational::from_int(free), near),
            ) {
                if a != b {
                    return LimitStep::Differ(Counterexample::numbers(a, b));
                }
            }
        }
    }
    LimitStep::Grey
}

/// The limit of a body at a fixed free value, read exactly from the
/// orders of numerator and denominator at the point.
fn limit_at_free(
    body: &Rat2,
    free: Rational,
    point: Rational,
) -> Option<Option<Rational>> {
    let fold = |poly: &Poly2| -> Option<Poly2> {
        let mut terms = std::collections::BTreeMap::new();
        for ((f_pow, a_pow), coeff) in &poly.terms {
            let scaled = coeff.times(free.pow(*f_pow as i32)?)?;
            if !scaled.is_zero() {
                terms.insert((0, *a_pow), scaled);
            }
        }
        Some(Poly2 { terms })
    };
    let num = fold(&body.num)?;
    let den = fold(&body.den)?;
    if den.is_zero() {
        return Some(None);
    }
    let ord_num = num.order_at(point);
    let ord_den = den.order_at(point)?;
    let ord_num = ord_num.unwrap_or(u32::MAX);
    if ord_num > ord_den {
        return Some(Some(Rational::ZERO));
    }
    if ord_num < ord_den {
        return Some(None);
    }
    let num_const = num
        .shifted(point)?
        .terms
        .get(&(0, ord_num))
        .copied()
        .unwrap_or(Rational::ZERO);
    let den_const = den
        .shifted(point)?
        .terms
        .get(&(0, ord_den))
        .copied()
        .unwrap_or(Rational::ZERO);
    Some(num_const.over(den_const))
}

/// The limit of `body` is the claimed `rest` (an approach-free value):
/// the difference numerator must vanish to a higher order at the point
/// than the denominator does.
fn limit_body_equals(
    body: &str,
    approach: char,
    point: Rational,
    rest: &str,
) -> LimitStep {
    let (Some(body_rat), Some(rest_rat)) = (
        parse_rat2(body, 'x', approach),
        parse_rat2(rest, 'x', approach),
    ) else {
        return LimitStep::Grey;
    };
    if body_rat.den.is_zero()
        || rest_rat.den.is_zero()
        || rest_rat
            .num
            .terms
            .keys()
            .any(|key| key.1 != 0)
        || rest_rat
            .den
            .terms
            .keys()
            .any(|key| key.1 != 0)
    {
        return LimitStep::Grey;
    }
    let Some(gap) = body_rat
        .num
        .mul(&rest_rat.den)
        .and_then(|left| rest_rat.num.mul(&body_rat.den).and_then(|right| left.sub(&right)))
    else {
        return LimitStep::Grey;
    };
    let ord_den = body_rat.den.order_at(point);
    let Some(ord_den) = ord_den else {
        return LimitStep::Grey;
    };
    if gap.is_zero() || gap.order_at(point).is_some_and(|order| order > ord_den) {
        return LimitStep::Equal;
    }
    for free in [0, 1, -1, 2, -2, 3] {
        let free_r = Rational::from_int(free);
        let Some(claimed) = rat2_eval(&rest_rat, free_r, point) else {
            continue;
        };
        if let Some(Some(actual)) = limit_at_free(&body_rat, free_r, point) {
            if actual != claimed {
                return LimitStep::Differ(Counterexample::numbers(actual, claimed));
            }
        }
    }
    LimitStep::Grey
}

/// `(f(b) - f(a))/(b - a)` as written: the two ends, in the order the
/// numerator writes them.
fn parse_mvt_rhs(rhs: &str, name: char) -> Option<(Rational, Rational)> {
    let chars: Vec<char> = rhs.chars().collect();
    let read_group = |chars: &[char], start: usize| -> Option<(String, usize)> {
        if chars.get(start) != Some(&'(') {
            return None;
        }
        let mut depth = 0i32;
        let mut at = start;
        while at < chars.len() {
            match chars[at] {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        let inner: String = chars[start + 1..at].iter().collect();
                        return Some((inner, at + 1));
                    }
                }
                _ => {}
            }
            at += 1;
        }
        None
    };
    let mut pos = 0usize;
    while chars.get(pos).is_some_and(|c| c.is_whitespace()) {
        pos += 1;
    }
    let (numerator, next) = read_group(&chars, pos)?;
    pos = next;
    while chars.get(pos).is_some_and(|c| c.is_whitespace()) {
        pos += 1;
    }
    if chars.get(pos) != Some(&'/') {
        return None;
    }
    pos += 1;
    while chars.get(pos).is_some_and(|c| c.is_whitespace()) {
        pos += 1;
    }
    let (denominator, next) = read_group(&chars, pos)?;
    if chars[next..].iter().any(|c| !c.is_whitespace()) {
        return None;
    }
    // One top-level minus inside the numerator group.
    let inner: Vec<char> = numerator.chars().collect();
    let mut depth = 0i32;
    let mut minus = None;
    for (at, c) in inner.iter().enumerate() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            '-' if depth == 0 => {
                if minus.is_some() {
                    return None;
                }
                minus = Some(at);
            }
            _ => {}
        }
    }
    let minus = minus?;
    let first: String = inner[..minus].iter().collect();
    let second: String = inner[minus + 1..].iter().collect();
    let (first_name, high) = parse_point_call_lhs(&first)?;
    let (second_name, low) = parse_point_call_lhs(&second)?;
    if first_name != name || second_name != name {
        return None;
    }
    // The denominator is the same two ends subtracted, in some split.
    let denom_chars: Vec<char> = denominator.chars().collect();
    for (at, c) in denom_chars.iter().enumerate() {
        if *c != '-' {
            continue;
        }
        let left: String = denom_chars[..at].iter().collect();
        let right: String = denom_chars[at + 1..].iter().collect();
        if let (Some(left_value), Some(right_value)) =
            (rational_value(&left), rational_value(&right))
        {
            if left_value == high && right_value == low {
                return Some((low, high));
            }
            if left_value == low && right_value == high {
                return Some((low, high));
            }
        }
    }
    None
}

fn dedup_used(used: &mut Vec<usize>, at: usize) {
    if !used.contains(&at) {
        used.push(at);
    }
}

impl FunctionScope {
    fn stmt_status(&self, name: char, order: u8) -> StmtStatus {
        let Some(stmt) = self.deriv_stmts.get(&(name, order)) else {
            return StmtStatus::Unsupported;
        };
        let Some(def) = self.defs.get(&name) else {
            return StmtStatus::Unsupported;
        };
        if self.conflicted.contains(&name) {
            return StmtStatus::Unsupported;
        }
        let Ok(rhs) = self.expand_text(&stmt.body) else {
            return StmtStatus::Unsupported;
        };
        if def.integral.is_some() && order == 1 {
            let Some(expected) = self.ftc_expected_text(def) else {
                return StmtStatus::Unsupported;
            };
            let (Ok(expected_expr), Ok(rhs_expr)) = (parse(&expected), parse(&rhs)) else {
                return StmtStatus::Unsupported;
            };
            if expected_expr == rhs_expr {
                return StmtStatus::Proven;
            }
            return match check_function_expressions(&expected_expr, &rhs_expr) {
                Ok(Step::Right) => StmtStatus::Proven,
                Ok(Step::Wrong { counterexample }) => StmtStatus::Wrong {
                    at: stmt.at,
                    counterexample,
                },
                _ => StmtStatus::Unsupported,
            };
        }
        let parent = if order == 1 {
            match self.expand_text(&def.body) {
                Ok(body) => body,
                Err(_) => return StmtStatus::Unsupported,
            }
        } else {
            match self.deriv_body_text(name, 1, BodyMode::True) {
                Some(body) => body,
                None => return StmtStatus::Unsupported,
            }
        };
        match self.judge_derivative(&parent, &rhs) {
            Ok(DerivativeCheck::Right { .. }) => StmtStatus::Proven,
            Ok(DerivativeCheck::Wrong { evidence }) => StmtStatus::Wrong {
                at: stmt.at,
                counterexample: Counterexample::derivative(evidence),
            },
            Ok(DerivativeCheck::DomainOnly(_)) | Err(_) => StmtStatus::Unsupported,
        }
    }

    fn def_ats_in_text(&self, text: &str) -> Vec<usize> {
        let mut out: Vec<usize> = Vec::new();
        let chars: Vec<char> = text.chars().collect();
        let mut at = 0;
        while at < chars.len() {
            if chars[at].is_ascii_alphabetic() {
                let start = at;
                while at < chars.len() && chars[at].is_ascii_alphabetic() {
                    at += 1;
                }
                if at - start == 1 {
                    if let Some(def) = self.defs.get(&chars[start]) {
                        let mut next = at;
                        while next < chars.len() && chars[next].is_whitespace() {
                            next += 1;
                        }
                        if chars.get(next) == Some(&'(') {
                            dedup_used(&mut out, def.at);
                        }
                    }
                }
            } else {
                at += 1;
            }
        }
        out.sort_unstable();
        out
    }

    fn check_conflict(&self, name: char) -> Result<(), StepError> {
        if self.conflicted.contains(&name) {
            Err(StepError::ConflictingGiven)
        } else {
            Ok(())
        }
    }

    fn tangent_expected(
        &self,
        name: char,
        point: Rational,
        value: Rational,
        slope: Rational,
    ) -> String {
        let var = self.defs.get(&name).map_or('x', |def| def.param);
        format!(
            "({})+({})*(({var})-({}))",
            format_rational(value),
            format_rational(slope),
            format_rational(point)
        )
    }

    fn check_tangent_eq(
        &self,
        eq_text: &str,
        name: char,
        point: Rational,
        point_at: Option<usize>,
        normal: bool,
    ) -> Result<FunctionVerdict, StepError> {
        self.check_conflict(name)?;
        let def = self.defs.get(&name).ok_or(StepError::UnknownGiven)?;
        let value = self
            .eval_def_at(name, point)
            .ok_or(StepError::UnsupportedGiven)?;
        // The normal's slope is the tangent slope turned over and negated;
        // a flat tangent has no normal slope to write.
        let turned = |slope: Rational| -> Option<Rational> {
            if normal {
                if slope.is_zero() {
                    None
                } else {
                    Rational::ONE.over(slope).and_then(|inv| inv.negated())
                }
            } else {
                Some(slope)
            }
        };
        let true_slope = self.true_deriv_value(name, point).and_then(turned);
        let stated = self
            .point_derivs
            .iter()
            .find(|pd| pd.name == name && pd.order == 1 && pd.point == point);
        let stated_slope = stated
            .and_then(|pd| rational_value(&pd.rhs))
            .and_then(turned);
        let slope = true_slope
            .or(stated_slope)
            .ok_or(StepError::UnsupportedGiven)?;
        let mut used = vec![def.at];
        if let Some(at) = point_at.or(stated.map(|pd| pd.at)) {
            dedup_used(&mut used, at);
        }
        let judge = |expected: &str| -> Result<Step, StepError> {
            let substituted = replace_y(eq_text, expected);
            let expanded = self.expand_text(&substituted)?;
            let (left, right) =
                split_exact_equality(&expanded).ok_or(StepError::UnsupportedGiven)?;
            let left_expr = parse(left).map_err(StepError::Parse)?;
            let right_expr = parse(right).map_err(StepError::Parse)?;
            if left_expr == right_expr {
                return Ok(Step::Right);
            }
            check_function_expressions(&left_expr, &right_expr)
        };
        let expected = self.tangent_expected(name, point, value, slope);
        match judge(&expected)? {
            Step::Right => {
                if let (Some(true_value), Some(written)) = (true_slope, stated_slope) {
                    if true_value != written && stated.is_some() {
                        return Ok(FunctionVerdict::Recovered { used });
                    }
                }
                Ok(FunctionVerdict::Right { used })
            }
            Step::Wrong { counterexample } => {
                if let (Some(true_value), Some(written), Some(pd)) =
                    (true_slope, stated_slope, stated)
                {
                    if true_value != written {
                        let stated_expected = self.tangent_expected(name, point, value, written);
                        if matches!(judge(&stated_expected), Ok(Step::Right)) {
                            let mut carried_used = used.clone();
                            dedup_used(&mut carried_used, pd.at);
                            return Ok(FunctionVerdict::Carried {
                                root: pd.at,
                                counterexample,
                                used: carried_used,
                            });
                        }
                    }
                }
                Ok(FunctionVerdict::Wrong {
                    counterexample,
                    used,
                })
            }
            Step::Unsupported(error) => Err(error),
        }
    }

    /// A numeric linearisation (`L(x) = 2 + (x - 4)/4 at x = 4`)
    /// judged against the page's one other definition: the constant
    /// and the slope must be the value and derivative there, exactly.
    fn check_worded_linearisation(
        &self,
        at: usize,
    ) -> Result<FunctionVerdict, StepError> {
        let shape = super::worded::parse_numeric_linearisation(
            self.lines[at].trim(),
        )
        .ok_or(StepError::UnsupportedGiven)?;
        let defs = self.worded_defs();
        let Some(def) = defs.first() else {
            return Err(StepError::UnsupportedGiven);
        };
        let judge = super::worded::judge_numeric_linearisation(&shape, &defs)
            .ok_or(StepError::UnsupportedGiven)?;
        let def_at = self
            .defs
            .get(&def.name)
            .map_or(at, |found| found.at);
        let used = vec![def_at, at];
        match judge? {
            super::ApplicationCheck::Right => Ok(FunctionVerdict::Right { used }),
            super::ApplicationCheck::Wrong {
                evidence: ApplicationEvidence::Tangent { at: point, slope, .. },
            } => {
                // Name the exact value or slope the line gets wrong.
                let claimed_value = self.eval_text_at(&shape.body, shape.point);
                let true_value = self.eval_def_at(def.name, point);
                let counterexample = match (true_value, claimed_value) {
                    (Some(true_value), Some(claimed))
                        if true_value != claimed =>
                    {
                        Counterexample::numbers(true_value, claimed)
                    }
                    _ => {
                        let claimed_slope = point
                            .plus(Rational::from_int(1))
                            .and_then(|next| self.eval_text_at(&shape.body, next))
                            .and_then(|at_next| {
                                claimed_value.and_then(|here| at_next.minus(here))
                            })
                            .unwrap_or(slope);
                        Counterexample::numbers(slope, claimed_slope)
                    }
                };
                Ok(FunctionVerdict::Wrong {
                    counterexample,
                    used,
                })
            }
            super::ApplicationCheck::Wrong { .. } => {
                Err(StepError::UnsupportedGiven)
            }
        }
    }

    fn check_linearisation(&self, at: usize) -> Result<FunctionVerdict, StepError> {
        let LineShape::CallDef { name, body, .. } = &self.shapes[at] else {
            return Err(StepError::UnsupportedGiven);
        };
        let (fname, point, point_at) = match self.linearisation_points.get(&at) {
            Some((fname, point)) => (*fname, *point, None),
            None => {
                let (fname, point, point_at) =
                    self.tangent_fix.ok_or(StepError::UnsupportedGiven)?;
                (fname, point, Some(point_at))
            }
        };
        self.check_conflict(fname)?;
        let value = self
            .eval_def_at(fname, point)
            .ok_or(StepError::UnsupportedGiven)?;
        let true_slope = self.true_deriv_value(fname, point);
        let stated = self
            .point_derivs
            .iter()
            .find(|pd| pd.name == fname && pd.order == 1 && pd.point == point);
        let stated_slope = stated.and_then(|pd| rational_value(&pd.rhs));
        let slope = true_slope
            .or(stated_slope)
            .ok_or(StepError::UnsupportedGiven)?;
        // Judge the body as written, not the stored body: the stored
        // body already stands for the true values, so a written wrong
        // slope or shift would be judged against itself. Expansion does
        // not resolve a derivative-at-a-point token, so put the values
        // it stands for in its place first.
        let rhs_text = substitute_point_calls(body, fname, self);
        let rhs_expanded = self.expand_text(&rhs_text)?;
        let rhs_expr = parse(&rhs_expanded).map_err(StepError::Parse)?;
        let fdef_at = self.defs.get(&fname).map_or(at, |def| def.at);
        let mut used = vec![fdef_at];
        if let Some(point_at) = point_at {
            dedup_used(&mut used, point_at);
        }
        let judge = |expected_slope: Rational| -> Result<Step, StepError> {
            let expected_text = {
                let var = self.defs.get(name).map_or('x', |def| def.param);
                format!(
                    "({})+({})*(({var})-({}))",
                    format_rational(value),
                    format_rational(expected_slope),
                    format_rational(point)
                )
            };
            let expanded = self.expand_text(&expected_text)?;
            let expected_expr = parse(&expanded).map_err(StepError::Parse)?;
            if expected_expr == rhs_expr {
                return Ok(Step::Right);
            }
            check_function_expressions(&expected_expr, &rhs_expr)
        };
        match judge(slope)? {
            Step::Right => Ok(FunctionVerdict::Right { used }),
            Step::Wrong { counterexample } => {
                if let (Some(true_value), Some(written), Some(pd)) =
                    (true_slope, stated_slope, stated)
                {
                    if true_value != written && matches!(judge(written), Ok(Step::Right)) {
                        dedup_used(&mut used, pd.at);
                        return Ok(FunctionVerdict::Carried {
                            root: pd.at,
                            counterexample,
                            used,
                        });
                    }
                }
                Ok(FunctionVerdict::Wrong {
                    counterexample,
                    used,
                })
            }
            Step::Unsupported(error) => Err(error),
        }
    }

    fn check_ivp_final(&self, name: char, at: usize) -> Result<FunctionVerdict, StepError> {
        let ivp = self.ivps.get(&name).ok_or(StepError::UnknownGiven)?;
        let param = match &self.shapes[at] {
            LineShape::CallDef { param, .. } => *param,
            _ => ivp.deriv_param,
        };
        let mut used = vec![ivp.deriv_at];
        for (_, _, point_at) in &ivp.points {
            dedup_used(&mut used, *point_at);
        }
        let claimed = self.expand_text(&ivp.final_body)?;
        let claimed = if param == 'x' {
            claimed
        } else {
            super::givens::rewrite_param_word(&claimed, param)
        };
        let deriv_rhs = self.expand_text(&ivp.deriv_body)?;
        let deriv_rhs = if ivp.deriv_param == 'x' {
            deriv_rhs
        } else {
            super::givens::rewrite_param_word(&deriv_rhs, ivp.deriv_param)
        };
        match self.judge_derivative(&claimed, &deriv_rhs) {
            Ok(DerivativeCheck::Right { .. }) => {}
            Ok(DerivativeCheck::DomainOnly(evidence)) => return Ok(FunctionVerdict::DomainOnly { evidence, used }),
            // Not from a first derivative that is wrong itself.
            Ok(DerivativeCheck::Wrong { .. })
                if ivp.second.is_some() && !matches!(self.check_ivp_first(name), Ok(FunctionVerdict::Right { .. } | FunctionVerdict::Context)) =>
            {
                return Err(StepError::UnsupportedGiven);
            }
            Ok(DerivativeCheck::Wrong { evidence }) => {
                return Ok(FunctionVerdict::Wrong {
                    counterexample: Counterexample::derivative(evidence),
                    used,
                });
            }
            Err(error) => return Err(error),
        }
        // It follows from the first derivative written, right or wrong.
        if ivp.second.is_some() {
            if let FunctionVerdict::Wrong { counterexample, .. } = self.check_ivp_first(name)? {
                return Ok(FunctionVerdict::Carried { root: ivp.deriv_at, counterexample, used });
            }
        }
        for (point, written, _) in &ivp.points {
            let expected = rational_value(written).ok_or(StepError::UnsupportedGiven)?;
            let actual = self
                .eval_text_at(&claimed, *point)
                .ok_or(StepError::UnsupportedGiven)?;
            if actual != expected {
                return Ok(FunctionVerdict::Wrong {
                    counterexample: Counterexample::numbers(actual, expected),
                    used,
                });
            }
        }
        Ok(FunctionVerdict::Right { used })
    }

    /// `f(x) = 2x` under `f(x) = x^2` is a wrong rewrite, unless the next
    /// line goes on to solve it as an equation. Then it claims nothing.
    fn second_statement_or_equation(&self, at: usize, name: char, rhs: &str) -> Result<FunctionVerdict, StepError> {
        let verdict = self.check_second_statement(name, rhs)?;
        let solved = self.lines.get(at + 1).zip(self.shapes.get(at + 1)).is_some_and(|(next, shape)| {
            matches!(shape, LineShape::Other)
                && split_exact_equality(next.trim()).is_some_and(|(left, right)| {
                    !left.trim().is_empty() && (standalone_letters(left).contains(&'x') || standalone_letters(right).contains(&'x'))
                })
        });
        if !matches!(verdict, FunctionVerdict::Wrong { .. }) {
            return Ok(verdict);
        }
        if solved {
            return Err(StepError::UnsupportedGiven);
        }
        self.check_line_beside(at, name, rhs).unwrap_or(Ok(verdict))
    }

    /// A straight `y = 6x - 9` under a curve that was differentiated is not
    /// the curve again. It is the tangent when it is that at a point the page
    /// stands at, and wrong only once the page has said it wants the tangent.
    fn check_line_beside(&self, at: usize, name: char, rhs: &str) -> Option<Result<FunctionVerdict, StepError>> {
        let def = self.defs.get(&name).filter(|_| matches!(self.shapes[at], LineShape::BareDef { .. }))?;
        let straight = |body: &str| {
            let function = self.rational_of(&self.expand_text(body).ok()?)?;
            Some(function.numerator.degree().unwrap_or(0) <= 1 && function.denominator.degree() == Some(0))
        };
        if straight(rhs) != Some(true) || straight(&def.body) == Some(true) || !self.sloped_between(def.at, at, name) {
            return None;
        }
        let slope_there = self.point_derivs.iter().rev().find(|pd| pd.name == name && pd.order == 1 && pd.at < at);
        let standing = self.standing_point(at, name).and_then(|(point, i)| Some((rational_value(&point)?, i)));
        let line = format!("y = {rhs}");
        for (point, point_at) in slope_there.map(|pd| (pd.point, pd.at)).into_iter().chain(standing) {
            let tangent = |line: &str, normal: bool| self.check_tangent_eq(line, name, point, Some(point_at), normal);
            let holds = |line: &str, normal: bool| matches!(tangent(line, normal), Ok(FunctionVerdict::Right { .. }));
            let verdict = tangent(&line, false);
            if !matches!(verdict, Ok(FunctionVerdict::Wrong { .. })) {
                return Some(verdict);
            }
            // `y - 9 = 6(x - 3)` above, or `y'(3) = 6`, or the word.
            let wanted = self.tangent_word
                || slope_there.is_some_and(|pd| pd.explicit)
                || (def.at + 1..at).any(|i| matches!(self.shapes[i], LineShape::Other) && standalone_y_count(&self.lines[i]) == 1 && holds(&self.lines[i], false));
            if wanted && !holds(&line, true) {
                return Some(verdict);
            }
        }
        Some(Err(StepError::UnsupportedGiven))
    }

    /// Whether the first derivative of `name` is written between two lines.
    fn sloped_between(&self, from: usize, to: usize, name: char) -> bool {
        (from + 1..to).any(|line| match &self.shapes[line] {
            LineShape::Deriv { lhs, .. } | LineShape::DerivChain { lhs, .. } => lhs.name == name && lhs.order == 1,
            // A typed fraction comes as `(dy)/(dx)`.
            _ => compact(&self.lines[line]).starts_with(&['(', 'd', name, ')', '/', '(', 'd']),
        })
    }

    /// The names line `at` starts the next exercise under, used before:
    /// `y = 5x^3`, `y' = 15x^2` below `y = 3x^2`, `y' = 6x`, and with
    /// `y = u^3` the `u` given under it. A derivative below that still fits
    /// the first function speaks of that one.
    fn used_again(&self, at: usize) -> Vec<NameUse> {
        self.used_again_as(at).unwrap_or_default()
    }

    fn used_again_as(&self, at: usize) -> Option<Vec<NameUse>> {
        if let Some(name) = self.solved_for_again(at) {
            // An answer `y = 4x^2 - 3x + 5` would be read as what is given.
            let clear = !self.shapes[at..].iter().any(|shape| matches!(shape, LineShape::BareDef { name: of, .. } if *of == name));
            return Some(vec![NameUse { at, name, clear }]);
        }
        let (LineShape::CallDef { name, body, .. } | LineShape::BareDef { name, body }) = self.shapes.get(at)? else { return None };
        let def = self.defs.get(name).filter(|def| def.at < at && def.integral.is_none())?;
        // `u = x^2 + 1` may stand between `y = u^3` and its derivative.
        let names = self.named_lines();
        // And the function may be multiplied out first.
        let again = |line: usize| match &self.shapes[line] {
            LineShape::CallDef { body: again, .. } | LineShape::BareDef { body: again, .. } => {
                self.expand_text(body).ok().zip(self.expand_text(again).ok()).is_some_and(|(body, again)| same_function(&body, &again))
            }
            _ => false,
        };
        let next = (at + 1..names.len()).find(|&line| names[line].is_none_or(|of| of == *name && !again(line)));
        let Some((next, LineShape::Deriv { lhs, rhs })) = next.map(|next| (next, &self.shapes[next])) else {
            // `g(x) = x^2 + 6x + 5` below finished work on `g`, and then
            // `x^2 + 6x + 5 = -3` or `g(x) = 0`, is what is worked with from
            // here.
            let same = |side: &str| !is_number(body) && compact(side) == compact(body);
            let solved = self.lines.get(at + 1).and_then(|line| line.split_once('=')).is_some_and(|(left, right)| same(left) || same(right))
                || matches!(self.shapes.get(at + 1), Some(LineShape::CallDef { name: of, body, .. }) if of == name && is_number(body));
            if solved
                && self.sloped_between(def.at, at, *name)
                && self.agree(&def.body, body) == Some(false)
                && !(self.may_be_expanded(&def.body, body) && self.shares_a_term(&def.body, body))
            {
                return Some(vec![NameUse { at, name: *name, clear: true }]);
            }
            // `u = 3x^2 + 1` beside `y = u^2` once more, with only `dy/dx`
            // to follow, is likely another `u`, and so another `y`.
            let outer = self.outer_again(def.at, at, *name).filter(|_| def.body != *body)?;
            return Some([*name, outer].map(|name| NameUse { at, name, clear: false }).into());
        };
        // Work done with the name above, `u' = 2x`, `du = 2x dx` or an answer.
        let worked = |line: usize| {
            self.is_answer(line) || compact(&self.lines[line]).starts_with(&['d', *name, '='])
        };
        if lhs.name != *name
            || lhs.order != 1
            || matches!(lhs.arg, DerivArg::Point(_))
            || is_number(body)
            || self.definition_error(def.at).is_some()
            || !(self.sloped_between(def.at, at, *name) || (def.at + 1..at).any(worked) || self.outer_again(def.at, at, *name).is_some())
        {
            return None;
        }
        // `y = u^3` where what `u` stands for is not clear.
        if standalone_letters(body).iter().any(|c| self.conflicted.contains(c)) {
            return Some(vec![NameUse { at, name: *name, clear: false }]);
        }
        // The first function once more, after one that was not clear.
        if self.conflicted.contains(name) && def.body == *body {
            return Some(self.once_more(at, *name, body));
        }
        let letters = |text: &str| {
            let mut found = standalone_letters(text);
            found.retain(|c| *c != 'e');
            found.sort_unstable();
            found.dedup();
            found
        };
        let (written, before) = (letters(body), letters(&def.body));
        // Another letter altogether is another function.
        let apart = !written.is_empty() && !written.iter().any(|c| *c == def.param || before.contains(c));
        if !apart {
            // `y = u^2` and `y = u^3` are compared in their `u`.
            let own = match (&written[..], lhs.arg) {
                (&[letter], DerivArg::Symbolic(by)) if letter == by && letter != 'x' && before == written => Some(letter),
                _ => None,
            };
            let read = |text: &str| match own {
                Some(letter) => Some(super::givens::rewrite_param_word(text, letter)),
                None => self.expand_text(text).ok(),
            };
            let (old, new, slope) = (read(&def.body)?, read(body)?, read(rhs)?);
            let (from, to) = (parse(&old).ok()?, parse(&new).ok()?);
            let (of_old, of_new) = (self.judge_derivative(&old, &slope), self.judge_derivative(&new, &slope));
            let fits = matches!(of_new, Ok(DerivativeCheck::Right { .. }));
            // `y' = 4` may only ask where, but it is what `g(x) = 4x + 1` has.
            let straight = is_number(rhs) && !((matches!(self.shapes[at], LineShape::CallDef { .. }) || *name != 'y') && fits);
            let differs = match of_old {
                Ok(DerivativeCheck::Wrong { .. }) => fits || matches!(check_function_expressions(&from, &to), Ok(Step::Wrong { .. })),
                // `u = 4x + 2` beside a new `y = ln(u)` begins another one,
                // though it climbs as `u = 4x + 1` did.
                Ok(_) => fits && other_constant(&def.body, body) || [at.checked_sub(1), Some(at + 1)].into_iter().flatten().any(|line| {
                    matches!(&self.shapes[line], LineShape::BareDef { name: of, body } if of != name && letters(body).contains(name))
                }),
                // `e^u` has a slope that is not compared with that of `sqrt(u)`.
                Err(_) => fits,
            };
            if straight || !differs {
                return None;
            }
        }
        // `y = 4t^3` over `dy/dx` is half of a curve, with an `x` beside it.
        let given = |letter: &char| {
            self.shapes[at + 1..next].iter().any(|shape| matches!(shape, LineShape::BareDef { name, body } | LineShape::CallDef { name, body, .. } if name == letter && !is_number(body)))
        };
        let above = |letter: &char| at > 0 && matches!(&self.shapes[at - 1], LineShape::BareDef { name, body } if name == letter && !is_number(body));
        let whole = match lhs.arg {
            DerivArg::Symbolic(letter) => written.iter().all(|c| *c == letter || given(c) || above(c)),
            _ => true,
        };
        let last = self.shapes[..at].iter().rev().find_map(|shape| match shape {
            LineShape::CallDef { name: of, body, .. } | LineShape::BareDef { name: of, body } if of == name => Some(body),
            _ => None,
        });
        let near = |old: &&String| letters(old).iter().any(|c| written.contains(c));
        let expanded = [(!apart).then_some(&def.body), last.filter(near)].into_iter().flatten().any(|old| self.may_be_expanded(old, body));
        let clear = whole && !expanded;
        let inner = written.iter().copied().filter(|c| clear && given(c));
        Some(std::iter::once(*name).chain(inner).map(|name| NameUse { at, name, clear }).collect())
    }

    /// Whether two polynomials have a term under the first in common.
    fn shares_a_term(&self, one: &str, other: &str) -> bool {
        let read = |text: &str| self.rational_of(&self.expand_text(text).ok()?);
        let (Some(one), Some(other)) = (read(one), read(other)) else { return true };
        (0..one.numerator.degree().unwrap_or(0)).any(|power| {
            let coeff = one.numerator.coeff(power);
            !coeff.is_zero() && coeff == other.numerator.coeff(power)
        })
    }

    /// The function that `y'' = 8`, `y'(2) = 13` and `y(2) = 15` set out to
    /// find, below finished work on another one that none of it fits.
    fn solved_for_again(&self, at: usize) -> Option<char> {
        let LineShape::Deriv { lhs, rhs } = self.shapes.get(at)? else { return None };
        let def = self.defs.get(&lhs.name).filter(|def| def.at < at && def.integral.is_none())?;
        if lhs.order != 2 || matches!(lhs.arg, DerivArg::Point(_)) || !self.sloped_between(def.at, at, lhs.name) {
            return None;
        }
        let misses = |line: usize, slope: bool| match self.shapes.get(line) {
            Some(LineShape::PointCall { name, point, rhs }) if !slope && *name == lhs.name => Some(self.eval_def_at(*name, *point)? != rational_value(rhs)?),
            Some(LineShape::Deriv { lhs: DerivLhs { name, order: 1, arg: DerivArg::Point(point) }, rhs }) if slope && *name == lhs.name => {
                Some(self.true_deriv_value(*name, *point)? != rational_value(rhs)?)
            }
            _ => None,
        };
        let values = misses(at + 1, true).zip(misses(at + 2, false)).or_else(|| misses(at + 1, false).zip(misses(at + 2, true)))?;
        let wrong = matches!(self.check_deriv_token(lhs, rhs), Ok(FunctionVerdict::Wrong { .. }));
        (wrong && (values.0 || values.1)).then_some(lhs.name)
    }

    /// A function given again just as it was, and with it the `u` under it.
    fn once_more(&self, at: usize, name: char, body: &str) -> Vec<NameUse> {
        let inner = match self.shapes.get(at + 1) {
            Some(LineShape::BareDef { name: inner, body: of }) if standalone_letters(body).contains(inner) && !is_number(of) => Some(*inner),
            _ => None,
        };
        std::iter::once(name).chain(inner).map(|name| NameUse { at, name, clear: true }).collect()
    }

    /// Whether two bodies are one function, where that can be told.
    fn agree(&self, one: &str, other: &str) -> Option<bool> {
        let read = |text: &str| parse(&self.expand_text(text).ok()?).ok();
        match check_function_expressions(&read(one)?, &read(other)?).ok()? {
            Step::Right => Some(true),
            Step::Wrong { .. } => Some(false),
            Step::Unsupported(_) => None,
        }
    }

    /// The function that `u` stands in, where that was differentiated since
    /// line `from` and is given once more beside line `at`.
    fn outer_again(&self, from: usize, at: usize, inner: char) -> Option<char> {
        let gives = |line: usize| match self.shapes.get(line) {
            Some(LineShape::BareDef { name, body }) if *name != inner && standalone_letters(body).contains(&inner) => Some(*name),
            _ => None,
        };
        let mut beside = [at.checked_sub(1), Some(at + 1)].into_iter().flatten().filter(|line| *line > from);
        beside.find_map(|line| {
            // It may be left out of view as the set-up of other work.
            let hidden = || self.lines.get(line).filter(|text| text.is_empty()).and_then(|_| {
                self.defs.iter().find(|(name, def)| **name != inner && standalone_letters(&def.body).contains(&inner)).map(|(name, _)| *name)
            });
            gives(line).or_else(hidden).filter(|outer| self.sloped_between(from, line.min(at), *outer))
        })
    }

    /// Whether `y = x^2 + 1` below `y = (x+1)^2` may be that one multiplied
    /// out wrongly, and not the next exercise: the old function is a product
    /// or a power of a bracket, the new one is neither, and it grows as fast.
    fn may_be_expanded(&self, old: &str, new: &str) -> bool {
        let (Ok(old), Ok(new)) = (self.expand_text(old), self.expand_text(new)) else { return true };
        let (Ok(from), Ok(to)) = (parse(&old), parse(&new)) else { return true };
        if !is_product(&from) || is_product(&to) {
            return false;
        }
        let degree = |function: &RationalFunction| {
            let of = |side: &Polynomial| side.degree().and_then(|degree| i64::try_from(degree).ok()).unwrap_or(0);
            of(&function.numerator) - of(&function.denominator)
        };
        match (self.rational_of(&old), self.rational_of(&new)) {
            (Some(old), Some(new)) => {
                // Two polynomials with no term in common are two exercises,
                // unless the first lost a factor: `(2x+1)^2` as `2x^2 + 1`.
                let terms = |function: &RationalFunction| function.numerator.divide(function.denominator.leading()).ok().filter(|_| function.denominator.is_constant());
                let related = terms(&old).zip(terms(&new)).is_none_or(|(old, new)| {
                    let shared = |power| !old.coeff(power).is_zero() && old.coeff(power) == new.coeff(power);
                    let lost = old.leading().over(new.leading()).is_none_or(|by| by.denom() == 1 && by.numer() >= -1);
                    lost || (0..=old.degree().unwrap_or(0)).any(shared)
                });
                degree(&old) == degree(&new) && related
            }
            _ => (from.contains_trig(), from.has_exp_log()) == (to.contains_trig(), to.has_exp_log()),
        }
    }

    /// The function each line speaks of by name.
    fn named_lines(&self) -> Vec<Option<char>> {
        let name = |shape: &LineShape| match shape {
            LineShape::CallDef { name, .. }
            | LineShape::BareDef { name, .. }
            | LineShape::PointCall { name, .. }
            | LineShape::DerivCompare { name, .. } => Some(*name),
            LineShape::Deriv { lhs, .. } | LineShape::DerivChain { lhs, .. } => Some(lhs.name),
            _ => None,
        };
        self.shapes.iter().map(name).collect()
    }

    fn check_second_statement(&self, name: char, rhs: &str) -> Result<FunctionVerdict, StepError> {
        self.check_conflict(name)?;
        let def = self.defs.get(&name).ok_or(StepError::UnknownGiven)?;
        if def.integral.is_some() {
            return Err(StepError::UnsupportedGiven);
        }
        let used = vec![def.at];
        let left = self.expand_text(&def.body)?;
        let right = self.expand_text(rhs)?;
        let left_expr = parse(&left).map_err(StepError::Parse)?;
        let right_expr = parse(&right).map_err(StepError::Parse)?;
        if left_expr == right_expr {
            return Ok(FunctionVerdict::Right { used });
        }
        match check_function_expressions(&left_expr, &right_expr)? {
            Step::Right => Ok(FunctionVerdict::Right { used }),
            Step::Wrong { counterexample } => Ok(FunctionVerdict::Wrong {
                counterexample,
                used,
            }),
            Step::Unsupported(error) => Err(error),
        }
    }

    /// `f'(x) = 3x^2 - 3 = 0`: the middle claim is judged as a derivative,
    /// and a proved middle chained to a number asks where the derivative
    /// is that number, so the lines after it may solve the equation.
    fn check_deriv_chain(
        &self,
        lhs: &DerivLhs,
        mid: &str,
        tail: &str,
    ) -> Result<FunctionVerdict, StepError> {
        let Some(tail_value) = rational_value(tail) else {
            return Err(StepError::UnsupportedGiven);
        };
        match self.check_deriv_token(lhs, mid)? {
            FunctionVerdict::Derivative { used, .. } => {
                let body = self
                    .deriv_body_text(lhs.name, lhs.order, BodyMode::True)
                    .ok_or(StepError::UnsupportedGiven)?;
                let flat = parse(&body).ok().and_then(|expr| expr.constant());
                Ok(if flat == Some(tail_value) {
                    FunctionVerdict::Right { used }
                } else {
                    FunctionVerdict::Context
                })
            }
            // A proved middle chained to a number also claims that
            // number: for a mean-value form it is the average slope, for
            // a point derivative the value there. Check it, never assume.
            FunctionVerdict::Right { used } => {
                let named = match lhs.arg {
                    DerivArg::Point(point) => self
                        .deriv_body_text(lhs.name, lhs.order, BodyMode::True)
                        .and_then(|body| self.eval_text_at(&body, point)),
                    DerivArg::Symbolic(_) => {
                        if let Some((low, high)) = parse_mvt_rhs(mid, lhs.name) {
                            match (
                                self.eval_def_at(lhs.name, low),
                                self.eval_def_at(lhs.name, high),
                            ) {
                                (Some(fa), Some(fb)) => high
                                    .minus(low)
                                    .and_then(|span| fb.minus(fa).and_then(|d| d.over(span))),
                                _ => None,
                            }
                        } else {
                            parse(mid).ok().and_then(|expr| expr.constant())
                        }
                    }
                    DerivArg::Bare => parse(mid).ok().and_then(|expr| expr.constant()),
                };
                match named {
                    Some(actual) if actual == tail_value => Ok(FunctionVerdict::Right { used }),
                    Some(actual) => Ok(FunctionVerdict::Wrong {
                        counterexample: Counterexample::numbers(actual, tail_value),
                        used,
                    }),
                    None => Ok(FunctionVerdict::Context),
                }
            }
            other => Ok(other),
        }
    }

    /// `v(t) = s'(t)`, with or without a chained value: the new name's
    /// body already stands for the source derivative, so a chained value
    /// is judged against the source derivative directly, and a bare
    /// restatement against the name's own body.
    fn check_alias(
        &self,
        name: char,
        source_name: char,
        source_order: u8,
        expr: Option<&str>,
    ) -> Result<FunctionVerdict, StepError> {
        self.check_conflict(source_name)?;
        let source_def = self
            .defs
            .get(&source_name)
            .ok_or(StepError::UnknownGiven)?;
        let used = vec![source_def.at];
        let true_body = self
            .deriv_body_text(source_name, source_order, BodyMode::True)
            .ok_or(StepError::UnsupportedGiven)?;
        let Some(expr) = expr else {
            self.check_conflict(name)?;
            let def = self.defs.get(&name).ok_or(StepError::UnknownGiven)?;
            let mut used = vec![def.at];
            dedup_used(&mut used, source_def.at);
            let left = self.expand_text(&def.body)?;
            let left_expr = parse(&left).map_err(StepError::Parse)?;
            let right_expr = parse(&true_body).map_err(StepError::Parse)?;
            if left_expr == right_expr {
                return Ok(FunctionVerdict::Right { used });
            }
            return match check_function_expressions(&left_expr, &right_expr)? {
                Step::Right => Ok(FunctionVerdict::Right { used }),
                Step::Wrong { counterexample } => Ok(FunctionVerdict::Wrong {
                    counterexample,
                    used,
                }),
                Step::Unsupported(error) => Err(error),
            };
        };
        let rhs_expanded = self.expand_text(expr)?;
        // The chained value is the derivative of the source body one
        // order down, read in the source's own letter.
        let base = self
            .deriv_body_text(
                source_name,
                source_order.saturating_sub(1),
                BodyMode::True,
            )
            .ok_or(StepError::UnsupportedGiven)?;
        match self.judge_derivative(&base, &rhs_expanded)? {
            DerivativeCheck::Right { domain } => Ok(FunctionVerdict::Derivative {
                domain,
                used,
            }),
            DerivativeCheck::DomainOnly(evidence) => Ok(FunctionVerdict::DomainOnly { evidence, used }),
            DerivativeCheck::Wrong { evidence } => Ok(FunctionVerdict::Wrong {
                counterexample: Counterexample::derivative(evidence),
                used,
            }),
        }
    }

    /// `v(t) = 0` under a derivative alias asks where that derivative is
    /// the written number, as `f'(x) = 0` does for a derivative token.
    fn check_alias_eq(&self, name: char, tail: &str) -> Result<FunctionVerdict, StepError> {
        self.check_conflict(name)?;
        let def = self.defs.get(&name).ok_or(StepError::UnknownGiven)?;
        let wanted = rational_value(tail).ok_or(StepError::UnsupportedGiven)?;
        let body = self
            .deriv_body_text(name, 0, BodyMode::True)
            .ok_or(StepError::UnsupportedGiven)?;
        let flat = parse(&body).ok().and_then(|expr| expr.constant());
        Ok(if flat == Some(wanted) {
            FunctionVerdict::Right {
                used: vec![def.at],
            }
        } else {
            FunctionVerdict::Context
        })
    }

    /// `f''(1) = 6 > 0`: the value at the point, and any value written
    /// after it, against the comparison written. A value following a
    /// wrong stated derivative is carried from that line.
    #[allow(clippy::too_many_arguments)]
    fn check_deriv_compare(
        &self,
        name: char,
        order: u8,
        point: Rational,
        middle: Option<&str>,
        op: &str,
        threshold: &str,
        flipped: bool,
    ) -> Result<FunctionVerdict, StepError> {
        self.check_conflict(name)?;
        let def = self.defs.get(&name).ok_or(StepError::UnknownGiven)?;
        let value = match order {
            0 => self.eval_def_at(name, point),
            1 => self.true_deriv_value(name, point),
            _ => self
                .deriv_body_text(name, order, BodyMode::True)
                .and_then(|body| self.eval_text_at(&body, point)),
        }
        .ok_or(StepError::UnsupportedGiven)?;
        let bound = rational_value(threshold).ok_or(StepError::UnsupportedGiven)?;
        let holds = |candidate: Rational| {
            let ordering = if flipped {
                compare(bound, candidate).ok()
            } else {
                compare(candidate, bound).ok()
            };
            matches!(
                (op, ordering),
                ("<", Some(std::cmp::Ordering::Less))
                    | ("<=", Some(std::cmp::Ordering::Less | std::cmp::Ordering::Equal))
                    | (">", Some(std::cmp::Ordering::Greater))
                    | (">=", Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal))
            )
        };
        let mut used = vec![def.at];
        let stmt = self.deriv_stmts.get(&(name, order));
        if let Some(stmt) = stmt {
            dedup_used(&mut used, stmt.at);
        }
        let stated_value = self
            .deriv_body_text(name, order, BodyMode::Stated)
            .and_then(|body| self.eval_text_at(&body, point));
        let carried = |counterexample: Counterexample,
                       used: &Vec<usize>|
         -> Option<FunctionVerdict> {
            let stmt = stmt?;
            if !matches!(self.stmt_status(name, order), StmtStatus::Wrong { .. }) {
                return None;
            }
            Some(FunctionVerdict::Carried {
                root: stmt.at,
                counterexample,
                used: used.clone(),
            })
        };
        if let Some(middle) = middle {
            let middle_value =
                rational_value(middle).ok_or(StepError::UnsupportedGiven)?;
            if middle_value != value {
                let make_counterexample = || Counterexample::numbers(value, middle_value);
                if stated_value == Some(middle_value) {
                    if let Some(verdict) = carried(make_counterexample(), &used) {
                        return Ok(verdict);
                    }
                }
                return Ok(FunctionVerdict::Wrong {
                    counterexample: make_counterexample(),
                    used,
                });
            }
        }
        if holds(value) {
            return Ok(FunctionVerdict::Right { used });
        }
        let make_counterexample = || {
            Counterexample::numbers(value, middle.and_then(rational_value).unwrap_or(bound))
        };
        if stated_value.is_some_and(holds) {
            if let Some(verdict) = carried(make_counterexample(), &used) {
                return Ok(verdict);
            }
        }
        Ok(FunctionVerdict::Wrong {
            counterexample: make_counterexample(),
            used,
        })
    }

    /// `f'(x) = 0` asks where the slope is nought. It claims nothing, so it
    /// is context for the lines that solve it, unless the slope really is
    /// nought everywhere.
    fn check_deriv_eq(&self, at: usize, name: char, order: u8) -> Result<FunctionVerdict, StepError> {
        self.check_conflict(name)?;
        if rational_value(self.slope_asked(at).unwrap_or("0")) != Some(Rational::ZERO) {
            let body = self.deriv_body_text(name, order, BodyMode::True).ok_or(StepError::UnsupportedGiven)?;
            // A slope that never changes is stated, not solved for.
            if parse(&body).is_ok_and(|expr| !expr.names_x()) {
                let LineShape::Deriv { lhs, rhs } = &self.shapes[at] else { return Err(StepError::UnsupportedGiven) };
                return self.check_deriv_token(lhs, rhs);
            }
            return Ok(FunctionVerdict::Context);
        }
        let def = self.defs.get(&name).ok_or(StepError::UnknownGiven)?;
        let body = self.deriv_body_text(name, order, BodyMode::True).ok_or(StepError::UnsupportedGiven)?;
        let flat = parse(&body).ok().and_then(|expr| expr.constant()) == Some(Rational::ZERO);
        Ok(if flat { FunctionVerdict::Right { used: vec![def.at] } } else { FunctionVerdict::Context })
    }

    fn chain_stmt(&self, at: usize) -> Option<(char, u8, usize)> {
        let mut i = at;
        for _ in 0..MAX_CHAIN_STEPS {
            if i == 0 {
                return None;
            }
            i -= 1;
            match &self.shapes[i] {
                LineShape::Deriv { lhs, rhs } | LineShape::DerivChain { lhs, mid: rhs, .. } => {
                    if !self.defs.contains_key(&lhs.name)
                        || !matches!(lhs.arg, DerivArg::Symbolic(_) | DerivArg::Bare)
                    {
                        return None;
                    }
                    if rational_value(rhs) == Some(Rational::ZERO) || self.deriv_eq_info(i).is_some() {
                        let stated = self.deriv_stmts.get(&(lhs.name, lhs.order)).map_or(i, |stmt| stmt.at);
                        return Some((lhs.name, lhs.order, stated));
                    }
                    return Some((lhs.name, lhs.order, i));
                }
                LineShape::CallDef { .. } | LineShape::BareDef { .. } => {
                    if let Some((name, _)) = self.alias_eq_info(i) {
                        let stated = self.defs.get(&name).map_or(i, |def| def.at);
                        return Some((name, 0, stated));
                    }
                    if !self.is_plain_equation_at(i) {
                        return None;
                    }
                }
                LineShape::Other => {
                    if !self.is_plain_equation_at(i) {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        None
    }

    /// The step from `f'(x) = 0` judged where `f` has a value. Under
    /// `f(x) = x^2 - 8ln(x)` the equation `2x - 8/x = 0` is solved by `-2`
    /// too, but that is no critical point: `x = 2` is the whole answer, and
    /// `x = 2 or x = -2` still has one to throw out.
    fn within_domain(&self, name: char, previous: &str, current: &str) -> Step {
        let step = check_step(previous, current);
        if !matches!(step, Step::Right | Step::Unsupported(StepError::IncompleteSolutions)) {
            return step;
        }
        let body = self.defs.get(&name).and_then(|def| parse(&self.expand_text(&def.body).ok()?).ok());
        let answers = stated_answers(current);
        let (Some(body), Some(answers)) = (body, answers) else { return step };
        let outside = |at: &Expr| no_value_at(&body, at);
        if answers.iter().any(outside) {
            return Step::Unsupported(StepError::ExtraSolutions);
        }
        if step == Step::Right {
            return step;
        }
        // The roots that may be missing: those of the top, and the other
        // root of a square.
        let mut left_out: Vec<String> = answers.iter().map(|at| Expr::Neg(Box::new(at.clone()))).filter(outside).filter_map(|at| crate::insight::render_nice(&at)).collect();
        let top = split_exact_equality(previous).and_then(|(l, r)| self.rational_of(&format!("({l}) - ({r})")));
        for root in top.and_then(|f| rational_roots(&f.numerator).ok()).unwrap_or_default() {
            let root = Expr::Number(root);
            if outside(&root) {
                left_out.extend(crate::insight::render_nice(&root));
            }
        }
        let whole = |extra: &[String]| extra.iter().fold(current.to_string(), |line, at| format!("{line} or x = {at}"));
        let whole_answer = !left_out.is_empty()
            && (check_step(previous, &whole(&left_out)) == Step::Right || left_out.iter().any(|at| check_step(previous, &whole(std::slice::from_ref(at))) == Step::Right));
        if whole_answer { Step::Right } else { step }
    }

    fn check_chain_eq(
        &self,
        at: usize,
        chain_prev: Option<usize>,
    ) -> Result<FunctionVerdict, StepError> {
        let current = self
            .expanded_line_text(at)
            .ok_or(StepError::UnsupportedGiven)?;
        let (stmt_name, stmt_order, stmt_at) = match self.chain_stmt(at) {
            Some(info) => info,
            None => return Err(StepError::UnsupportedGiven),
        };
        // `6x = 0` under `f''(x) = 6x` asks anew, whatever was solved above.
        let chain_prev = chain_prev.filter(|prev| prev + 1 == at || !self.is_starter_at(at));
        // The first equation asks where the slope is that number: nothing
        // above it says so, and nothing can be wrong with asking.
        if chain_prev.is_none() && asked_sides(&current).is_some_and(|(_, right)| rational_value(right) != Some(Rational::ZERO)) {
            return if self.is_starter_at(at) { Ok(FunctionVerdict::Context) } else { Err(StepError::UnsupportedGiven) };
        }
        let status = self.stmt_status(stmt_name, stmt_order);
        let stmt_wrong = matches!(status, StmtStatus::Wrong { .. });
        let mut used: Vec<usize> = Vec::new();
        if let Some(def) = self.defs.get(&stmt_name) {
            dedup_used(&mut used, def.at);
        }
        dedup_used(&mut used, stmt_at);
        if let Some(prev) = chain_prev {
            dedup_used(&mut used, prev);
        }
        let prev_true = match chain_prev {
            Some(prev) => self.expanded_line_text(prev),
            None => self
                .deriv_body_text(stmt_name, stmt_order, BodyMode::True)
                .map(|body| format!("{body} = 0")),
        };
        let Some(prev_true) = prev_true else {
            return Err(StepError::UnsupportedGiven);
        };
        match self.within_domain(stmt_name, &prev_true, &current) {
            Step::Right => {
                if stmt_wrong {
                    Ok(FunctionVerdict::Recovered { used })
                } else {
                    Ok(FunctionVerdict::Right { used })
                }
            }
            // The answers of a squared equation, before they are tried.
            Step::Wrong { .. }
                if !stmt_wrong
                    && chain_prev.is_some_and(|prev| {
                        (prev + 1..at).rev().filter_map(|k| self.expanded_line_text(k)).any(|line| {
                            check_step(&line, &current) == Step::Right
                                && self.within_domain(stmt_name, &prev_true, &line) == Step::Unsupported(StepError::ExtraSolutions)
                        })
                    }) =>
            {
                Err(StepError::ExtraSolutions)
            }
            Step::Wrong { counterexample } => {
                if stmt_wrong {
                    let prev_stated = self
                        .deriv_body_text(stmt_name, stmt_order, BodyMode::Stated)
                        .map(|body| format!("{body} = 0"));
                    if let Some(prev_stated) = prev_stated {
                        if matches!(check_step(&prev_stated, &current), Step::Right) {
                            return Ok(FunctionVerdict::Carried {
                                root: stmt_at,
                                counterexample,
                                used,
                            });
                        }
                    }
                    return Ok(FunctionVerdict::Carried {
                        root: stmt_at,
                        counterexample,
                        used,
                    });
                }
                Ok(FunctionVerdict::Wrong {
                    counterexample,
                    used,
                })
            }
            Step::Unsupported(error) => Err(error),
        }
    }

    /// `f'(c) = (f(b) - f(a))/(b - a)`: some point strictly between the
    /// two ends has that slope. Proved by an exact rational point with
    /// that slope, or by a sign change of a polynomial derivative across
    /// the interval; refused only when the slope never changes and
    /// differs from the average. Anything else stays grey.
    fn check_mvt(
        &self,
        lhs: &DerivLhs,
        rhs: &str,
    ) -> Option<Result<FunctionVerdict, StepError>> {
        let (low, high) = parse_mvt_rhs(rhs, lhs.name)?;
        let def = self.defs.get(&lhs.name)?;
        let used = vec![def.at];
        if low != high && self.mean_value_roots(&format!("{}'(c) = {rhs}", lhs.name)).is_some_and(|inside| !inside.is_empty()) {
            return Some(Ok(FunctionVerdict::Right { used }));
        }
        let grey = Some(Err(StepError::UnsupportedGiven));
        if low == high {
            return grey;
        }
        let (Some(fa), Some(fb)) = (
            self.eval_def_at(lhs.name, low),
            self.eval_def_at(lhs.name, high),
        ) else {
            return grey;
        };
        let Some(span) = high.minus(low) else {
            return grey;
        };
        let Some(average) = fb.minus(fa).and_then(|diff| diff.over(span)) else {
            return grey;
        };
        let Some(body) = self.deriv_body_text(lhs.name, 1, BodyMode::True) else {
            return grey;
        };
        let Some(function) = self.rational_of(&body) else {
            return grey;
        };
        let (lo, hi) = if compare(low, high).ok() == Some(std::cmp::Ordering::Less) {
            (low, high)
        } else {
            (high, low)
        };
        // An exact point inside with that slope settles it outright.
        if let Ok(constant) = Polynomial::constant(average)
            .mul(&function.denominator)
            .and_then(|scaled| function.numerator.sub(&scaled))
        {
            if let Ok(roots) = rational_roots(&constant) {
                for root in roots {
                    let inside = compare(lo, root).ok() == Some(std::cmp::Ordering::Less)
                        && compare(root, hi).ok() == Some(std::cmp::Ordering::Less);
                    if inside
                        && self.eval_text_at(&body, root) == Some(average)
                    {
                        return Some(Ok(FunctionVerdict::Right { used }));
                    }
                }
            }
        }
        let at_lo = self.eval_text_at(&body, lo);
        let at_hi = self.eval_text_at(&body, hi);
        // A polynomial slope changing sign across the interval crosses.
        let polynomial = function.denominator.degree() == Some(0);
        if polynomial {
            if let (Some(lo_value), Some(hi_value)) = (at_lo, at_hi) {
                let lo_sign = compare(lo_value, average).ok();
                let hi_sign = compare(hi_value, average).ok();
                let crossed = matches!(
                    (lo_sign, hi_sign),
                    (
                        Some(std::cmp::Ordering::Less),
                        Some(std::cmp::Ordering::Greater)
                    ) | (
                        Some(std::cmp::Ordering::Greater),
                        Some(std::cmp::Ordering::Less)
                    )
                );
                if crossed {
                    return Some(Ok(FunctionVerdict::Right { used }));
                }
                // A slope that never changes and differs is wrong here.
                if function.numerator.degree() == Some(0)
                    && function.denominator.degree() == Some(0)
                    && lo_value != average
                {
                    return Some(Ok(FunctionVerdict::Wrong {
                        counterexample: Counterexample::numbers(lo_value, average),
                        used,
                    }));
                }
            }
        }
        grey
    }

    /// The letter `name` is defined in, where one body settles it.
    pub(crate) fn letter_of(&self, name: char) -> Option<char> {
        let def = self.defs.get(&name).filter(|def| def.integral.is_none())?;
        (!self.conflicted.contains(&name)).then_some(def.param)
    }

    /// The body of `name`, or of its first or second derivative, in `x`.
    pub(crate) fn body_at(&self, name: char, order: u8) -> Option<String> {
        self.letter_of(name)?;
        let body = match order {
            0 => self.expand_text(&self.defs.get(&name)?.body).ok()?,
            _ => {
                let body = self.deriv_body_text(name, order, BodyMode::True)?;
                parse(&body).ok().and_then(|e| crate::insight::render_nice(&e)).unwrap_or(body)
            }
        };
        let one_letter = standalone_letters(&body).iter().all(|c| matches!(c, 'x' | 'e'));
        (one_letter && parse(&body).is_ok_and(|e| e.names_x())).then_some(body)
    }

    /// `(f(2) - f(0))/(2 - 0)` out of a line that gives it the value `slope`.
    pub(crate) fn average_slope(&self, name: char, line: &str, slope: &str) -> Option<String> {
        let ratio = line.split('=').next()?.trim();
        let (low, high) = parse_mvt_rhs(ratio, name)?;
        let rise = self.eval_def_at(name, high)?.minus(self.eval_def_at(name, low)?)?;
        (rise.over(high.minus(low)?)? == rational_value(slope)?).then(|| ratio.to_string())
    }

    /// The text with named calls expanded and every other defined letter
    /// replaced by that definition's body read in `var`, for chain-rule
    /// lines through a named inside function (`y = u^3, u = 2x + 1`).
    fn text_in_var(&self, text: &str, var: char) -> Option<String> {
        let (definitions, params) = self.definitions_map();
        // `e^u(2x+1)` under `u = x^2 + x` is a product, no value of `u`.
        let mut text = text.to_string();
        for shape in &self.shapes {
            if let LineShape::BareDef { name, .. } = shape {
                text = text.replace(&format!("^{name}("), &format!("^{name}*("));
            }
        }
        let mut out =
            super::givens::expand_calls(&text, &definitions, &params, &self.conflicted).ok()?;
        for _ in 0..8 {
            let letters: Vec<char> = standalone_letters(&out)
                .into_iter()
                .filter(|letter| *letter != var && self.defs.contains_key(letter))
                .collect();
            if letters.is_empty() {
                break;
            }
            for letter in letters {
                let body = self.body_in_var_text(letter, var, &mut Vec::new())?;
                out = super::givens::replace_param_word(&out, letter, &body);
                if out.len() > MAX_FUNCTION_LINE {
                    return None;
                }
            }
        }
        if standalone_letters(&out)
            .iter()
            .any(|letter| *letter != var && self.defs.contains_key(letter))
        {
            return None;
        }
        Some(out)
    }

    fn body_in_var_text(
        &self,
        name: char,
        var: char,
        seen: &mut Vec<char>,
    ) -> Option<String> {
        if seen.contains(&name) || seen.len() > 4 {
            return None;
        }
        let def = self.defs.get(&name)?;
        seen.push(name);
        let result = self.text_in_var(&def.body.clone(), var);
        seen.pop();
        result
    }

    /// `dy/dx = 3u^2 * 2` under `y = u^3, u = 2x + 1`: the inside letter
    /// is a defined function of the written variable, so both sides are
    /// read in that variable and judged there. A line following a wrong
    /// stated inside or outside derivative is carried from it.
    fn check_deriv_via_intermediate(
        &self,
        lhs: &DerivLhs,
        rhs: &str,
        var: char,
    ) -> Result<FunctionVerdict, StepError> {
        let def = self.defs.get(&lhs.name).ok_or(StepError::UnknownGiven)?;
        let intermediate = def.param;
        let Some(inside) = self.defs.get(&intermediate) else {
            return Err(StepError::UnsupportedGiven);
        };
        if inside.param != var {
            return Err(StepError::UnsupportedGiven);
        }
        let body = self
            .body_in_var_text(lhs.name, var, &mut Vec::new())
            .ok_or(StepError::UnsupportedGiven)?;
        let rhs_in_var = self
            .text_in_var(rhs, var)
            .ok_or(StepError::UnsupportedGiven)?;
        let mut used = vec![def.at];
        dedup_used(&mut used, inside.at);
        let wrong_stmt = |name: char| -> Option<usize> {
            match self.stmt_status(name, 1) {
                StmtStatus::Wrong { at, .. } => Some(at),
                _ => None,
            }
        };
        match self.judge_derivative(&body, &rhs_in_var)? {
            DerivativeCheck::Right { domain } => {
                if lhs.order == 1 {
                    let wrong = wrong_stmt(lhs.name).or_else(|| wrong_stmt(intermediate));
                    if let Some(stmt_at) = wrong {
                        dedup_used(&mut used, stmt_at);
                        return Ok(FunctionVerdict::Recovered { used });
                    }
                }
                Ok(FunctionVerdict::Derivative { domain, used })
            }
            DerivativeCheck::DomainOnly(evidence) => Ok(FunctionVerdict::DomainOnly { evidence, used }),
            DerivativeCheck::Wrong { evidence } => {
                let counterexample = Counterexample::derivative(evidence);
                if lhs.order == 1 {
                    if let (Some(outer), Some(inner)) = (
                        self.deriv_stmts.get(&(lhs.name, 1)),
                        self.deriv_stmts.get(&(intermediate, 1)),
                    ) {
                        if let (Some(outer_v), Some(inner_v)) = (
                            self.text_in_var(&outer.body.clone(), var),
                            self.text_in_var(&inner.body.clone(), var),
                        ) {
                            let product = format!("({outer_v})*({inner_v})");
                            let follows_stated = match (parse(&rhs_in_var), parse(&product)) {
                                (Ok(written), Ok(stated)) => {
                                    written == stated
                                        || matches!(
                                            check_function_expressions(&written, &stated),
                                            Ok(Step::Right)
                                        )
                                }
                                _ => false,
                            };
                            if follows_stated {
                                if let Some(root) =
                                    wrong_stmt(lhs.name).or_else(|| wrong_stmt(intermediate))
                                {
                                    if let Some(stmt) = self.deriv_stmts.get(&(lhs.name, 1)) {
                                        dedup_used(&mut used, stmt.at);
                                    }
                                    if let Some(stmt) =
                                        self.deriv_stmts.get(&(intermediate, 1))
                                    {
                                        dedup_used(&mut used, stmt.at);
                                    }
                                    return Ok(FunctionVerdict::Carried {
                                        root,
                                        counterexample,
                                        used,
                                    });
                                }
                            }
                        }
                    }
                }
                Ok(FunctionVerdict::Wrong {
                    counterexample,
                    used,
                })
            }
        }
    }

    /// Limit-definition pages: a derivative line whose body is a limit,
    /// then `= lim ...` lines, then a closing `= value` line. Each
    /// continuation is proved against the last proved body; a body
    /// following a wrong body is carried from that line, and a body
    /// returning to the proved line recovers.
    fn compute_limit_pages(&mut self) {
        let mut conts: std::collections::HashMap<usize, LimitCont> =
            std::collections::HashMap::new();
        for start in 0..self.lines.len() {
            let (name, rhs) = match &self.shapes[start] {
                LineShape::Deriv { lhs, rhs } if lhs.order == 1 => (lhs.name, rhs.clone()),
                _ => continue,
            };
            if !self.defs.contains_key(&name) || self.conflicted.contains(&name) {
                continue;
            }
            let Ok(rhs_expanded) = self.expand_text(&rhs) else {
                continue;
            };
            if !is_limit(&rhs_expanded) {
                continue;
            }
            let Some((target, rest)) = limit_parts(&rhs_expanded) else {
                continue;
            };
            let Ok((approach, point, side)) = parse_limit_target(&target) else {
                continue;
            };
            if side != LimitSide::Both || approach == 'x' {
                continue;
            }
            let LimitPoint::Finite(point_value) = point else {
                continue;
            };
            let body0 = match split_exact_equality(rest.trim()) {
                Some((body, _)) => body.trim().to_string(),
                None => rest.trim().to_string(),
            };
            let Some(true_body) = self.deriv_body_text(name, 1, BodyMode::True) else {
                continue;
            };
            let def_at = self.defs.get(&name).map_or(start, |def| def.at);
            let step0 = limit_body_equals(&body0, approach, point_value, &true_body);
            let mut last_body: Option<String> = None;
            let mut last_at = start;
            let mut root: Option<usize> = None;
            let mut root_counterexample: Option<Counterexample> = None;
            let mut prev_body = body0.clone();
            match &step0 {
                LimitStep::Equal => last_body = Some(body0.clone()),
                LimitStep::Differ(counterexample) => {
                    root = Some(start);
                    root_counterexample = Some(counterexample.clone());
                }
                LimitStep::Grey => continue,
            }
            let target_key = (approach, point_value);
            for i in (start + 1)..self.lines.len() {
                let line = self.lines[i].clone();
                let trimmed = line.trim_start();
                if !trimmed.starts_with('=') {
                    break;
                }
                let rest_line = trimmed[1..].trim().to_string();
                let mut used = vec![def_at];
                dedup_used(&mut used, start);
                if last_body.is_some() {
                    dedup_used(&mut used, last_at);
                }
                if rest_line.is_empty() {
                    conts.insert(i, LimitCont::Grey);
                    break;
                }
                if is_limit(&rest_line) {
                    let Ok(expanded_rest) = self.expand_text(&rest_line) else {
                        conts.insert(i, LimitCont::Grey);
                        break;
                    };
                    let Some((target2, rest2)) = limit_parts(&expanded_rest) else {
                        conts.insert(i, LimitCont::Grey);
                        break;
                    };
                    let parsed2 = parse_limit_target(&target2).ok();
                    let body_i = match split_exact_equality(rest2.trim()) {
                        Some((body, _)) => body.trim().to_string(),
                        None => rest2.trim().to_string(),
                    };
                    let same_target = matches!(
                        parsed2,
                        Some((a2, LimitPoint::Finite(p2), LimitSide::Both))
                            if (a2, p2) == target_key
                    );
                    if !same_target {
                        conts.insert(i, LimitCont::Grey);
                        break;
                    }
                    let mut done = false;
                    if let Some(last) = &last_body {
                        if matches!(
                            limit_bodies_equal(last, &body_i, approach, point_value),
                            LimitStep::Equal
                        ) {
                            let verdict = if root.is_some() {
                                FunctionVerdict::Recovered { used: used.clone() }
                            } else {
                                FunctionVerdict::Right { used: used.clone() }
                            };
                            conts.insert(i, LimitCont::Verdict(verdict));
                            last_body = Some(body_i.clone());
                            last_at = i;
                            root = None;
                            root_counterexample = None;
                            prev_body = body_i.clone();
                            done = true;
                        }
                    }
                    if done {
                        continue;
                    }
                    if root.is_some()
                        && matches!(
                            limit_bodies_equal(&prev_body, &body_i, approach, point_value),
                            LimitStep::Equal
                        )
                    {
                        let counterexample = root_counterexample
                            .clone()
                            .unwrap_or_else(|| Counterexample::numbers(Rational::ZERO, Rational::ONE));
                        conts.insert(
                            i,
                            LimitCont::Verdict(FunctionVerdict::Carried {
                                root: root.unwrap_or(start),
                                counterexample,
                                used,
                            }),
                        );
                        prev_body = body_i;
                        continue;
                    }
                    if last_body.is_none()
                        && matches!(
                            limit_body_equals(&body_i, approach, point_value, &true_body),
                            LimitStep::Equal
                        )
                    {
                        conts.insert(
                            i,
                            LimitCont::Verdict(FunctionVerdict::Recovered { used }),
                        );
                        last_body = Some(body_i.clone());
                        last_at = i;
                        root = None;
                        root_counterexample = None;
                        prev_body = body_i;
                        continue;
                    }
                    match last_body
                        .as_deref()
                        .map_or(LimitStep::Grey, |last| {
                            limit_bodies_equal(last, &body_i, approach, point_value)
                        })
                    {
                        LimitStep::Differ(counterexample) => {
                            conts.insert(
                                i,
                                LimitCont::Verdict(FunctionVerdict::Wrong {
                                    counterexample,
                                    used,
                                }),
                            );
                            root = Some(i);
                            root_counterexample = None;
                            prev_body = body_i.clone();
                        }
                        _ => {
                            conts.insert(i, LimitCont::Grey);
                            break;
                        }
                    }
                    continue;
                }
                // A closing value line.
                let Some(last) = &last_body else {
                    conts.insert(i, LimitCont::Grey);
                    break;
                };
                let Ok(rest_norm) = self.expand_text(&rest_line) else {
                    conts.insert(i, LimitCont::Grey);
                    break;
                };
                match limit_body_equals(last, approach, point_value, &rest_norm) {
                    LimitStep::Equal => {
                        let verdict = if root.is_some() {
                            FunctionVerdict::Recovered { used }
                        } else {
                            FunctionVerdict::Right { used }
                        };
                        conts.insert(i, LimitCont::Verdict(verdict));
                    }
                    LimitStep::Differ(counterexample) => {
                        conts.insert(
                            i,
                            LimitCont::Verdict(FunctionVerdict::Wrong {
                                counterexample,
                                used,
                            }),
                        );
                    }
                    LimitStep::Grey => {
                        conts.insert(i, LimitCont::Grey);
                    }
                }
                break;
            }
        }
        self.limit_conts = conts;
    }

    /// `f'(x) = lim_{h->0} (f(x+h) - f(x))/h` with the calls expanded:
    /// proved when that limit, read in the two letters, is the true
    /// derivative body.
    fn check_limit_definition(
        &self,
        lhs: &DerivLhs,
        rhs_expanded: &str,
    ) -> Option<Result<FunctionVerdict, StepError>> {
        let (target, rest) = limit_parts(rhs_expanded)?;
        let (approach, point, side) = parse_limit_target(&target).ok()?;
        if side != LimitSide::Both || approach == 'x' {
            return None;
        }
        let point_value = match point {
            LimitPoint::Finite(value) => value,
            _ => return None,
        };
        let body = match split_exact_equality(rest.trim()) {
            Some((body, _)) => body.trim(),
            None => rest.trim(),
        };
        let def = self.defs.get(&lhs.name)?;
        let used = vec![def.at];
        let true_body = match self.deriv_body_text(lhs.name, 1, BodyMode::True) {
            Some(body) => body,
            None => return Some(Err(StepError::UnsupportedGiven)),
        };
        match limit_body_equals(body, approach, point_value, &true_body) {
            LimitStep::Equal => {
                let domain = self
                    .expand_text(&def.body)
                    .ok()
                    .and_then(|parent| self.judge_derivative(&parent, &true_body).ok())
                    .map_or(DerivativeDomain::Unlisted, |check| match check {
                        DerivativeCheck::Right { domain } => domain,
                        _ => DerivativeDomain::Unlisted,
                    });
                Some(Ok(FunctionVerdict::Derivative { domain, used }))
            }
            LimitStep::Differ(counterexample) => Some(Ok(FunctionVerdict::Wrong {
                counterexample,
                used,
            })),
            LimitStep::Grey => None,
        }
    }

    fn check_deriv_token(&self, lhs: &DerivLhs, rhs: &str) -> Result<FunctionVerdict, StepError> {
        self.check_conflict(lhs.name)?;
        let def = self.defs.get(&lhs.name).ok_or(StepError::UnknownGiven)?;
        let used = vec![def.at];
        if let DerivArg::Point(point) = lhs.arg {
            let actual = if lhs.order == 1 {
                self.true_deriv_value(lhs.name, point)
            } else {
                self.deriv_body_text(lhs.name, lhs.order, BodyMode::True)
                    .and_then(|body| self.eval_text_at(&body, point))
            };
            let (Some(claimed), Some(actual)) = (rational_value(rhs), actual) else {
                return self.check_exact_value(lhs.name, lhs.order, &format_rational(point), rhs, used);
            };
            return Ok(if actual == claimed {
                FunctionVerdict::Right { used }
            } else {
                FunctionVerdict::Wrong {
                    counterexample: Counterexample::numbers(actual, claimed),
                    used,
                }
            });
        }
        if let DerivArg::Symbolic(var) = lhs.arg {
            if var != def.param {
                // `f'(c) = (f(3) - f(1))/(3 - 1)` is the mean value form;
                // `dy/dx = 3u^2 * 2` under `y = u^3, u = 2x + 1` is the
                // chain rule through the named inside function.
                if lhs.order == 1 {
                    if let Some(verdict) = self.check_mvt(lhs, rhs) {
                        return verdict;
                    }
                }
                return self.check_deriv_via_intermediate(lhs, rhs, var);
            }
        }
        let rhs_expanded = self.expand_text(rhs)?;
        if lhs.order == 1 && is_limit(&rhs_expanded) {
            if let Some(verdict) = self.check_limit_definition(lhs, &rhs_expanded) {
                return verdict;
            }
        }
        if lhs.order == 1 {
            if def.integral.is_some() {
                let expected = self
                    .ftc_expected_text(def)
                    .ok_or(StepError::UnsupportedGiven)?;
                let expected_expr = parse(&expected).map_err(StepError::Parse)?;
                let rhs_expr = parse(&rhs_expanded).map_err(StepError::Parse)?;
                if expected_expr == rhs_expr {
                    return Ok(FunctionVerdict::Derivative {
                        domain: DerivativeDomain::AllReals,
                        used,
                    });
                }
                return match check_function_expressions(&expected_expr, &rhs_expr)? {
                    Step::Right => Ok(FunctionVerdict::Derivative {
                        domain: DerivativeDomain::AllReals,
                        used,
                    }),
                    Step::Wrong { counterexample } => Ok(FunctionVerdict::Wrong {
                        counterexample,
                        used,
                    }),
                    Step::Unsupported(error) => Err(error),
                };
            }
            let body = self.expand_text(&def.body)?;
            return match self.judge_derivative(&body, &rhs_expanded)? {
                DerivativeCheck::Right { domain } => {
                    Ok(FunctionVerdict::Derivative { domain, used })
                }
                DerivativeCheck::DomainOnly(evidence) => Ok(FunctionVerdict::DomainOnly { evidence, used }),
                DerivativeCheck::Wrong { evidence } => Ok(FunctionVerdict::Wrong {
                    counterexample: Counterexample::derivative(evidence),
                    used,
                }),
            };
        }
        // Second derivative: differentiate the true first derivative,
        // never a stated one that is itself wrong.
        let stmt_wrong = match self.stmt_status(lhs.name, 1) {
            StmtStatus::Wrong { at, counterexample } => Some((at, counterexample)),
            _ => None,
        };
        let mut used2 = used.clone();
        if let Some((stmt_at, _)) = stmt_wrong {
            dedup_used(&mut used2, stmt_at);
        }
        let judge = |parent: &str| self.judge_derivative(parent, &rhs_expanded);
        if let Some(parent_true) = self.deriv_body_text(lhs.name, 1, BodyMode::True) {
            match judge(&parent_true) {
                Ok(DerivativeCheck::Right { domain }) => {
                    return Ok(if stmt_wrong.is_some() {
                        FunctionVerdict::Recovered { used: used2 }
                    } else {
                        FunctionVerdict::Derivative { domain, used }
                    });
                }
                Ok(DerivativeCheck::DomainOnly(evidence)) => return Ok(FunctionVerdict::DomainOnly { evidence, used }),
                Ok(DerivativeCheck::Wrong { evidence }) => {
                    let counterexample = Counterexample::derivative(evidence);
                    if let Some((stmt_at, _)) = stmt_wrong {
                        return Ok(FunctionVerdict::Carried {
                            root: stmt_at,
                            counterexample,
                            used: used2,
                        });
                    }
                    return Ok(FunctionVerdict::Wrong {
                        counterexample,
                        used,
                    });
                }
                Err(error) => {
                    if stmt_wrong.is_none() {
                        return Err(error);
                    }
                }
            }
        }
        if let (Some(stmt), Some((stmt_at, stmt_ce))) =
            (self.deriv_stmts.get(&(lhs.name, 1)), stmt_wrong.clone())
        {
            let parent_stated = self.expand_text(&stmt.body)?;
            // Carried only when it follows from the wrong line. Anything else
            // that could not be judged is not that line's doing.
            if matches!(judge(&parent_stated), Ok(DerivativeCheck::Right { .. })) {
                return Ok(FunctionVerdict::Carried {
                    root: stmt_at,
                    counterexample: stmt_ce,
                    used: used2,
                });
            }
        }
        Err(StepError::UnsupportedGiven)
    }

    fn check_limit_with_f(&self, text: &str) -> Result<FunctionVerdict, StepError> {
        let (target, rest) = limit_parts(text).ok_or(StepError::LimitForm)?;
        let (body, written) = split_exact_equality(rest.trim()).ok_or(StepError::LimitForm)?;
        let used = self.def_ats_in_text(body);
        let expanded_body = self.expand_text(body)?;
        let written_expanded = if contains_defined_call(written, &self.defs) {
            self.expand_text(written)?
        } else {
            written.to_string()
        };
        let (variable, point, side) = super::limit::parse_limit_target(&target)?;
        let _ = variable;
        let point_text = match point {
            super::limit::LimitPoint::Finite(value) => format_rational(value),
            super::limit::LimitPoint::PositiveInfinity => "inf".to_string(),
            super::limit::LimitPoint::NegativeInfinity => "-inf".to_string(),
        };
        let suffix = match side {
            super::limit::LimitSide::Right => "^+",
            super::limit::LimitSide::Left => "^-",
            super::limit::LimitSide::Both => "",
        };
        let claim = format!("lim_{{x->{point_text}{suffix}}} {expanded_body} = {written_expanded}");
        let checked = limit_claim(&claim)?;
        if checked.holds() {
            Ok(FunctionVerdict::Limit {
                claim: checked,
                used,
            })
        } else {
            Ok(FunctionVerdict::Wrong {
                counterexample: Counterexample::limit(
                    checked.actual,
                    checked.claimed,
                    checked.continuity,
                ),
                used,
            })
        }
    }

    fn check_deriv_op(&self, text: &str) -> Result<FunctionVerdict, StepError> {
        let (left, right) = split_exact_equality(text).ok_or(StepError::DerivativeForm)?;
        let (_, body) =
            super::derivative::derivative_parts(left).ok_or(StepError::DerivativeForm)?;
        let used = self.def_ats_in_text(text);
        let expanded_body = self.expand_text(body)?;
        let expanded_rhs = self.expand_text(right)?;
        match self.judge_derivative(&expanded_body, &expanded_rhs)? {
            DerivativeCheck::Right { domain } => Ok(FunctionVerdict::Derivative { domain, used }),
            DerivativeCheck::DomainOnly(evidence) => Ok(FunctionVerdict::DomainOnly { evidence, used }),
            DerivativeCheck::Wrong { evidence } => Ok(FunctionVerdict::Wrong {
                counterexample: Counterexample::derivative(evidence),
                used,
            }),
        }
    }

    fn check_value_or_identity(&self, text: &str) -> Result<FunctionVerdict, StepError> {
        let (left, right) = split_exact_equality(text).ok_or(StepError::UnsupportedGiven)?;
        let used = self.def_ats_in_text(text);
        let left_expanded = self.expand_text(left)?;
        let right_expanded = self.expand_text(right)?;
        let left_expr = parse(&left_expanded).map_err(StepError::Parse)?;
        let right_expr = parse(&right_expanded).map_err(StepError::Parse)?;
        if !left_expr.names_x() && !right_expr.names_x() {
            let (Some(left_value), Some(right_value)) =
                (left_expr.constant(), right_expr.constant())
            else {
                return Err(StepError::UnsupportedGiven);
            };
            return Ok(if left_value == right_value {
                FunctionVerdict::Right { used }
            } else {
                FunctionVerdict::Wrong {
                    counterexample: Counterexample::numbers(left_value, right_value),
                    used,
                }
            });
        }
        if left_expr == right_expr {
            return Ok(FunctionVerdict::Right { used });
        }
        match check_function_expressions(&left_expr, &right_expr)? {
            Step::Right => Ok(FunctionVerdict::Right { used }),
            Step::Wrong { counterexample } => Ok(FunctionVerdict::Wrong {
                counterexample,
                used,
            }),
            Step::Unsupported(error) => Err(error),
        }
    }

    pub fn check_at(
        &self,
        at: usize,
        line: &str,
        chain_prev: Option<usize>,
    ) -> Result<FunctionVerdict, StepError> {
        // The work is done in `x`; what it shows is said in the letter the
        // functions are written in.
        let mut letters = self.defs.values().map(|def| def.param);
        let own = letters.next().filter(|first| *first != 'x' && letters.all(|other| other == *first));
        let verdict = self.check_at_in_x(at, line, chain_prev)?;
        Ok(match (verdict, own) {
            (FunctionVerdict::Wrong { counterexample, used }, Some(own)) => {
                FunctionVerdict::Wrong { counterexample: counterexample.named(own), used }
            }
            (FunctionVerdict::Carried { root, counterexample, used }, Some(own)) => {
                FunctionVerdict::Carried { root, counterexample: counterexample.named(own), used }
            }
            (verdict, _) => verdict,
        })
    }

    fn check_at_in_x(
        &self,
        at: usize,
        line: &str,
        chain_prev: Option<usize>,
    ) -> Result<FunctionVerdict, StepError> {
        let text = line.trim();
        if at >= self.lines.len() {
            return Err(StepError::GivenForm);
        }
        if let Some((point, rest, normal)) = parse_tangent_prefix(text) {
            if self.defs.len() != 1 {
                return Err(StepError::UnsupportedGiven);
            }
            let name = *self.defs.keys().next().unwrap();
            let (point, point_at) = match point {
                Some(point) => (point, None),
                None => match self.tangent_fix {
                    Some((_, fix_point, fix_at)) => (fix_point, Some(fix_at)),
                    None => return Err(StepError::UnsupportedGiven),
                },
            };
            return self.check_tangent_eq(&rest, name, point, point_at, normal);
        }
        if self.numeric_linearisations.contains(&at) {
            return self.check_worded_linearisation(at);
        }
        if self.linearisation_ats.contains(&at) {
            return self.check_linearisation(at);
        }
        if let Some(cont) = self.limit_conts.get(&at) {
            return match cont {
                LimitCont::Verdict(verdict) => Ok(verdict.clone()),
                LimitCont::Grey => Err(StepError::UnsupportedGiven),
            };
        }
        if self.picks_point(at) {
            return Ok(FunctionVerdict::Context);
        }
        match &self.shapes[at] {
            LineShape::CallDef { name, body, .. } => {
                if let Some((alias_name, tail)) = self.alias_eq_info(at) {
                    return self.check_alias_eq(alias_name, tail);
                }
                if let Some(ivp) = self.ivps.get(name) {
                    if ivp.final_at == Some(at) {
                        return self.check_ivp_final(*name, at);
                    }
                    if !ivp.final_body.is_empty() {
                        let used = vec![ivp.deriv_at];
                        let left = self.expand_text(&ivp.final_body)?;
                        let right = self.expand_text(body)?;
                        let left_expr = parse(&left).map_err(StepError::Parse)?;
                        let right_expr = parse(&right).map_err(StepError::Parse)?;
                        if left_expr == right_expr {
                            return Ok(FunctionVerdict::Right { used });
                        }
                        return match check_function_expressions(&left_expr, &right_expr)? {
                            Step::Right => Ok(FunctionVerdict::Right { used }),
                            Step::Wrong { counterexample } => Ok(FunctionVerdict::Wrong {
                                counterexample,
                                used,
                            }),
                            Step::Unsupported(error) => Err(error),
                        };
                    }
                    return Err(StepError::UnsupportedGiven);
                }
                self.second_statement_or_equation(at, *name, body)
            }
            LineShape::BareDef { .. } if self.chain_line.get(at).copied().unwrap_or(false) => {
                self.check_chain_eq(at, chain_prev)
            }
            LineShape::BareDef { name, body } if self.alias_eq_info(at).is_some() => {
                self.check_alias_eq(*name, body)
            }
            LineShape::BareDef { name, body } if is_number(body) => match self.standing_point(at, *name) {
                Some((point, point_at)) => {
                    let verdict = self.check_standing_value(*name, 0, &point, point_at, body)?;
                    // It may be the height of a `y = 3x + 8` left open above.
                    let open = |i: usize| matches!(&self.shapes[i], LineShape::BareDef { name: of, body } if of == name && !is_number(body) && self.second_statement_or_equation(i, *of, body).is_err());
                    if matches!(verdict, FunctionVerdict::Wrong { .. }) && self.defs.get(name).is_some_and(|def| (def.at + 1..at).any(open)) {
                        return Err(StepError::UnsupportedGiven);
                    }
                    Ok(verdict)
                }
                None => Err(StepError::UnsupportedGiven),
            },
            LineShape::BareDef { name, body } => self.second_statement_or_equation(at, *name, body),
            LineShape::DerivChain { lhs, mid, tail } => self.check_deriv_chain(lhs, mid, tail),
            LineShape::AliasDeriv {
                name,
                source_name,
                source_order,
                expr,
                ..
            } => self.check_alias(*name, *source_name, *source_order, expr.as_deref()),
            LineShape::DerivCompare {
                name,
                order,
                point,
                middle,
                op,
                threshold,
                flipped,
            } => self.check_deriv_compare(
                *name,
                *order,
                *point,
                middle.as_deref(),
                op,
                threshold,
                *flipped,
            ),
            LineShape::CommaDefs { .. } => Err(StepError::UnsupportedGiven),
            LineShape::Deriv { lhs, rhs } => {
                if self.ivps.contains_key(&lhs.name) && !self.defs.contains_key(&lhs.name) {
                    return self.check_ivp_deriv_line(at, lhs, rhs);
                }
                if let Some((name, order)) = self.deriv_eq_info(at) {
                    return self.check_deriv_eq(at, name, order);
                }
                if is_number(rhs) && !matches!(lhs.arg, DerivArg::Point(_)) {
                    if let Some((point, point_at)) = self.standing_point(at, lhs.name) {
                        // `dy/dx = 1000` at `u = 5` is no value of `dy/du`.
                        if matches!(lhs.arg, DerivArg::Symbolic(by) if self.defs.get(&lhs.name).is_some_and(|def| def.param != by)) {
                            return Err(StepError::UnsupportedGiven);
                        }
                        return self.check_standing_value(lhs.name, lhs.order, &point, point_at, rhs);
                    }
                }
                let verdict = self.check_deriv_token(lhs, rhs)?;
                // `dy/dx = -x/y` under `x^2 + y^2 = 16` is that curve's slope,
                // and `dy/dx = 3y` below finished work an equation to solve.
                let curve = |line: &str| line.contains('=') && standalone_letters(line).contains(&lhs.name);
                let beside = || self.defs.get(&lhs.name).is_some_and(|def| {
                    (def.at + 1..at).any(|i| matches!(self.shapes[i], LineShape::Other) && curve(&self.lines[i])) || self.sloped_between(def.at, at, lhs.name)
                });
                if matches!(verdict, FunctionVerdict::Wrong { .. }) && standalone_letters(rhs).contains(&lhs.name) && beside() {
                    return Err(StepError::UnsupportedGiven);
                }
                Ok(verdict)
            }
            LineShape::PointCall { name, point, rhs } => {
                self.check_conflict(*name)?;
                let def = self.defs.get(name).ok_or(StepError::UnknownGiven)?;
                let used = vec![def.at];
                let (Some(claimed), Some(actual)) = (rational_value(rhs), self.eval_def_at(*name, *point)) else {
                    return self.check_exact_value(*name, 0, &format_rational(*point), rhs, used);
                };
                Ok(if actual == claimed {
                    FunctionVerdict::Right { used }
                } else {
                    FunctionVerdict::Wrong {
                        counterexample: Counterexample::numbers(actual, claimed),
                        used,
                    }
                })
            }
            LineShape::Other => {
                if self.chain_line.get(at).copied().unwrap_or(false) {
                    return self.check_chain_eq(at, chain_prev);
                }
                if is_limit(text) {
                    let Some((_, rest)) = limit_parts(text) else {
                        return Err(StepError::LimitForm);
                    };
                    let Some((body, _)) = split_exact_equality(rest.trim()) else {
                        return Err(StepError::LimitForm);
                    };
                    if contains_defined_call(body, &self.defs) {
                        return self.check_limit_with_f(text);
                    }
                }
                if is_derivative(text) {
                    return self.check_deriv_op(text);
                }
                if let Some((name, order, point, claimed)) = exact_call(text) {
                    if let Some(def) = self.defs.get(&name) {
                        return self.check_exact_value(name, order, point, claimed, vec![def.at]);
                    }
                }
                if standalone_y_count(text) == 1
                    && (self.tangent_word || self.has_explicit_point_deriv())
                {
                    if let Some((name, point, point_at)) = self.tangent_fix_at(at) {
                        let verdict = self.check_tangent_eq(text, name, point, Some(point_at), false);
                        // The normal there is a right line too, but not one
                        // the page has said it wants. Below `y_1 = 7` a line
                        // may be the one through two points.
                        let wrong = matches!(verdict, Ok(FunctionVerdict::Wrong { .. }));
                        let through = !self.tangent_word && self.lines[..at].iter().skip(if point_at < at { point_at } else { 0 }).any(|line| compact(line).starts_with(&['y', '_']));
                        if wrong && through || wrong && matches!(self.check_tangent_eq(text, name, point, Some(point_at), true), Ok(FunctionVerdict::Right { .. })) {
                            return Err(StepError::UnsupportedGiven);
                        }
                        return verdict;
                    }
                }
                self.check_value_or_identity(text)
            }
        }
    }

    /// `f'(x) = 3x^2 + 1` under `f''(x) = 6x` and `f'(0) = 1`. Without a
    /// value to fix the constant it claims nothing yet.
    fn check_ivp_first(&self, name: char) -> Result<FunctionVerdict, StepError> {
        let ivp = self.ivps.get(&name).ok_or(StepError::UnknownGiven)?;
        let (second, second_at) = ivp.second.as_ref().ok_or(StepError::UnsupportedGiven)?;
        let in_x = |text: &str| self.expand_text(text).map(|text| super::givens::rewrite_param_word(&text, ivp.deriv_param));
        let mut used = vec![*second_at];
        let claimed = in_x(&ivp.deriv_body)?;
        match self.judge_derivative(&claimed, &in_x(second)?)? {
            DerivativeCheck::Right { .. } => {}
            DerivativeCheck::DomainOnly(evidence) => return Ok(FunctionVerdict::DomainOnly { evidence, used }),
            DerivativeCheck::Wrong { evidence } => {
                return Ok(FunctionVerdict::Wrong { counterexample: Counterexample::derivative(evidence), used });
            }
        }
        let mut fixed = false;
        for pd in self.point_derivs.iter().filter(|pd| pd.name == name && pd.order == 1 && pd.at < ivp.deriv_at) {
            let expected = rational_value(&pd.rhs).ok_or(StepError::UnsupportedGiven)?;
            let actual = self.eval_text_at(&claimed, pd.point).ok_or(StepError::UnsupportedGiven)?;
            dedup_used(&mut used, pd.at);
            if actual != expected {
                return Ok(FunctionVerdict::Wrong { counterexample: Counterexample::numbers(actual, expected), used });
            }
            fixed = true;
        }
        Ok(if fixed { FunctionVerdict::Right { used } } else { FunctionVerdict::Context })
    }

    fn check_ivp_deriv_line(
        &self,
        at: usize,
        lhs: &DerivLhs,
        rhs: &str,
    ) -> Result<FunctionVerdict, StepError> {
        let ivp = self.ivps.get(&lhs.name).ok_or(StepError::UnknownGiven)?;
        if ivp.deriv_at == at {
            return self.check_ivp_first(lhs.name);
        }
        let used = vec![ivp.deriv_at];
        if let DerivArg::Point(point) = lhs.arg {
            let claimed = rational_value(rhs).ok_or(StepError::UnsupportedGiven)?;
            let body = self.expand_text(&ivp.deriv_body)?;
            let body = if ivp.deriv_param == 'x' {
                body
            } else {
                super::givens::rewrite_param_word(&body, ivp.deriv_param)
            };
            let actual = self
                .eval_text_at(&body, point)
                .ok_or(StepError::UnsupportedGiven)?;
            return Ok(if actual == claimed {
                FunctionVerdict::Right { used }
            } else {
                FunctionVerdict::Wrong {
                    counterexample: Counterexample::numbers(actual, claimed),
                    used,
                }
            });
        }
        if lhs.order != 1 {
            return Err(StepError::UnsupportedGiven);
        }
        let left = self.expand_text(&ivp.deriv_body)?;
        let left = if ivp.deriv_param == 'x' {
            left
        } else {
            super::givens::rewrite_param_word(&left, ivp.deriv_param)
        };
        let right = self.expand_text(rhs)?;
        let left_expr = parse(&left).map_err(StepError::Parse)?;
        let right_expr = parse(&right).map_err(StepError::Parse)?;
        if left_expr == right_expr {
            return Ok(FunctionVerdict::Right { used });
        }
        match check_function_expressions(&left_expr, &right_expr)? {
            Step::Right => Ok(FunctionVerdict::Right { used }),
            Step::Wrong { counterexample } => Ok(FunctionVerdict::Wrong {
                counterexample,
                used,
            }),
            Step::Unsupported(error) => Err(error),
        }
    }
}

/// Whether the line has the shape of a named-function claim (a call, a
/// primed or Leibniz derivative), for relation routing. A definition in
/// the same box is still required before any verdict is given.
pub fn is_claim_shape(text: &str) -> bool {
    if is_probability_claim(text) {
        return false;
    }
    let Some((left, _)) = split_exact_equality(text.trim()) else {
        return false;
    };
    parse_call_lhs(left).is_some()
        || parse_point_call_lhs(left).is_some()
        || parse_deriv_lhs(left).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shapes_parse_the_written_forms() {
        assert_eq!(parse_call_lhs("f(x)"), Some(('f', 'x')));
        assert_eq!(parse_call_lhs("F(t)"), Some(('F', 't')));
        assert_eq!(parse_call_lhs("f(x, y)"), None);
        assert_eq!(parse_call_lhs("sin(x)"), None);
        assert_eq!(parse_bare_lhs("A"), Some('A'));
        assert_eq!(parse_bare_lhs("x"), None);
        let lhs = parse_deriv_lhs("f'(x)").unwrap();
        assert_eq!(
            (lhs.name, lhs.order, lhs.arg),
            ('f', 1, DerivArg::Symbolic('x'))
        );
        let lhs = parse_deriv_lhs("f''(2)").unwrap();
        assert_eq!(lhs.order, 2);
        assert!(matches!(lhs.arg, DerivArg::Point(_)));
        let lhs = parse_deriv_lhs("d^2y/dx^2").unwrap();
        assert_eq!((lhs.name, lhs.order), ('y', 2));
        assert_eq!(parse_deriv_lhs("dy/dx").unwrap().name, 'y');
        assert_eq!(parse_deriv_lhs("d/dx"), None);
        assert_eq!(parse_deriv_lhs("y''").unwrap().order, 2);
        assert!(is_claim_shape("f'(x) = 2x"));
        assert!(!is_claim_shape("P(X=2) = 1/6"));
        assert!(!is_claim_shape("2x + 1 = 3"));
    }

    #[test]
    fn scope_marks_only_first_statements_as_definitions() {
        let scope = FunctionScope::new(&["f(x) = x^2", "f(x) = x^2 + 1", "f'(x) = 2x"]);
        assert!(scope.is_definition(0));
        assert!(!scope.is_definition(1));
        assert!(scope.claims_at(1, "f(x) = x^2 + 1"));
        assert!(scope.claims_at(2, "f'(x) = 2x"));
        assert_eq!(scope.definition_error(0), None);
        // A bare name with no differentiating line defines nothing.
        let scope = FunctionScope::new(&["y = 2x + 1", "y = 2x + 2"]);
        assert!(!scope.is_definition(0));
        assert!(!scope.claims_at(1, "y = 2x + 2"));
        // A given name stays with the givens lane.
        let scope = FunctionScope::new(&["given f(x) = x^2", "f(x) = x"]);
        assert!(!scope.is_definition(1));
        assert!(!scope.claims_at(1, "f(x) = x"));
    }

    #[test]
    fn chain_lines_need_the_zero_step() {
        let scope = FunctionScope::new(&[
            "f(x) = x^3 - 3x",
            "f'(x) = 3x^2 - 3",
            "3x^2 - 3 = 0",
            "x = 1 or x = -1",
        ]);
        assert!(scope.is_chain_eq(2));
        assert!(scope.is_chain_eq(3));
        assert!(matches!(
            scope.check_at(3, "x = 1 or x = -1", Some(2)),
            Ok(FunctionVerdict::Right { .. })
        ));
        let scope = FunctionScope::new(&["A = x(20 - x)", "dA/dx = 20 - 2x", "x = 10"]);
        assert!(!scope.is_chain_eq(2));
        assert!(!scope.claims_at(2, "x = 10"));
    }
}
