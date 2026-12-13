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
}

#[derive(Clone, Debug)]
struct DerivStmt {
    body: String,
    at: usize,
}

#[derive(Clone, Debug)]
struct PointDeriv {
    name: char,
    order: u8,
    point: Rational,
    rhs: String,
    at: usize,
}

#[derive(Clone, Debug)]
struct IvP {
    deriv_body: String,
    deriv_at: usize,
    deriv_param: char,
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
    chain_line: Vec<bool>,
    has_function: bool,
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

fn parse_deriv_lhs(lhs: &str) -> Option<DerivLhs> {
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

fn classify_line(text: &str) -> LineShape {
    if text.len() > MAX_FUNCTION_LINE || text.starts_with("given") {
        return LineShape::Other;
    }
    let Some((left, right)) = split_exact_equality(text) else {
        return LineShape::Other;
    };
    if let Some((name, param)) = parse_call_lhs(left) {
        if right.trim_start().starts_with('{') {
            return LineShape::Other;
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
    for shape in shapes {
        if let LineShape::Deriv { lhs, .. } = shape {
            if lhs.name == name {
                if let DerivArg::Symbolic(var) = lhs.arg {
                    if !out.contains(&var) {
                        out.push(var);
                    }
                }
            }
        }
    }
    out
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
        // Angles and roots: put the point in and let the exact constant
        // lanes compare the two numbers.
        let body = match order {
            0 => self.expand_text(&def.body).ok(),
            _ => self.deriv_body_text(name, order, BodyMode::True),
        }
        .ok_or(StepError::UnsupportedGiven)?;
        let value = super::substitute_var(&body, 'x', &format!("({point})"));
        if value.len() > MAX_FUNCTION_LINE {
            return Err(StepError::UnsupportedGiven);
        }
        if super::implicit::same_number(&value, claimed) {
            return Ok(FunctionVerdict::Right { used });
        }
        let value = ChainValue::Expr(value);
        match continuation_claim(&value, &value, claimed, &ChainContext::new(&[])).0 {
            ChainVerdict::Right | ChainVerdict::DomainOnly(_) => Ok(FunctionVerdict::Right { used }),
            ChainVerdict::Wrong(counterexample) => Ok(FunctionVerdict::Wrong { counterexample, used }),
            ChainVerdict::Grey(_) => Err(StepError::UnsupportedGiven),
        }
    }

    pub fn new(lines: &[&str]) -> Self {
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
                LineShape::Deriv { lhs, .. } => {
                    deriv_token_names.insert(lhs.name);
                }
                _ => {}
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

        let mut defs: HashMap<char, FuncDef> = HashMap::new();
        for (name, at) in &call_first {
            if ivp_names.contains(name) || given_names.contains(name) {
                continue;
            }
            // A probability call (`E(X) = ...`) belongs to the
            // probability lane, never to a bare definition.
            if is_probability_claim(&owned[*at]) {
                continue;
            }
            if let LineShape::CallDef { param, body, .. } = &shapes[*at] {
                let integral = parse_integral_body(body, *param);
                defs.insert(
                    *name,
                    FuncDef {
                        param: *param,
                        body: body.clone(),
                        at: *at,
                        integral,
                    },
                );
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
                    },
                );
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
        for (at, shape) in shapes.iter().enumerate() {
            let LineShape::Deriv { lhs, rhs } = shape else {
                continue;
            };
            match lhs.arg {
                DerivArg::Point(point) => {
                    point_derivs.push(PointDeriv {
                        name: lhs.name,
                        order: lhs.order,
                        point,
                        rhs: rhs.clone(),
                        at,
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
                    } else if !given_names.contains(&lhs.name) {
                        ivp_derivs
                            .entry(lhs.name)
                            .or_insert_with(|| (rhs.clone(), at, var));
                    }
                }
            }
        }

        let mut ivps: HashMap<char, IvP> = HashMap::new();
        let mut ivp_premise_ats: HashSet<usize> = HashSet::new();
        for (name, (body, at, var)) in &ivp_derivs {
            if !defs.contains_key(name) {
                ivp_premise_ats.insert(*at);
                ivps.insert(
                    *name,
                    IvP {
                        deriv_body: body.clone(),
                        deriv_at: *at,
                        deriv_param: *var,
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
            chain_line: Vec::new(),
            has_function: false,
        };
        scope.validate_definitions();
        scope.tangent_fix = scope.compute_tangent_fix();
        scope.linearisation_ats = scope.compute_linearisations();
        scope.chain_line = scope.compute_chain_lines();
        scope.has_function = !scope.defs.is_empty() || !scope.ivps.is_empty();
        scope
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
        let mut function = self.rational_of(&expanded)?;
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
        let mut found: Option<(char, Rational, usize)> = None;
        for pd in &self.point_derivs {
            if pd.order != 1 || !self.defs.contains_key(&pd.name) {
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

    fn compute_linearisations(&self) -> HashSet<usize> {
        let mut out = HashSet::new();
        let Some((fname, _, _)) = self.tangent_fix else {
            return out;
        };
        for (at, shape) in self.shapes.iter().enumerate() {
            let LineShape::CallDef { name, body, .. } = shape else {
                continue;
            };
            if *name == fname {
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
        out
    }

    fn deriv_eq_info(&self, at: usize) -> Option<(char, u8)> {
        let LineShape::Deriv { lhs, rhs } = self.shapes.get(at)? else {
            return None;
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
        matches!(parse_relation_line(&self.rewrite_params(text)), Ok(LineSet::Equation(_)))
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
        let Some((_, right)) = split_exact_equality(&self.lines[at]) else {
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
            let Some((left, _)) = split_exact_equality(&expanded) else {
                continue;
            };
            let Ok(left_expr) = parse(left) else {
                continue;
            };
            let Ok(body_expr) = parse(&body) else {
                continue;
            };
            if left_expr == body_expr {
                return true;
            }
            if matches!(
                check_function_expressions(&left_expr, &body_expr),
                Ok(Step::Right)
            ) {
                return true;
            }
        }
        false
    }

    fn compute_chain_lines(&self) -> Vec<bool> {
        let mut out = vec![false; self.lines.len()];
        for at in 0..self.lines.len() {
            if self.deriv_eq_info(at).is_some()
                || (self.is_plain_equation_at(at)
                    && (self.is_starter_at(at) || (at > 0 && out[at - 1])))
            {
                out[at] = true;
            }
        }
        out
    }

    pub fn is_chain_eq(&self, at: usize) -> bool {
        self.chain_line.get(at).copied().unwrap_or(false)
    }

    pub fn expanded_line_text(&self, at: usize) -> Option<String> {
        if let Some((name, order)) = self.deriv_eq_info(at) {
            let body = self.deriv_body_text(name, order, BodyMode::True)?;
            return Some(format!("{body} = {}", self.slope_asked(at).unwrap_or("0")));
        }
        self.expand_text(self.lines.get(at)?).ok()
    }

    pub fn supplies_context(&self, at: usize, line: &str) -> bool {
        if !self.has_function {
            return false;
        }
        if self.is_chain_eq(at) {
            return true;
        }
        if parse_tangent_words(line.trim()).is_some() {
            return !self.defs.is_empty();
        }
        standalone_y_count(line) == 1
            && self.tangent_fix.is_some()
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
        if let Some((_, rest)) = parse_tangent_words(text) {
            return !self.defs.is_empty() && split_exact_equality(&rest).is_some();
        }
        if self.linearisation_ats.contains(&at) || self.picks_point(at) {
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
                let Some(def) = self.defs.get(name) else {
                    return false;
                };
                at != def.at
                    && (self.rhs_names_param(body, def.param)
                        || (is_number(body) && self.standing_point(at, *name).is_some()))
            }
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
                    return rational_value(rhs).is_some();
                }
                true
            }
            LineShape::PointCall { name, rhs, .. } => {
                if self.ivp_premise_ats.contains(&at) {
                    return false;
                }
                (self.defs.contains_key(name) || self.ivps.contains_key(name))
                    && rational_value(rhs).is_some()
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
                    && self.tangent_fix.is_some()
                    && split_exact_equality(text).is_some()
                {
                    return true;
                }
                contains_defined_call(text, &self.defs) && self.identity_claimable(text)
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum BodyMode {
    True,
    Stated,
}

#[derive(Clone, Debug, PartialEq)]
enum StmtStatus {
    Proven,
    Wrong {
        at: usize,
        counterexample: Counterexample,
    },
    Unsupported,
}

fn parse_tangent_words(text: &str) -> Option<(Rational, String)> {
    let lower = text.to_ascii_lowercase();
    if !lower.starts_with("tangent at") {
        return None;
    }
    let colon = text.find(':')?;
    let prefix = &lower[..colon];
    let after = prefix.strip_prefix("tangent at")?;
    let (_, value) = after.split_once('=')?;
    let point = rational_value(value)?;
    Some((point, text[colon + 1..].trim().to_string()))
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
            Err(_) => StmtStatus::Unsupported,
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
    ) -> Result<FunctionVerdict, StepError> {
        self.check_conflict(name)?;
        let def = self.defs.get(&name).ok_or(StepError::UnknownGiven)?;
        let value = self
            .eval_def_at(name, point)
            .ok_or(StepError::UnsupportedGiven)?;
        let true_slope = self.true_deriv_value(name, point);
        let stated = self
            .point_derivs
            .iter()
            .find(|pd| pd.name == name && pd.order == 1 && pd.point == point);
        let stated_slope = stated.and_then(|pd| rational_value(&pd.rhs));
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

    fn check_linearisation(&self, at: usize) -> Result<FunctionVerdict, StepError> {
        let LineShape::CallDef { name, body, .. } = &self.shapes[at] else {
            return Err(StepError::UnsupportedGiven);
        };
        let (fname, point, point_at) = self.tangent_fix.ok_or(StepError::UnsupportedGiven)?;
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
        let rhs_expanded = self.expand_text(body)?;
        let rhs_expr = parse(&rhs_expanded).map_err(StepError::Parse)?;
        let fdef_at = self.defs.get(&fname).map_or(at, |def| def.at);
        let mut used = vec![fdef_at, point_at];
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
            Ok(DerivativeCheck::Wrong { evidence }) => {
                return Ok(FunctionVerdict::Wrong {
                    counterexample: Counterexample::derivative(evidence),
                    used,
                });
            }
            Err(error) => return Err(error),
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
        if solved && matches!(verdict, FunctionVerdict::Wrong { .. }) {
            return Err(StepError::UnsupportedGiven);
        }
        Ok(verdict)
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
                LineShape::Deriv { lhs, rhs } => {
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
        // The first equation asks where the slope is that number: nothing
        // above it says so, and nothing can be wrong with asking.
        if chain_prev.is_none() && split_exact_equality(&current).is_some_and(|(_, right)| rational_value(right) != Some(Rational::ZERO)) {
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
        match check_step(&prev_true, &current) {
            Step::Right => {
                if stmt_wrong {
                    Ok(FunctionVerdict::Recovered { used })
                } else {
                    Ok(FunctionVerdict::Right { used })
                }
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

    fn check_deriv_token(&self, lhs: &DerivLhs, rhs: &str) -> Result<FunctionVerdict, StepError> {
        self.check_conflict(lhs.name)?;
        let def = self.defs.get(&lhs.name).ok_or(StepError::UnknownGiven)?;
        let used = vec![def.at];
        if let DerivArg::Point(point) = lhs.arg {
            let claimed = rational_value(rhs).ok_or(StepError::UnsupportedGiven)?;
            let actual = if lhs.order == 1 {
                self.true_deriv_value(lhs.name, point)
            } else {
                self.deriv_body_text(lhs.name, lhs.order, BodyMode::True)
                    .and_then(|body| self.eval_text_at(&body, point))
            }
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
        if let DerivArg::Symbolic(var) = lhs.arg {
            if var != def.param {
                return Err(StepError::UnsupportedGiven);
            }
        }
        let rhs_expanded = self.expand_text(rhs)?;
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
            return match judge(&parent_stated) {
                Ok(DerivativeCheck::Right { .. }) => Ok(FunctionVerdict::Carried {
                    root: stmt_at,
                    counterexample: stmt_ce,
                    used: used2,
                }),
                _ => Ok(FunctionVerdict::Carried {
                    root: stmt_at,
                    counterexample: stmt_ce,
                    used: used2,
                }),
            };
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
            super::limit::LimitSide::Right => "^{+}",
            super::limit::LimitSide::Left => "^{-}",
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
        if let Some((point, rest)) = parse_tangent_words(text) {
            if self.defs.len() != 1 {
                return Err(StepError::UnsupportedGiven);
            }
            let name = *self.defs.keys().next().unwrap();
            return self.check_tangent_eq(&rest, name, point, None);
        }
        if self.linearisation_ats.contains(&at) {
            return self.check_linearisation(at);
        }
        if self.picks_point(at) {
            return Ok(FunctionVerdict::Context);
        }
        match &self.shapes[at] {
            LineShape::CallDef { name, body, .. } => {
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
            LineShape::BareDef { name, body } if is_number(body) => match self.standing_point(at, *name) {
                Some((point, point_at)) => self.check_standing_value(*name, 0, &point, point_at, body),
                None => Err(StepError::UnsupportedGiven),
            },
            LineShape::BareDef { name, body } => self.second_statement_or_equation(at, *name, body),
            LineShape::Deriv { lhs, rhs } => {
                if self.ivps.contains_key(&lhs.name) && !self.defs.contains_key(&lhs.name) {
                    return self.check_ivp_deriv_line(lhs, rhs);
                }
                if let Some((name, order)) = self.deriv_eq_info(at) {
                    return self.check_deriv_eq(at, name, order);
                }
                if is_number(rhs) && !matches!(lhs.arg, DerivArg::Point(_)) {
                    if let Some((point, point_at)) = self.standing_point(at, lhs.name) {
                        return self.check_standing_value(lhs.name, lhs.order, &point, point_at, rhs);
                    }
                }
                self.check_deriv_token(lhs, rhs)
            }
            LineShape::PointCall { name, point, rhs } => {
                self.check_conflict(*name)?;
                let claimed = rational_value(rhs).ok_or(StepError::UnsupportedGiven)?;
                let def = self.defs.get(name).ok_or(StepError::UnknownGiven)?;
                let actual = self
                    .eval_def_at(*name, *point)
                    .ok_or(StepError::UnsupportedGiven)?;
                let used = vec![def.at];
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
                if standalone_y_count(text) == 1 {
                    if let Some((name, point, point_at)) = self.tangent_fix {
                        return self.check_tangent_eq(text, name, point, Some(point_at));
                    }
                }
                self.check_value_or_identity(text)
            }
        }
    }

    fn check_ivp_deriv_line(
        &self,
        lhs: &DerivLhs,
        rhs: &str,
    ) -> Result<FunctionVerdict, StepError> {
        let ivp = self.ivps.get(&lhs.name).ok_or(StepError::UnknownGiven)?;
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
