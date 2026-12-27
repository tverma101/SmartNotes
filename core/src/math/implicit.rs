//! Implicit differentiation, related rates, differentials and logarithmic
//! differentiation, judged exactly.
//!
//! The first line of a derivation is the relation (`F = 0`); it becomes the
//! start of this lane only when a later line in the same box differentiates
//! it. A differentiated line is right exactly when it is a nonzero multiple
//! of the differentiated relation, compared modulo the relation itself, so
//! a solved form such as `dy/dx = -x/y` and a form using the relation again,
//! such as `y' = -1/x^2` on `xy = 1`, can both be proven. Each derivative
//! (`dy/dx`, `y'`, `dx/dt`, ...) and each differential (`dy`, `dx`, ...) is
//! its own unknown, linear in the differentiated relation, over exact
//! rational functions in the letters. Nothing is sampled or floated: green
//! needs the proportional-modulo proof, red needs an exact point on the
//! relation or the exact differing terms, and anything past the work
//! budgets stays grey.
//!
//! A relation alone keeps its existing owner (conic, coordinate, system);
//! this lane claims a pair only when the later line differentiates.

use super::*;
use std::collections::{BTreeMap, BTreeSet};

mod bounds;

const MAX_TERMS: usize = 128;
const MAX_MONO_DEGREE: u32 = 16;
const MAX_AST_DEPTH: usize = 80;
const MAX_PARSE_DEPTH: usize = 48;
const MAX_PARSE_NODES: usize = 1024;
const MAX_REDUCE_STEPS: usize = 160;
const MAX_WITNESS_EVALS: usize = 2000;

/// One atom of the coefficient ring: a letter, an exact constant, a
/// logarithm of a written argument, or a written power. Logarithm and power
/// keys are the rendered argument, so substitution can rebuild them.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Atom {
    Var(char),
    Pi,
    Eu,
    Ln(String),
    Pow(String),
    /// A root of a written argument, with the root's order: its powers are
    /// folded back into the argument when two forms are compared.
    Root(String, u32),
    /// Sine and cosine of a written argument, tied by `sin² = 1 - cos²`.
    Sin(String),
    Cos(String),
}

type Mono = BTreeMap<Atom, u32>;

fn mono_degree(m: &Mono) -> u32 {
    m.values().sum()
}

/// An exact multivariate polynomial over the rationals.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Poly {
    terms: BTreeMap<Mono, Rational>,
}

fn mono_of(atom: Atom) -> Mono {
    BTreeMap::from([(atom, 1)])
}

impl Poly {
    fn zero() -> Self {
        Poly::default()
    }

    fn constant(v: Rational) -> Self {
        let mut p = Poly::zero();
        let _ = p.add_term(Mono::new(), v);
        p
    }

    fn atom(a: Atom) -> Self {
        let mut p = Poly::zero();
        let _ = p.add_term(mono_of(a), Rational::ONE);
        p
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    fn add_term(&mut self, m: Mono, v: Rational) -> Result<(), StepError> {
        if v.is_zero() {
            return Ok(());
        }
        if mono_degree(&m) > MAX_MONO_DEGREE {
            return Err(StepError::UnsupportedImplicit);
        }
        match self.terms.get(&m) {
            Some(old) => {
                let s = old.plus(v).ok_or(StepError::Overflow)?;
                if s.is_zero() {
                    self.terms.remove(&m);
                } else {
                    self.terms.insert(m, s);
                }
            }
            None => {
                if self.terms.len() >= MAX_TERMS {
                    return Err(StepError::UnsupportedImplicit);
                }
                self.terms.insert(m, v);
            }
        }
        Ok(())
    }

    fn add(&self, o: &Self) -> Result<Self, StepError> {
        let mut out = self.clone();
        for (m, v) in &o.terms {
            out.add_term(m.clone(), *v)?;
        }
        Ok(out)
    }

    fn neg(&self) -> Result<Self, StepError> {
        let mut out = Poly::zero();
        for (m, v) in &self.terms {
            out.add_term(m.clone(), v.negated().ok_or(StepError::Overflow)?)?;
        }
        Ok(out)
    }



    fn mul(&self, o: &Self) -> Result<Self, StepError> {
        let mut out = Poly::zero();
        for (am, av) in &self.terms {
            for (bm, bv) in &o.terms {
                let mut m = am.clone();
                for (a, e) in bm {
                    let cur = m.get(a).copied().unwrap_or(0);
                    m.insert(a.clone(), cur + e);
                }
                out.add_term(m, av.times(*bv).ok_or(StepError::Overflow)?)?;
            }
        }
        Ok(out)
    }

    fn pow(&self, by: u32) -> Result<Self, StepError> {
        let mut out = Poly::constant(Rational::ONE);
        let mut base = self.clone();
        let mut n = by;
        while n > 0 {
            if n & 1 == 1 {
                out = out.mul(&base)?;
            }
            n >>= 1;
            if n > 0 {
                base = base.mul(&base)?;
            }
        }
        Ok(out)
    }

    /// The exponent of `atom` in the highest monomial containing it
    /// (0 when it never appears).
    fn degree_in(&self, atom: &Atom) -> u32 {
        self.terms
            .keys()
            .map(|m| m.get(atom).copied().unwrap_or(0))
            .max()
            .unwrap_or(0)
    }
}

impl Poly {
    fn constant_checked(v: Rational) -> Result<Self, StepError> {
        let mut p = Poly::zero();
        p.add_term(Mono::new(), v)?;
        Ok(p)
    }
}

/// An exact rational function. Equality is by cross-multiplication, never by
/// cancelling to a normal form.
#[derive(Clone, Debug, PartialEq, Eq)]
struct RatFun {
    num: Poly,
    den: Poly,
}

impl RatFun {
    fn zero() -> Self {
        RatFun {
            num: Poly::zero(),
            den: Poly::constant_checked(Rational::ONE).expect("one"),
        }
    }

    fn constant(v: Rational) -> Result<Self, StepError> {
        Ok(RatFun {
            num: Poly::constant_checked(v)?,
            den: Poly::constant_checked(Rational::ONE)?,
        })
    }

    fn atom(a: Atom) -> Self {
        RatFun {
            num: Poly::atom(a),
            den: Poly::constant_checked(Rational::ONE).expect("one"),
        }
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn neg(&self) -> Result<Self, StepError> {
        Ok(RatFun {
            num: self.num.neg()?,
            den: self.den.clone(),
        })
    }

    fn add(&self, o: &Self) -> Result<Self, StepError> {
        Ok(RatFun {
            num: self
                .num
                .mul(&o.den)?
                .add(&o.num.mul(&self.den)?)?,
            den: self.den.mul(&o.den)?,
        })
    }

    fn sub(&self, o: &Self) -> Result<Self, StepError> {
        self.add(&o.neg()?)
    }

    fn mul(&self, o: &Self) -> Result<Self, StepError> {
        Ok(RatFun {
            num: self.num.mul(&o.num)?,
            den: self.den.mul(&o.den)?,
        })
    }

    fn div(&self, o: &Self) -> Result<Self, StepError> {
        if o.is_zero() {
            return Err(StepError::UnsupportedImplicit);
        }
        Ok(RatFun {
            num: self.num.mul(&o.den)?,
            den: self.den.mul(&o.num)?,
        })
    }

    fn pow(&self, by: i32) -> Result<Self, StepError> {
        if by == 0 {
            return Self::constant(Rational::ONE);
        }
        let n = by.unsigned_abs();
        if by > 0 {
            Ok(RatFun {
                num: self.num.pow(n)?,
                den: self.den.pow(n)?,
            })
        } else {
            if self.is_zero() {
                return Err(StepError::UnsupportedImplicit);
            }
            Ok(RatFun {
                num: self.den.pow(n)?,
                den: self.num.pow(n)?,
            })
        }
    }

    fn equal(&self, o: &Self) -> Result<bool, StepError> {
        Ok(self.num.mul(&o.den)?.terms == o.num.mul(&self.den)?.terms)
    }
}

/// One written derivative or differential, before its independent variable
/// is settled (a prime takes the line's `d/d…` variable, else a default).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Spec {
    Deriv { dep: char, ind: char },
    Prime { dep: char },
    Diff { var: char },
}

/// A parsed expression in letters, exact constants, `ln`, written powers
/// and derivative or differential atoms.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Ast {
    Num(Rational),
    Var(char),
    Pi,
    Eu,
    Deriv { dep: char, ind: char },
    Prime { dep: char },
    Diff { var: char },
    Neg(Box<Ast>),
    Add(Box<Ast>, Box<Ast>),
    Sub(Box<Ast>, Box<Ast>),
    Mul(Box<Ast>, Box<Ast>),
    Div(Box<Ast>, Box<Ast>),
    Pow(Box<Ast>, i32),
    /// A written power whose exponent is not an integer literal, as in
    /// `x^x` or `x^(2/3)`.
    Exp(Box<Ast>, Box<Ast>),
    Ln(Box<Ast>),
    Sin(Box<Ast>),
    Cos(Box<Ast>),
}

const SPEC_START: char = '\u{E000}';
const SPEC_END: char = '\u{E001}';

fn boundary_before(chars: &[char], at: usize) -> bool {
    // A digit just before `d` still starts a factor (`2dx`, `2dy/dx` after
    // the transcript's space joining); a letter before it means a word.
    match at.checked_sub(1).and_then(|i| chars.get(i)) {
        None => true,
        Some(c) => !c.is_ascii_alphabetic(),
    }
}

fn skip_spaces(chars: &[char], mut at: usize) -> usize {
    while chars.get(at).is_some_and(|c| c.is_whitespace()) {
        at += 1;
    }
    at
}

/// Whether the bracket at `open` holds a sum, so that a rate written
/// against it is multiplied and not evaluated there.
fn opens_product(chars: &[char], open: usize) -> bool {
    let mut depth = 0;
    let mut sum = false;
    for (i, c) in chars.iter().enumerate().skip(open) {
        match c {
            '(' => depth += 1,
            ')' if depth == 1 => return sum,
            ')' => depth -= 1,
            '+' | '-' | '−' | '–' if i > open + 1 && depth == 1 => sum = true,
            _ => {}
        }
    }
    false
}

/// Replaces derivative, prime and differential spellings with placeholders
/// the parser reads as atoms. Covers the plain forms `dy/dx`, `dV/dt`,
/// `y'`, `dy`, the transcript's parenthesized fraction form, and a raw
/// `\frac{dy}{dx}` in a typed box.
/// A one-letter name: Latin, or the Greek ones angles are given.
fn is_letter(c: char) -> bool {
    c.is_ascii_alphabetic() || matches!(c, 'θ' | 'α' | 'β' | 'φ')
}

fn preprocess(text: &str) -> (String, Vec<Spec>) {
    let chars: Vec<char> = text.chars().collect();
    let mut specs: Vec<Spec> = Vec::new();
    let mut out: Vec<char> = Vec::new();
    let mut i = 0usize;
    let push_spec = |out: &mut Vec<char>, specs: &mut Vec<Spec>, spec: Spec| {
        let idx = specs.len();
        specs.push(spec);
        out.push(SPEC_START);
        for c in idx.to_string().chars() {
            out.push(c);
        }
        out.push(SPEC_END);
    };
    // Reads `d<letter>` at `at` (spaces allowed inside), returning the
    // letter and the index past it.
    let read_dletter = |chars: &[char], at: usize| -> Option<(char, usize)> {
        let at = skip_spaces(chars, at);
        if chars.get(at) != Some(&'d') {
            return None;
        }
        let at = skip_spaces(chars, at + 1);
        let c = *chars.get(at)?;
        if !is_letter(c) {
            return None;
        }
        // The letter must end the token: `dx` is fine, `dxz` is a word.
        if chars.get(at + 1).is_some_and(|n| is_letter(*n) || n.is_ascii_digit()) {
            return None;
        }
        Some((c, at + 1))
    };
    while i < chars.len() {
        // `\frac{dX}{dY}` written raw.
        if chars.get(i) == Some(&'\\') {
            let from = i;
            let rest: String = chars[i..].iter().collect();
            for cmd in ["\\frac", "\\dfrac"] {
                if let Some(after) = rest.strip_prefix(cmd) {
                    let inner: Vec<char> = after.chars().collect();
                    let mut p = skip_spaces(&inner, 0);
                    let parsed = (|| {
                        if inner.get(p) != Some(&'{') {
                            return None;
                        }
                        let (dep, q) = read_dletter(&inner, p + 1)?;
                        let q = skip_spaces(&inner, q);
                        if inner.get(q) != Some(&'}') {
                            return None;
                        }
                        let q = skip_spaces(&inner, q + 1);
                        if inner.get(q) != Some(&'{') {
                            return None;
                        }
                        let (ind, q) = read_dletter(&inner, q + 1)?;
                        let q = skip_spaces(&inner, q);
                        if inner.get(q) != Some(&'}') {
                            return None;
                        }
                        Some((dep, ind, q + 1))
                    })();
                    if let Some((dep, ind, used)) = parsed {
                        push_spec(&mut out, &mut specs, Spec::Deriv { dep, ind });
                        i += cmd.chars().count() + used;
                        p = 0;
                        let _ = p;
                        break;
                    }
                }
            }
            // Any other command is kept as written.
            if i == from {
                out.push(chars[i]);
                i += 1;
            }
            continue;
        }
        // Parenthesized `(dX)/(dY)` fraction form.
        if chars.get(i) == Some(&'(') && boundary_before(&chars, i) {
            let parsed = (|| {
                let (dep, q) = read_dletter(&chars, i + 1)?;
                let q = skip_spaces(&chars, q);
                if chars.get(q) != Some(&')') {
                    return None;
                }
                let q = skip_spaces(&chars, q + 1);
                if chars.get(q) != Some(&'/') {
                    return None;
                }
                let q = skip_spaces(&chars, q + 1);
                if chars.get(q) != Some(&'(') {
                    return None;
                }
                let (ind, q) = read_dletter(&chars, q + 1)?;
                let q = skip_spaces(&chars, q);
                if chars.get(q) != Some(&')') {
                    return None;
                }
                Some((dep, ind, q + 1))
            })();
            if let Some((dep, ind, next)) = parsed {
                push_spec(&mut out, &mut specs, Spec::Deriv { dep, ind });
                i = next;
                continue;
            }
        }
        // Plain `dX/dY`.
        if chars.get(i) == Some(&'d') && boundary_before(&chars, i) {
            if let Some((dep, q)) = read_dletter(&chars, i) {
                let q = skip_spaces(&chars, q);
                if chars.get(q) == Some(&'/') {
                    if let Some((ind, q2)) = read_dletter(&chars, q + 1) {
                        push_spec(&mut out, &mut specs, Spec::Deriv { dep, ind });
                        i = q2;
                        continue;
                    }
                }
            }
        }
        // A prime: one letter, then `'`, not a function call `f'(x)`.
        let c = chars[i];
        let prime_at = |chars: &[char], at: usize| -> Option<(char, usize)> {
            let c = *chars.get(at)?;
            if !is_letter(c) {
                return None;
            }
            let q = at + 1;
            let is_p = matches!(chars.get(q), Some('\'') | Some('\u{2032}'));
            if !is_p || !boundary_before(chars, at) {
                return None;
            }
            match chars.get(q + 1) {
                // A second prime belongs to another lane, and so does a
                // call, `y'(2)`; `y'(x^2 + 1)` is a product.
                Some('\'' | '\u{2032}') => None,
                Some('(') if !opens_product(chars, q + 1) => None,
                Some(n) if (is_letter(*n) || n.is_ascii_digit()) => None,
                _ => Some((c, q + 1)),
            }
        };
        if let Some((dep, next)) = prime_at(&chars, i) {
            push_spec(&mut out, &mut specs, Spec::Prime { dep });
            i = next;
            continue;
        }
        // A standalone differential `dX`.
        if c == 'd' && boundary_before(&chars, i) {
            if let Some((var, next)) = read_dletter(&chars, i) {
                push_spec(&mut out, &mut specs, Spec::Diff { var });
                i = next;
                continue;
            }
        }
        out.push(c);
        i += 1;
    }
    (out.iter().collect(), specs)
}

struct AstParser {
    s: Vec<char>,
    at: usize,
    deep: usize,
    nodes: usize,
    specs: Vec<Spec>,
}

impl AstParser {
    fn peek(&self) -> Option<char> {
        self.s.get(self.at).copied()
    }

    fn space(&mut self) {
        while self.peek().is_some_and(|c| c.is_whitespace()) {
            self.at += 1;
        }
    }

    fn bump(&mut self) -> Result<(), StepError> {
        self.nodes += 1;
        if self.nodes > MAX_PARSE_NODES {
            return Err(StepError::UnsupportedImplicit);
        }
        Ok(())
    }

    fn at_factor_start(&self) -> bool {
        // A digit here would glue onto the last factor (`x2`), refused.
        matches!(self.peek(), Some('(') | Some(SPEC_START))
            || self.peek().is_some_and(is_letter)
            || self.peek() == Some('π')
    }

    fn expr(&mut self) -> Result<Ast, StepError> {
        let mut left = self.term()?;
        loop {
            self.space();
            match self.peek() {
                Some('+') => {
                    self.at += 1;
                    let right = self.term()?;
                    self.bump()?;
                    left = Ast::Add(Box::new(left), Box::new(right));
                }
                Some(c) if "-−–".contains(c) => {
                    self.at += 1;
                    let right = self.term()?;
                    self.bump()?;
                    left = Ast::Sub(Box::new(left), Box::new(right));
                }
                _ => return Ok(left),
            }
        }
    }

    fn term(&mut self) -> Result<Ast, StepError> {
        let mut left = self.unary()?;
        loop {
            self.space();
            match self.peek() {
                Some(c) if "*×·".contains(c) => {
                    self.at += 1;
                    let right = self.unary()?;
                    self.bump()?;
                    left = Ast::Mul(Box::new(left), Box::new(right));
                }
                Some(c) if "/÷".contains(c) => {
                    self.at += 1;
                    let right = self.unary()?;
                    self.bump()?;
                    left = Ast::Div(Box::new(left), Box::new(right));
                }
                _ if self.at_factor_start() => {
                    // No digit-after-digit implicit product (`x2` is refused
                    // by the trailing check), and no word glued to a word.
                    let right = self.unary()?;
                    self.bump()?;
                    left = Ast::Mul(Box::new(left), Box::new(right));
                }
                _ => return Ok(left),
            }
        }
    }

    fn unary(&mut self) -> Result<Ast, StepError> {
        self.deep += 1;
        if self.deep > MAX_PARSE_DEPTH {
            return Err(StepError::UnsupportedImplicit);
        }
        let out = self.unary_inner();
        self.deep -= 1;
        out
    }

    fn unary_inner(&mut self) -> Result<Ast, StepError> {
        self.space();
        match self.peek() {
            Some('+') => {
                self.at += 1;
                self.unary()
            }
            Some(c) if "-−–".contains(c) => {
                self.at += 1;
                self.bump()?;
                Ok(Ast::Neg(Box::new(self.unary()?)))
            }
            _ => self.power(),
        }
    }

    fn power(&mut self) -> Result<Ast, StepError> {
        let base = self.primary()?;
        self.space();
        if self.peek() == Some('^') {
            self.at += 1;
            self.space();
            // A parenthesized exponent may be an integer (`^(2)`) or a
            // written fraction (`^(2/3)`); a bare signed integer binds one
            // token, as in the shared parser.
            if self.peek() == Some('(') {
                let save = self.at;
                self.at += 1;
                if let Ok(n) = self.signed_int() {
                    self.space();
                    if self.peek() == Some(')') {
                        self.at += 1;
                        self.bump()?;
                        return pow_ast(base, n);
                    }
                }
                self.at = save;
                let exponent = self.primary()?;
                self.bump()?;
                return Ok(exp_or_pow(base, exponent));
            }
            match self.signed_int() {
                Ok(n) => {
                    self.bump()?;
                    return pow_ast(base, n);
                }
                Err(_) => {
                    let exponent = self.primary()?;
                    self.bump()?;
                    return Ok(exp_or_pow(base, exponent));
                }
            }
        }
        if self.peek().is_some_and(is_superscript) {
            let n = self.superscript()?;
            self.bump()?;
            return pow_ast(base, n);
        }
        Ok(base)
    }

    fn signed_int(&mut self) -> Result<i32, StepError> {
        self.space();
        let mut sign = 1i64;
        if self.peek() == Some('+') {
            self.at += 1;
        } else if self.peek().is_some_and(|c| "-−–".contains(c)) {
            self.at += 1;
            sign = -1;
        }
        self.space();
        let mut any = false;
        let mut n: i64 = 0;
        while let Some(c) = self.peek().and_then(|c| c.to_digit(10)) {
            n = n
                .checked_mul(10)
                .and_then(|n| n.checked_add(i64::from(c)))
                .ok_or(StepError::UnsupportedImplicit)?;
            any = true;
            self.at += 1;
        }
        if !any || n > 64 {
            return Err(StepError::UnsupportedImplicit);
        }
        Ok((sign * n) as i32)
        // A following letter or dot means this was no plain integer token;
        // the caller falls back to a written exponent and refuses there.
    }

    fn superscript(&mut self) -> Result<i32, StepError> {
        let mut sign = 1i64;
        let mut n: i64 = 0;
        let mut any = false;
        while let Some(c) = self.peek() {
            let d = match c {
                '⁰' => 0,
                '¹' => 1,
                '²' => 2,
                '³' => 3,
                '⁴'..='⁹' => i64::from(u32::from(c) - u32::from('⁰')),
                '⁻' if !any => {
                    sign = -1;
                    self.at += 1;
                    continue;
                }
                _ => break,
            };
            n = n * 10 + d;
            if n > 64 {
                return Err(StepError::UnsupportedImplicit);
            }
            any = true;
            self.at += 1;
        }
        if !any {
            return Err(StepError::UnsupportedImplicit);
        }
        Ok((sign * n) as i32)
    }

    fn primary(&mut self) -> Result<Ast, StepError> {
        self.bump()?;
        self.space();
        if self.peek() == Some(SPEC_START) {
            self.at += 1;
            let mut idx: usize = 0;
            let mut any = false;
            while let Some(c) = self.peek().and_then(|c| c.to_digit(10)) {
                idx = idx * 10 + c as usize;
                any = true;
                self.at += 1;
            }
            if !any || self.peek() != Some(SPEC_END) {
                return Err(StepError::UnsupportedImplicit);
            }
            self.at += 1;
            let spec = *self
                .specs
                .get(idx)
                .ok_or(StepError::UnsupportedImplicit)?;
            return Ok(match spec {
                Spec::Deriv { dep, ind } => Ast::Deriv { dep, ind },
                Spec::Prime { dep } => Ast::Prime { dep },
                Spec::Diff { var } => Ast::Diff { var },
            });
        }
        if self.peek() == Some('(') {
            self.at += 1;
            let out = self.expr()?;
            self.space();
            if self.peek() != Some(')') {
                return Err(StepError::UnsupportedImplicit);
            }
            self.at += 1;
            return Ok(out);
        }
        if self.word("ln") {
            self.space();
            if self.peek() != Some('(') {
                return Err(StepError::UnsupportedImplicit);
            }
            self.at += 1;
            let arg = self.expr()?;
            self.space();
            if self.peek() != Some(')') {
                return Err(StepError::UnsupportedImplicit);
            }
            self.at += 1;
            self.bump()?;
            return Ok(Ast::Ln(Box::new(arg)));
        }
        for name in ["sin", "cos", "tan", "sec", "csc", "cot", "sqrt"] {
            if self.starts(name) {
                self.at += name.len();
                return self.function(name);
            }
        }
        if self.peek() == Some('√') {
            self.at += 1;
            return self.function("sqrt");
        }
        if self.word("pi") {
            return Ok(Ast::Pi);
        }
        if self.peek() == Some('π') {
            self.at += 1;
            return Ok(Ast::Pi);
        }
        let Some(c) = self.peek() else {
            return Err(StepError::UnsupportedImplicit);
        };
        if c.is_ascii_digit() || c == '.' {
            return self.number();
        }
        if is_letter(c) {
            // One-letter variables, glued or spaced (`xy`, `x y`); a known
            // function word is another lane's or a refusal.
            let rest: String = self.s[self.at..].iter().collect();
            for w in ["arc", "log", "exp", "abs", "lim"] {
                if rest.starts_with(w) {
                    return Err(StepError::UnsupportedImplicit);
                }
            }
            self.at += 1;
            return Ok(if c == 'e' {
                Ast::Eu
            } else {
                Ast::Var(c)
            });
        }
        Err(StepError::UnsupportedImplicit)
    }

    fn starts(&self, w: &str) -> bool {
        w.chars().enumerate().all(|(i, c)| self.s.get(self.at + i) == Some(&c))
    }

    /// `sin(x)`, `sin^2(x)`, `sin 2x` or a root, after the name.
    fn function(&mut self, name: &str) -> Result<Ast, StepError> {
        self.space();
        let mut power = 1;
        if name != "sqrt" {
            if self.peek() == Some('^') {
                self.at += 1;
                self.space();
                let grouped = self.peek() == Some('(');
                let save = self.at;
                self.at += usize::from(grouped);
                power = self.signed_int()?;
                self.space();
                if grouped && self.peek() != Some(')') {
                    self.at = save;
                    return Err(StepError::UnsupportedImplicit);
                }
                self.at += usize::from(grouped);
            } else if self.peek().is_some_and(is_superscript) {
                power = self.superscript()?;
            }
            // `sin^(-1)` names the inverse function, not a reciprocal.
            if power < 1 {
                return Err(StepError::UnsupportedImplicit);
            }
            self.space();
        }
        let arg = if self.peek() == Some('(') {
            self.primary()?
        } else {
            // Without brackets the argument is what is written against it:
            // `cos 2x` is of `2x`, `sin y dy/dx` is of `y`.
            let mut arg = self.primary()?;
            while self.peek().is_some_and(|c| is_letter(c) || c == 'π') {
                let next = self.primary()?;
                arg = Ast::Mul(Box::new(arg), Box::new(next));
            }
            arg
        };
        self.bump()?;
        let sin = || Box::new(Ast::Sin(Box::new(arg.clone())));
        let cos = || Box::new(Ast::Cos(Box::new(arg.clone())));
        let one = || Box::new(Ast::Num(Rational::ONE));
        let value = match name {
            "sin" => *sin(),
            "cos" => *cos(),
            "tan" => Ast::Div(sin(), cos()),
            "cot" => Ast::Div(cos(), sin()),
            "sec" => Ast::Div(one(), cos()),
            "csc" => Ast::Div(one(), sin()),
            _ => {
                let half = Rational::new(1, 2).ok_or(StepError::Overflow)?;
                Ast::Exp(Box::new(arg.clone()), Box::new(Ast::Num(half)))
            }
        };
        if power == 1 { Ok(value) } else { pow_ast(value, power) }
    }

    fn word(&mut self, w: &str) -> bool {
        let mut at = self.at;
        for c in w.chars() {
            if self.s.get(at) != Some(&c) {
                return false;
            }
            at += 1;
        }
        if self.s.get(at).is_some_and(|c| c.is_ascii_alphanumeric()) {
            return false;
        }
        self.at = at;
        true
    }

    fn number(&mut self) -> Result<Ast, StepError> {
        let mut text = String::new();
        let mut seen_dot = false;
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() {
                text.push(c);
                self.at += 1;
            } else if c == '.' && !seen_dot {
                seen_dot = true;
                text.push(c);
                self.at += 1;
            } else {
                break;
            }
        }
        parse_decimal_rational(&text)
            .map(Ast::Num)
            .ok_or(StepError::UnsupportedImplicit)
    }
}

fn is_superscript(c: char) -> bool {
    matches!(c, '⁰' | '¹' | '²' | '³' | '⁴' | '⁵' | '⁶' | '⁷' | '⁸' | '⁹' | '⁻')
}

fn pow_ast(base: Ast, n: i32) -> Result<Ast, StepError> {
    if n.unsigned_abs() > 16 {
        return Err(StepError::UnsupportedImplicit);
    }
    Ok(Ast::Pow(Box::new(base), n))
}

fn exp_or_pow(base: Ast, exponent: Ast) -> Ast {
    match &exponent {
        Ast::Num(v) if v.denom() == 1 && v.numer().abs() <= 16 => {
            Ast::Pow(Box::new(base), v.numer() as i32)
        }
        _ => Ast::Exp(Box::new(base), Box::new(exponent)),
    }
}

fn parse_decimal_rational(text: &str) -> Option<Rational> {
    if text.is_empty() || text == "." {
        return None;
    }
    let (int_part, frac_part) = match text.split_once('.') {
        Some((a, b)) => (a, b),
        None => (text, ""),
    };
    if int_part.is_empty() && frac_part.is_empty() {
        return None;
    }
    let digits = format!("{}{}", if int_part.is_empty() { "0" } else { int_part }, frac_part);
    let whole: i128 = digits.parse().ok()?;
    let mut den: i128 = 1;
    for _ in 0..frac_part.len() {
        den = den.checked_mul(10)?;
    }
    Rational::new(whole, den)
}

/// Parses one expression, refusing anything outside this lane's grammar.
fn parse_ast(text: &str) -> Result<Ast, StepError> {
    let (clean, specs) = preprocess(text);
    let mut p = AstParser {
        s: clean.chars().collect(),
        at: 0,
        deep: 0,
        nodes: 0,
        specs,
    };
    let out = p.expr()?;
    p.space();
    if p.peek().is_some() {
        return Err(StepError::UnsupportedImplicit);
    }
    if ast_depth_over(&out, MAX_AST_DEPTH) {
        return Err(StepError::UnsupportedImplicit);
    }
    Ok(out)
}

fn ast_depth_over(root: &Ast, limit: usize) -> bool {
    let mut stack = vec![(root, 1usize)];
    while let Some((node, depth)) = stack.pop() {
        if depth > limit {
            return true;
        }
        match node {
            Ast::Neg(a) | Ast::Ln(a) | Ast::Sin(a) | Ast::Cos(a) | Ast::Pow(a, _) => stack.push((a, depth + 1)),
            Ast::Add(a, b)
            | Ast::Sub(a, b)
            | Ast::Mul(a, b)
            | Ast::Div(a, b)
            | Ast::Exp(a, b) => {
                stack.push((a, depth + 1));
                stack.push((b, depth + 1));
            }
            Ast::Num(_)
            | Ast::Var(_)
            | Ast::Pi
            | Ast::Eu
            | Ast::Deriv { .. }
            | Ast::Prime { .. }
            | Ast::Diff { .. } => {}
        }
    }
    false
}

fn render_ast(ast: &Ast) -> String {
    match ast {
        Ast::Num(v) => rational_text(*v),
        Ast::Var(v) => v.to_string(),
        Ast::Pi => "pi".into(),
        Ast::Eu => "e".into(),
        Ast::Deriv { dep, ind } => format!("d{dep}/d{ind}"),
        Ast::Prime { dep } => format!("{dep}'"),
        Ast::Diff { var } => format!("d{var}"),
        Ast::Neg(a) => format!("(-{})", render_ast(a)),
        Ast::Add(a, b) => format!("({}+{})", render_ast(a), render_ast(b)),
        Ast::Sub(a, b) => format!("({}-{})", render_ast(a), render_ast(b)),
        Ast::Mul(a, b) => format!("({}*)", render_ast(a)) + &render_ast(b),
        Ast::Div(a, b) => format!("({}/{})", render_ast(a), render_ast(b)),
        Ast::Pow(a, n) => format!("({})^{}", render_ast(a), n),
        Ast::Exp(a, b) => format!("({})^({})", render_ast(a), render_ast(b)),
        Ast::Ln(a) => format!("ln({})", render_ast(a)),
        Ast::Sin(a) => format!("sin({})", render_ast(a)),
        Ast::Cos(a) => format!("cos({})", render_ast(a)),
    }
}

fn ast_contains_atom(ast: &Ast) -> bool {
    match ast {
        Ast::Deriv { .. } | Ast::Prime { .. } | Ast::Diff { .. } => true,
        Ast::Neg(a) | Ast::Ln(a) | Ast::Sin(a) | Ast::Cos(a) | Ast::Pow(a, _) => ast_contains_atom(a),
        Ast::Add(a, b)
        | Ast::Sub(a, b)
        | Ast::Mul(a, b)
        | Ast::Div(a, b)
        | Ast::Exp(a, b) => ast_contains_atom(a) || ast_contains_atom(b),
        Ast::Num(_) | Ast::Var(_) | Ast::Pi | Ast::Eu => false,
    }
}

fn ast_contains_ln(ast: &Ast) -> bool {
    match ast {
        Ast::Ln(_) => true,
        Ast::Neg(a) | Ast::Sin(a) | Ast::Cos(a) | Ast::Pow(a, _) => ast_contains_ln(a),
        Ast::Add(a, b)
        | Ast::Sub(a, b)
        | Ast::Mul(a, b)
        | Ast::Div(a, b)
        | Ast::Exp(a, b) => ast_contains_ln(a) || ast_contains_ln(b),
        Ast::Num(_) | Ast::Var(_) | Ast::Pi | Ast::Eu | Ast::Deriv { .. } | Ast::Prime { .. }
        | Ast::Diff { .. } => false,
    }
}

/// Whether some `ln` here is taken of an argument holding a letter:
/// `ln(y)` counts, `ln(2)` is a constant of the exp/log lane.
fn ast_has_var_ln(ast: &Ast) -> bool {
    match ast {
        Ast::Ln(a) => {
            let mut vars = Vec::new();
            collect_vars(a, &mut vars);
            !vars.is_empty() || ast_has_var_ln(a)
        }
        Ast::Neg(a) | Ast::Sin(a) | Ast::Cos(a) | Ast::Pow(a, _) => ast_has_var_ln(a),
        Ast::Add(a, b)
        | Ast::Sub(a, b)
        | Ast::Mul(a, b)
        | Ast::Div(a, b)
        | Ast::Exp(a, b) => ast_has_var_ln(a) || ast_has_var_ln(b),
        Ast::Num(_) | Ast::Var(_) | Ast::Pi | Ast::Eu | Ast::Deriv { .. } | Ast::Prime { .. }
        | Ast::Diff { .. } => false,
    }
}

fn collect_vars(ast: &Ast, vars: &mut Vec<char>) {
    match ast {
        Ast::Var(v) => {
            if !vars.contains(v) {
                vars.push(*v);
            }
        }
        Ast::Neg(a) | Ast::Ln(a) | Ast::Sin(a) | Ast::Cos(a) | Ast::Pow(a, _) => collect_vars(a, vars),
        Ast::Add(a, b)
        | Ast::Sub(a, b)
        | Ast::Mul(a, b)
        | Ast::Div(a, b)
        | Ast::Exp(a, b) => {
            collect_vars(a, vars);
            collect_vars(b, vars);
        }
        Ast::Num(_)
        | Ast::Pi
        | Ast::Eu
        | Ast::Deriv { .. }
        | Ast::Prime { .. }
        | Ast::Diff { .. } => {}
    }
}

fn collect_inds(ast: &Ast, inds: &mut BTreeSet<char>) {
    match ast {
        Ast::Deriv { ind, .. } => {
            inds.insert(*ind);
        }
        Ast::Neg(a) | Ast::Ln(a) | Ast::Sin(a) | Ast::Cos(a) | Ast::Pow(a, _) => collect_inds(a, inds),
        Ast::Add(a, b)
        | Ast::Sub(a, b)
        | Ast::Mul(a, b)
        | Ast::Div(a, b)
        | Ast::Exp(a, b) => {
            collect_inds(a, inds);
            collect_inds(b, inds);
        }
        Ast::Num(_)
        | Ast::Var(_)
        | Ast::Pi
        | Ast::Eu
        | Ast::Prime { .. }
        | Ast::Diff { .. } => {}
    }
}

fn collect_prime_deps(ast: &Ast, deps: &mut BTreeSet<char>) {
    match ast {
        Ast::Prime { dep } => {
            deps.insert(*dep);
        }
        Ast::Neg(a) | Ast::Ln(a) | Ast::Sin(a) | Ast::Cos(a) | Ast::Pow(a, _) => collect_prime_deps(a, deps),
        Ast::Add(a, b)
        | Ast::Sub(a, b)
        | Ast::Mul(a, b)
        | Ast::Div(a, b)
        | Ast::Exp(a, b) => {
            collect_prime_deps(a, deps);
            collect_prime_deps(b, deps);
        }
        Ast::Num(_)
        | Ast::Var(_)
        | Ast::Pi
        | Ast::Eu
        | Ast::Deriv { .. }
        | Ast::Diff { .. } => {}
    }
}

fn resolve_primes(ast: &Ast, ind: char) -> Ast {
    match ast {
        Ast::Prime { dep } => Ast::Deriv { dep: *dep, ind },
        Ast::Neg(a) => Ast::Neg(Box::new(resolve_primes(a, ind))),
        Ast::Ln(a) => Ast::Ln(Box::new(resolve_primes(a, ind))),
        Ast::Sin(a) => Ast::Sin(Box::new(resolve_primes(a, ind))),
        Ast::Cos(a) => Ast::Cos(Box::new(resolve_primes(a, ind))),
        Ast::Pow(a, n) => Ast::Pow(Box::new(resolve_primes(a, ind)), *n),
        Ast::Add(a, b) => Ast::Add(
            Box::new(resolve_primes(a, ind)),
            Box::new(resolve_primes(b, ind)),
        ),
        Ast::Sub(a, b) => Ast::Sub(
            Box::new(resolve_primes(a, ind)),
            Box::new(resolve_primes(b, ind)),
        ),
        Ast::Mul(a, b) => Ast::Mul(
            Box::new(resolve_primes(a, ind)),
            Box::new(resolve_primes(b, ind)),
        ),
        Ast::Div(a, b) => Ast::Div(
            Box::new(resolve_primes(a, ind)),
            Box::new(resolve_primes(b, ind)),
        ),
        Ast::Exp(a, b) => Ast::Exp(
            Box::new(resolve_primes(a, ind)),
            Box::new(resolve_primes(b, ind)),
        ),
        other => other.clone(),
    }
}

fn const_rational(ast: &Ast) -> Option<Rational> {
    match ast {
        Ast::Num(v) => Some(*v),
        Ast::Neg(a) => const_rational(a).and_then(Rational::negated),
        Ast::Add(a, b) => const_rational(a)?.plus(const_rational(b)?),
        Ast::Sub(a, b) => const_rational(a)?.minus(const_rational(b)?),
        Ast::Mul(a, b) => const_rational(a)?.times(const_rational(b)?),
        Ast::Div(a, b) => const_rational(a)?.over(const_rational(b)?),
        Ast::Pow(a, n) => const_rational(a)?.pow(*n),
        _ => None,
    }
}

/// Prime factorization of a positive integer, bounded: `Some` factors while
/// a divisor up to 10000 is found at each step; a leftover above 1 is one
/// last factor. Callers treat a large leftover log atom cautiously.
fn factorize(mut n: i128) -> Vec<i128> {
    let mut out = Vec::new();
    let mut d: i128 = 2;
    while n > 1 && d <= 10_000 {
        if n % d == 0 {
            out.push(d);
            n /= d;
        } else {
            d += 1;
            if d > 2 {
                d += if d % 2 == 0 { 1 } else { 0 };
                // Keep the scan odd after 2; duplicates only repeat work.
                if d % 2 == 0 {
                    d = 3;
                }
            }
        }
    }
    if n > 1 {
        out.push(n);
    }
    out
}

/// `ln` of an atom-free expression, expanded over products, quotients,
/// integer powers and written powers, with `ln` of a positive rational
/// split over its prime factors (bounded).
fn expand_ln(ast: &Ast) -> Result<RatFun, StepError> {
    match ast {
        Ast::Num(c) => {
            if c.numer() <= 0 {
                return Err(StepError::UnsupportedImplicit);
            }
            let mut out = RatFun::zero();
            for p in factorize(c.numer()) {
                out = out.add(&RatFun::atom(Atom::Ln(p.to_string())))?;
            }
            for p in factorize(c.denom()) {
                out = out.sub(&RatFun::atom(Atom::Ln(p.to_string())))?;
            }
            Ok(out)
        }
        Ast::Eu => RatFun::constant(Rational::ONE),
        Ast::Mul(a, b) => Ok(expand_ln(a)?.add(&expand_ln(b)?)?),
        Ast::Div(a, b) => Ok(expand_ln(a)?.sub(&expand_ln(b)?)?),
        Ast::Pow(u, n) => {
            let f = RatFun::constant(Rational::from_int(i128::from(*n)))?;
            Ok(f.mul(&expand_ln(u)?)?)
        }
        Ast::Exp(u, w) => {
            let wr = to_rat(w)?;
            Ok(wr.mul(&expand_ln(u)?)?)
        }
        Ast::Neg(_) | Ast::Add(_, _) | Ast::Sub(_, _) | Ast::Sin(_) | Ast::Cos(_) => {
            if ast_contains_atom(ast) {
                return Err(StepError::UnsupportedImplicit);
            }
            Ok(RatFun::atom(Atom::Ln(canonical_text(ast)?)))
        }
        Ast::Var(_)
        | Ast::Pi
        | Ast::Ln(_)
        | Ast::Deriv { .. }
        | Ast::Prime { .. }
        | Ast::Diff { .. } => {
            if ast_contains_atom(ast) {
                return Err(StepError::UnsupportedImplicit);
            }
            Ok(RatFun::atom(Atom::Ln(render_ast(ast))))
        }
    }
}

/// Converts an atom-free expression to an exact rational function.
fn to_rat(ast: &Ast) -> Result<RatFun, StepError> {
    match ast {
        Ast::Num(v) => RatFun::constant(*v),
        Ast::Var(v) => Ok(RatFun::atom(Atom::Var(*v))),
        Ast::Pi => Ok(RatFun::atom(Atom::Pi)),
        Ast::Eu => Ok(RatFun::atom(Atom::Eu)),
        Ast::Deriv { .. } | Ast::Prime { .. } | Ast::Diff { .. } => {
            Err(StepError::UnsupportedImplicit)
        }
        Ast::Neg(a) => to_rat(a)?.neg(),
        Ast::Add(a, b) => Ok(to_rat(a)?.add(&to_rat(b)?)?),
        Ast::Sub(a, b) => Ok(to_rat(a)?.sub(&to_rat(b)?)?),
        Ast::Mul(a, b) => Ok(to_rat(a)?.mul(&to_rat(b)?)?),
        Ast::Div(a, b) => Ok(to_rat(a)?.div(&to_rat(b)?)?),
        Ast::Pow(a, n) => Ok(to_rat(a)?.pow(*n)?),
        Ast::Ln(u) => {
            if matches!(u.as_ref(), Ast::Num(c) if *c == Rational::ONE) {
                return Ok(RatFun::zero());
            }
            expand_ln(u)
        }
        Ast::Sin(u) => trig_rat(u, true),
        Ast::Cos(u) => trig_rat(u, false),
        Ast::Exp(u, w) => power_rat(u, w),
    }
}

/// One text for an expression however it was written, so `sin(2x)` and
/// `sin(x*2)` are the same unknown. It parses back to the same value.
fn canonical_text(ast: &Ast) -> Result<String, StepError> {
    Ok(render_ratfun(&settle_ratfun(&to_rat(ast)?)?))
}

/// Whether the first written term of a value is negative.
fn leads_negative(v: &RatFun) -> bool {
    v.num.terms.values().next().is_some_and(|c| c.numer() < 0)
}

/// The number of twelfths of a half turn, for an exact multiple of `pi`.
fn half_turn_twelfths(v: &RatFun) -> Option<i128> {
    let v = tidy(v)?;
    if v.num.is_zero() {
        return Some(0);
    }
    let den = ratfun_const_rational(&ratfun_from_poly(&v.den))?;
    let mut terms = v.num.terms.iter();
    let ((mono, c), None) = (terms.next()?, terms.next()) else {
        return None;
    };
    if *mono != mono_of(Atom::Pi) {
        return None;
    }
    let twelfths = c.over(den)?.times(Rational::from_int(12))?;
    (twelfths.denom() == 1).then(|| twelfths.numer().rem_euclid(24))
}

/// Sine or cosine of an atom-free argument: exact at the usual angles, else
/// an unknown of the argument with its sign taken out.
fn trig_rat(arg: &Ast, sine: bool) -> Result<RatFun, StepError> {
    let value = settle_ratfun(&to_rat(arg)?)?;
    if let Some(at) = half_turn_twelfths(&value) {
        // Cosine is sine a quarter turn on.
        let at = if sine { at } else { (at + 6) % 24 };
        let (up, at) = if at >= 12 { (-1, at - 12) } else { (1, at) };
        let at = at.min(12 - at);
        let half = Rational::new(up, 2).ok_or(StepError::Overflow)?;
        let root = |n: u32| RatFun::atom(Atom::Root(n.to_string(), 2));
        match at {
            0 => return Ok(RatFun::zero()),
            2 => return RatFun::constant(half),
            3 => return RatFun::constant(half)?.mul(&root(2)),
            4 => return RatFun::constant(half)?.mul(&root(3)),
            6 => return RatFun::constant(Rational::from_int(up)),
            _ => {}
        }
    }
    let flip = leads_negative(&value);
    let key = render_ratfun(&if flip { value.neg()? } else { value });
    let out = RatFun::atom(if sine { Atom::Sin(key) } else { Atom::Cos(key) });
    if flip && sine { out.neg() } else { Ok(out) }
}

/// The `order`th root of a positive whole number, with whole factors out.
fn whole_root(n: i128, order: u32) -> Result<RatFun, StepError> {
    let factors = factorize(n);
    let mut outside = Rational::ONE;
    let mut out = RatFun::constant(Rational::ONE)?;
    let mut seen: Vec<i128> = Vec::new();
    for p in &factors {
        if seen.contains(p) {
            continue;
        }
        seen.push(*p);
        let times = factors.iter().filter(|q| *q == p).count() as u32;
        for _ in 0..times / order {
            outside = outside.times(Rational::from_int(*p)).ok_or(StepError::Overflow)?;
        }
        for _ in 0..times % order {
            out = out.mul(&RatFun::atom(Atom::Root(p.to_string(), order)))?;
        }
    }
    out.mul(&RatFun::constant(outside)?)
}

/// A written power as whole powers of unknowns: `x^(3/2)` is the square
/// root of `x` cubed, and `e^(x+y)` is `e^x` times `e^y`.
fn power_rat(base: &Ast, exponent: &Ast) -> Result<RatFun, StepError> {
    if let Some(q) = const_rational(exponent) {
        let n = i32::try_from(q.numer()).map_err(|_| StepError::Overflow)?;
        if n.unsigned_abs() > 16 || q.denom() > 16 {
            return Err(StepError::UnsupportedImplicit);
        }
        if q.denom() == 1 {
            return to_rat(base)?.pow(n);
        }
        let order = u32::try_from(q.denom()).map_err(|_| StepError::Overflow)?;
        let under = settle_ratfun(&to_rat(base)?)?;
        let under = tidy(&under).unwrap_or(under);
        if under.num.is_zero() {
            return if n > 0 { Ok(RatFun::zero()) } else { Err(StepError::UnsupportedImplicit) };
        }
        // A positive number in front comes out of the root.
        let front = under.num.terms.values().next().copied().unwrap_or(Rational::ONE);
        let front = if front.numer() < 0 { front.negated().ok_or(StepError::Overflow)? } else { front };
        let rest = under.div(&RatFun::constant(front)?)?;
        let rest = tidy(&rest).unwrap_or(rest);
        let mut root = whole_root(front.numer(), order)?.div(&whole_root(front.denom(), order)?)?;
        match ratfun_const_rational(&rest) {
            Some(c) if c == Rational::ONE => {}
            // An even root of a negative number is no number.
            Some(_) => return Err(StepError::UnsupportedImplicit),
            None => root = root.mul(&RatFun::atom(Atom::Root(render_ratfun(&rest), order)))?,
        }
        return root.pow(n);
    }
    let whole = || -> Result<RatFun, StepError> {
        Ok(RatFun::atom(Atom::Pow(format!("({})^({})", canonical_text(base)?, canonical_text(exponent)?))))
    };
    let power = settle_ratfun(&to_rat(exponent)?)?;
    let power = tidy(&power).unwrap_or(power);
    let Some(den) = ratfun_const_rational(&ratfun_from_poly(&power.den)) else {
        return whole();
    };
    let mut out = RatFun::constant(Rational::ONE)?;
    for (mono, c) in &power.num.terms {
        let c = c.over(den).ok_or(StepError::Overflow)?;
        let n = i32::try_from(c.numer()).map_err(|_| StepError::Overflow)?;
        if n.unsigned_abs() > 16 {
            return whole();
        }
        let log = match (base, mono.iter().next()) {
            (Ast::Eu, Some((Atom::Ln(key), 1))) if mono.len() == 1 => Some(key),
            _ => None,
        };
        let factor = if let Some(key) = log {
            // `e^(ln x)` is `x`.
            power_rat(&parse_ast(key)?, &Ast::Num(Rational::new(1, c.denom()).ok_or(StepError::Overflow)?))?
        } else if mono.is_empty() {
            let part = Ast::Num(Rational::new(1, c.denom()).ok_or(StepError::Overflow)?);
            power_rat(base, &part)?
        } else {
            let mut unit = Poly::zero();
            unit.add_term(mono.clone(), Rational::new(1, c.denom()).ok_or(StepError::Overflow)?)?;
            RatFun::atom(Atom::Pow(format!("({})^({})", canonical_text(base)?, render_poly(&unit))))
        };
        out = out.mul(&factor.pow(n)?)?;
    }
    Ok(out)
}

/// Folds the powers of roots and sines that have another name: `√x²` is
/// `x` and `sin²` is `1 - cos²`, until none is left.
fn settle(poly: &Poly) -> Result<RatFun, StepError> {
    let mut out = ratfun_from_poly(poly);
    for _ in 0..6 {
        let folds = |m: &Mono| m.iter().any(|(a, e)| matches!(a, Atom::Sin(_)) && *e > 1 || matches!(a, Atom::Root(_, q) if e >= q));
        if !out.num.terms.keys().any(folds) {
            return Ok(out);
        }
        let mut next = RatFun::zero();
        for (mono, c) in &out.num.terms {
            let mut term = RatFun::constant(*c)?;
            for (atom, e) in mono {
                let (whole, left) = match atom {
                    Atom::Sin(_) => (e / 2, e % 2),
                    Atom::Root(_, q) => (e / q, e % q),
                    _ => (0, *e),
                };
                if whole > 0 {
                    let unit = match atom {
                        Atom::Sin(key) => {
                            let cos = RatFun::atom(Atom::Cos(key.clone()));
                            RatFun::constant(Rational::ONE)?.sub(&cos.mul(&cos)?)?
                        }
                        Atom::Root(key, _) => to_rat(&parse_ast(key)?)?,
                        _ => return Err(StepError::UnsupportedImplicit),
                    };
                    term = term.mul(&unit.pow(whole as i32)?)?;
                }
                if left > 0 {
                    term = term.mul(&RatFun::atom(atom.clone()).pow(left as i32)?)?;
                }
            }
            next = next.add(&term)?;
        }
        out = RatFun { num: next.num, den: out.den.mul(&next.den)? };
    }
    Err(StepError::UnsupportedImplicit)
}

/// The same value with both halves settled.
fn settle_ratfun(v: &RatFun) -> Result<RatFun, StepError> {
    settle(&v.num)?.div(&settle(&v.den)?)
}

/// The exact partial derivative of an atom-free expression in one letter.
fn partial_rat(ast: &Ast, var: char) -> Result<RatFun, StepError> {
    match ast {
        Ast::Num(_) | Ast::Pi | Ast::Eu => RatFun::constant(Rational::ZERO),
        Ast::Var(v) => RatFun::constant(if *v == var {
            Rational::ONE
        } else {
            Rational::ZERO
        }),
        Ast::Deriv { .. } | Ast::Prime { .. } | Ast::Diff { .. } => {
            Err(StepError::UnsupportedImplicit)
        }
        Ast::Neg(a) => partial_rat(a, var)?.neg(),
        Ast::Add(a, b) => Ok(partial_rat(a, var)?.add(&partial_rat(b, var)?)?),
        Ast::Sub(a, b) => Ok(partial_rat(a, var)?.sub(&partial_rat(b, var)?)?),
        Ast::Mul(a, b) => {
            let pa = partial_rat(a, var)?;
            let pb = partial_rat(b, var)?;
            Ok(pa.mul(&to_rat(b)?)?.add(&pb.mul(&to_rat(a)?)?)?)
        }
        Ast::Div(a, b) => {
            let pa = partial_rat(a, var)?;
            let pb = partial_rat(b, var)?;
            let rb = to_rat(b)?;
            let num = pa.mul(&rb)?.sub(&pb.mul(&to_rat(a)?)?)?;
            Ok(num.div(&rb.pow(2)?)?)
        }
        Ast::Pow(u, n) => {
            if *n == 0 {
                return RatFun::constant(Rational::ZERO);
            }
            let f = RatFun::constant(Rational::from_int(i128::from(*n)))?;
            Ok(f.mul(&to_rat(u)?.pow(*n - 1)?)?.mul(&partial_rat(u, var)?)?)
        }
        Ast::Ln(u) => Ok(partial_rat(u, var)?.div(&to_rat(u)?)?),
        Ast::Sin(u) => partial_rat(u, var)?.mul(&to_rat(&Ast::Cos(u.clone()))?),
        Ast::Cos(u) => partial_rat(u, var)?.neg()?.mul(&to_rat(&Ast::Sin(u.clone()))?),
        Ast::Exp(u, w) => {
            let whole = to_rat(ast)?;
            // A constant power needs no logarithm of what is under it.
            if let Some(n) = const_rational(w) {
                let rate = partial_rat(u, var)?.div(&to_rat(u)?)?;
                return whole.mul(&RatFun::constant(n)?.mul(&rate)?);
            }
            let term = partial_rat(w, var)?
                .mul(&expand_ln(u)?)?
                .add(&to_rat(w)?.mul(&partial_rat(u, var)?.div(&to_rat(u)?)?)?)?;
            Ok(whole.mul(&term)?)
        }
    }
}

/// One derivative or differential unknown in a linear form.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum AtomId {
    Deriv { dep: char, ind: char },
    Diff { var: char },
}

/// `const + Σ coeff·atom`, exact over the coefficient ring.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Linear {
    constant: RatFun,
    terms: BTreeMap<AtomId, RatFun>,
}

impl Linear {
    fn zero() -> Self {
        Linear {
            constant: RatFun::zero(),
            terms: BTreeMap::new(),
        }
    }

    fn is_zero_formal(&self) -> bool {
        self.constant.is_zero() && self.terms.values().all(RatFun::is_zero)
    }

    fn add(&self, o: &Self) -> Result<Self, StepError> {
        let mut out = Linear {
            constant: self.constant.add(&o.constant)?,
            terms: self.terms.clone(),
        };
        for (k, v) in &o.terms {
            let e = out.terms.entry(*k).or_insert_with(RatFun::zero);
            *e = e.add(v)?;
        }
        Ok(out)
    }

    fn neg(&self) -> Result<Self, StepError> {
        let mut terms = BTreeMap::new();
        for (k, v) in &self.terms {
            terms.insert(*k, v.neg()?);
        }
        Ok(Linear {
            constant: self.constant.neg()?,
            terms,
        })
    }

    fn sub(&self, o: &Self) -> Result<Self, StepError> {
        self.add(&o.neg()?)
    }

    fn scale(&self, by: &RatFun) -> Result<Self, StepError> {
        let mut terms = BTreeMap::new();
        for (k, v) in &self.terms {
            terms.insert(*k, v.mul(by)?);
        }
        Ok(Linear {
            constant: self.constant.mul(by)?,
            terms,
        })
    }

    fn components(&self, ids: &[AtomId]) -> Vec<RatFun> {
        let mut out = vec![self.constant.clone()];
        for id in ids {
            out.push(self.terms.get(id).cloned().unwrap_or_else(RatFun::zero));
        }
        out
    }
}

fn ast_to_linear(ast: &Ast) -> Result<Linear, StepError> {
    if !ast_contains_atom(ast) {
        return Ok(Linear {
            constant: to_rat(ast)?,
            terms: BTreeMap::new(),
        });
    }
    match ast {
        Ast::Deriv { dep, ind } => {
            let mut terms = BTreeMap::new();
            terms.insert(
                AtomId::Deriv {
                    dep: *dep,
                    ind: *ind,
                },
                RatFun::constant(Rational::ONE)?,
            );
            Ok(Linear {
                constant: RatFun::zero(),
                terms,
            })
        }
        Ast::Diff { var } => {
            let mut terms = BTreeMap::new();
            terms.insert(
                AtomId::Diff { var: *var },
                RatFun::constant(Rational::ONE)?,
            );
            Ok(Linear {
                constant: RatFun::zero(),
                terms,
            })
        }
        Ast::Prime { .. } => Err(StepError::UnsupportedImplicit),
        Ast::Neg(a) => ast_to_linear(a)?.neg(),
        Ast::Add(a, b) => Ok(ast_to_linear(a)?.add(&ast_to_linear(b)?)?),
        Ast::Sub(a, b) => Ok(ast_to_linear(a)?.sub(&ast_to_linear(b)?)?),
        Ast::Mul(a, b) => {
            let la = ast_to_linear(a)?;
            let lb = ast_to_linear(b)?;
            if la.terms.values().all(RatFun::is_zero) {
                return lb.scale(&la.constant);
            }
            if lb.terms.values().all(RatFun::is_zero) {
                return la.scale(&lb.constant);
            }
            Err(StepError::UnsupportedImplicit)
        }
        Ast::Div(a, b) => {
            let la = ast_to_linear(a)?;
            let lb = ast_to_linear(b)?;
            if !lb.terms.values().all(RatFun::is_zero) {
                return Err(StepError::UnsupportedImplicit);
            }
            Ok(la.scale(&RatFun::constant(Rational::ONE)?.div(&lb.constant)?)?)
        }
        Ast::Pow(u, 1) => ast_to_linear(u),
        Ast::Pow(_, 0) => Ok(Linear {
            constant: RatFun::constant(Rational::ONE)?,
            terms: BTreeMap::new(),
        }),
        _ => Err(StepError::UnsupportedImplicit),
    }
}

/// The relation `lhs = rhs` as `F = lhs - rhs`, with its letters in order
/// of first appearance and an elimination letter for reduction modulo `F`.
#[derive(Clone, Debug)]
struct Relation {
    lhs: Ast,
    rhs: Ast,
    f_ast: Ast,
    vars: Vec<char>,
    f_num: Poly,
    elim: Option<char>,
}

/// Whether dividing by the polynomial in this letter keeps to its curve.
/// What the coefficients share is lost: in `x`, `x y^2 - 4x` keeps the line
/// `x = 0` and loses `y = 2` and `y = -2`, and everything divides there. A
/// letter they share (`y x - y^3`) is only an axis, and in any letter but
/// the one the rates are taken in only upright lines are lost.
fn keeps_curve(num: &Poly, letter: char) -> bool {
    if !matches!(letter, 'x' | 't') {
        return true;
    }
    let parts: Vec<Poly> = split_poly_elim(num, &Atom::Var(letter))
        .into_values()
        .filter(|part| !part.terms.is_empty())
        .map(|part| without_shared_letters(&part))
        .collect();
    parts.iter().any(|part| part.terms.len() == 1)
        || parts.iter().enumerate().any(|(i, a)| parts[i + 1..].iter().any(|b| never_both_zero(a, b)))
}

/// Whether the axis and upright lines are all there is: `4y = -2x y` is `y = 0`
/// or `x = -2`. Nobody means either as the curve, and a line that holds on
/// one of them says nothing about the working.
fn only_lines(num: &Poly) -> bool {
    let rest = without_shared_letters(num);
    ['x', 't'].iter().any(|&letter| names_other_letter(num, letter) && !names_other_letter(&rest, letter))
}

/// Whether a letter other than this one stands in the polynomial, alone or
/// inside a sine, root or power.
fn names_other_letter(poly: &Poly, letter: char) -> bool {
    let other = |text: &str| {
        text.split(|c: char| !c.is_alphabetic()).any(|word| word.len() == 1 && word != "e" && !word.starts_with(letter))
    };
    poly.terms.keys().flat_map(|mono| mono.keys()).any(|atom| match atom {
        Atom::Var(c) => *c != letter,
        Atom::Pi | Atom::Eu => false,
        Atom::Ln(text) | Atom::Pow(text) | Atom::Root(text, _) | Atom::Sin(text) | Atom::Cos(text) => other(text),
    })
}

/// A polynomial divided by the letters every one of its terms has.
fn without_shared_letters(poly: &Poly) -> Poly {
    let mut shared = poly.terms.keys().next().cloned().unwrap_or_default();
    shared.retain(|atom, by| {
        *by = poly.terms.keys().map(|mono| mono.get(atom).copied().unwrap_or(0)).min().unwrap_or(0);
        *by > 0
    });
    let terms = poly.terms.iter().map(|(mono, coeff)| {
        let mut mono = mono.clone();
        for (atom, by) in &shared {
            if let Some(power) = mono.get_mut(atom) {
                *power -= by;
            }
        }
        mono.retain(|_, power| *power > 0);
        (mono, *coeff)
    });
    Poly { terms: terms.collect() }
}

/// The elimination letter: smallest positive degree in the polynomial,
/// ties to the last letter written. None where only lines are left.
fn choose_elim(vars: &[char], num: &Poly) -> Option<char> {
    if only_lines(num) {
        return None;
    }
    let mut best: Option<(u32, char)> = None;
    for v in vars {
        let deg = num.degree_in(&Atom::Var(*v));
        if deg == 0 || !keeps_curve(num, *v) {
            continue;
        }
        match best {
            None => best = Some((deg, *v)),
            Some((bd, _)) if deg <= bd => best = Some((deg, *v)),
            Some(_) => {}
        }
    }
    best.map(|(_, c)| c)
}

fn relation_from_sides(lhs: Ast, rhs: Ast) -> Option<Relation> {
    if ast_contains_atom(&lhs) || ast_contains_atom(&rhs) {
        return None;
    }
    let mut vars = Vec::new();
    collect_vars(&lhs, &mut vars);
    collect_vars(&rhs, &mut vars);
    if vars.is_empty() {
        return None;
    }
    let f_ast = Ast::Sub(Box::new(lhs.clone()), Box::new(rhs.clone()));
    let f = settle_ratfun(&to_rat(&f_ast).ok()?).ok()?;
    // Eliminate in the letter of smallest positive degree (ties: the last
    // letter written), so `y` is eliminated for a circle and the dependent
    // letter of `V = (4/3) pi r^3` (degree one in `V`) there.
    let elim_char = choose_elim(&vars, &f.num);
    Some(Relation {
        lhs,
        rhs,
        f_ast,
        vars,
        f_num: f.num,
        elim: elim_char,
    })
}

fn parse_relation(text: &str) -> Option<Relation> {
    if speaks_of_events(text) {
        return None;
    }
    let (lhs_t, rhs_t) = split_exact_equality(text)?;
    let lhs = parse_ast(lhs_t).ok()?;
    let rhs = parse_ast(rhs_t).ok()?;
    relation_from_sides(lhs, rhs)
}

/// A relation written under a `d/dx` operator on both sides,
/// `d/dx (x^2 + y^2) = d/dx (25)`: the relation is the inner equality.
/// Used only where this lane judges a box, never for the plain
/// `is_relation` routing, so a lone operator line keeps its owner.
fn parse_relation_op(text: &str) -> Option<Relation> {
    if let Some(rel) = parse_relation(text) {
        return Some(rel);
    }
    let (lhs_t, rhs_t) = split_exact_equality(text)?;
    let (lind, lrest) = strip_operator(lhs_t)?;
    let (rind, rrest) = strip_operator(rhs_t)?;
    if lind != rind {
        return None;
    }
    let lhs = parse_ast(&lrest).ok()?;
    let rhs = parse_ast(&rrest).ok()?;
    relation_from_sides(lhs, rhs)
}

/// Total derivative of `F` in the independent letter: a linear form whose
/// constant term is the `x` (or `t`) part and whose atoms are the rates.
fn total_derivative(f_ast: &Ast, vars: &[char], ind: char) -> Result<Linear, StepError> {
    let mut out = Linear::zero();
    for v in vars {
        let p = partial_rat(f_ast, *v)?;
        if *v == ind {
            out.constant = out.constant.add(&p)?;
        } else {
            let e = out
                .terms
                .entry(AtomId::Deriv { dep: *v, ind })
                .or_insert_with(RatFun::zero);
            *e = e.add(&p)?;
        }
    }
    Ok(out)
}

/// The differential form `Σ F_v dv`.
fn differential_form(f_ast: &Ast, vars: &[char]) -> Result<Linear, StepError> {
    let mut out = Linear::zero();
    for v in vars {
        let p = partial_rat(f_ast, *v)?;
        let e = out
            .terms
            .entry(AtomId::Diff { var: *v })
            .or_insert_with(RatFun::zero);
        *e = e.add(&p)?;
    }
    Ok(out)
}

fn split_poly_elim(poly: &Poly, elim: &Atom) -> BTreeMap<u32, Poly> {
    let mut out: BTreeMap<u32, Poly> = BTreeMap::new();
    for (mono, coeff) in &poly.terms {
        let exp = mono.get(elim).copied().unwrap_or(0);
        let mut rest = mono.clone();
        rest.remove(elim);
        let entry = out.entry(exp).or_default();
        let _ = entry.add_term(rest, *coeff);
    }
    out
}

fn ratfun_from_poly(poly: &Poly) -> RatFun {
    RatFun {
        num: poly.clone(),
        den: Poly::constant(Rational::ONE),
    }
}

/// Reduction of a polynomial modulo the relation's numerator, by division
/// in the elimination letter over rational functions in the rest.
fn reduce_poly_mod(poly: &Poly, rel: &Relation) -> Result<RatFun, StepError> {
    // Folding roots can bring back the letter being eliminated and the
    // other way round, so each is done until neither changes anything.
    let mut value = settle(poly)?;
    for _ in 0..4 {
        let reduced = divide_by_relation(&value.num, rel)?;
        let next = settle(&reduced.num)?;
        let done = next.num == reduced.num || next.num.is_zero();
        value = RatFun { num: next.num, den: value.den.mul(&reduced.den)?.mul(&next.den)? };
        if done {
            return Ok(value);
        }
    }
    Err(StepError::UnsupportedImplicit)
}

/// One division by the relation's numerator in the elimination letter.
fn divide_by_relation(poly: &Poly, rel: &Relation) -> Result<RatFun, StepError> {
    let Some(elim_char) = rel.elim else {
        return Ok(ratfun_from_poly(poly));
    };
    let elim = Atom::Var(elim_char);
    let f_deg = rel.f_num.degree_in(&elim);
    if f_deg == 0 {
        return Ok(ratfun_from_poly(poly));
    }
    let f_parts = split_poly_elim(&rel.f_num, &elim);
    let lead = ratfun_from_poly(
        f_parts
            .get(&f_deg)
            .ok_or(StepError::UnsupportedImplicit)?,
    );
    if lead.is_zero() {
        return Err(StepError::UnsupportedImplicit);
    }
    let mut rem: BTreeMap<u32, RatFun> = split_poly_elim(poly, &elim)
        .into_iter()
        .map(|(e, c)| (e, ratfun_from_poly(&c)))
        .collect();
    let elim_f = RatFun::atom(elim);
    for _ in 0..MAX_REDUCE_STEPS {
        let top = rem
            .iter()
            .rev()
            .find(|(e, c)| **e >= f_deg && !c.is_zero())
            .map(|(e, _)| *e);
        let Some(top) = top else { break };
        let coeff = rem.get(&top).cloned().unwrap_or_else(RatFun::zero);
        let factor = coeff.div(&lead)?;
        let shift = top - f_deg;
        for (fexp, fcoeff) in &f_parts {
            let at = fexp + shift;
            // Coefficients only: the elimination power is the map key.
            let sub = factor.mul(&ratfun_from_poly(fcoeff))?;
            let cur = rem.get(&at).cloned().unwrap_or_else(RatFun::zero);
            let next = cur.sub(&sub)?;
            if next.is_zero() {
                rem.remove(&at);
            } else {
                rem.insert(at, next);
            }
            if rem.len() > MAX_TERMS + 8 {
                return Err(StepError::UnsupportedImplicit);
            }
        }
    }
    if rem.keys().any(|e| *e >= f_deg && !rem[e].is_zero()) {
        return Err(StepError::UnsupportedImplicit);
    }
    let mut out = RatFun::zero();
    for (exp, coeff) in &rem {
        if coeff.is_zero() {
            continue;
        }
        let power = elim_f.pow(i32::try_from(*exp).map_err(|_| StepError::Overflow)?)?;
        out = out.add(&coeff.mul(&power)?)?;
    }
    Ok(out)
}

/// Reduces a rational function modulo the relation: its numerator is
/// divided by the relation numerator, the denominator unchanged. A zero
/// remainder proves the value is zero wherever the relation and the
/// denominator hold; a nonzero remainder is not by itself a witness.
fn reduce_ratfun_mod(value: &RatFun, rel: &Relation) -> Result<RatFun, StepError> {
    let num = reduce_poly_mod(&value.num, rel)?;
    Ok(RatFun {
        num: num.num,
        den: value.den.clone(),
    })
    // `num.den` is the division's own denominator, folded into `num` by
    // the caller through cross-multiplication below.
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Prop {
    Yes,
    No,
    Grey,
}

fn linear_nonzero_mod(lin: &Linear, ids: &[AtomId], rel: &Relation) -> Option<bool> {
    for coeff in lin.components(ids) {
        match reduce_ratfun_mod(&coeff, rel) {
            Ok(r) => {
                if !r.is_zero() {
                    // The remainder may still carry a denominator from the
                    // division; zero-ness is decided on its numerator.
                    return Some(true);
                }
            }
            Err(_) => {
                // Division by a leading coefficient can put the remainder
                // over a denominator; recheck by numerator alone.
                match reduce_poly_mod(&coeff.num, rel) {
                    Ok(r) if !r.num.is_zero() => return Some(true),
                    Ok(_) => {}
                    Err(_) => return None,
                }
            }
        }
    }
    Some(false)
}

/// Whether two linear forms are nonzero multiples of each other modulo
/// the relation, decided by exact cross-multiplication with reduction.
fn proportional_mod(a: &Linear, b: &Linear, rel: &Relation) -> Prop {
    let mut ids: Vec<AtomId> = a.terms.keys().copied().collect();
    for k in b.terms.keys() {
        if !ids.contains(k) {
            ids.push(*k);
        }
    }
    ids.sort();
    let a_nz = match linear_nonzero_mod(a, &ids, rel) {
        Some(v) => v,
        None => return Prop::Grey,
    };
    let b_nz = match linear_nonzero_mod(b, &ids, rel) {
        Some(v) => v,
        None => return Prop::Grey,
    };
    if !a_nz || !b_nz {
        return if !a_nz && !b_nz { Prop::Yes } else { Prop::No };
    }
    let av = a.components(&ids);
    let bv = b.components(&ids);
    for i in 0..av.len() {
        for j in (i + 1)..av.len() {
            let cross = match av[i].mul(&bv[j]).and_then(|x| x.sub(&av[j].mul(&bv[i])?)) {
                Ok(c) => c,
                Err(_) => return Prop::Grey,
            };
            match reduce_ratfun_mod(&cross, rel) {
                Ok(r) => {
                    if !r.num.is_zero() {
                        return Prop::No;
                    }
                }
                Err(_) => return Prop::Grey,
            }
        }
    }
    Prop::Yes
}

fn render_atom(atom: &Atom) -> String {
    match atom {
        Atom::Var(v) => v.to_string(),
        Atom::Pi => "pi".into(),
        Atom::Eu => "e".into(),
        Atom::Ln(k) => format!("ln({k})"),
        Atom::Pow(k) => k.clone(),
        Atom::Root(k, 2) => format!("sqrt({k})"),
        Atom::Root(k, q) => format!("({k})^(1/{q})"),
        Atom::Sin(k) => format!("sin({k})"),
        Atom::Cos(k) => format!("cos({k})"),
    }
}

fn render_poly(poly: &Poly) -> String {
    if poly.terms.is_empty() {
        return "0".into();
    }
    let mut pieces: Vec<String> = Vec::new();
    let mut first = true;
    for (mono, coeff) in &poly.terms {
        let negative = coeff.numer() < 0;
        let mag = if negative {
            coeff.negated().unwrap_or(*coeff)
        } else {
            *coeff
        };
        let mut factors: Vec<String> = Vec::new();
        if mag != Rational::ONE || mono.is_empty() {
            factors.push(rational_text(mag));
        }
        for (atom, exp) in mono {
            if *exp == 1 {
                factors.push(render_atom(atom));
            } else {
                factors.push(format!("{}^({})", render_atom(atom), exp));
            }
        }
        let term = factors.join(" ");
        if first {
            pieces.push(if negative {
                format!("-{term}")
            } else {
                term
            });
            first = false;
        } else {
            pieces.push(if negative {
                format!(" - {term}")
            } else {
                format!(" + {term}")
            });
        }
    }
    pieces.concat()
}

/// The same value with its shared letters and number cancelled when the
/// bottom is one term, so evidence reads `-3/4` and not `(-6)/(8)`.
fn tidy(v: &RatFun) -> Option<RatFun> {
    let mut terms = v.den.terms.iter();
    let ((bottom, lead), None) = (terms.next()?, terms.next()) else {
        return None;
    };
    let mut shared = bottom.clone();
    for mono in v.num.terms.keys() {
        shared = shared
            .iter()
            .filter_map(|(atom, e)| Some((atom.clone(), (*e).min(*mono.get(atom)?))))
            .filter(|(_, e)| *e > 0)
            .collect();
    }
    let without = |mono: &Mono| -> Mono {
        mono.iter()
            .map(|(atom, e)| (atom.clone(), e - shared.get(atom).copied().unwrap_or(0)))
            .filter(|(_, e)| *e > 0)
            .collect()
    };
    // A whole number in front stays below the line; a fraction moves up.
    let mut num = Poly::zero();
    for (mono, c) in &v.num.terms {
        num.add_term(without(mono), c.over(*lead)?).ok()?;
    }
    let mut den = Poly::zero();
    den.add_term(without(bottom), Rational::ONE).ok()?;
    Some(RatFun { num, den })
}

fn render_ratfun(v: &RatFun) -> String {
    let tidied = tidy(v);
    let v = tidied.as_ref().unwrap_or(v);
    let one = Poly::constant(Rational::ONE);
    if v.den == one {
        render_poly(&v.num)
    } else if v.num.is_zero() {
        "0".into()
    } else {
        // Brackets only where leaving them out would change the meaning.
        let (above, below) = (render_poly(&v.num), render_poly(&v.den));
        let above = if v.num.terms.len() > 1 { format!("({above})") } else { above };
        let single = below.chars().all(char::is_alphanumeric);
        if single { format!("{above}/{below}") } else { format!("{above}/({below})") }
    }
}

fn render_atom_id(id: &AtomId) -> String {
    match id {
        AtomId::Deriv { dep, ind } => format!("d{dep}/d{ind}"),
        AtomId::Diff { var } => format!("d{var}"),
    }
}

fn render_linear(lin: &Linear) -> String {
    let mut pieces: Vec<String> = Vec::new();
    let mut first = true;
    let push = |text: String, negative: bool, pieces: &mut Vec<String>, first: &mut bool| {
        if *first {
            pieces.push(if negative {
                format!("-{text}")
            } else {
                text
            });
            *first = false;
        } else {
            pieces.push(if negative {
                format!(" - {text}")
            } else {
                format!(" + {text}")
            });
        }
    };
    if !lin.constant.is_zero() {
        // Sign is read off the rendered numerator of a constant rational
        // function when it is a plain number; otherwise keep `+`.
        let text = render_ratfun(&lin.constant);
        let neg = text.starts_with('-');
        let text = text.strip_prefix('-').unwrap_or(&text).to_string();
        push(text, neg, &mut pieces, &mut first);
    }
    for (id, coeff) in &lin.terms {
        if coeff.is_zero() {
            continue;
        }
        let text = render_ratfun(coeff);
        let neg = text.starts_with('-');
        let coeff_text = text.strip_prefix('-').unwrap_or(&text).to_string();
        let term = if coeff_text == "1" {
            render_atom_id(id)
        } else {
            format!("{coeff_text} {}", render_atom_id(id))
        };
        push(term, neg, &mut pieces, &mut first);
    }
    if pieces.is_empty() {
        "0".into()
    } else {
        let joined = pieces.concat();
        truncate_evidence(joined)
    }
}

fn truncate_evidence(mut s: String) -> String {
    if s.chars().count() > 800 {
        s = s.chars().take(797).collect();
        s.push_str("...");
    }
    s
}

fn ratfun_const_rational(v: &RatFun) -> Option<Rational> {
    let const_term = |p: &Poly| -> Option<Rational> {
        if p.terms.is_empty() {
            Some(Rational::ZERO)
        } else if p.terms.len() == 1 {
            let (m, c) = p.terms.iter().next()?;
            if m.is_empty() {
                Some(*c)
            } else {
                None
            }
        } else {
            None
        }
    };
    const_term(&v.num)?.over(const_term(&v.den)?)
}

fn subst_ast_rational(ast: &Ast, map: &BTreeMap<char, Rational>) -> Ast {
    match ast {
        Ast::Var(v) => map.get(v).map_or_else(|| ast.clone(), |x| Ast::Num(*x)),
        Ast::Neg(a) => Ast::Neg(Box::new(subst_ast_rational(a, map))),
        Ast::Sin(a) => Ast::Sin(Box::new(subst_ast_rational(a, map))),
        Ast::Cos(a) => Ast::Cos(Box::new(subst_ast_rational(a, map))),
        Ast::Ln(a) => Ast::Ln(Box::new(subst_ast_rational(a, map))),
        Ast::Pow(a, n) => Ast::Pow(Box::new(subst_ast_rational(a, map)), *n),
        Ast::Add(a, b) => Ast::Add(
            Box::new(subst_ast_rational(a, map)),
            Box::new(subst_ast_rational(b, map)),
        ),
        Ast::Sub(a, b) => Ast::Sub(
            Box::new(subst_ast_rational(a, map)),
            Box::new(subst_ast_rational(b, map)),
        ),
        Ast::Mul(a, b) => Ast::Mul(
            Box::new(subst_ast_rational(a, map)),
            Box::new(subst_ast_rational(b, map)),
        ),
        Ast::Div(a, b) => Ast::Div(
            Box::new(subst_ast_rational(a, map)),
            Box::new(subst_ast_rational(b, map)),
        ),
        Ast::Exp(a, b) => Ast::Exp(
            Box::new(subst_ast_rational(a, map)),
            Box::new(subst_ast_rational(b, map)),
        ),
        other => other.clone(),
    }
}

fn subst_poly_ratfun(
    poly: &Poly,
    map: &BTreeMap<char, RatFun>,
) -> Result<RatFun, StepError> {
    let mut out = RatFun::zero();
    for (mono, coeff) in &poly.terms {
        let mut term = RatFun::constant(*coeff)?;
        for (atom, exp) in mono {
            let base = match atom {
                Atom::Var(v) => map
                    .get(v)
                    .cloned()
                    .unwrap_or_else(|| RatFun::atom(Atom::Var(*v))),
                Atom::Pi | Atom::Eu => RatFun::atom(atom.clone()),
                // Put the value inside and work the function out again.
                Atom::Ln(_) | Atom::Pow(_) | Atom::Root(..) | Atom::Sin(_) | Atom::Cos(_) => {
                    let mut written = parse_ast(&render_atom(atom))?;
                    let mut letters = Vec::new();
                    collect_vars(&written, &mut letters);
                    letters.retain(|v| map.contains_key(v));
                    if letters.is_empty() {
                        RatFun::atom(atom.clone())
                    } else {
                        for v in letters {
                            written = subst_ast(&written, v, &parse_ast(&render_ratfun(&map[&v]))?);
                        }
                        to_rat(&written)?
                    }
                }
            };
            term = term.mul(&base.pow(i32::try_from(*exp).map_err(|_| StepError::Overflow)?)?)?;
        }
        out = out.add(&term)?;
    }
    settle(&out.num)?.div(&ratfun_from_poly(&out.den))
}

/// The expression with one letter replaced.
fn subst_ast(ast: &Ast, letter: char, by: &Ast) -> Ast {
    let go = |a: &Ast| Box::new(subst_ast(a, letter, by));
    match ast {
        Ast::Var(v) if *v == letter => by.clone(),
        Ast::Neg(a) => Ast::Neg(go(a)),
        Ast::Ln(a) => Ast::Ln(go(a)),
        Ast::Sin(a) => Ast::Sin(go(a)),
        Ast::Cos(a) => Ast::Cos(go(a)),
        Ast::Pow(a, n) => Ast::Pow(go(a), *n),
        Ast::Add(a, b) => Ast::Add(go(a), go(b)),
        Ast::Sub(a, b) => Ast::Sub(go(a), go(b)),
        Ast::Mul(a, b) => Ast::Mul(go(a), go(b)),
        Ast::Div(a, b) => Ast::Div(go(a), go(b)),
        Ast::Exp(a, b) => Ast::Exp(go(a), go(b)),
        Ast::Var(_) | Ast::Num(_) | Ast::Pi | Ast::Eu | Ast::Deriv { .. } | Ast::Prime { .. } | Ast::Diff { .. } => ast.clone(),
    }
}

fn subst_ratfun(
    value: &RatFun,
    map: &BTreeMap<char, RatFun>,
) -> Result<RatFun, StepError> {
    let num = subst_poly_ratfun(&value.num, map)?;
    let den = subst_poly_ratfun(&value.den, map)?;
    num.div(&den)
}

fn subst_ratfun_rational(
    value: &RatFun,
    map: &BTreeMap<char, Rational>,
) -> Result<RatFun, StepError> {
    let ratfun_map: BTreeMap<char, RatFun> = map
        .iter()
        .map(|(k, v)| {
            (
                *k,
                RatFun::constant(*v).unwrap_or_else(|_| RatFun::zero()),
            )
        })
        .collect();
    subst_ratfun(value, &ratfun_map)
}

fn linear_subst_rational(
    lin: &Linear,
    map: &BTreeMap<char, Rational>,
) -> Result<Linear, StepError> {
    let mut terms = BTreeMap::new();
    for (id, coeff) in &lin.terms {
        terms.insert(*id, subst_ratfun_rational(coeff, map)?);
    }
    Ok(Linear {
        constant: subst_ratfun_rational(&lin.constant, map)?,
        terms,
    })
}

/// Whether an expression is defined at an exact rational point: no zero
/// denominator, no logarithm of a nonpositive rational, and no real power
/// of a negative base to a noninteger exponent.
fn defined_at(ast: &Ast, point: &BTreeMap<char, Rational>) -> bool {
    // Only letter-only subexpressions decide definedness at a letter
    // point; a denominator carrying a derivative atom is not decided by
    // the letters alone and never makes the line undefined here.
    fn check(ast: &Ast) -> bool {
        match ast {
            Ast::Div(a, b) => {
                check(a)
                    && check(b)
                    && (ast_contains_atom(b)
                        || to_rat(b).is_ok_and(|v| !v.is_zero()))
            }
            Ast::Ln(u) => {
                check(u)
                    && (ast_contains_atom(u)
                        || to_rat(u).is_ok_and(|v| {
                            ratfun_const_rational(&v).is_none_or(|c| c.numer() > 0)
                        }))
            }
            Ast::Exp(u, w) => {
                check(u)
                    && check(w)
                    && (ast_contains_atom(u)
                        || ast_contains_atom(w)
                        || match (const_rational(u), const_rational(w)) {
                            (Some(base), Some(exp)) => {
                                !(base.numer() < 0 && exp.denom() != 1)
                                    && !(base.is_zero() && exp.numer() <= 0)
                            }
                            _ => true,
                        })
            }
            Ast::Neg(a) | Ast::Sin(a) | Ast::Cos(a) | Ast::Pow(a, _) => check(a),
            Ast::Add(a, b)
            | Ast::Sub(a, b)
            | Ast::Mul(a, b) => check(a) && check(b),
            Ast::Deriv { .. } | Ast::Prime { .. } | Ast::Diff { .. } => true,
            Ast::Num(_)
            | Ast::Var(_)
            | Ast::Pi
            | Ast::Eu => true,
        }
    }
    let sub = subst_ast_rational(ast, point);
    check(&sub)
}

fn point_on_relation(rel: &Relation, point: &BTreeMap<char, Rational>) -> bool {
    if !rel.vars.iter().all(|v| point.contains_key(v)) {
        return false;
    }
    if !defined_at(&rel.lhs, point) || !defined_at(&rel.rhs, point) {
        return false;
    }
    let diff = match (
        to_rat(&subst_ast_rational(&rel.lhs, point)),
        to_rat(&subst_ast_rational(&rel.rhs, point)),
    ) {
        (Ok(a), Ok(b)) => a.sub(&b),
        _ => return false,
    };
    diff.is_ok_and(|d| d.is_zero())
}

fn candidate_points(
    vars: &[char],
) -> Vec<BTreeMap<char, Rational>> {
    let values: Vec<Rational> = if vars.len() <= 2 {
        (-20..=20)
            .filter_map(|i| Rational::new(i128::from(i), 2))
            .collect()
    } else {
        let mut out: Vec<Rational> = Vec::new();
        for i in [-2i128, -1, 0, 1, 2] {
            for v in [Rational::new(i, 2), Rational::new(i, 1)].into_iter().flatten() {
                if !out.contains(&v) {
                    out.push(v);
                }
            }
        }
        out
    };
    let mut out = Vec::new();
    let mut current: BTreeMap<char, Rational> = BTreeMap::new();
    fn build(
        vars: &[char],
        values: &[Rational],
        at: usize,
        current: &mut BTreeMap<char, Rational>,
        out: &mut Vec<BTreeMap<char, Rational>>,
    ) {
        if out.len() >= MAX_WITNESS_EVALS {
            return;
        }
        if at == vars.len() {
            out.push(current.clone());
            return;
        }
        for v in values {
            current.insert(vars[at], *v);
            build(vars, values, at + 1, current, out);
            if out.len() >= MAX_WITNESS_EVALS {
                break;
            }
        }
        current.remove(&vars[at]);
    }
    build(vars, &values, 0, &mut current, &mut out);
    out
}

fn relation_points(rel: &Relation) -> Vec<BTreeMap<char, Rational>> {
    candidate_points(&rel.vars)
        .into_iter()
        .filter(|p| point_on_relation(rel, p))
        .collect()
}

fn proportional_at_point(a: &Linear, b: &Linear) -> bool {
    let mut ids: Vec<AtomId> = a.terms.keys().copied().collect();
    for k in b.terms.keys() {
        if !ids.contains(k) {
            ids.push(*k);
        }
    }
    ids.sort();
    let av = a.components(&ids);
    let bv = b.components(&ids);
    for i in 0..av.len() {
        for j in (i + 1)..av.len() {
            let cross = av[i].mul(&bv[j]).and_then(|x| x.sub(&av[j].mul(&bv[i])?));
            match cross {
                Ok(c) if c.is_zero() => {}
                _ => return false,
            }
        }
    }
    true
}

fn eval_linear_with_atoms(lin: &Linear, atoms: &BTreeMap<AtomId, RatFun>) -> Result<RatFun, StepError> {
    let mut out = lin.constant.clone();
    for (id, coeff) in &lin.terms {
        if let Some(v) = atoms.get(id) {
            out = out.add(&coeff.mul(v)?)?;
        }
    }
    Ok(out)
}

/// Two lines written so they can be read side by side: each solved for the
/// rate when they hold the same one, else as the equation each stands for.
fn compared(expected: &Linear, claimed: &Linear) -> (String, String) {
    let solved = |line: &Linear| -> Option<(AtomId, String)> {
        let mut rates = line.terms.iter().filter(|(_, c)| !c.is_zero());
        let ((id, c), None) = (rates.next()?, rates.next()) else {
            return None;
        };
        let value = settle_ratfun(&line.constant.neg().ok()?.div(c).ok()?).ok()?;
        Some((*id, format!("{} = {}", render_atom_id(id), render_ratfun(&value))))
    };
    match (solved(expected), solved(claimed)) {
        (Some((a, expected)), Some((b, claimed))) if a == b => (truncate_evidence(expected), truncate_evidence(claimed)),
        _ => (
            truncate_evidence(format!("{} = 0", render_linear(expected))),
            truncate_evidence(format!("{} = 0", render_linear(claimed))),
        ),
    }
}

/// Whether any letter of the relation is left in a line.
fn lettered(line: &Linear) -> bool {
    std::iter::once(&line.constant).chain(line.terms.values()).any(|v| !no_letters(v))
}

/// Whether a line is the expected one with a number in place of one rate:
/// `100 = 4πr² dr/dt` for `dV/dt = 4πr² dr/dt`. The number one is a rate left
/// out altogether.
fn one_rate_given(expected: &Linear, line: &Linear) -> bool {
    let coefficient = |l: &Linear, id: &AtomId| l.terms.get(id).filter(|c| !c.is_zero()).cloned();
    expected.terms.iter().filter(|(id, c)| !c.is_zero() && coefficient(line, id).is_none()).any(|(gone, by)| {
        expected.terms.iter().any(|(id, c)| {
            let number = || {
                let scale = c.div(&coefficient(line, id)?).ok()?;
                let rest = expected.sub(&line.scale(&scale).ok()?).ok()?;
                let alone = rest.terms.iter().all(|(k, v)| k == gone || settle_ratfun(v).is_ok_and(|v| v.is_zero()));
                let number = rest.constant.neg().ok()?.div(by).ok()?;
                let number = tidy(&number).unwrap_or(number);
                (alone && no_letters(&number)).then(|| ratfun_const_rational(&number))
            };
            number().is_some_and(|value| value != Some(Rational::ONE))
        })
    })
}

/// Whether a root, an angle or a written power of a letter is in a line.
fn has_function(line: &Linear) -> bool {
    std::iter::once(&line.constant).chain(line.terms.values()).any(has_function_in)
}

fn has_function_in(v: &RatFun) -> bool {
    v.num.terms.keys().chain(v.den.terms.keys()).any(|m| {
        m.keys().any(|a| matches!(a, Atom::Pow(_) | Atom::Root(..) | Atom::Sin(_) | Atom::Cos(_)))
    })
}

/// At one exact point on the relation, an atom assignment satisfying one
/// line and not the other is a complete witness against the claim.
fn witness_at_point(
    expected: &Linear,
    claimed: &Linear,
    point: &BTreeMap<char, Rational>,
) -> Option<ImplicitEvidence> {
    let ev = linear_subst_rational(expected, point).ok()?;
    let cl = linear_subst_rational(claimed, point).ok()?;
    if proportional_at_point(&ev, &cl) {
        return None;
    }
    let distinguishes = |sat: &Linear, other: &Linear| -> bool {
        if sat.is_zero_formal() {
            if !other.constant.is_zero() {
                return true;
            }
            for (id, coeff) in &other.terms {
                if coeff.is_zero() {
                    continue;
                }
                let mut atoms = BTreeMap::new();
                atoms.insert(*id, RatFun::constant(Rational::ONE).unwrap_or_else(|_| RatFun::zero()));
                if eval_linear_with_atoms(other, &atoms).is_ok_and(|v| !v.is_zero()) {
                    return true;
                }
            }
            return false;
        }
        let mut ids: Vec<AtomId> = sat.terms.keys().copied().collect();
        ids.sort();
        for id in &ids {
            let coeff = sat.terms.get(id).cloned().unwrap_or_else(RatFun::zero);
            if coeff.is_zero() {
                continue;
            }
            let value = match sat.constant.neg().and_then(|n| n.div(&coeff)) {
                Ok(v) => v,
                Err(_) => continue,
            };
            let mut atoms = BTreeMap::new();
            for other_id in &ids {
                atoms.insert(*other_id, RatFun::zero());
            }
            atoms.insert(*id, value);
            // Atoms present only in the other line take the value that
            // satisfies that line at this atom instead.
            let other_eval = eval_linear_with_atoms(other, &atoms);
            let other_ids: Vec<AtomId> = other.terms.keys().copied().collect();
            if other_eval.is_ok_and(|v| !v.is_zero()) {
                return true;
            }
            let _ = other_ids;
        }
        false
    };
    if distinguishes(&ev, &cl) || distinguishes(&cl, &ev) {
        // A line of numbers alone is not about any one point.
        let here = lettered(expected) || lettered(claimed);
        let (expected, claimed) = compared(&ev, &cl);
        let at = point.iter().filter(|_| here).map(|(k, v)| (*k, *v)).collect();
        return Some(ImplicitEvidence { at, expected, claimed });
    }
    None
}

/// A cheap scan for a differentiated shape: a `dX/dY` derivative, a prime,
/// a standalone differential, a `d/dX` operator, or a `ln(` equation. The
/// full parser decides everything else.
pub fn is_differentiated_line(text: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    let at_letter = |i: usize| chars.get(i).is_some_and(|c| c.is_ascii_alphabetic());
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        // `d/dX` operator and `dX/dY` derivative.
        if c == 'd' {
            let mut j = i + 1;
            while chars.get(j).is_some_and(|x| x.is_whitespace()) {
                j += 1;
            }
            if chars.get(j) == Some(&'/') {
                let mut k = j + 1;
                while chars.get(k).is_some_and(|x| x.is_whitespace()) {
                    k += 1;
                }
                if chars.get(k) == Some(&'d') {
                    let mut m = k + 1;
                    while chars.get(m).is_some_and(|x| x.is_whitespace()) {
                        m += 1;
                    }
                    if at_letter(m) {
                        return true;
                    }
                }
            }
            if at_letter(j) && !chars.get(j + 1).is_some_and(|x| x.is_ascii_alphanumeric()) {
                let prev_ok = i == 0
                    || !chars[i - 1].is_ascii_alphabetic();
                if prev_ok {
                    return true;
                }
            }
        }
        // `dX` spaced inside `d/(dX)`: the numerator `d` alone before `/`.
        if (c == '\'' || c == '\u{2032}')
            && i > 0
            && chars[i - 1].is_ascii_alphabetic()
            && !matches!(chars.get(i + 1), Some('\'') | Some('\u{2032}'))
            && (chars.get(i + 1) != Some(&'(') || opens_product(&chars, i + 1))
        {
            return true;
        }
        // Parenthesized fraction derivative `(dX)/(dY)`.
        if c == '(' {
            let mut j = i + 1;
            while chars.get(j).is_some_and(|x| x.is_whitespace()) {
                j += 1;
            }
            if chars.get(j) == Some(&'d') {
                let mut k = j + 1;
                while chars.get(k).is_some_and(|x| x.is_whitespace()) {
                    k += 1;
                }
                if at_letter(k) {
                    let mut m = k + 1;
                    while chars.get(m).is_some_and(|x| x.is_whitespace()) {
                        m += 1;
                    }
                    if chars.get(m) == Some(&')') {
                        return true;
                    }
                }
            }
        }
        i += 1;
    }
    text.contains("ln(") || text.contains('\\')
        && (text.contains("dfrac") || text.contains("\\frac"))
        && text.contains('d')
}

/// Whether a line is a relation this lane can read: an equation in two or
/// more letters, or one carrying `pi`, a logarithm or a written power.
pub fn is_relation_line(text: &str) -> bool {
    let Some(rel) = parse_relation(text) else {
        return false;
    };
    if rel.vars.len() >= 2 {
        return true;
    }
    rel.f_num.terms.keys().any(|m| {
        m.keys()
            .any(|a| matches!(a, Atom::Pi | Atom::Ln(_) | Atom::Pow(_)))
    })
}

/// Whether the line belongs to this lane at all for relationship purposes.
pub fn is_claim_line(text: &str) -> bool {
    is_differentiated_line(text) || is_relation_line(text)
}

/// Whether the line only states numbers (`r = 3`, `dr/dt = 2`, `(3, 4)`):
/// context for a differentiated claim, so typed grouping keeps it inside
/// the run instead of breaking the derivation around it.
pub fn is_assignment_line(text: &str) -> bool {
    parse_assignment_line(text, &['x', 'y', 'r', 't', 'h', 's', 'A', 'V', 'z']).is_some()
}

/// Strips a leading derivative operator `d/dx`, `(d)/(dx)` or
/// `((d)/(dx))` from one side, returning the independent letter and the
/// remaining expression text.
fn strip_operator(side: &str) -> Option<(char, String)> {
    let chars: Vec<char> = side.trim().chars().collect();
    let mut i = 0usize;
    let skip = |chars: &[char], mut at: usize| {
        while chars.get(at).is_some_and(|c| c.is_whitespace()) {
            at += 1;
        }
        at
    };
    i = skip(&chars, i);
    // `((d)/(dx))` and `(d)/(dx)` forms first.
    if chars.get(i) == Some(&'(') {
        let mut j = skip(&chars, i + 1);
        while chars.get(j) == Some(&'(') {
            j = skip(&chars, j + 1);
        }
        let paren_form = (|| {
            if chars.get(j) != Some(&'d') {
                return None;
            }
            j = skip(&chars, j + 1);
            if chars.get(j) != Some(&')') {
                return None;
            }
            j = skip(&chars, j + 1);
            if chars.get(j) != Some(&'/') {
                return None;
            }
            j = skip(&chars, j + 1);
            if chars.get(j) != Some(&'(') {
                return None;
            }
            j = skip(&chars, j + 1);
            if chars.get(j) != Some(&'d') {
                return None;
            }
            j = skip(&chars, j + 1);
            let ind = *chars.get(j)?;
            if !ind.is_ascii_alphabetic() {
                return None;
            }
            j = skip(&chars, j + 1);
            if chars.get(j) != Some(&')') {
                return None;
            }
            Some((ind, j + 1))
        })();
        if let Some((ind, mut next)) = paren_form {
            // Swallow one closing paren of an outer pair when present.
            let after = skip(&chars, next);
            if chars.get(after) == Some(&')') {
                // Only when the outer paren actually wraps the fraction:
                // `(d/dx)` written with the paren form has one extra.
                if chars.get(i + 1) == Some(&'(') {
                    next = after + 1;
                }
            }
            let rest: String = chars[next..].iter().collect();
            return Some((ind, rest.trim().trim_start_matches(')').trim().to_string()));
        }
    }
    // Plain `d/dx`.
    if chars.get(i) == Some(&'d') {
        let mut j = skip(&chars, i + 1);
        if chars.get(j) == Some(&'/') {
            j = skip(&chars, j + 1);
            if chars.get(j) == Some(&'d') {
                j = skip(&chars, j + 1);
                let ind = *chars.get(j)?;
                if ind.is_ascii_alphabetic() {
                    let rest: String = chars[j + 1..].iter().collect();
                    return Some((ind, rest.trim().to_string()));
                }
            }
        }
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum AssignKey {
    Var(char),
    Deriv { dep: char, ind: char },
    Prime { dep: char },
    Diff { var: char },
}

/// Parses a comma-separated list of exact constant expressions.
fn parse_const_list(text: &str) -> Option<Vec<RatFun>> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for c in text.chars() {
        match c {
            '(' | '[' => {
                depth += 1;
                cur.push(c);
            }
            ')' | ']' => {
                depth -= 1;
                if depth < 0 {
                    return None;
                }
                cur.push(c);
            }
            ',' if depth == 0 => {
                parts.push(cur.clone());
                cur.clear();
            }
            _ => cur.push(c),
        }
    }
    if depth != 0 {
        return None;
    }
    parts.push(cur);
    let mut out = Vec::new();
    for part in parts {
        let ast = parse_ast(part.trim()).ok()?;
        if ast_contains_atom(&ast) {
            return None;
        }
        let mut vars = Vec::new();
        collect_vars(&ast, &mut vars);
        if !vars.is_empty() {
            return None;
        }
        out.push(to_rat(&ast).ok()?);
    }
    Some(out)
}

/// A point written `(a, b)`, or `(x, y) = (a, b)`; returns the letters (the
/// relation's order when none are written) with exact values.
fn parse_point_line(
    text: &str,
    relation_vars: &[char],
) -> Option<Vec<(AssignKey, RatFun)>> {
    let t = text.trim();
    let (letters_t, values_t) = match split_exact_equality(t) {
        Some((a, b)) => (Some(a.trim()), b.trim()),
        None => (None, t),
    };
    let values_t = values_t
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))?;
    let values = parse_const_list(values_t)?;
    let letters: Vec<char> = match letters_t {
        Some(lt) => {
            let lt = lt.strip_prefix('(')?.strip_suffix(')')?;
            lt.split(',')
                .map(|p| {
                    let p = p.trim();
                    let mut it = p.chars();
                    let c = it.next()?;
                    if it.next().is_some() || !is_letter(c) {
                        None
                    } else {
                        Some(c)
                    }
                })
                .collect::<Option<Vec<_>>>()?
        }
        None => {
            if relation_vars.len() != values.len() {
                return None;
            }
            relation_vars.to_vec()
        }
    };
    if letters.len() != values.len() {
        return None;
    }
    Some(
        letters
            .into_iter()
            .zip(values)
            .map(|(v, x)| (AssignKey::Var(v), x))
            .collect(),
    )
}

/// One assignment `v = const`, `dX/dY = const` or `X' = const`.
fn parse_single_assignment(part: &str) -> Option<(AssignKey, RatFun)> {
    let (lhs, rhs) = split_exact_equality(part.trim())?;
    let rhs_ast = parse_ast(rhs.trim()).ok()?;
    if ast_contains_atom(&rhs_ast) {
        return None;
    }
    let mut vars = Vec::new();
    collect_vars(&rhs_ast, &mut vars);
    if !vars.is_empty() {
        return None;
    }
    let value = to_rat(&rhs_ast).ok()?;
    let lhs_t = lhs.trim();
    let (clean, specs) = preprocess(lhs_t);
    if specs.len() == 1 {
        let rest: String = clean.chars().filter(|c| !c.is_whitespace()).collect();
        if rest == format!("{}{}{}", SPEC_START, 0, SPEC_END) {
            return Some((
                match specs[0] {
                    Spec::Deriv { dep, ind } => AssignKey::Deriv { dep, ind },
                    Spec::Prime { dep } => AssignKey::Prime { dep },
                    Spec::Diff { var } => AssignKey::Diff { var },
                },
                value,
            ));
        }
    }
    let mut it = lhs_t.chars().filter(|c| !c.is_whitespace());
    let c = it.next()?;
    if it.next().is_some() || !is_letter(c) {
        return None;
    }
    Some((AssignKey::Var(c), value))
}

/// All stated-number assignments on one line: a point, `x = a, y = b`,
/// `x = a and y = b`, or one assignment.
fn parse_assignment_line(
    text: &str,
    relation_vars: &[char],
) -> Option<Vec<(AssignKey, RatFun)>> {
    if let Some(point) = parse_point_line(text, relation_vars) {
        if !point.is_empty() {
            return Some(point);
        }
    }
    let t = text.trim();
    let mut parts: Vec<String> = Vec::new();
    for chunk in t.split(" and ") {
        let mut depth = 0i32;
        let mut cur = String::new();
        for c in chunk.chars() {
            match c {
                '(' => {
                    depth += 1;
                    cur.push(c);
                }
                ')' => {
                    depth -= 1;
                    cur.push(c);
                }
                ',' if depth == 0 => {
                    parts.push(cur.clone());
                    cur.clear();
                }
                _ => cur.push(c),
            }
        }
        parts.push(cur);
    }
    let mut out = Vec::new();
    for part in &parts {
        out.push(parse_single_assignment(part)?);
    }
    if out.is_empty() {
        None
    } else {
        Some(out)
    }
}

/// The independent letter when a line names none: `x` when the relation
/// has one, `t` for the usual related-rates letters, else the first.
fn default_ind(vars: &[char]) -> char {
    if vars.contains(&'x') {
        'x'
    } else if vars.iter().all(|v| ['r', 'h', 's', 'A', 'V'].contains(v)) {
        't'
    } else {
        vars.first().copied().unwrap_or('x')
    }
}

/// A line with every derivative factor dropped but the terms kept, as in
/// `2x + 2y = 0` after the circle: exactly the differentiated relation
/// with each derivative read as `1`. Such a line starts this lane too,
/// so it can be judged wrong with the differing term as witness.
fn is_missing_factor_line(rel: &Relation, text: &str) -> bool {
    let Some((lhs_t, rhs_t)) = split_exact_equality(text) else {
        return false;
    };
    let (Ok(lhs), Ok(rhs)) = (parse_ast(lhs_t), parse_ast(rhs_t)) else {
        return false;
    };
    if ast_contains_atom(&lhs)
        || ast_contains_atom(&rhs)
        || ast_contains_ln(&lhs)
        || ast_contains_ln(&rhs)
    {
        return false;
    }
    let f_curr = Ast::Sub(Box::new(lhs), Box::new(rhs));
    let Ok(cr) = to_rat(&f_curr) else {
        return false;
    };
    let ind = default_ind(&rel.vars);
    let Ok(d) = total_derivative(&rel.f_ast, &rel.vars, ind) else {
        return false;
    };
    if !d.terms.values().any(|c| !c.is_zero()) {
        return false;
    }
    let mut at_one = d.constant.clone();
    for coeff in d.terms.values() {
        match at_one.add(coeff) {
            Ok(v) => at_one = v,
            Err(_) => return false,
        }
    }
    cr.equal(&at_one).unwrap_or(false)
}

/// One exercise on the page: a relation, the working that led to it, and
/// everything written under it until the next one.
struct Exercise {
    start: usize,
    end: usize,
    relation: usize,
    rel: Relation,
    /// Numbers stated in this exercise, and the ones stated twice with
    /// different values, which decide nothing.
    assigns: BTreeMap<AssignKey, (RatFun, usize)>,
    conflicts: BTreeSet<AssignKey>,
    assignment_lines: BTreeSet<usize>,
    /// The rates are the one-variable lanes' own, and only the working that
    /// led to the relation is read here.
    plain: bool,
}

/// The implicit derivations of a page: which lines belong to one, and the
/// numbers stated beside it.
pub struct ImplicitScope {
    exercises: Vec<Exercise>,
    /// What each line claims, one equality at a time.
    claims: Vec<Vec<String>>,
    /// The relation each differentiated line speaks of.
    speaks: BTreeMap<usize, usize>,
    relations: BTreeMap<usize, Relation>,
}

/// One line as separate equalities: `dy/dx = -x/y = -3/4` claims both
/// values of `dy/dx`, and a line starting with `=` continues the left side
/// of the equation above it. A list of equations is left as written.
fn split_claims(line: &str, held: &mut Option<String>) -> Vec<String> {
    let text = line.trim();
    let mut depth = 0i32;
    let mut parts = vec![String::new()];
    for c in text.chars() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' | ';' | '<' | '>' | '≤' | '≥' | '≠' if depth == 0 => {
                *held = None;
                return vec![text.to_string()];
            }
            _ => {}
        }
        if c == '=' && depth == 0 {
            parts.push(String::new());
        } else if let Some(part) = parts.last_mut() {
            part.push(c);
        }
    }
    if parts.len() < 2 || text.contains(" and ") || text.contains(" or ") {
        *held = None;
        return vec![text.to_string()];
    }
    let first = parts.remove(0).trim().to_string();
    let left = if first.is_empty() {
        match held {
            Some(left) => left.clone(),
            None => return vec![text.to_string()],
        }
    } else {
        first
    };
    *held = Some(left.clone());
    parts.iter().map(|part| format!("{left} = {}", part.trim())).collect()
}

fn has_integral(text: &str) -> bool {
    text.contains('∫') || text.split(|c: char| !c.is_ascii_alphabetic()).any(|word| word == "int")
}

/// A named function being defined, `f(x) = …`: the function lane's own.
fn defines_function(text: &str) -> bool {
    let t: Vec<char> = text.chars().filter(|c| !c.is_whitespace()).collect();
    matches!(t.as_slice(), [f, '(', v, ')', '=', ..] if f.is_ascii_alphabetic() && v.is_ascii_alphabetic())
}

/// A probability: `P(A and B) = 0.15`, `P(A') = 0.7`. Its prime is the other
/// event and `and` is a word.
fn speaks_of_events(text: &str) -> bool {
    let t: Vec<char> = text.chars().filter(|c| !c.is_whitespace()).collect();
    let word = text.split(|c: char| !c.is_ascii_alphabetic()).any(|word| matches!(word, "and" | "or" | "not" | "given"));
    t.windows(4).any(|w| matches!(w, ['P', '(', event, next] if event.is_ascii_uppercase() && (word || matches!(next, '\'' | '\u{2032}' | ')' | '|' | '^'))))
}

/// A second derivative, `y''` or `d^2y/dx^2`. This lane reads first
/// rates only.
fn is_second_derivative(text: &str) -> bool {
    let t: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    ["''", "\u{2032}\u{2032}", "\u{2033}", "d^2", "d²", "d^(2)", "d^{2}"].iter().any(|mark| t.contains(mark))
}

/// A logarithm, or a letter raised to a letter. `e^x` and `2^x` have rules
/// of their own in the one-variable lanes.
fn is_log_or_power(atom: &Atom) -> bool {
    match atom {
        Atom::Ln(_) => true,
        Atom::Pow(key) => match parse_ast(key) {
            Ok(Ast::Exp(base, _)) => {
                let mut letters = Vec::new();
                collect_vars(&base, &mut letters);
                !letters.is_empty()
            }
            _ => true,
        },
        _ => false,
    }
}

/// Whether both sides of `y = x^x` are positive wherever the relation has a
/// meaning, so taking logarithms of them loses nothing.
fn always_positive(rel: &Relation) -> bool {
    fn powers(ast: &Ast, bases: &mut BTreeSet<char>) -> bool {
        match ast {
            Ast::Num(v) => v.numer() > 0,
            Ast::Pi | Ast::Eu => true,
            Ast::Exp(base, power) => {
                // A letter under a changing power is positive by itself.
                if let (Ast::Var(v), None) = (base.as_ref(), const_rational(power)) {
                    bases.insert(*v);
                    return true;
                }
                powers(base, bases)
            }
            Ast::Pow(base, _) => powers(base, bases),
            Ast::Mul(a, b) | Ast::Div(a, b) => {
                let first = powers(a, bases);
                powers(b, bases) && first
            }
            Ast::Var(v) => bases.contains(v),
            _ => false,
        }
    }
    let side = |one: &Ast, other: &Ast| matches!(one, Ast::Var(_)) && powers(other, &mut BTreeSet::new());
    side(&rel.lhs, &rel.rhs) || side(&rel.rhs, &rel.lhs)
}

/// `(dependent, independent)` of a relation solved for one letter in terms
/// of one other, as in `y = x^3` or `A = pi r^2`.
fn explicit_letters(rel: &Relation) -> Option<(char, char)> {
    let solved = |one: &Ast, other: &Ast| {
        let Ast::Var(dep) = one else { return None };
        let mut vars = Vec::new();
        collect_vars(other, &mut vars);
        match vars.as_slice() {
            [ind] if ind != dep => Some((*dep, *ind)),
            _ => None,
        }
    };
    solved(&rel.lhs, &rel.rhs).or_else(|| solved(&rel.rhs, &rel.lhs))
}

/// Whether a line needs this lane: it carries a rate, a prime, a
/// differential or a logarithm of the relation that the one-variable
/// derivative and function lanes do not read.
fn needs_lane(rel: &Relation, claim: &str) -> bool {
    if is_second_derivative(claim) {
        return false;
    }
    if is_missing_factor_line(rel, claim) {
        return true;
    }
    let Some((lt, rt)) = split_exact_equality(claim) else {
        return false;
    };
    match (strip_operator(lt), strip_operator(rt)) {
        (Some(_), Some(_)) => return true,
        (None, None) => {}
        _ => return false,
    }
    let (claim, _) = strip_embedded_point(claim, &rel.vars);
    let Some((lt, rt)) = split_exact_equality(&claim) else {
        return false;
    };
    let (Ok(lhs), Ok(rhs)) = (parse_ast(lt), parse_ast(rt)) else {
        return false;
    };
    let Some((dep, ind)) = explicit_letters(rel) else {
        return ast_contains_atom(&lhs) || ast_contains_atom(&rhs);
    };
    // The power rule for `y = x^x` is this lane's, and so is every line
    // under it.
    let written_power = rel
        .f_num
        .terms
        .keys()
        .any(|m| m.keys().any(is_log_or_power) && m.keys().any(|a| matches!(a, Atom::Pow(_))));
    let of_dep = |a: &Ast| matches!(a, Ast::Ln(arg) if matches!(arg.as_ref(), Ast::Var(v) if *v == dep));
    let plain = |one: &Ast, other: &Ast| {
        let answer = match one {
            Ast::Prime { dep: d } => *d == dep,
            Ast::Deriv { dep: d, ind: i } => *d == dep && *i == ind,
            _ => false,
        };
        answer && !ast_contains_atom(other)
    };
    if of_dep(&lhs) || of_dep(&rhs) {
        return true;
    }
    if !ast_contains_atom(&lhs) && !ast_contains_atom(&rhs) {
        return false;
    }
    written_power || !(plain(&lhs, &rhs) || plain(&rhs, &lhs))
}

impl ImplicitScope {
    pub fn new(lines: &[&str]) -> Self {
        let mut held = None;
        let claims: Vec<Vec<String>> = lines
            .iter()
            .map(|line| {
                if line.trim().len() > super::MAX_LINE_BYTES {
                    held = None;
                    return Vec::new();
                }
                split_claims(line, &mut held)
            })
            .collect();
        let (exercises, speaks, relations) = find_exercises(lines, &claims);
        ImplicitScope { exercises, claims, speaks, relations }
    }

    fn exercise(&self, at: usize) -> Option<&Exercise> {
        self.exercises.iter().find(|e| (e.start..e.end).contains(&at))
    }

    /// Whether this line is part of an implicit derivation. Other lanes that
    /// read the same shapes (a named function, a run of equal values) then
    /// leave it to this one.
    pub fn owns(&self, at: usize) -> bool {
        self.exercise(at).is_some_and(|e| {
            // Beside a plain function only the set-up is read here, and the
            // answers for letters the function does not name.
            !e.plain || (e.start < e.relation && (at <= e.relation || self.sets_up(e, at)))
        })
    }

    fn sets_up(&self, e: &Exercise, at: usize) -> bool {
        e.assignment_lines.contains(&at)
            && self.claims[at].iter().filter_map(|claim| parse_assignment_line(claim, &e.rel.vars)).flatten().all(|(key, _)| match key {
                AssignKey::Var(v) => !e.rel.vars.contains(&v),
                _ => false,
            })
    }

    /// Whether a line another lane judged states a number this line may use.
    pub fn may_use(&self, stated: usize, at: usize) -> bool {
        self.exercise(at).is_some_and(|e| (e.relation + 1..at).contains(&stated) && e.assignment_lines.contains(&stated))
    }

    /// The page as the one-variable lanes should read it: the working that
    /// led to a plain function left out, so `A = xy` is not its definition.
    pub fn function_view<'a>(&self, lines: &[&'a str]) -> Vec<&'a str> {
        let set_up = |at: usize| self.exercise(at).is_some_and(|e| e.plain && at < e.relation);
        lines.iter().enumerate().map(|(at, line)| if set_up(at) { "" } else { *line }).collect()
    }

    /// Whether this line opens an exercise.
    pub fn starts(&self, at: usize) -> bool {
        self.exercise(at).is_some_and(|e| e.start == at)
    }

    /// Whether this line is the relation its exercise differentiates.
    pub fn is_relation(&self, at: usize) -> bool {
        self.exercise(at).is_some_and(|e| e.relation == at)
    }

    /// Whether some equality on this line carries a rate, a prime, a
    /// differential or a logarithm.
    pub fn is_differentiated_at(&self, at: usize) -> bool {
        self.claims.get(at).is_some_and(|parts| parts.iter().any(|part| is_differentiated_line(part)))
    }

    pub fn is_assignment_at(&self, at: usize) -> bool {
        self.exercise(at).is_some_and(|e| e.assignment_lines.contains(&at))
    }

    /// Assignments for one claim line: its own embedded point and the
    /// numbers stated above it, each with the line it came from. A later
    /// number is a claim to be judged, never evidence for an earlier one.
    fn assignments_for(
        &self,
        at: usize,
        known: &[usize],
        embedded: &[(AssignKey, RatFun)],
    ) -> Vec<(AssignKey, RatFun, usize)> {
        let mut out: Vec<(AssignKey, RatFun, usize)> = Vec::new();
        if let Some(e) = self.exercise(at) {
            for (key, (value, line)) in &e.assigns {
                if *line < at && known.contains(line) && !e.conflicts.contains(key) {
                    out.push((*key, value.clone(), *line));
                }
            }
        }
        out.extend(embedded.iter().map(|(key, value)| (*key, value.clone(), at)));
        out
    }

    /// The single equality a working line states in letters alone, as
    /// `left - right`.
    fn working(&self, at: usize) -> Option<Relation> {
        let [claim] = self.claims.get(at)?.as_slice() else { return None };
        parse_relation(claim)
    }
}

/// Splits a page into implicit exercises: each differentiated line is tied
/// to the relation above it that it differentiates.
#[allow(clippy::type_complexity)]
fn find_exercises(lines: &[&str], claims: &[Vec<String>]) -> (Vec<Exercise>, BTreeMap<usize, usize>, BTreeMap<usize, Relation>) {
    // A substitution integral (`u = x^2`, `du = 2x dx`) writes the same
    // shapes; a page holding an integral stays with the integral lane.
    if lines.iter().any(|line| has_integral(line)) || !claims.iter().flatten().any(|c| is_differentiated_line(c) || c.contains('=')) {
        return (Vec::new(), BTreeMap::new(), BTreeMap::new());
    }
    let equations: Vec<Option<Relation>> = lines
        .iter()
        .zip(claims)
        .map(|(line, parts)| match parts.as_slice() {
            [claim] if !defines_function(line) && !has_operator_one_side(claim) => parse_relation_op(claim),
            _ => None,
        })
        .collect();
    let stated = |i: usize, vars: &[char]| claims[i].iter().all(|c| parse_assignment_line(c, vars).is_some());
    // The relation each differentiated line speaks of, in page order.
    let mut found: Vec<(usize, bool)> = Vec::new();
    let mut speaks: BTreeMap<usize, usize> = BTreeMap::new();
    let mut budget = 200usize;
    let values = super::givens::unknown_values(lines);
    for (i, parts) in claims.iter().enumerate() {
        let Some(claim) = parts.first() else { continue };
        let floor = lines[..i].iter().rposition(|line| defines_function(line)).map_or(0, |at| at + 1);
        let current = found.last().map(|(at, _)| *at).filter(|at| *at >= floor);
        let above = (floor..i).rev().filter(|at| equations[*at].is_some() && !stated(*at, &[]));
        let candidates: Vec<usize> = current.into_iter().chain(above.filter(|at| Some(*at) != current)).take(8).collect();
        let is_rate = is_differentiated_line(claim) && !has_operator_one_side(claim);
        if !is_rate {
            // Every rate left out starts the lane too, right under its
            // relation, so it can be shown what it lost. A value `y(0) = -3`
            // lost none.
            if values[i] {
                continue;
            }
            if let Some(at) = candidates.iter().copied().find(|at| {
                (*at + 1..i).all(|k| stated(k, &[])) && equations[*at].as_ref().is_some_and(|rel| rel.vars.len() > 1 && is_missing_factor_line(rel, claim))
            }) {
                found.push((at, true));
            }
            continue;
        }
        let mut letters = BTreeSet::new();
        let mut rates = false;
        for side in split_exact_equality(claim).map(|(a, b)| [a, b]).into_iter().flatten() {
            if let Ok(ast) = parse_ast(side) {
                rates |= ast_contains_atom(&ast);
                collect_rate_letters(&ast, &mut letters);
            }
        }
        let holds = |at: usize| equations[at].as_ref().is_some_and(|rel| letters.iter().all(|v| rel.vars.contains(v)));
        let mut proven = None;
        for at in &candidates {
            if budget == 0 || !holds(*at) {
                continue;
            }
            budget -= 1;
            if equations[*at].as_ref().is_some_and(|rel| differentiates(rel, claim)) {
                proven = Some(*at);
                break;
            }
        }
        // A wrong or substituted line stays with the exercise it is under.
        let chosen = proven.or_else(|| candidates.iter().copied().find(|at| holds(*at)));
        let Some(at) = chosen.filter(|_| rates || proven.is_some() || claim.contains("ln(")) else { continue };
        let Some(rel) = &equations[at] else { continue };
        speaks.insert(i, at);
        found.push((at, needs_lane(rel, claim) || !function_lane_reads(lines, at, i)));
    }
    let mut out: Vec<Exercise> = Vec::new();
    for (at, _) in &found {
        let at = *at;
        // Two relations written first and differentiated after share one
        // exercise; each rate knows its own.
        if out.iter().any(|e| e.relation == at) || out.last().is_some_and(|e| at < e.relation) {
            continue;
        }
        let Some(rel) = equations[at].clone() else { continue };
        // Plain `y = x^3`, `dy/dx = 3x^2` belongs to the function lane until
        // a line only this lane reads is worked from it.
        let plain = !found.iter().any(|(other, needed)| *other == at && *needed);
        let floor = out.last().map_or(0, |e| e.relation + 1);
        // Working that led to the relation: `V = pi r^2 h/3`, `r = h/2`.
        let mut letters = rel.vars.clone();
        let mut start = at;
        while start > floor {
            let joins = match &equations[start - 1] {
                Some(before) if before.vars.iter().any(|v| letters.contains(v)) => Some(before.vars.clone()),
                _ if stated(start - 1, &rel.vars) && !claims[start - 1].is_empty() => Some(Vec::new()),
                _ => None,
            };
            let Some(more) = joins else { break };
            letters.extend(more);
            start -= 1;
        }
        // Algebra in one letter above a plain function is its own exercise.
        if plain && !(start..at).any(|i| equations[i].as_ref().is_some_and(|e| e.vars.len() > 1)) {
            start = at;
        }
        if let Some(last) = out.last_mut() {
            last.end = last.end.min(start);
        }
        out.push(Exercise {
            start,
            end: lines.len(),
            relation: at,
            rel,
            assigns: BTreeMap::new(),
            conflicts: BTreeSet::new(),
            assignment_lines: BTreeSet::new(),
            plain,
        });
    }
    for e in &mut out {
        if let Some(next) = (e.relation + 1..e.end).find(|i| defines_function(lines[*i])) {
            e.end = next;
        }
        for (i, parts) in claims.iter().enumerate().take(e.end).skip(e.start) {
            if i == e.relation || parts.is_empty() {
                continue;
            }
            let stated: Vec<_> = parts.iter().map(|part| parse_assignment_line(part, &e.rel.vars)).collect();
            if stated.iter().all(Option::is_some) {
                e.assignment_lines.insert(i);
            }
            for (key, value) in stated.into_iter().flatten().flatten() {
                match e.assigns.get(&key) {
                    None => {
                        e.assigns.insert(key, (value, i));
                    }
                    Some((old, _)) => {
                        if !old.sub(&value).and_then(|d| settle_ratfun(&d)).is_ok_and(|d| d.is_zero()) {
                            e.conflicts.insert(key);
                        }
                    }
                }
            }
        }
    }
    let relations = speaks.values().filter_map(|at| Some((*at, equations[*at].clone()?))).collect();
    (out, speaks, relations)
}

/// Whether the function lane reads a rate of the relation above it.
fn function_lane_reads(lines: &[&str], relation: usize, at: usize) -> bool {
    let part = [lines[relation], lines[at]];
    let scope = super::FunctionScope::new(&part);
    scope.claims_at(1, part[1])
        && scope.definition_error(0).is_none()
        && scope.check_at(1, part[1], None).is_ok()
}

/// `d/dx (x^2) = 2x`: an exercise of its own in the derivative lane.
fn has_operator_one_side(claim: &str) -> bool {
    split_exact_equality(claim).is_some_and(|(l, r)| strip_operator(l).is_some() != strip_operator(r).is_some())
}

/// Letters whose rates or differentials an expression names.
fn collect_rate_letters(ast: &Ast, out: &mut BTreeSet<char>) {
    match ast {
        Ast::Deriv { dep, .. } | Ast::Prime { dep } => {
            out.insert(*dep);
        }
        Ast::Diff { var } => {
            out.insert(*var);
        }
        Ast::Neg(a) | Ast::Ln(a) | Ast::Sin(a) | Ast::Cos(a) | Ast::Pow(a, _) => collect_rate_letters(a, out),
        Ast::Add(a, b) | Ast::Sub(a, b) | Ast::Mul(a, b) | Ast::Div(a, b) | Ast::Exp(a, b) => {
            collect_rate_letters(a, out);
            collect_rate_letters(b, out);
        }
        Ast::Num(_) | Ast::Var(_) | Ast::Pi | Ast::Eu => {}
    }
}

/// Whether a line is this relation differentiated.
fn differentiates(rel: &Relation, claim: &str) -> bool {
    let Some((lt, rt)) = split_exact_equality(claim) else { return false };
    if let (Some((_, l)), Some((_, r))) = (strip_operator(lt), strip_operator(rt)) {
        let same = |text: &str, side: &Ast| {
            parse_ast(text).and_then(|a| to_rat(&a)).is_ok_and(|a| to_rat(side).is_ok_and(|b| a.equal(&b).unwrap_or(false)))
        };
        return same(&l, &rel.lhs) && same(&r, &rel.rhs);
    }
    let (Ok(lhs), Ok(rhs)) = (parse_ast(lt), parse_ast(rt)) else { return false };
    let ind = prime_ind_for(&[&lhs, &rhs], &rel.vars);
    let line = Ast::Sub(Box::new(resolve_primes(&lhs, ind)), Box::new(resolve_primes(&rhs, ind)));
    let Ok(line) = ast_to_linear(&line) else { return false };
    let rates = line.terms.keys().any(|id| matches!(id, AtomId::Deriv { .. }));
    let ind = line.terms.keys().find_map(|id| match id {
        AtomId::Deriv { ind, .. } => Some(*ind),
        AtomId::Diff { .. } => None,
    });
    let expected = if rates {
        total_derivative(&rel.f_ast, &rel.vars, ind.unwrap_or('x'))
    } else {
        differential_form(&rel.f_ast, &rel.vars)
    };
    expected.is_ok_and(|expected| proportional_exact_or_mod(&line, &expected, Some(rel)) == Prop::Yes)
}

/// Removes an embedded `at (a, b)` point from a claim line, returning the
/// remaining text and the point's assignments in the relation's letter
/// order. Handles a trailing, leading or middle `at (...)`.
fn strip_embedded_point(
    text: &str,
    relation_vars: &[char],
) -> (String, Vec<(AssignKey, RatFun)>) {
    let chars: Vec<char> = text.chars().collect();
    let mut found: Vec<(AssignKey, RatFun)> = Vec::new();
    let mut spans: Vec<(usize, usize)> = Vec::new();
    let mut i = 0usize;
    while i + 1 < chars.len() {
        if chars[i] == 'a'
            && chars[i + 1] == 't'
            && (i == 0 || !chars[i - 1].is_ascii_alphabetic())
        {
            let mut j = i + 2;
            while chars.get(j).is_some_and(|c| c.is_whitespace()) {
                j += 1;
            }
            if chars.get(j) == Some(&'(') {
                let mut depth = 0i32;
                let mut k = j;
                let mut closed = None;
                while k < chars.len() {
                    match chars[k] {
                        '(' => depth += 1,
                        ')' => {
                            depth -= 1;
                            if depth == 0 {
                                closed = Some(k);
                                break;
                            }
                        }
                        _ => {}
                    }
                    k += 1;
                }
                if let Some(end) = closed {
                    let inner: String = chars[j + 1..end].iter().collect();
                    if let Some(values) = parse_const_list(&inner) {
                        if values.len() == relation_vars.len() {
                            for (v, x) in relation_vars.iter().zip(values) {
                                found.push((AssignKey::Var(*v), x));
                            }
                            spans.push((i, end + 1));
                        }
                    }
                    i = end + 1;
                    continue;
                }
            }
        }
        // A leading `at (3, 4):` is covered above; a bare leading point
        // before a colon, `(3, 4): dy/dx = ...`, is handled by the caller
        // through the scope's point lines only when on its own line.
        i += 1;
    }
    if spans.is_empty() {
        return (text.to_string(), found);
    }
    let mut out = String::new();
    let mut last = 0usize;
    for (a, b) in &spans {
        out.extend(&chars[last..*a]);
        last = *b;
        // Swallow one separator colon or comma after the point.
        if matches!(chars.get(last), Some(':') | Some(',')) {
            last += 1;
        }
    }
    out.extend(&chars[last..]);
    (out.trim().to_string(), found)
}

/// Which independent letter a prime line differentiates by: an explicit
/// `d/d…` in the line wins, related-rates letters take `t`, else `x`.
fn prime_ind_for(asts: &[&Ast], rel_vars: &[char]) -> char {
    let mut inds = BTreeSet::new();
    for a in asts {
        collect_inds(a, &mut inds);
    }
    if inds.len() == 1 {
        return *inds.iter().next().expect("one");
    }
    let mut deps = BTreeSet::new();
    for a in asts {
        collect_prime_deps(a, &mut deps);
    }
    let related = ['r', 'h', 's', 'A', 'V'];
    if !deps.is_empty()
        && deps.iter().all(|d| related.contains(d))
        && !rel_vars.contains(&'x')
        && !rel_vars.contains(&'y')
    {
        return 't';
    }
    'x'
}

fn ratfun_uses_var(v: &RatFun, var: char) -> bool {
    let atom = Atom::Var(var);
    v.num.terms.keys().chain(v.den.terms.keys()).any(|m| m.contains_key(&atom))
}

fn linear_subst_ratfun(
    lin: &Linear,
    map: &BTreeMap<char, RatFun>,
) -> Result<Linear, StepError> {
    let mut terms = BTreeMap::new();
    for (id, coeff) in &lin.terms {
        terms.insert(*id, subst_ratfun(coeff, map)?);
    }
    Ok(Linear {
        constant: subst_ratfun(&lin.constant, map)?,
        terms,
    })
}

fn apply_atom_assignments(
    lin: &Linear,
    assigns: &BTreeMap<AtomId, RatFun>,
) -> Result<Linear, StepError> {
    let mut out = Linear {
        constant: lin.constant.clone(),
        terms: BTreeMap::new(),
    };
    for (id, coeff) in &lin.terms {
        if let Some(v) = assigns.get(id) {
            out.constant = out.constant.add(&coeff.mul(v)?)?;
        } else {
            out.terms.insert(*id, coeff.clone());
        }
    }
    Ok(out)
}

fn has_big_ln_const(v: &RatFun) -> bool {
    v.num.terms.keys().chain(v.den.terms.keys()).any(|m| {
        m.keys().any(|a| match a {
            Atom::Ln(k) => {
                !k.is_empty()
                    && k.chars().all(|c| c.is_ascii_digit())
                    && k.parse::<i128>().is_ok_and(|n| n > 1000)
            }
            _ => false,
        })
    })
}

/// Whether a value has no letter left in it.
fn no_letters(v: &RatFun) -> bool {
    v.num
        .terms
        .keys()
        .chain(v.den.terms.keys())
        .all(|m| m.keys().all(|a| matches!(a, Atom::Pi | Atom::Eu)) )
}

/// Letters as powers with rational coefficients, or `None` when something
/// else (`pi`, a logarithm, a written power) is in the way.
fn plain_poly(p: &Poly) -> Option<&Poly> {
    p.terms.keys().all(|m| m.keys().all(|a| matches!(a, Atom::Var(_)))).then_some(p)
}

/// Coefficients of a polynomial in one letter at most, lowest first.
fn one_letter(p: &Poly) -> Option<(Option<char>, Vec<Rational>)> {
    let mut letter = None;
    let mut out = vec![Rational::ZERO];
    for (mono, c) in &p.terms {
        let mut power = 0usize;
        for (atom, e) in mono.iter().filter(|(_, e)| **e > 0) {
            let Atom::Var(v) = atom else { return None };
            if letter.is_some_and(|l| l != *v) {
                return None;
            }
            letter = Some(*v);
            power = *e as usize;
        }
        if out.len() <= power {
            out.resize(power + 1, Rational::ZERO);
        }
        out[power] = out[power].plus(*c)?;
    }
    while out.len() > 1 && out.last().is_some_and(|c| c.is_zero()) {
        out.pop();
    }
    Some((letter, out))
}

/// Whether two polynomials are never zero together, when exact arithmetic
/// settles it: one is a nonzero number, or both are in one letter and share
/// no factor.
fn never_both_zero(a: &Poly, b: &Poly) -> bool {
    let (Some((la, mut a)), Some((lb, mut b))) = (one_letter(a), one_letter(b)) else {
        // One may still be a plain nonzero number.
        return [a, b].into_iter().any(|p| one_letter(p).is_some_and(|(_, c)| c.len() == 1 && !c[0].is_zero()));
    };
    let number = |p: &[Rational]| p.len() == 1 && !p[0].is_zero();
    if number(&a) || number(&b) {
        return true;
    }
    if la.is_some() && lb.is_some() && la != lb {
        return false;
    }
    // Euclid's algorithm: the last nonzero remainder is the shared factor.
    loop {
        if b.len() == 1 && b[0].is_zero() {
            return number(&a);
        }
        while a.len() >= b.len() && !(a.len() == 1 && a[0].is_zero()) {
            let Some(q) = b.last().and_then(|lead| a.last()?.over(*lead)) else { return false };
            let shift = a.len() - b.len();
            for (k, c) in b.iter().enumerate() {
                let Some(next) = c.times(q).and_then(|t| a[k + shift].minus(t)) else { return false };
                a[k + shift] = next;
            }
            if a.len() == 1 {
                break;
            }
            a.pop();
            while a.len() > 1 && a.last().is_some_and(|c| c.is_zero()) {
                a.pop();
            }
        }
        std::mem::swap(&mut a, &mut b);
    }
}

/// Whether the rate's coefficient can only be zero on the relation where
/// the differentiated line has no answer at all. Dividing by it then loses
/// nothing: `2x + 2y dy/dx = 0` says `10 = 0` at `(5, 0)`, so `dy/dx = -x/y`
/// is true everywhere the rate exists. A crossing such as the origin of
/// `x^3 + y^3 = 6xy` leaves both sides zero, and stays a domain matter.
fn solving_loses_nothing(rel: &Relation, line: &Linear) -> bool {
    let mut rates = line.terms.iter().filter(|(_, c)| !c.is_zero());
    let (Some((_, b)), None) = (rates.next(), rates.next()) else {
        return false;
    };
    let whole = |v: &RatFun| one_letter(&v.den).is_some_and(|(_, c)| c.len() == 1);
    if !whole(b) || !whole(&line.constant) {
        return false;
    }
    let (Some(a), Some(b), Some(f)) = (plain_poly(&line.constant.num), plain_poly(&b.num), plain_poly(&rel.f_num)) else {
        return false;
    };
    let at = |letter: char, value: &RatFun| {
        let map = BTreeMap::from([(letter, value.clone())]);
        let put = |p: &Poly| subst_poly_ratfun(p, &map).ok().map(|v| v.num);
        matches!((put(a), put(f)), (Some(a), Some(f)) if never_both_zero(&a, &f))
    };
    // A product of letters is zero only where one of them is.
    if b.terms.len() == 1 {
        return b.terms.keys().all(|m| {
            m.keys().all(|atom| matches!(atom, Atom::Var(v) if at(*v, &RatFun::zero())))
        });
    }
    // Otherwise solve it for a letter it holds once, with a plain number in front.
    rel.vars.iter().any(|v| {
        let parts = split_poly_elim(b, &Atom::Var(*v));
        let (Some(lead), 1) = (parts.get(&1), parts.keys().copied().max().unwrap_or(0)) else {
            return false;
        };
        let Some((None, lead)) = one_letter(lead) else { return false };
        let rest = ratfun_from_poly(&parts.get(&0).cloned().unwrap_or_default());
        RatFun::constant(lead[0])
            .and_then(|lead| rest.neg()?.div(&lead))
            .is_ok_and(|value| at(*v, &value))
    })
}

fn domain_witness(
    points: &[BTreeMap<char, Rational>],
    expected_ast: &Ast,
    curr_ast: &Ast,
) -> Option<Box<ImplicitEvidence>> {
    for point in points {
        let e_def = defined_at(expected_ast, point);
        let c_def = defined_at(curr_ast, point);
        if e_def != c_def {
            let side = |ast: &Ast, def: bool| {
                let text: String = render_ast(ast).chars().take(160).collect();
                format!("{text} ({})", if def { "defined" } else { "undefined" })
            };
            return Some(Box::new(ImplicitEvidence {
                at: point.iter().map(|(k, v)| (*k, *v)).collect(),
                expected: side(expected_ast, e_def),
                claimed: side(curr_ast, c_def),
            }));
        }
    }
    None
}

/// The verdict on one differentiated line, with the assignment lines it
/// used (for `with_deps`); the relation and previous lines are the
/// caller's to list.
pub struct ImplicitVerdict {
    pub kind: ImplicitVerdictKind,
    pub used: Vec<usize>,
    /// A wrong value whose right one follows from the numbers already
    /// stated, with nothing left unknown. Any other bare number is data.
    pub determined: bool,
}

pub enum ImplicitVerdictKind {
    Right,
    DomainOnly(Box<ImplicitEvidence>),
    Wrong(Box<ImplicitEvidence>),
    /// Wrong as a step of ordinary algebra beside the derivation.
    Algebra(Box<Counterexample>),
    /// Numbers the page never states are put in: taken as written, and the
    /// lines under it are worked from it.
    Given,
}

fn derivation_step_inner(
    scope: &ImplicitScope,
    rel: Option<Relation>,
    previous: Option<&str>,
    previous_is_relation: bool,
    current: &str,
    current_idx: usize,
    known: &[usize],
) -> Option<Result<ImplicitVerdict, StepError>> {
    // A base-ten logarithm is not read here.
    if current.contains("log") {
        return None;
    }
    let rel_vars: Vec<char> = rel
        .as_ref()
        .map_or_else(Vec::new, |r| r.vars.clone());
    if is_second_derivative(current) {
        return if scope.owns(current_idx) { Some(Err(StepError::UnsupportedImplicit)) } else { None };
    }
    let (mut core, mut embedded) = strip_embedded_point(current, &rel_vars);
    // A leading bare point `(3, 4): …` before the claim.
    {
        let t = core.trim_start().to_string();
        if let Some(rest) = t.strip_prefix('(') {
            if let Some(close) = rest.find("):") {
                let inner = &rest[..close];
                if let Some(values) = parse_const_list(inner) {
                    if values.len() == rel_vars.len() && !rel_vars.is_empty() {
                        for (v, x) in rel_vars.iter().zip(values) {
                            embedded.push((AssignKey::Var(*v), x));
                        }
                        core = rest[close + 2..].trim().to_string();
                    }
                }
            }
        }
    }
    // The operator form `d/dx (lhs) = d/dx (rhs)`.
    if let Some((lt, rt)) = split_exact_equality(&core) {
        let lop = strip_operator(lt);
        let rop = strip_operator(rt);
        if let (Some((lind, lrest)), Some((rind, rrest))) = (lop, rop) {
            if lind == rind {
                let rel = rel.as_ref()?;
                let la = parse_ast(&lrest).ok()?;
                let ra = parse_ast(&rrest).ok()?;
                let same = match (to_rat(&la), to_rat(&ra), to_rat(&rel.lhs), to_rat(&rel.rhs)) {
                    (Ok(a), Ok(b), Ok(x), Ok(y)) => {
                        (a.equal(&x).unwrap_or(false) && b.equal(&y).unwrap_or(false))
                            || (a.equal(&y).unwrap_or(false) && b.equal(&x).unwrap_or(false))
                    }
                    _ => return Some(Err(StepError::UnsupportedImplicit)),
                };
                if same {
                    return Some(Ok(ImplicitVerdict {
                        kind: ImplicitVerdictKind::Right,
                        used: Vec::new(),
                        determined: false,
                    }));
                }
                let points = relation_points(rel);
                let at: Vec<(char, Rational)> = points
                    .first()
                    .map(|p| p.iter().map(|(k, v)| (*k, *v)).collect())
                    .unwrap_or_default();
                return Some(Ok(ImplicitVerdict {
                    kind: ImplicitVerdictKind::Wrong(Box::new(ImplicitEvidence {
                        at,
                        expected: format!(
                            "d/d{lind} ({}) = d/d{lind} ({})",
                            truncate_evidence(render_ast(&rel.lhs)),
                            truncate_evidence(render_ast(&rel.rhs))
                        ),
                        claimed: truncate_evidence(core.clone()),
                    })),
                    used: Vec::new(),
                    determined: false,
                }));
            }
        }
    }
    let (lhs_t, rhs_t) = split_exact_equality(&core)?;
    // A one-sided operator claim (`d/dx (x^2) = 2x`) is the derivative
    // lane's own exercise, transparent between relation and step; the
    // both-sides form was handled above.
    if strip_operator(lhs_t).is_some() || strip_operator(rhs_t).is_some() {
        return None;
    }
    let lhs_raw = parse_ast(lhs_t).ok()?;
    let rhs_raw = parse_ast(rhs_t).ok()?;
    let curr_ind = prime_ind_for(&[&lhs_raw, &rhs_raw], &rel_vars);
    let lhs = resolve_primes(&lhs_raw, curr_ind);
    let rhs = resolve_primes(&rhs_raw, curr_ind);
    let f_curr = Ast::Sub(Box::new(lhs.clone()), Box::new(rhs.clone()));
    // Previous line, resolved in its own independent letter.
    let mut prev_f: Option<Ast> = None;
    let mut prev_is_atomfree = false;
    if let Some(prev_text) = previous {
        if let Some((plt, prt)) = split_exact_equality(prev_text) {
            if let (Ok(pl), Ok(pr)) = (parse_ast(plt), parse_ast(prt)) {
                let pind = prime_ind_for(&[&pl, &pr], &rel_vars);
                let pl = resolve_primes(&pl, pind);
                let pr = resolve_primes(&pr, pind);
                prev_is_atomfree = !ast_contains_atom(&pl) && !ast_contains_atom(&pr);
                prev_f = Some(Ast::Sub(Box::new(pl), Box::new(pr)));
            }
        }
    }
    let mut curr_inds = BTreeSet::new();
    collect_inds(&lhs, &mut curr_inds);
    collect_inds(&rhs, &mut curr_inds);
    let mut curr_has_deriv = false;
    let mut curr_has_diff = false;
    {
        fn scan(ast: &Ast, deriv: &mut bool, diff: &mut bool) {
            match ast {
                Ast::Deriv { .. } => *deriv = true,
                Ast::Diff { .. } => *diff = true,
                Ast::Neg(a) | Ast::Ln(a) | Ast::Sin(a) | Ast::Cos(a) | Ast::Pow(a, _) => scan(a, deriv, diff),
                Ast::Add(a, b)
                | Ast::Sub(a, b)
                | Ast::Mul(a, b)
                | Ast::Div(a, b)
                | Ast::Exp(a, b) => {
                    scan(a, deriv, diff);
                    scan(b, deriv, diff);
                }
                _ => {}
            }
        }
        scan(&lhs, &mut curr_has_deriv, &mut curr_has_diff);
        scan(&rhs, &mut curr_has_deriv, &mut curr_has_diff);
    }
    if curr_has_deriv && curr_inds.len() > 1 {
        return Some(Err(StepError::UnsupportedImplicit));
    }
    let ind: Option<char> = if curr_has_deriv {
        curr_inds.iter().next().copied().or(Some(curr_ind))
    } else {
        None
    };
    // An explicit polynomial `y = f(x)` followed by `dy/dx = …` belongs
    // to the one-variable derivative lane; differentials, related rates
    // (independent letter `t`, not the relation's own letter) and the
    // logarithmic steps stay here.
    if curr_has_deriv && previous_is_relation && !scope.owns(current_idx) {
        if let Some(rel) = &rel {
            let explicit = |dep_side: &Ast, other_side: &Ast| -> bool {
                let Ast::Var(dep) = dep_side else {
                    return false;
                };
                let mut vs = Vec::new();
                collect_vars(other_side, &mut vs);
                vs.len() == 1 && vs[0] != *dep && Some(vs[0]) == ind
            };
            let has_log_or_pow = rel.f_num.terms.keys().any(|m| m.keys().any(is_log_or_power));
            if !has_log_or_pow
                && (explicit(&rel.lhs, &rel.rhs) || explicit(&rel.rhs, &rel.lhs))
            {
                return None;
            }
        }
    }
    // Taking logs of the relation: `ln(y) = x ln(x)` from `y = x^x`.
    if let Some(rel) = &rel {
        if previous_is_relation {
            let ln_side = |a: &Ast| match a {
                Ast::Ln(arg) => Some(arg.as_ref().clone()),
                Ast::Neg(inner) => match inner.as_ref() {
                    Ast::Ln(arg) => Some(arg.as_ref().clone()),
                    _ => None,
                },
                _ => None,
            };
            let pair = match (ln_side(&lhs_raw), ln_side(&rhs_raw)) {
                (Some(arg), None) => Some((arg, rhs_raw.clone())),
                (None, Some(arg)) => Some((arg, lhs_raw.clone())),
                _ => None,
            };
            if let Some((arg, other)) = pair {
                if !ast_contains_atom(&arg) && !ast_contains_atom(&other) {
                    if let (Ok(arg_r), Ok(lhs_r), Ok(rhs_r)) =
                        (to_rat(&arg), to_rat(&rel.lhs), to_rat(&rel.rhs))
                    {
                        let other_rel = if arg_r.equal(&lhs_r).unwrap_or(false) {
                            Some(&rel.rhs)
                        } else if arg_r.equal(&rhs_r).unwrap_or(false) {
                            Some(&rel.lhs)
                        } else {
                            None
                        };
                        if let Some(other_rel) = other_rel {
                            let expected = expand_ln(other_rel);
                            let got = to_rat(&other);
                            return Some(match (expected, got) {
                                (Ok(exp), Ok(g)) => {
                                    if exp.equal(&g).unwrap_or(false) {
                                        let points = if always_positive(rel) { Vec::new() } else { relation_points(rel) };
                                        if let Some(ev) =
                                            domain_witness(&points, &rel.f_ast, &f_curr)
                                        {
                                            Ok(ImplicitVerdict {
                                                kind: ImplicitVerdictKind::DomainOnly(ev),
                                                used: Vec::new(),
                                                determined: false,
                                            })
                                        } else {
                                            Ok(ImplicitVerdict {
                                                kind: ImplicitVerdictKind::Right,
                                                used: Vec::new(),
                                                determined: false,
                                            })
                                        }
                                    } else if has_big_ln_const(&exp) || has_big_ln_const(&g) {
                                        Err(StepError::UnsupportedImplicit)
                                    } else {
                                        let points = relation_points(rel);
                                        let at: Vec<(char, Rational)> = points
                                            .first()
                                            .map(|p| p.iter().map(|(k, v)| (*k, *v)).collect())
                                            .unwrap_or_default();
                                        Ok(ImplicitVerdict {
                                            kind: ImplicitVerdictKind::Wrong(Box::new(
                                                ImplicitEvidence {
                                                    at,
                                                    expected: truncate_evidence(render_ratfun(&exp)),
                                                    claimed: truncate_evidence(render_ratfun(&g)),
                                                },
                                            )),
                                            used: Vec::new(),
                                            determined: false,
                                        })
                                    }
                                }
                                _ => Err(StepError::UnsupportedImplicit),
                            });
                        }
                    }
                }
            }
        }
    }
    let curr_linear = match ast_to_linear(&f_curr) {
        Ok(l) => l,
        Err(e) => return Some(Err(e)),
    };
    // Expected forms to prove the claim against.
    let mut d_rel_lin: Option<Linear> = None;
    let mut d_diff_lin: Option<Linear> = None;
    let mut prev_linear: Option<Linear> = None;
    let mut d_prev_lin: Option<Linear> = None;
    if let Some(rel) = &rel {
        if curr_has_diff {
            d_diff_lin = differential_form(&rel.f_ast, &rel.vars).ok();
        } else if let Some(ind_v) = ind {
            d_rel_lin = total_derivative(&rel.f_ast, &rel.vars, ind_v).ok();
        }
    }
    if let Some(pf) = &prev_f {
        if !prev_is_atomfree {
            if let Ok(l) = ast_to_linear(pf) {
                // A previous form in another independent letter cannot
                // prove this line here.
                let mut pinds = BTreeSet::new();
                collect_inds(pf, &mut pinds);
                if ind.is_none() || pinds.is_empty() || pinds == curr_inds {
                    prev_linear = Some(l);
                }
            }
        } else if !previous_is_relation {
            if let Some(ind_v) = ind {
                let mut pvars = Vec::new();
                collect_vars(pf, &mut pvars);
                d_prev_lin = total_derivative(pf, &pvars, ind_v).ok();
            }
        }
    }
    let mut attempts: Vec<(Linear, Ast)> = Vec::new();
    let mut rel_equiv = false;
    // An atom-free current line may simply restate the relation (a
    // rearrangement like `A = 20x - x^2` after `A = x(20-x)`): it follows
    // from the relation itself, not from differentiating it. Check both
    // directions of the exact division before anything else can claim it.
    if !ast_contains_atom(&f_curr) && !ast_contains_ln(&f_curr) {
        if let (Some(rel), Ok(cr)) = (&rel, to_rat(&f_curr)) {
            let fwd = reduce_poly_mod(&cr.num, rel);
            let back: Result<RatFun, ()> = match choose_elim(&rel.vars, &cr.num) {
                Some(ec) => {
                    let tmp = Relation {
                        elim: Some(ec),
                        f_num: cr.num.clone(),
                        ..rel.clone()
                    };
                    reduce_poly_mod(&rel.f_num, &tmp).map_err(|_| ())
                }
                None => Err(()),
            };
            if let (Ok(a), Ok(b)) = (fwd, back) {
                if a.num.is_zero() && b.num.is_zero() {
                    rel_equiv = true;
                }
            }
        }
    }
    if let (Some(l), Some(rel)) = (&d_rel_lin, &rel) {
        attempts.push((l.clone(), rel.f_ast.clone()));
    }
    if let (Some(l), Some(rel)) = (&d_diff_lin, &rel) {
        attempts.push((l.clone(), rel.f_ast.clone()));
    }
    if let (Some(l), Some(pf)) = (&prev_linear, &prev_f) {
        attempts.push((l.clone(), pf.clone()));
    }
    if let (Some(l), Some(pf)) = (&d_prev_lin, &prev_f) {
        attempts.push((l.clone(), pf.clone()));
    }
    let mut any_no = false;
    let mut any_yes_ast: Option<Ast> = None;
    for (expected, domain_ast) in &attempts {
        match proportional_exact_or_mod(&curr_linear, expected, rel.as_ref()) {
            Prop::Yes => {
                any_yes_ast = Some(domain_ast.clone());
                break;
            }
            Prop::No => any_no = true,
            Prop::Grey => {}
        }
    }
    if any_yes_ast.is_none() && rel_equiv {
        if let Some(rel) = &rel {
            any_yes_ast = Some(rel.f_ast.clone());
        }
    }
    if let Some(domain_ast) = any_yes_ast {
        if let Some(rel) = &rel {
            // The written-domain comparison is against the previous line
            // (the step's own left side); the relation only supplies the
            // points to test at.
            let dom_ast = prev_f.clone().unwrap_or(domain_ast);
            // Where a relation has no rate (`√x` at zero) differentiating it
            // has nothing to keep: that line is compared with nothing.
            let mut points = if previous_is_relation && ast_contains_atom(&f_curr) {
                Vec::new()
            } else {
                relation_points(rel)
            };
            if let Some(line) = d_rel_lin.as_ref().filter(|line| solving_loses_nothing(rel, line)) {
                // Points where the rate does not exist decide nothing.
                let rate = line.terms.values().find(|c| !c.is_zero());
                points.retain(|point| {
                    rate.and_then(|c| subst_ratfun_rational(c, point).ok()).is_some_and(|v| !v.is_zero())
                });
            }
            if let Some(ev) = domain_witness(&points, &dom_ast, &f_curr) {
                return Some(Ok(ImplicitVerdict {
                    kind: ImplicitVerdictKind::DomainOnly(ev),
                    used: Vec::new(),
                    determined: false,
                }));
            }
        }
        return Some(Ok(ImplicitVerdict {
            kind: ImplicitVerdictKind::Right,
            used: Vec::new(),
            determined: false,
        }));
    }
    // Substituting stated numbers into the proven differentiated line
    // (or straight into the differentiated relation): a value claim.
    // Only attempted when numbers were actually stated for this line.
    {
        let stated = scope.assignments_for(current_idx, known, &embedded);
        if !stated.is_empty() {
            // Both the previous proven line and the differentiated
            // relation itself are candidate bases: the previous line may
            // be a stated number (`dr/dt = 2`), through which the value
            // claim still proves from the differentiated relation.
            let bases: Vec<Linear> = [prev_linear.clone(), d_rel_lin.clone(), d_diff_lin.clone()]
                .into_iter()
                .flatten()
                .collect();
            let mut subst_wrong: Option<ImplicitVerdict> = None;
            let assigns = stated;
            let mut var_map: BTreeMap<char, RatFun> = BTreeMap::new();
            let mut var_lines: BTreeMap<char, usize> = BTreeMap::new();
            let mut rational_map: BTreeMap<char, Rational> = BTreeMap::new();
            let mut atom_map: BTreeMap<AtomId, RatFun> = BTreeMap::new();
            let mut atom_lines: BTreeMap<AtomId, usize> = BTreeMap::new();
            for (key, value, line_idx) in &assigns {
                match key {
                    AssignKey::Var(v) => {
                        var_map.insert(*v, value.clone());
                        var_lines.insert(*v, *line_idx);
                        if let Some(c) = ratfun_const_rational(value) {
                            rational_map.insert(*v, c);
                        }
                    }
                    AssignKey::Deriv { dep, ind: dind } => {
                        let id = AtomId::Deriv {
                            dep: *dep,
                            ind: *dind,
                        };
                        atom_map.insert(id, value.clone());
                        atom_lines.insert(id, *line_idx);
                    }
                    AssignKey::Diff { var } => {
                        let id = AtomId::Diff { var: *var };
                        atom_map.insert(id, value.clone());
                        atom_lines.insert(id, *line_idx);
                    }
                    AssignKey::Prime { dep } => {
                        let id = AtomId::Deriv {
                            dep: *dep,
                            ind: ind.unwrap_or(curr_ind),
                        };
                        atom_map.insert(id, value.clone());
                        atom_lines.insert(id, *line_idx);
                    }
                }
            }
            // A second way of writing a value (`= 72 pi` under it) is judged
            // again, never against the line it repeats.
            if let Ast::Deriv { dep, ind } = lhs {
                atom_map.remove(&AtomId::Deriv { dep, ind });
                atom_lines.remove(&AtomId::Deriv { dep, ind });
            } else if let Ast::Diff { var } = lhs {
                atom_map.remove(&AtomId::Diff { var });
                atom_lines.remove(&AtomId::Diff { var });
            }
            let subst_both = |lin: &Linear| -> Result<Linear, StepError> {
                let s = linear_subst_ratfun(lin, &var_map)?;
                apply_atom_assignments(&s, &atom_map)
            };
            for base in &bases {
            if let (Ok(resid_base), Ok(resid_curr)) =
                (subst_both(base), subst_both(&curr_linear))
            {
                let nonzero_atoms = |l: &Linear| -> Vec<AtomId> {
                    l.terms
                        .iter()
                        .filter(|(_, c)| !c.is_zero())
                        .map(|(k, _)| *k)
                        .collect()
                };
                let base_atoms = nonzero_atoms(&resid_base);
                let curr_atoms = nonzero_atoms(&resid_curr);
                if base_atoms.len() == 1 && curr_atoms.len() == 1 && base_atoms == curr_atoms {
                    let target = base_atoms[0];
                    let coeff_b = resid_base.terms.get(&target).cloned().unwrap_or_else(RatFun::zero);
                    let coeff_c = resid_curr.terms.get(&target).cloned().unwrap_or_else(RatFun::zero);
                    if !coeff_b.is_zero() && !coeff_c.is_zero() {
                        let val_b = resid_base.constant.neg().and_then(|n| n.div(&coeff_b));
                        let val_c = resid_curr.constant.neg().and_then(|n| n.div(&coeff_c));
                        if let (Ok(val_b), Ok(val_c)) = (val_b, val_c) {
                            let mut used: Vec<usize> = Vec::new();
                            let uses = |lin: &Linear, var: char| -> bool {
                                ratfun_uses_var(&lin.constant, var)
                                    || lin.terms.values().any(|c| ratfun_uses_var(c, var))
                            };
                            for (v, line_idx) in &var_lines {
                                if (uses(base, *v) || uses(&curr_linear, *v))
                                    && *line_idx != current_idx
                                    && !used.contains(line_idx)
                                {
                                    used.push(*line_idx);
                                }
                            }
                            for (id, line_idx) in &atom_lines {
                                if (base.terms.contains_key(id) || curr_linear.terms.contains_key(id))
                                    && *line_idx != current_idx
                                    && !used.contains(line_idx)
                                {
                                    used.push(*line_idx);
                                }
                            }
                            let equal_mod_rel = match (val_b.sub(&val_c), &rel) {
                                (Ok(diff), Some(rel)) => reduce_ratfun_mod(&diff, rel)
                                    .map(|r| r.num.is_zero())
                                    .unwrap_or(false),
                                (Ok(diff), None) => diff.is_zero(),
                                (Err(_), _) => false,
                            };
                            if equal_mod_rel {
                                return Some(Ok(ImplicitVerdict {
                                    kind: ImplicitVerdictKind::Right,
                                    used,
                                    determined: false,
                                }));
                            }
                            let at: Vec<(char, Rational)> = rel
                                .as_ref()
                                .map(|r| {
                                    r.vars
                                        .iter()
                                        .filter_map(|v| rational_map.get(v).map(|c| (*v, *c)))
                                        .collect()
                                })
                                .unwrap_or_default();
                            // `0.32` for `1/π`, or `3.14` worked in for π, is
                            // a rounded number and not a wrong one.
                            if bounds::may_be_rounded(&val_b, &val_c, decimals(&core)) {
                                return Some(Err(StepError::UnsupportedImplicit));
                            }
                            if subst_wrong.is_none() {
                                subst_wrong = Some(ImplicitVerdict {
                                    kind: ImplicitVerdictKind::Wrong(Box::new(ImplicitEvidence {
                                        at,
                                        expected: truncate_evidence(render_ratfun(&val_b)),
                                        claimed: truncate_evidence(render_ratfun(&val_c)),
                                    })),
                                    used,
                                    determined: no_letters(&val_b)
                                        && no_letters(&val_c)
                                        && rel.as_ref().is_none_or(|r| {
                                            !r.vars.iter().all(|v| rational_map.contains_key(v))
                                                || point_on_relation(r, &rational_map)
                                        }),
                                });
                            }
                        }
                    }
                }
            }
            }
            if let Some(wrong) = subst_wrong {
                return Some(Ok(wrong));
            }
        }
    }
    // No proof: an exact witness at a point on the relation, or the
    // differing terms when the relation has rational points but none in
    // the bounded grid separates the lines; otherwise grey.
    let witness_expected: Option<Linear> = prev_linear
        .clone()
        .or_else(|| d_prev_lin.clone())
        .or_else(|| d_diff_lin.clone())
        .or_else(|| d_rel_lin.clone())
        .or_else(|| {
            rel.as_ref().and_then(|rel| {
                let ind_v = ind.unwrap_or_else(|| {
                    if rel.vars.contains(&'x') {
                        'x'
                    } else if rel
                        .vars
                        .iter()
                        .all(|v| ['r', 'h', 's', 'A', 'V'].contains(v))
                    {
                        't'
                    } else {
                        rel.vars.first().copied().unwrap_or('x')
                    }
                });
                total_derivative(&rel.f_ast, &rel.vars, ind_v).ok()
            })
        });
    if attempts.is_empty() {
        if let (Some(w), Some(rel)) = (&witness_expected, &rel) {
            let ind_v = ind.unwrap_or('x');
            let _ = ind_v;
            if proportional_exact_or_mod(&curr_linear, w, Some(rel)) == Prop::No {
                any_no = true;
            }
        }
    }
    // An atom-free line after a differentiated line (setting the
    // derivative to zero to solve, say) is a new condition, not a claim
    // that it equals the previous line: never red on it. The first line
    // after the relation itself is different: there a dropped factor
    // is exactly the wrong step being judged.
    let curr_atom_free = curr_linear.terms.values().all(|c| c.is_zero());
    // Numbers put in that the page never states, from the question perhaps,
    // can only be followed and not judged.
    if let Some(expected) = witness_expected.as_ref().filter(|_| !curr_atom_free) {
        if !lettered(&curr_linear) && lettered(expected) || one_rate_given(expected, &curr_linear) {
            return Some(Ok(ImplicitVerdict { kind: ImplicitVerdictKind::Given, used: Vec::new(), determined: false }));
        }
    }
    let witness_ok = previous_is_relation || curr_has_diff || !curr_atom_free;
    if witness_ok {
        if let (Some(expected), Some(rel)) = (&witness_expected, &rel) {
            let points = relation_points(rel);
            // With a root or an angle in it a line may hold on one branch
            // of the relation only, which no single point can settle.
            let branches = [expected, &curr_linear].iter().any(|line| has_function(line));
            let apart = || bounds::surely_differ(expected, &curr_linear, rel);
            if !branches || apart() {
                let witness = points
                    .iter()
                    .filter(|point| defined_at(&f_curr, point))
                    .find_map(|point| witness_at_point(expected, &curr_linear, point));
                let evidence = witness.or_else(|| {
                    (any_no && (branches || apart())).then(|| {
                        let (expected, claimed) = compared(expected, &curr_linear);
                        ImplicitEvidence { at: Vec::new(), expected, claimed }
                    })
                });
                // `6 + 8 dy/dx = 0` above settles the value under it.
                let settled = prev_linear.as_ref().is_some_and(|l| {
                    l.terms.len() == 1 && l.terms.keys().eq(curr_linear.terms.keys()) && !lettered(l) && !lettered(&curr_linear)
                }) && previous.is_some_and(|text| parse_assignment_line(text, &rel_vars).is_none())
                    && decimals(&core).is_none();
                if let Some(evidence) = evidence {
                    return Some(Ok(ImplicitVerdict {
                        kind: ImplicitVerdictKind::Wrong(Box::new(evidence)),
                        used: Vec::new(),
                        determined: settled,
                    }));
                }
            }
        }
    }
    Some(Err(StepError::UnsupportedImplicit))
}

/// What this lane says about one line of an exercise.
pub enum ImplicitLine {
    /// The relation, a stated number, or working with nothing to check it
    /// against yet that the rest is built on.
    Premise,
    Verdict(ImplicitVerdict),
    Unsupported(StepError),
    /// A line of another lane's: an exercise of its own between two steps.
    NotMine,
}

impl ImplicitScope {
    /// Judges line `at`. `previous` is the last differentiated line that
    /// holds, and `known` are the lines of letters and numbers above that do.
    /// `held` are all the lines of the page above that stand.
    pub fn judge(&self, at: usize, previous: Option<usize>, known: &[usize], held: &[usize]) -> ImplicitLine {
        let Some(e) = self.exercise(at) else { return ImplicitLine::NotMine };
        let differentiated = self.is_differentiated_at(at);
        if at == e.relation {
            return match self.substituted(at, known) {
                Some(verdict) => ImplicitLine::Verdict(verdict),
                None => ImplicitLine::Premise,
            };
        }
        if e.assignment_lines.contains(&at) {
            if let Some(line) = self.stated_value(e, at, known) {
                return line;
            }
            return match self.derivation(e, at, previous, known, held) {
                Some(Ok(verdict)) => ImplicitLine::Verdict(verdict),
                _ => ImplicitLine::Premise,
            };
        }
        let finished = (e.relation + 1..at).any(|k| self.is_differentiated_at(k));
        let working = self.working(at);
        if differentiated {
            // `y = ln(u)` below finished work on `y = e^u` is the next curve,
            // and not its logarithm taken wrongly. What is under a next curve
            // is that one's.
            let curve = |rel: &Relation| matches!((&rel.lhs, &e.rel.lhs), (Ast::Var(now), Ast::Var(before)) if now == before && rel.vars.len() > 1);
            let of = self.speaks.get(&at).copied().unwrap_or(e.relation);
            let above = |k: usize| self.working(k).as_ref().is_some_and(curve) && (e.relation + 1..k).any(|k| self.is_differentiated_at(k));
            // So is `y' = 10x - 6` what `y'' = 10` leads to.
            let named = |k: usize, order: &str| self.claims[k].first().and_then(|claim| claim.split_once('=')?.0.trim().strip_suffix(order)?.chars().next());
            let second = |k: usize| named(k, "''").is_some_and(|name| named(at, "'") == Some(name));
            let next = || finished && (working.as_ref().is_some_and(curve) || (of + 1..at).any(|k| above(k) || second(k)));
            return match self.derivation(e, at, previous, known, held) {
                Some(Ok(verdict)) if matches!(verdict.kind, ImplicitVerdictKind::Wrong(_)) && (next() || self.of_another(e, at, held)) => ImplicitLine::Unsupported(StepError::UnsupportedImplicit),
                Some(Ok(verdict)) => ImplicitLine::Verdict(verdict),
                Some(Err(error)) => ImplicitLine::Unsupported(error),
                None => ImplicitLine::NotMine,
            };
        }
        if let Some(verdict) = self.substituted(at, known) {
            return ImplicitLine::Verdict(verdict);
        }
        let Some(line) = self.claims.get(at).and_then(|parts| parts.first()) else {
            return ImplicitLine::NotMine;
        };
        if previous == Some(e.relation) && is_missing_factor_line(&e.rel, line) {
            if let Some(Ok(verdict)) = self.derivation(e, at, previous, known, held) {
                return ImplicitLine::Verdict(verdict);
            }
        }
        if let Some(line) = self.slope_set(e, at, known) {
            return line;
        }
        if let Some(line) = self.side_algebra(at, known) {
            return line;
        }
        if at < e.relation {
            return ImplicitLine::Premise;
        }
        // `r = 2t` under `A = pi r^2`: a letter given by one the page has not
        // used yet, so nothing above can speak against it. Once the relation
        // is differentiated it may be the next exercise's instead.
        if !finished && working.as_ref().is_some_and(|rel| {
            let new = |v: &char| !(0..at).any(|k| self.working(k).is_some_and(|above| above.vars.contains(v)));
            matches!(rel.lhs, Ast::Var(letter) if rel.vars.len() > 1 && rel.vars.iter().all(|v| *v == letter || new(v)))
        }) {
            return ImplicitLine::Premise;
        }
        if working.is_some() {
            ImplicitLine::Unsupported(StepError::UnsupportedImplicit)
        } else {
            ImplicitLine::NotMine
        }
    }

    /// Whether line `at` speaks of something the relation does not: `dy/dx =
    /// 3y` below `A = pi r^2` shares no letter with it, and `dy/y = 3dx` ties
    /// `y` to another one below a rate that `y = u^4` could not give.
    fn of_another(&self, e: &Exercise, at: usize, held: &[usize]) -> bool {
        let left_open = (e.relation + 1..at).rev().find(|k| self.is_differentiated_at(*k)).is_some_and(|k| !held.contains(&k));
        self.claims.get(at).into_iter().flatten().any(|claim| {
            let words: Vec<&str> = claim.split(|c: char| !is_letter(c)).filter(|word| !matches!(*word, "" | "e" | "pi" | "ln" | "sin" | "cos" | "sqrt")).collect();
            let named = words.iter().map(|word| match word.strip_prefix('d').unwrap_or(word).chars().collect::<Vec<_>>()[..] {
                [letter] => Some(letter),
                _ => None,
            });
            // Another word, such as `xy`, may name any.
            let Some(named) = named.collect::<Option<Vec<char>>>() else { return false };
            let own = |letter: &char| e.rel.vars.contains(letter);
            let tied = left_open && !claim.contains("/d") && (claim.contains("ln") || words.iter().any(|word| word.len() == 2));
            !named.iter().any(own) || tied && !named.iter().all(own)
        })
    }

    /// Solving beside the derivation: `y^2 = 16`, then `y = 4 or y = -4`.
    fn side_algebra(&self, at: usize, known: &[usize]) -> Option<ImplicitLine> {
        let text = self.claims.get(at)?.join(" = ");
        let (from, before) = known.iter().rev().find_map(|k| Some((*k, self.working(*k).filter(|rel| rel.vars.len() == 1)?)))?;
        if !names_only(&text, before.vars[0]) {
            return None;
        }
        let kind = match check_step(self.claims[from].first()?, &text) {
            Step::Right => ImplicitVerdictKind::Right,
            Step::Wrong { counterexample } => ImplicitVerdictKind::Algebra(Box::new(counterexample)),
            Step::Unsupported(error) => return Some(ImplicitLine::Unsupported(error)),
        };
        Some(ImplicitLine::Verdict(ImplicitVerdict { kind, used: vec![from], determined: true }))
    }

    /// The rate set to a number to find where it happens: `2x - y = 0` for
    /// a level tangent. Without a stated rate it is the writer's own choice.
    fn slope_set(&self, e: &Exercise, at: usize, known: &[usize]) -> Option<ImplicitLine> {
        let goal = rel_side(&self.working(at)?.f_ast)?;
        let (line, relation) = known.iter().rev().find_map(|k| Some((*k, *self.speaks.get(k)?)))?;
        let rel = self.relations.get(&relation)?;
        let (lhs, rhs) = split_exact_equality(self.claims.get(line)?.first()?)?;
        let both = [parse_ast(lhs).ok()?, parse_ast(rhs).ok()?];
        let ind = prime_ind_for(&[&both[0], &both[1]], &rel.vars);
        let total = total_derivative(&rel.f_ast, &rel.vars, ind).ok()?;
        let rates: Vec<_> = total.terms.iter().filter(|(_, c)| !c.is_zero()).collect();
        let [(id, by)] = rates.as_slice() else { return None };
        let AtomId::Deriv { dep, .. } = **id else { return None };
        let rate = total.constant.neg().ok()?.div(by).ok()?;
        let stated = self.assignments_for(at, known, &[]).into_iter().find(|(key, _, _)| match key {
            AssignKey::Deriv { dep: d, ind: i } => (*d, *i) == (dep, ind),
            AssignKey::Prime { dep: d } => *d == dep,
            _ => false,
        });
        let asked = stated.as_ref().map_or_else(RatFun::zero, |(_, value, _)| value.clone());
        let left = settle_ratfun(&rate.sub(&asked).ok()?).ok()?;
        if left.is_zero() || !(multiple_of(&left.num, &goal.num) || tidy(&left).is_some_and(|v| multiple_of(&v.num, &goal.num))) {
            return None;
        }
        Some(match stated {
            Some((_, _, from)) => ImplicitLine::Verdict(ImplicitVerdict {
                kind: ImplicitVerdictKind::Right,
                used: vec![e.relation, line, from],
                determined: false,
            }),
            None => ImplicitLine::Premise,
        })
    }

    /// A stated letter checked against the relation once every other letter
    /// in it has a number: `V = 36 pi` after `r = 3`.
    fn stated_value(&self, e: &Exercise, at: usize, known: &[usize]) -> Option<ImplicitLine> {
        let [claim] = self.claims.get(at)?.as_slice() else { return None };
        let found = parse_assignment_line(claim, &e.rel.vars)?;
        let [(AssignKey::Var(letter), value)] = found.as_slice() else { return None };
        let mut at_numbers: BTreeMap<char, RatFun> = BTreeMap::new();
        let mut used = Vec::new();
        for (key, number, line) in self.assignments_for(at, known, &[]) {
            if let AssignKey::Var(v) = key {
                if v != *letter {
                    at_numbers.insert(v, number);
                    used.push(line);
                }
            }
        }
        // The nearest equation in this letter alone, then the relation, then
        // any other equation above whose letters all have numbers.
        let alone = known.iter().rev().copied().find_map(|k| {
            let rel = self.working(k)?;
            (rel.vars == [*letter] && !e.assignment_lines.contains(&k)).then_some((rel, k))
        });
        let (rel, from) = match alone {
            Some((rel, from)) => {
                at_numbers.clear();
                used.clear();
                (rel, from)
            }
            None => std::iter::once(e.relation)
                .chain(known.iter().rev().copied())
                .filter(|k| *k < at)
                .find_map(|k| {
                    let rel = if k == e.relation { e.rel.clone() } else { self.working(k)? };
                    let others = |v: &char| v == letter || at_numbers.contains_key(v);
                    (rel.vars.len() > 1 && rel.vars.contains(letter) && rel.vars.iter().all(others)).then_some((rel, k))
                })?,
        };
        if !used.contains(&from) {
            used.push(from);
        }
        let left = subst_ratfun(&rel_side(&rel.f_ast)?, &at_numbers).ok()?;
        let one = plain_in(&left.num, *letter);
        let map = BTreeMap::from([(*letter, value.clone())]);
        let here = subst_ratfun(&left, &map).and_then(|v| settle_ratfun(&v)).ok()?;
        if here.is_zero() {
            let kind = ImplicitVerdictKind::Right;
            return Some(if one { ImplicitLine::Verdict(ImplicitVerdict { kind, used, determined: true }) } else { ImplicitLine::Premise });
        }
        if !no_letters(&here) || at < e.relation || rounded(claim) || !bounds::value_not_zero(&here) {
            return None;
        }
        // `r = 3t` is no longer said once the relation is given again under
        // finished work.
        let again = |k: usize| self.working(k).is_some_and(|rel| (&rel.lhs, &rel.rhs) == (&e.rel.lhs, &e.rel.rhs));
        if (from + 1..at).any(|k| again(k) && (from + 1..k).any(|k| self.is_differentiated_at(k))) {
            return None;
        }
        let put = |side: &Ast| subst_ratfun(&to_rat(side).ok()?, &at_numbers).ok().map(|v| render_ratfun(&v));
        let evidence = ImplicitEvidence {
            at: Vec::new(),
            expected: format!("{} = {}", put(&rel.lhs)?, put(&rel.rhs)?),
            claimed: claim.clone(),
        };
        Some(ImplicitLine::Verdict(ImplicitVerdict { kind: ImplicitVerdictKind::Wrong(Box::new(evidence)), used, determined: true }))
    }

    /// Whether a line of letters follows from the lines above by putting one
    /// into another: `V = pi h^3/12` from `V = pi r^2 h/3` and `r = h/2`, or
    /// `3^2 + y^2 = 25` from the circle and `x = 3`.
    fn substituted(&self, at: usize, known: &[usize]) -> Option<ImplicitVerdict> {
        let target = self.working(at)?;
        let whole = |v: &RatFun| ratfun_const_rational(&ratfun_from_poly(&v.den)).is_some() || no_letters(&ratfun_from_poly(&v.den));
        let goal = rel_side(&target.f_ast).filter(whole)?;
        if goal.is_zero() {
            return None;
        }
        // Letters the page has a value or a formula for.
        let mut defined: Vec<(char, RatFun, usize)> = Vec::new();
        for k in known.iter().copied().filter(|k| *k < at) {
            for claim in self.claims.get(k).into_iter().flatten() {
                if let Some(numbers) = parse_assignment_line(claim, &target.vars) {
                    defined.extend(numbers.into_iter().filter_map(|(key, v)| match key {
                        AssignKey::Var(letter) => Some((letter, v, k)),
                        _ => None,
                    }));
                } else if let Some(rel) = parse_relation(claim) {
                    for (one, other) in [(&rel.lhs, &rel.rhs), (&rel.rhs, &rel.lhs)] {
                        let Ast::Var(letter) = one else { continue };
                        let mut vars = Vec::new();
                        collect_vars(other, &mut vars);
                        if !vars.contains(letter) {
                            if let Ok(v) = to_rat(other) {
                                defined.push((*letter, v, k));
                            }
                        }
                    }
                }
            }
        }
        defined.truncate(6);
        let mut clash: Option<ImplicitVerdict> = None;
        for from in known.iter().rev().copied().filter(|k| *k < at) {
            let Some(source) = self.working(from) else { continue };
            let Some(base) = rel_side(&source.f_ast).filter(whole) else { continue };
            let usable: Vec<&(char, RatFun, usize)> = defined.iter().filter(|(_, _, line)| *line != from).collect();
            for chosen in 0u32..1 << usable.len() {
                let mut value = base.clone();
                let mut used = vec![from];
                let mut put_in = false;
                for (i, (letter, v, line)) in usable.iter().enumerate() {
                    if chosen & (1 << i) == 0 {
                        continue;
                    }
                    put_in |= [&value.num, &value.den].iter().any(|p| p.degree_in(&Atom::Var(*letter)) > 0);
                    let map = BTreeMap::from([(*letter, v.clone())]);
                    let Ok(next) = subst_ratfun(&value, &map) else { break };
                    value = next;
                    used.push(*line);
                }
                let Ok(value) = settle_ratfun(&value) else { continue };
                if value.is_zero() || !whole(&value) {
                    continue;
                }
                if multiple_of(&value.num, &goal.num) {
                    return Some(ImplicitVerdict { kind: ImplicitVerdictKind::Right, used, determined: false });
                }
                // Both give the same letter by a formula in the same other
                // letters, so only one of them can be right. With nothing put
                // in, or under finished rates, it is stated anew instead.
                if clash.is_none() && put_in && !(used.iter().min().unwrap() + 1..at).any(|k| self.is_differentiated_at(k)) {
                    clash = formula_clash(&target, &value, &source).map(|evidence| ImplicitVerdict {
                        kind: ImplicitVerdictKind::Wrong(Box::new(evidence)),
                        used,
                        determined: true,
                    });
                }
            }
        }
        clash
    }

    /// `dy/dx` where the page gives `x` and `y` by another letter (`x = t^2`,
    /// `y = t^3`), or `y` by a letter that `x` gives (`y = u^5`,
    /// `u = x^2 + 1`). Both are written in the one letter they come down to.
    /// `held` are the lines above that stand, of this exercise or another, and
    /// `under` is the nearest relation above, with its line.
    fn through_a_letter(&self, (relation, under): (usize, &Relation), rel: &Relation, claim: &str, at: usize, known: &[usize], held: &[usize]) -> Option<Result<ImplicitVerdict, StepError>> {
        let (left, right) = split_exact_equality(claim)?;
        let Ast::Deriv { dep, ind } = parse_ast(left).ok()? else { return None };
        let value = parse_ast(right).ok()?;
        let (mut letters, mut inds) = (Vec::new(), BTreeSet::new());
        collect_vars(&value, &mut letters);
        collect_inds(&value, &mut inds);
        let own = |v: &char| rel.vars.contains(v);
        // Rates in the same letter, or none and nothing but the relation's
        // own letters: that is differentiated as it stands.
        if inds.iter().all(|i| *i == ind) && (ast_contains_atom(&value) || own(&ind) && letters.iter().all(own)) {
            return None;
        }
        // The nearest formula for each letter, and the letters whose nearest
        // one does not stand: an older one may belong to work now finished.
        let mut formulas: BTreeMap<char, (Ast, usize)> = BTreeMap::new();
        let mut open: BTreeSet<char> = BTreeSet::new();
        // `r = 8` under this exercise's relation is nearer than what `r` was
        // in the work before.
        let mut given: BTreeSet<char> = BTreeSet::new();
        let mut page: Vec<char> = Vec::new();
        for k in (0..at).rev() {
            let Some(line) = self.working(k) else { continue };
            let stands = held.contains(&k);
            if let Ast::Var(letter) = line.lhs {
                if line.vars.len() == 1 && k > relation && under.vars.contains(&letter) {
                    given.insert(letter);
                } else if line.vars.len() > 1 && !(k < relation && given.contains(&letter)) {
                    if stands && !open.contains(&letter) {
                        formulas.entry(letter).or_insert((line.rhs, k));
                    } else if !stands && !formulas.contains_key(&letter) {
                        open.insert(letter);
                    }
                }
            }
            if stands {
                page.extend(line.vars);
            }
        }
        let grey = Some(Err(StepError::UnsupportedImplicit));
        // The letters the claim comes down to, as far as `ind`, or to the end.
        let reached = |ind: Option<char>| {
            let mut reached = [&[dep], &letters[..]].concat();
            reached.extend(inds.iter());
            let mut next = 0;
            while let Some(letter) = reached.get(next).copied() {
                next += 1;
                if let Some((by, _)) = formulas.get(&letter).filter(|_| ind != Some(letter)) {
                    collect_vars(by, &mut reached);
                }
            }
            reached
        };
        // `dy/dx = 6x` below other rates, of `V` say, is the next question.
        let whole = reached(None);
        if formulas.get(&dep).is_some_and(|(_, k)| *k < relation) && ind != dep && !whole.iter().any(|v| *v != ind && under.vars.contains(v)) {
            return grey;
        }
        // Nor is anything settled by one of those open letters, unless the
        // claim comes down to `ind` without it.
        let direct = reached(Some(ind)).iter().all(|v| *v == ind || formulas.contains_key(v) && !open.contains(v));
        if !direct && whole.iter().chain([&ind]).any(|v| open.contains(v)) {
            return grey;
        }
        let bases = std::iter::once(ind).chain(page.iter().copied());
        let Some(base) = bases.into_iter().find(|base| [dep, ind].iter().all(|v| in_letter(*v, *base, &formulas, 0).is_some())) else {
            // The other letter is on the page, tied to these in another way.
            let left = |k: usize, rel: &Relation| k < relation && matches!(rel.lhs, Ast::Var(letter) if given.contains(&letter));
            let tied = known.iter().any(|k| {
                *k < at && self.working(*k).is_some_and(|rel| rel.vars.len() > 1 && rel.vars.contains(&ind) && !left(*k, &rel))
            });
            return if !own(&ind) && tied { grey } else { None };
        };
        let slope = |v: char| super::same::slope(&in_letter(v, base, &formulas, 0)?);
        let rate = |d: char, i: char| {
            Some(match in_letter(d, i, &formulas, 0).and_then(|text| super::same::slope(&text)) {
                Some(slope) => super::substitute_var(&format!("({slope})"), 'x', &format!("({})", in_letter(i, base, &formulas, 0)?)),
                None => format!("(({})/({}))", slope(d)?, slope(i)?),
            })
        };
        let written = in_x(&value, &|v| in_letter(v, base, &formulas, 0), &rate);
        let (Some(rise), Some(run), Some(claimed)) = (slope(dep), slope(ind), written) else { return grey };
        let mut used: Vec<usize> = formulas.values().map(|(_, k)| *k).collect();
        let wrong = |expected: String, claimed: String| {
            let said = |side: String| format!("d{dep}/d{ind} = {side}");
            ImplicitVerdictKind::Wrong(Box::new(ImplicitEvidence { at: Vec::new(), expected: said(expected), claimed: said(claimed) }))
        };
        let kind = if letters.is_empty() && inds.is_empty() {
            // A number is the slope at the value stated for that letter.
            let stated = self.assignments_for(at, known, &[]).into_iter().find(|(key, ..)| *key == AssignKey::Var(base));
            let (_, point, line) = stated?;
            let Some(point) = ratfun_const_rational(&point) else { return grey };
            used.push(line);
            let there = super::substitute_var(&format!("({rise})/({run})"), 'x', &format!("({})", rational_text(point)));
            let left_behind = whole.iter().filter_map(|v| formulas.get(v)).any(|(_, k)| *k < relation && (*k + 1..relation).any(|k| self.is_differentiated_at(k)));
            let number = |text: &str| parse(text).ok()?.constant();
            match (number(&there), number(&claimed)) {
                (Some(a), Some(b)) if a == b => ImplicitVerdictKind::Right,
                // `dr/dt = 5` for a relation given since is the next exercise's,
                // and `t = 2` was where the finished one stood.
                (Some(_), Some(_)) if line < relation && left_behind => return None,
                (Some(a), Some(b)) if !right.contains('.') => wrong(rational_text(a), rational_text(b)),
                _ if same_number(&there, &claimed) => ImplicitVerdictKind::Right,
                _ => return grey,
            }
        } else {
            use super::same::{functions, Same};
            // `3t/2` is the slope where both rates are nought too.
            if matches!(functions(&format!("({claimed})*({run})"), &rise), Same::Yes) {
                ImplicitVerdictKind::Right
            } else {
                match functions(&format!("({rise})/({run})"), &claimed) {
                    Same::Yes => ImplicitVerdictKind::Right,
                    // `dy/dx = 5x` under a curve in `t` may be the next question.
                    Same::No(_) if base != ind && letters.iter().all(|v| *v == dep || *v == ind) => return grey,
                    Same::No(IntegralEvidence::MethodSymbolic { expected, claimed }) => {
                        let named = |side: &str| super::substitute_var(side, 'x', &base.to_string());
                        wrong(named(&expected), named(&claimed))
                    }
                    _ => return grey,
                }
            }
        };
        Some(Ok(ImplicitVerdict { kind, used, determined: true }))
    }

    /// Judges one differentiated line fresh, never through the pair cache:
    /// the verdict depends on the relation and on any stated numbers.
    fn derivation(
        &self,
        e: &Exercise,
        at: usize,
        previous: Option<usize>,
        known: &[usize],
        held: &[usize],
    ) -> Option<Result<ImplicitVerdict, StepError>> {
        let relation = self.speaks.get(&at).copied().unwrap_or(e.relation);
        let rel = self.relations.get(&relation).unwrap_or(&e.rel);
        // Only a line about the same relation can be worked from.
        let previous = match previous {
            Some(last) if last == relation || self.speaks.get(&last).is_none_or(|of| *of == relation) && last != e.relation => Some(last),
            Some(_) if known.contains(&relation) => Some(relation),
            other => other,
        };
        let from = previous;
        let previous_is_relation = previous == Some(relation);
        // Every equality of a proven line holds, and its last is the one
        // the next line is worked from.
        let previous = previous.and_then(|at| self.claims.get(at)?.last()).map(String::as_str);
        let mut out: Option<ImplicitVerdict> = None;
        // The numbers of the next exercise may be read with the last answer.
        let nearest = if e.relation < at { (e.relation, &e.rel) } else { (relation, rel) };
        for claim in self.claims.get(at)? {
            let through = self.through_a_letter(nearest, rel, claim, at, known, held);
            let mut next = match through.or_else(|| derivation_step_inner(self, Some(rel.clone()), previous, previous_is_relation, claim, at, known))? {
                Ok(next) => next,
                Err(error) => return Some(Err(error)),
            };
            if matches!(next.kind, ImplicitVerdictKind::Given) {
                return Some(match parse_assignment_line(claim, &rel.vars) {
                    Some(_) => Err(StepError::UnsupportedImplicit),
                    None => Ok(next),
                });
            }
            // A bare number that nothing stated settles is data, so it can
            // neither prove nor sink a longer line.
            if matches!(next.kind, ImplicitVerdictKind::Wrong(_)) {
                if parse_assignment_line(claim, &rel.vars).is_some() && !next.determined {
                    return Some(Err(StepError::UnsupportedImplicit));
                }
                next.used.push(relation);
                next.used.extend(from);
                return Some(Ok(next));
            }
            out = Some(match out {
                None => next,
                Some(mut held) => {
                    held.used.extend(next.used);
                    if matches!(next.kind, ImplicitVerdictKind::DomainOnly(_)) {
                        held.kind = next.kind;
                    }
                    held
                }
            });
        }
        out.map(|mut verdict| {
            verdict.used.push(relation);
            Ok(verdict)
        })
    }
}

/// `letter` written in `base` by the formulas above, with `x` for `base`.
fn in_letter(letter: char, base: char, formulas: &BTreeMap<char, (Ast, usize)>, depth: usize) -> Option<String> {
    if letter == base {
        return Some("x".into());
    }
    let inner = |v: char| in_letter(v, base, formulas, depth + 1);
    formulas.get(&letter).filter(|_| depth < 4).and_then(|(by, _)| in_x(by, &inner, &|_, _| None))
}

/// An expression as the one-variable checks read it, each letter and rate
/// put in as given.
fn in_x(ast: &Ast, letter: &dyn Fn(char) -> Option<String>, rate: &dyn Fn(char, char) -> Option<String>) -> Option<String> {
    let go = |a: &Ast| in_x(a, letter, rate);
    Some(match ast {
        Ast::Var(v) => format!("({})", letter(*v)?),
        Ast::Deriv { dep, ind } => rate(*dep, *ind)?,
        Ast::Prime { .. } | Ast::Diff { .. } => return None,
        Ast::Num(_) | Ast::Pi | Ast::Eu => render_ast(ast),
        Ast::Neg(a) => format!("(-{})", go(a)?),
        Ast::Add(a, b) => format!("({}+{})", go(a)?, go(b)?),
        Ast::Sub(a, b) => format!("({}-{})", go(a)?, go(b)?),
        Ast::Mul(a, b) => format!("({}*{})", go(a)?, go(b)?),
        Ast::Div(a, b) => format!("({}/{})", go(a)?, go(b)?),
        Ast::Pow(a, n) => format!("({})^({n})", go(a)?),
        Ast::Exp(a, b) => format!("({})^({})", go(a)?, go(b)?),
        Ast::Ln(a) => format!("ln({})", go(a)?),
        Ast::Sin(a) => format!("sin({})", go(a)?),
        Ast::Cos(a) => format!("cos({})", go(a)?),
    })
}

/// An expression as one exact fraction.
fn rel_side(ast: &Ast) -> Option<RatFun> {
    settle_ratfun(&to_rat(ast).ok()?).ok()
}

/// A number written to a few decimal places, which may be rounded.
fn rounded(claim: &str) -> bool {
    let chars: Vec<char> = claim.chars().collect();
    claim.contains(['≈', '~']) || chars.windows(2).any(|w| w[0] == '.' && w[1].is_ascii_digit())
}

/// Decimal places written after a point, at most.
fn decimals(claim: &str) -> Option<u32> {
    let chars: Vec<char> = claim.chars().collect();
    let runs = chars.iter().enumerate().filter(|(_, c)| **c == '.');
    runs.map(|(at, _)| chars[at + 1..].iter().take_while(|c| c.is_ascii_digit()).count() as u32).filter(|n| *n > 0).max()
}

/// Whether the letter appears once, to the first power, on its own.
fn plain_in(p: &Poly, letter: char) -> bool {
    let atom = Atom::Var(letter);
    p.degree_in(&atom) == 1 && p.terms.keys().all(|m| m.keys().all(|a| matches!(a, Atom::Var(_) | Atom::Pi | Atom::Eu)))
}

/// Whether a text names no letter but this one.
fn names_only(text: &str, letter: char) -> bool {
    text.split(|c: char| !is_letter(c)).all(|word| word.is_empty() || matches!(word, "or" | "pi" | "sqrt") || word.chars().eq([letter]))
}

/// Whether one polynomial is a nonzero number times the other.
fn multiple_of(a: &Poly, b: &Poly) -> bool {
    let (Some((mono, c)), true) = (a.terms.iter().next(), a.terms.len() == b.terms.len()) else { return false };
    let Some(by) = b.terms.get(mono).and_then(|d| d.over(*c)) else { return false };
    a.terms.iter().all(|(mono, c)| b.terms.get(mono).is_some_and(|d| c.times(by) == Some(*d)))
}

/// The two formulas for one letter when a substituted line and a written
/// one both give it in terms of the same other letters and disagree.
fn formula_clash(target: &Relation, value: &RatFun, source: &Relation) -> Option<ImplicitEvidence> {
    let (dep, _) = explicit_letters(target)?;
    if !matches!((&source.lhs, &source.rhs), (Ast::Var(v), _) | (_, Ast::Var(v)) if *v == dep) {
        return None;
    }
    let letters = |p: &Poly| -> BTreeSet<char> {
        p.terms.keys().flat_map(|m| m.keys()).filter_map(|a| match a { Atom::Var(v) => Some(*v), _ => None }).collect()
    };
    let goal = rel_side(&target.f_ast)?;
    if letters(&value.num) != letters(&goal.num) || has_function_in(value) || has_function_in(&goal) {
        return None;
    }
    let solve = |p: &Poly| -> Option<RatFun> {
        let parts = split_poly_elim(p, &Atom::Var(dep));
        if parts.keys().max() != Some(&1) {
            return None;
        }
        ratfun_from_poly(&parts.get(&0).cloned().unwrap_or_default()).neg().ok()?.div(&ratfun_from_poly(parts.get(&1)?)).ok()
    };
    let (right, written) = (solve(&value.num)?, solve(&goal.num)?);
    if right.equal(&written).ok()? {
        return None;
    }
    Some(ImplicitEvidence {
        at: Vec::new(),
        expected: format!("{dep} = {}", render_ratfun(&right)),
        claimed: format!("{dep} = {}", render_ratfun(&written)),
    })
}

/// Whether two written numbers are the same one, settled exactly.
pub(super) fn same_number(left: &str, right: &str) -> bool {
    let (Ok(left), Ok(right)) = (parse_ast(left), parse_ast(right)) else { return false };
    let f = Ast::Sub(Box::new(left), Box::new(right));
    let mut letters = Vec::new();
    collect_vars(&f, &mut letters);
    letters.is_empty() && !ast_contains_atom(&f) && rel_side(&f).is_some_and(|v| v.is_zero())
}

/// The pairwise (hint) form: right only when the step follows from the
/// previous line alone, or from differentiating it when it is the
/// relation. `None` means this lane does not claim the pair.
pub(super) fn step_pair(
    previous: &str,
    current: &str,
) -> Option<Result<Step, StepError>> {
    if is_derivative(previous) || !is_differentiated_line(current) {
        return None;
    }
    // `dx = 0.1` or `dx/dt = 3` beside `x = 4` is another number given: the
    // letter still changes.
    if parse_assignment_line(previous, &[]).is_some() || speaks_of_events(previous) || speaks_of_events(current) {
        return Some(Err(StepError::UnsupportedImplicit));
    }
    // A pair with no derivative, differential or variable-logarithm atom
    // in the current line (a constant log fold like `ln(2) + ln(3) =
    // ln(6)`) belongs to its own lane, not this one. An operator form
    // still claims, as the pairwise circle step needs it.
    if let Some((lt, rt)) = split_exact_equality(current) {
        if strip_operator(lt).is_none() && strip_operator(rt).is_none() {
            if let (Ok(l), Ok(r)) = (parse_ast(lt), parse_ast(rt)) {
                let f = Ast::Sub(Box::new(l), Box::new(r));
                if !ast_contains_atom(&f) && !ast_has_var_ln(&f) {
                    return None;
                }
            }
        }
    }
    let scope = ImplicitScope::new(&[previous, current]);
    let rel = parse_relation_op(previous);
    let previous_is_relation = rel.is_some();
    let verdict = derivation_step_inner(
        &scope,
        rel,
        Some(previous),
        previous_is_relation,
        current,
        1,
        &[0],
    )?;
    Some(verdict.map(|v| match v.kind {
        ImplicitVerdictKind::Right | ImplicitVerdictKind::DomainOnly(_) => Step::Right,
        ImplicitVerdictKind::Wrong(evidence) => Step::Wrong {
            counterexample: Counterexample::implicit(*evidence),
        },
        ImplicitVerdictKind::Algebra(counterexample) => Step::Wrong { counterexample: *counterexample },
        ImplicitVerdictKind::Given => Step::Unsupported(StepError::UnsupportedImplicit),
    }))
}


fn proportional_exact_or_mod(
    a: &Linear,
    b: &Linear,
    rel: Option<&Relation>,
) -> Prop {
    let Some(rel) = rel else {
        // Pairwise honesty without the relation in hand: only an exact
        // multiple, with no reduction, proves the step.
        let mut ids: Vec<AtomId> = a.terms.keys().copied().collect();
        for k in b.terms.keys() {
            if !ids.contains(k) {
                ids.push(*k);
            }
        }
        ids.sort();
        let av = a.components(&ids);
        let bv = b.components(&ids);
        let a_nz = !a.is_zero_formal();
        let b_nz = !b.is_zero_formal();
        if !a_nz || !b_nz {
            return if !a_nz && !b_nz { Prop::Yes } else { Prop::No };
        }
        for i in 0..av.len() {
            for j in (i + 1)..av.len() {
                let cross = av[i].mul(&bv[j]).and_then(|x| x.sub(&av[j].mul(&bv[i])?));
                match cross {
                    Ok(c) if c.is_zero() => {}
                    Ok(_) => return Prop::No,
                    Err(_) => return Prop::Grey,
                }
            }
        }
        return Prop::Yes;
    };
    proportional_mod(a, b, rel)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn linear_of(text: &str) -> Linear {
        let (lhs, rhs) = split_exact_equality(text).expect("an equality");
        let l = parse_ast(lhs).expect("lhs parses");
        let r = parse_ast(rhs).expect("rhs parses");
        let ind = prime_ind_for(&[&l, &r], &['x', 'y']);
        let f = Ast::Sub(
            Box::new(resolve_primes(&l, ind)),
            Box::new(resolve_primes(&r, ind)),
        );
        ast_to_linear(&f).expect("linear")
    }

    #[test]
    fn total_derivative_matches_handwritten_circle_line() {
        let rel = parse_relation("x^2 + y^2 = 25").unwrap();
        let d = total_derivative(&rel.f_ast, &rel.vars, 'x').unwrap();
        let want = linear_of("2x + 2y dy/dx = 0");
        assert!(matches!(
            proportional_exact_or_mod(&d, &want, Some(&rel)),
            Prop::Yes
        ));
        let wrong = linear_of("2x - 2y dy/dx = 0");
        assert!(matches!(
            proportional_exact_or_mod(&d, &wrong, Some(&rel)),
            Prop::No
        ));
    }

    #[test]
    fn solved_forms_agree_modulo_the_relation() {
        // On `xy = 1`: `-y/x` and `-1/x^2` are the same solved form.
        let rel = parse_relation("x y = 1").unwrap();
        let a = linear_of("y' = -y/x");
        let b = linear_of("y' = -1/x^2");
        assert!(matches!(
            proportional_exact_or_mod(&a, &b, Some(&rel)),
            Prop::Yes
        ));
        // `-x/y` and `x/(-y)` agree on the circle.
        let rel = parse_relation("x^2 + y^2 = 25").unwrap();
        let a = linear_of("dy/dx = -x/y");
        let b = linear_of("dy/dx = x/(-y)");
        assert!(matches!(
            proportional_exact_or_mod(&a, &b, Some(&rel)),
            Prop::Yes
        ));
    }

    #[test]
    fn operator_relation_and_missing_factor_shapes() {
        let rel = parse_relation_op("d/dx (x^2 + y^2) = d/dx (25)").unwrap();
        assert_eq!(rel.vars, vec!['x', 'y']);
        assert!(parse_relation("d/dx (x^2 + y^2) = d/dx (25)").is_none());
        let rel = parse_relation("x^2 + y^2 = 25").unwrap();
        assert!(is_missing_factor_line(&rel, "2x + 2y = 0"));
        assert!(!is_missing_factor_line(&rel, "2x = 6"));
        assert!(!is_missing_factor_line(&rel, "x^2 + y^2 = 25"));
    }

    #[test]
    fn derivation_agrees_on_xy_variant() {
        // Regression: equality modulo `xy = 1` must reduce exactly, so
        // the `-1/x^2` solved form proves straight from the relation.
        let lines = ["x y = 1", "y' = -1/x^2"];
        let scope = ImplicitScope::new(&lines);
        let rel = parse_relation_op(lines[0]).unwrap();
        let verdict = derivation_step_inner(&scope, Some(rel), Some(lines[0]), true, lines[1], 1, &[0])
            .expect("this lane claims the step")
            .expect("the step is decidable");
        assert!(matches!(verdict.kind, ImplicitVerdictKind::Right));
    }
}
