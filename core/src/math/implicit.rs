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

/// Replaces derivative, prime and differential spellings with placeholders
/// the parser reads as atoms. Covers the plain forms `dy/dx`, `dV/dt`,
/// `y'`, `dy`, the transcript's parenthesized fraction form, and a raw
/// `\frac{dy}{dx}` in a typed box.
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
        if !c.is_ascii_alphabetic() {
            return None;
        }
        // The letter must end the token: `dx` is fine, `dxz` is a word.
        if chars.get(at + 1).is_some_and(|n| n.is_ascii_alphanumeric()) {
            return None;
        }
        Some((c, at + 1))
    };
    while i < chars.len() {
        // `\frac{dX}{dY}` written raw.
        if chars.get(i) == Some(&'\\') {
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
            if i < chars.len() && chars.get(i) == Some(&'\\') && !out.ends_with(&[SPEC_END]) {
                out.push(chars[i]);
                i += 1;
                continue;
            }
            if out.last() == Some(&SPEC_END) {
                continue;
            }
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
            if !c.is_ascii_alphabetic() {
                return None;
            }
            let q = at + 1;
            let is_p = matches!(chars.get(q), Some('\'') | Some('\u{2032}'));
            if !is_p || !boundary_before(chars, at) {
                return None;
            }
            match chars.get(q + 1) {
                // A call or a second prime belongs to another lane.
                Some('(' | '\'' | '\u{2032}') => None,
                Some(n) if n.is_ascii_alphanumeric() => None,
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
            || self.peek().is_some_and(|c| c.is_ascii_alphabetic())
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
                '⁰'..='⁹' => i64::from(c.to_digit(10).expect("digit")),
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
        if c.is_ascii_alphabetic() {
            // One-letter variables, glued or spaced (`xy`, `x y`); a known
            // function word is another lane's or a refusal.
            let rest: String = self.s[self.at..].iter().collect();
            for w in ["sin", "cos", "tan", "sec", "csc", "cot", "log", "sqrt", "exp", "abs", "lim"] {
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
            Ast::Neg(a) | Ast::Ln(a) | Ast::Pow(a, _) => stack.push((a, depth + 1)),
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
    }
}

fn ast_contains_atom(ast: &Ast) -> bool {
    match ast {
        Ast::Deriv { .. } | Ast::Prime { .. } | Ast::Diff { .. } => true,
        Ast::Neg(a) | Ast::Ln(a) | Ast::Pow(a, _) => ast_contains_atom(a),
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
        Ast::Neg(a) | Ast::Pow(a, _) => ast_contains_ln(a),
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
        Ast::Neg(a) | Ast::Pow(a, _) => ast_has_var_ln(a),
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
        Ast::Neg(a) | Ast::Ln(a) | Ast::Pow(a, _) => collect_vars(a, vars),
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
        Ast::Neg(a) | Ast::Ln(a) | Ast::Pow(a, _) => collect_inds(a, inds),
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
        Ast::Neg(a) | Ast::Ln(a) | Ast::Pow(a, _) => collect_prime_deps(a, deps),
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
        Ast::Neg(_) | Ast::Add(_, _) | Ast::Sub(_, _) => {
            Ok(RatFun::atom(Atom::Ln(render_ast(ast))))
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
        Ast::Ln(u) => expand_ln(u),
        Ast::Exp(u, w) => {
            if let Some(q) = const_rational(w) {
                if q.denom() == 1 {
                    let n = i32::try_from(q.numer()).map_err(|_| StepError::Overflow)?;
                    if n.unsigned_abs() > 16 {
                        return Err(StepError::UnsupportedImplicit);
                    }
                    return to_rat(u)?.pow(n);
                }
                return Ok(RatFun::atom(Atom::Pow(render_ast(ast))));
            }
            if matches!(u.as_ref(), Ast::Eu) {
                return Ok(RatFun::atom(Atom::Pow(render_ast(ast))));
            }
            Ok(RatFun::atom(Atom::Pow(render_ast(ast))))
        }
    }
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
        Ast::Exp(u, w) => {
            let whole = to_rat(ast)?;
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

/// The elimination letter: smallest positive degree in the polynomial,
/// ties to the last letter written.
fn choose_elim(vars: &[char], num: &Poly) -> Option<char> {
    let mut best: Option<(u32, char)> = None;
    for v in vars {
        let deg = num.degree_in(&Atom::Var(*v));
        if deg == 0 {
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
    let f = to_rat(&f_ast).ok()?;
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

fn render_ratfun(v: &RatFun) -> String {
    let one = Poly::constant(Rational::ONE);
    if v.den == one {
        render_poly(&v.num)
    } else if v.num.is_zero() {
        "0".into()
    } else {
        format!("({})/({})", render_poly(&v.num), render_poly(&v.den))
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
    rational_map: &BTreeMap<char, Rational>,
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
                Atom::Pi => RatFun::atom(Atom::Pi),
                Atom::Eu => RatFun::atom(Atom::Eu),
                Atom::Ln(key) => {
                    let arg = parse_ast(key)?;
                    let mut vars = Vec::new();
                    collect_vars(&arg, &mut vars);
                    if vars.iter().all(|v| rational_map.contains_key(v)) {
                        expand_ln(&subst_ast_rational(&arg, rational_map))?
                    } else if vars.iter().any(|v| map.contains_key(v)) {
                        return Err(StepError::UnsupportedImplicit);
                    } else {
                        RatFun::atom(Atom::Ln(key.clone()))
                    }
                }
                Atom::Pow(key) => {
                    let arg = parse_ast(key)?;
                    let mut vars = Vec::new();
                    collect_vars(&arg, &mut vars);
                    if vars.iter().all(|v| rational_map.contains_key(v)) {
                        to_rat(&subst_ast_rational(&arg, rational_map))?
                    } else if vars.iter().any(|v| map.contains_key(v)) {
                        return Err(StepError::UnsupportedImplicit);
                    } else {
                        RatFun::atom(Atom::Pow(key.clone()))
                    }
                }
            };
            term = term.mul(&base.pow(i32::try_from(*exp).map_err(|_| StepError::Overflow)?)?)?;
        }
        out = out.add(&term)?;
    }
    Ok(out)
}

fn subst_ratfun(
    value: &RatFun,
    map: &BTreeMap<char, RatFun>,
    rational_map: &BTreeMap<char, Rational>,
) -> Result<RatFun, StepError> {
    let num = subst_poly_ratfun(&value.num, map, rational_map)?;
    let den = subst_poly_ratfun(&value.den, map, rational_map)?;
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
    subst_ratfun(value, &ratfun_map, map)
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
            Ast::Neg(a) | Ast::Pow(a, _) => check(a),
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
        return Some(ImplicitEvidence {
            at: point.iter().map(|(k, v)| (*k, *v)).collect(),
            expected: render_linear(&ev),
            claimed: render_linear(&cl),
        });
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
            && !matches!(chars.get(i + 1), Some('(') | Some('\'') | Some('\u{2032}'))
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
                    if it.next().is_some() || !c.is_ascii_alphabetic() {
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
                    Spec::Diff { .. } => return None,
                },
                value,
            ));
        }
    }
    let mut it = lhs_t.chars().filter(|c| !c.is_whitespace());
    let c = it.next()?;
    if it.next().is_some() || !c.is_ascii_alphabetic() {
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

/// Stated numbers found anywhere in the box: the relation line and every
/// assignment or point line, with conflicts named so a substitution that
/// needs a conflicted letter stays grey.
pub struct ImplicitScope {
    relation: Option<usize>,
    relation_vars: Vec<char>,
    assigns: BTreeMap<AssignKey, (RatFun, usize)>,
    conflicts: BTreeSet<AssignKey>,
    assignment_lines: BTreeSet<usize>,
}

impl ImplicitScope {
    pub fn new(lines: &[&str]) -> Self {
        let mut relation = None;
        let mut relation_vars = Vec::new();
        for (i, line) in lines.iter().enumerate() {
            if let Some(rel) = parse_relation_op(line) {
                let starts_lane = lines[i + 1..]
                    .iter()
                    .any(|l| is_differentiated_line(l) || is_missing_factor_line(&rel, l));
                if starts_lane {
                    relation = Some(i);
                    relation_vars = rel.vars.clone();
                    break;
                }
            }
        }
        let mut assigns: BTreeMap<AssignKey, (RatFun, usize)> = BTreeMap::new();
        let mut conflicts = BTreeSet::new();
        let mut assignment_lines = BTreeSet::new();
        for (i, line) in lines.iter().enumerate() {
            if Some(i) == relation {
                continue;
            }
            let Some(found) = parse_assignment_line(line, &relation_vars) else {
                continue;
            };
            assignment_lines.insert(i);
            for (key, value) in found {
                match assigns.get(&key) {
                    None => {
                        assigns.insert(key, (value, i));
                    }
                    Some((old, _)) => {
                        let same = old.equal(&value).unwrap_or(false);
                        if !same {
                            conflicts.insert(key);
                        }
                    }
                }
            }
        }
        ImplicitScope {
            relation,
            relation_vars,
            assigns,
            conflicts,
            assignment_lines,
        }
    }

    pub fn relation_index(&self) -> Option<usize> {
        self.relation
    }

    pub fn is_assignment_at(&self, line_index: usize) -> bool {
        self.assignment_lines.contains(&line_index)
    }

    /// Assignments for one claim line: its own embedded point and the
    /// box's stated numbers (never the claim line's own assignment, which
    /// would prove itself), each with the line it came from.
    fn assignments_for(
        &self,
        current_idx: usize,
        embedded: &[(AssignKey, RatFun)],
    ) -> Vec<(AssignKey, RatFun, usize)> {
        let mut out: Vec<(AssignKey, RatFun, usize)> = Vec::new();
        for key in self.conflicts.iter() {
            let _ = key;
        }
        for (key, (value, line_idx)) in &self.assigns {
            // Only numbers stated before this line count: a later line is
            // a claim to be judged, never evidence for an earlier one.
            if *line_idx >= current_idx || self.conflicts.contains(key) {
                continue;
            }
            out.push((*key, value.clone(), *line_idx));
        }
        for (key, value) in embedded {
            out.push((*key, value.clone(), current_idx));
        }
        out
    }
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
    rational_map: &BTreeMap<char, Rational>,
) -> Result<Linear, StepError> {
    let mut terms = BTreeMap::new();
    for (id, coeff) in &lin.terms {
        terms.insert(*id, subst_ratfun(coeff, map, rational_map)?);
    }
    Ok(Linear {
        constant: subst_ratfun(&lin.constant, map, rational_map)?,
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
}

pub enum ImplicitVerdictKind {
    Right,
    DomainOnly(Box<ImplicitEvidence>),
    Wrong(Box<ImplicitEvidence>),
}

fn derivation_step_inner(
    scope: &ImplicitScope,
    rel: Option<Relation>,
    previous: Option<&str>,
    previous_is_relation: bool,
    current: &str,
    current_idx: usize,
) -> Option<Result<ImplicitVerdict, StepError>> {
    // Lines another lane owns outright stay with that lane.
    for w in ["sin", "cos", "tan", "sec", "csc", "cot", "sqrt", "log("] {
        if current.contains(w) {
            return None;
        }
    }
    let rel_vars: Vec<char> = rel
        .as_ref()
        .map_or_else(|| scope.relation_vars.clone(), |r| r.vars.clone());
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
                Ast::Neg(a) | Ast::Ln(a) | Ast::Pow(a, _) => scan(a, deriv, diff),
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
    if curr_has_deriv && previous_is_relation {
        if let Some(rel) = &rel {
            let explicit = |dep_side: &Ast, other_side: &Ast| -> bool {
                let Ast::Var(dep) = dep_side else {
                    return false;
                };
                let mut vs = Vec::new();
                collect_vars(other_side, &mut vs);
                vs.len() == 1 && vs[0] != *dep && Some(vs[0]) == ind
            };
            let has_log_or_pow = rel.f_num.terms.keys().any(|m| {
                m.keys()
                    .any(|a| matches!(a, Atom::Ln(_) | Atom::Pow(_)))
            });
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
                                        let points = relation_points(rel);
                                        if let Some(ev) =
                                            domain_witness(&points, &rel.f_ast, &f_curr)
                                        {
                                            Ok(ImplicitVerdict {
                                                kind: ImplicitVerdictKind::DomainOnly(ev),
                                                used: Vec::new(),
                                            })
                                        } else {
                                            Ok(ImplicitVerdict {
                                                kind: ImplicitVerdictKind::Right,
                                                used: Vec::new(),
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
            let points = relation_points(rel);
            if let Some(ev) = domain_witness(&points, &dom_ast, &f_curr) {
                return Some(Ok(ImplicitVerdict {
                    kind: ImplicitVerdictKind::DomainOnly(ev),
                    used: Vec::new(),
                }));
            }
        }
        return Some(Ok(ImplicitVerdict {
            kind: ImplicitVerdictKind::Right,
            used: Vec::new(),
        }));
    }
    // Substituting stated numbers into the proven differentiated line
    // (or straight into the differentiated relation): a value claim.
    // Only attempted when numbers were actually stated for this line.
    {
        let stated = scope.assignments_for(current_idx, &embedded);
        if !stated.is_empty() {
            // Both the previous proven line and the differentiated
            // relation itself are candidate bases: the previous line may
            // be a stated number (`dr/dt = 2`), through which the value
            // claim still proves from the differentiated relation.
            let bases: Vec<Linear> = [prev_linear.clone(), d_rel_lin.clone()]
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
            let subst_both = |lin: &Linear| -> Result<Linear, StepError> {
                let s = linear_subst_ratfun(lin, &var_map, &rational_map)?;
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
                            if subst_wrong.is_none() {
                                subst_wrong = Some(ImplicitVerdict {
                                    kind: ImplicitVerdictKind::Wrong(Box::new(ImplicitEvidence {
                                        at,
                                        expected: truncate_evidence(render_ratfun(&val_b)),
                                        claimed: truncate_evidence(render_ratfun(&val_c)),
                                    })),
                                    used,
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
    let witness_ok = previous_is_relation || curr_has_diff || !curr_atom_free;
    if witness_ok {
        if let (Some(expected), Some(rel)) = (&witness_expected, &rel) {
            let points = relation_points(rel);
        for point in &points {
            if !defined_at(&f_curr, point) {
                continue;
            }
            if let Some(ev) = witness_at_point(expected, &curr_linear, point) {
                return Some(Ok(ImplicitVerdict {
                    kind: ImplicitVerdictKind::Wrong(Box::new(ev)),
                    used: Vec::new(),
                }));
            }
        }
        if any_no && !points.is_empty() {
            let at: Vec<(char, Rational)> = points[0]
                .iter()
                .map(|(k, v)| (*k, *v))
                .collect();
            return Some(Ok(ImplicitVerdict {
                kind: ImplicitVerdictKind::Wrong(Box::new(ImplicitEvidence {
                    at,
                    expected: truncate_evidence(render_linear(expected)),
                    claimed: truncate_evidence(render_linear(&curr_linear)),
                })),
                used: Vec::new(),
            }));
            }
        }
    }
    Some(Err(StepError::UnsupportedImplicit))
}

/// Judges one differentiated line in a derivation, fresh (never through
/// the pair cache: the verdict depends on the relation line and on any
/// stated-number lines, which the caller lists in `with_deps`).
pub fn derivation_step(
    scope: &ImplicitScope,
    relation_text: &str,
    previous: Option<&str>,
    current: &str,
    current_idx: usize,
) -> Option<Result<ImplicitVerdict, StepError>> {
    let rel = parse_relation_op(relation_text)?;
    let previous_is_relation = previous.is_some_and(|p| p == relation_text);
    derivation_step_inner(scope, Some(rel), previous, previous_is_relation, current, current_idx)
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
    )?;
    Some(verdict.map(|v| match v.kind {
        ImplicitVerdictKind::Right | ImplicitVerdictKind::DomainOnly(_) => Step::Right,
        ImplicitVerdictKind::Wrong(evidence) => Step::Wrong {
            counterexample: Counterexample::implicit(*evidence),
        },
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
        let verdict = derivation_step_inner(&scope, Some(rel), Some(lines[0]), true, lines[1], 1)
            .expect("this lane claims the step")
            .expect("the step is decidable");
        assert!(matches!(verdict.kind, ImplicitVerdictKind::Right));
    }
}







