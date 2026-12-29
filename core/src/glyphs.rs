//! Which pen strokes drew which characters of a line that was read.
//!
//! The reader says what a whole line reads, not where each character is.
//! Written from the checker's text alone this module decides, fail-closed,
//! which strokes drew a given stretch of the line. The text is parsed into
//! ink tokens with the checker's own scoping (a superscript binds one
//! token or a group, a stacked fraction's denominator is one factor, a
//! root's body is the group under its vinculum), and then every stroke
//! must be accounted for exactly once by a token whose stroke count and
//! shape fit and whose place fits the structure: sequence neighbours run
//! left to right and only touch, a superscript sits up and to the right
//! of its base, numerator ink is above the bar and denominator ink below
//! it, the bar spans both, and so on. The search keeps at most two
//! complete assignments; unless exactly one exists the answer is None,
//! so a mark on the wrong character is impossible by construction: where
//! the strokes could belong to two readings, or fewer or more strokes
//! are present than the tokens can take, nothing is returned at all.
//!
//! Characters the checker writes but a pen never draws that way are
//! syntax, not ink: `^`, `_`, script braces, the spaced `*`/`·` product
//! marks, and parentheses the transcript itself inserted around scripts
//! and fractions (those tokens may take no stroke). `sqrt(...)`, `pi` and
//! `inf` are written as the root sign with its vinculum, `π` and `∞`, so
//! they are single tokens spanning their words. A `/` may be an inline
//! slash or a stacked bar; the stroke's shape and the ink above and
//! below it decide, and both readings are searched.
use crate::draw::Rect;
use std::ops::Range;

/// A level stroke, as in a minus or each half of an equals sign.
fn flat(b: &Rect) -> bool {
    b.w >= 2.5 * b.h.max(1.0)
}

fn tall(b: &Rect) -> bool {
    b.h >= 1.3 * b.w.max(0.5)
}

fn cx(b: &Rect) -> f32 {
    b.x + b.w / 2.0
}

fn cy(b: &Rect) -> f32 {
    b.y + b.h / 2.0
}

fn overlap_x(a: &Rect, b: &Rect) -> f32 {
    (a.right().min(b.right()) - a.x.max(b.x)).max(0.0)
}

fn overlap_y(a: &Rect, b: &Rect) -> f32 {
    (a.bottom().min(b.bottom()) - a.y.max(b.y)).max(0.0)
}

/// What one token is written as, for its count and shape checks.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Ch(char),
    Greek(char),
    Minus,
    Plus,
    Times,
    Divide,
    Equals,
    Slash,
    Bar,
    Root,
    Le,
    Ge,
    Ne,
    Lt,
    Gt,
    Arrow,
    Delim(char),
    Dot,
    Comma,
    Colon,
    Semi,
    Bang,
    Percent,
    Degree,
    Prime,
    Pi,
    Inf,
    Int,
    Sum,
    AbsBars,
    Approx,
}

#[derive(Clone, Copy, Debug)]
struct Form {
    kind: Kind,
    min: u8,
    max: u8,
}

#[derive(Clone, Debug)]
struct Tok {
    start: usize,
    end: usize,
    forms: Vec<Form>,
}

/// A place relation between tokens. `cond` ties a relation to one form
/// of a token (form 0 of a slash/bar token is the bar, form 1 the slash).
#[derive(Clone, Debug)]
enum Cons {
    After { a: usize, b: usize, seq: bool, cond: Option<(usize, usize)> },
    Above { a: usize, b: usize, cond: Option<(usize, usize)> },
    Below { a: usize, b: usize, cond: Option<(usize, usize)> },
    ScriptAbove(usize, usize),
    ScriptBelow(usize, usize),
    Under { a: usize, word: Vec<usize> },
    BarSpans { bar: usize, num: Vec<usize>, den: Vec<usize> },
    RootBody { body: usize, root: usize },
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Cls {
    Ord,
    Bin,
    Rel,
    Tight,
    Prefix,
    Punct,
    Unit,
    Text,
    Big,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Script {
    Sup,
    Sub,
    LogSub,
}

struct Item {
    toks: Vec<usize>,
    cls: Cls,
}

fn superscript_digit(c: char) -> Option<char> {
    Some(match c {
        '⁰' => '0',
        '¹' => '1',
        '²' => '2',
        '³' => '3',
        '⁴' => '4',
        '⁵' => '5',
        '⁶' => '6',
        '⁷' => '7',
        '⁸' => '8',
        '⁹' => '9',
        _ => return None,
    })
}

fn subscript_digit(c: char) -> Option<char> {
    Some(match c {
        '₀' => '0',
        '₁' => '1',
        '₂' => '2',
        '₃' => '3',
        '₄' => '4',
        '₅' => '5',
        '₆' => '6',
        '₇' => '7',
        '₈' => '8',
        '₉' => '9',
        _ => return None,
    })
}

const FUNCTIONS: &[&str] = &["sin", "cos", "tan", "sec", "csc", "cot", "ln", "exp", "log", "asin", "acos", "atan", "arcsin", "arccos", "arctan"];
const UNITS: &[&str] = &["cm", "mm", "km", "dm", "nm", "ms", "kg", "mg", "ml", "min", "hz", "khz", "mhz", "pa", "kpa", "mpa", "kj", "kw", "rad"];

struct Parser {
    s: Vec<(usize, char)>,
    len: usize,
    at: usize,
    depth: usize,
    toks: Vec<Tok>,
    cons: Vec<Cons>,
    /// Where each part of the line itself begins, as tokens in order.
    starts: Vec<usize>,
}

impl Parser {
    fn peek(&self) -> Option<char> {
        self.s.get(self.at).map(|&(_, c)| c)
    }

    fn peek_at(&self, k: usize) -> Option<char> {
        self.s.get(self.at + k).map(|&(_, c)| c)
    }

    fn byte_end(&self, at: usize) -> usize {
        self.s.get(at + 1).map_or(self.len, |&(b, _)| b)
    }

    fn skip_ws(&mut self) {
        while self.peek().is_some_and(|c| c.is_whitespace()) {
            self.at += 1;
        }
    }

    fn enter(&mut self) -> Option<()> {
        self.depth += 1;
        (self.depth <= 24).then_some(())
    }

    fn leave(&mut self) {
        self.depth -= 1;
    }

    fn tok(&mut self, start: usize, end: usize, kind: Kind, min: u8, max: u8) -> usize {
        self.toks.push(Tok { start, end, forms: vec![Form { kind, min, max }] });
        self.toks.len() - 1
    }

    fn char_tok(&mut self, at: usize) -> usize {
        let (start, c) = self.s[at];
        let end = self.byte_end(at);
        let (kind, min, max) = char_kind(c);
        self.tok(start, end, kind, min, max)
    }

    fn after_seq(&mut self, a: usize, b: usize) {
        self.cons.push(Cons::After { a, b, seq: true, cond: None });
    }

    fn word(&mut self) -> (usize, usize, String) {
        let start = self.at;
        let mut w = String::new();
        while let Some(c) = self.peek() {
            if c.is_ascii_alphabetic() {
                w.push(c);
                self.at += 1;
            } else {
                break;
            }
        }
        let (lo, hi) = (self.s[start].0, self.byte_end(self.at - 1));
        (lo, hi, w)
    }
}

fn char_kind(c: char) -> (Kind, u8, u8) {
    let range = match c {
        '4' | '5' => (1, 2),
        'i' | 'j' | 't' | 'f' | 'x' | 'y' | 'k' => (1, 2),
        'F' => (1, 3),
        c if c.is_ascii_uppercase() => (1, 2),
        _ => (1, 1),
    };
    (Kind::Ch(c), range.0, range.1)
}

impl Parser {
    fn parse_all(&mut self) -> Option<()> {
        let items = self.seq(&[])?;
        self.link(&items);
        // The digits of a number are in order too.
        for i in &items {
            let number = i.toks.windows(2).all(|w| self.toks[w[0]].end == self.toks[w[1]].start)
                && i.toks.iter().all(|&t| matches!(self.toks[t].forms[0].kind, Kind::Dot | Kind::Ch('0'..='9')));
            if number {
                self.starts.extend(&i.toks);
            } else {
                self.starts.extend(i.toks.iter().min());
            }
        }
        self.skip_ws();
        (self.at >= self.s.len()).then_some(())
    }

    fn link(&mut self, items: &[Item]) {
        for w in items.windows(2) {
            if let (Some(&a), Some(&b)) = (w[1].toks.first(), w[0].toks.last()) {
                self.after_seq(a, b);
            }
        }
    }

    fn link_toks(&mut self, toks: &[usize]) {
        for w in toks.windows(2) {
            self.after_seq(w[1], w[0]);
        }
    }

    fn flatten(items: &[Item]) -> Vec<usize> {
        items.iter().flat_map(|i| i.toks.iter().copied()).collect()
    }

    /// A relation at the cursor: Some(Some(item)) when there is one,
    /// Some(None) when there is not, None when the text is refused.
    fn relation_item(&mut self) -> Option<Option<Item>> {
        let (kind, n, min, max): (Kind, usize, u8, u8) = match (self.peek()?, self.peek_at(1)) {
            ('<', Some('=')) => (Kind::Le, 2, 1, 2),
            ('>', Some('=')) => (Kind::Ge, 2, 1, 2),
            ('!', Some('=')) => (Kind::Ne, 2, 1, 2),
            ('-', Some('>')) => (Kind::Arrow, 2, 1, 2),
            (':', Some('=')) => return None,
            _ => match self.peek()? {
                '=' => (Kind::Equals, 1, 2, 2),
                '<' => (Kind::Lt, 1, 1, 1),
                '>' => (Kind::Gt, 1, 1, 1),
                '≤' => (Kind::Le, 1, 1, 2),
                '≥' => (Kind::Ge, 1, 1, 2),
                '≠' => (Kind::Ne, 1, 1, 2),
                '→' => (Kind::Arrow, 1, 1, 2),
                '≈' => (Kind::Approx, 1, 1, 2),
                _ => return Some(None),
            },
        };
        let start = self.s[self.at].0;
        self.at += n;
        let end = self.byte_end(self.at - 1);
        let t = self.tok(start, end, kind, min, max);
        Some(Some(Item { toks: vec![t], cls: if kind == Kind::Equals || matches!(kind, Kind::Le | Kind::Ge | Kind::Ne | Kind::Lt | Kind::Gt | Kind::Arrow | Kind::Approx) { Cls::Rel } else { Cls::Bin } }))
    }

    fn relation_ahead(&self) -> bool {
        matches!((self.peek(), self.peek_at(1)), (Some('<'), Some('=')) | (Some('>'), Some('=')) | (Some('!'), Some('=')) | (Some('-'), Some('>')))
            || matches!(self.peek(), Some('=' | '<' | '>' | '≤' | '≥' | '≠' | '→' | '≈'))
    }

    fn seq(&mut self, stops: &[char]) -> Option<Vec<Item>> {
        self.enter()?;
        let out = self.seq_inner(stops);
        self.leave();
        out
    }

    fn seq_inner(&mut self, stops: &[char]) -> Option<Vec<Item>> {
        let mut items: Vec<Item> = Vec::new();
        let mut operand = true;
        loop {
            self.skip_ws();
            let Some(c) = self.peek() else { break };
            if stops.contains(&c) {
                break;
            }
            if matches!(c, ')' | ']' | '}') {
                return None;
            }
            if !operand {
                if let Some(item) = self.relation_item()? {
                    items.push(item);
                    operand = true;
                    continue;
                }
                match c {
                    '+' => {
                        let (s, e) = (self.s[self.at].0, self.byte_end(self.at));
                        self.at += 1;
                        let t = self.tok(s, e, Kind::Plus, 2, 2);
                        items.push(Item { toks: vec![t], cls: Cls::Bin });
                        operand = true;
                    }
                    '-' | '−' | '–' => {
                        let t = self.char_tok(self.at);
                        self.at += 1;
                        let start = self.toks[t].start;
                        let end = self.toks[t].end;
                        self.toks[t] = Tok { start, end, forms: vec![Form { kind: Kind::Minus, min: 1, max: 1 }] };
                        items.push(Item { toks: vec![t], cls: Cls::Bin });
                        operand = true;
                    }
                    '×' => {
                        let (s, e) = (self.s[self.at].0, self.byte_end(self.at));
                        self.at += 1;
                        let t = self.tok(s, e, Kind::Times, 2, 2);
                        items.push(Item { toks: vec![t], cls: Cls::Bin });
                        operand = true;
                    }
                    '*' | '·' => {
                        self.at += 1;
                        items.push(Item { toks: Vec::new(), cls: Cls::Bin });
                        operand = true;
                    }
                    '÷' => {
                        let (s, e) = (self.s[self.at].0, self.byte_end(self.at));
                        self.at += 1;
                        let t = self.tok(s, e, Kind::Divide, 2, 3);
                        items.push(Item { toks: vec![t], cls: Cls::Bin });
                        operand = true;
                    }
                    '/' => {
                        self.fraction(&mut items)?;
                        operand = false;
                    }
                    ',' | ';' | ':' => {
                        let at = self.at;
                        let (s, e) = (self.s[at].0, self.byte_end(at));
                        self.at += 1;
                        let (kind, lo, hi) = match c {
                            ',' => (Kind::Comma, 1, 1),
                            ';' => (Kind::Semi, 1, 2),
                            _ => (Kind::Colon, 2, 2),
                        };
                        let t = self.tok(s, e, kind, lo, hi);
                        items.push(Item { toks: vec![t], cls: Cls::Punct });
                        operand = true;
                    }
                    _ => {
                        let (toks, cls, _) = self.factor()?;
                        items.push(Item { toks, cls });
                        operand = false;
                    }
                }
            } else {
                match c {
                    '+' => {
                        let (s, e) = (self.s[self.at].0, self.byte_end(self.at));
                        self.at += 1;
                        let t = self.tok(s, e, Kind::Plus, 2, 2);
                        items.push(Item { toks: vec![t], cls: Cls::Tight });
                    }
                    '-' | '−' | '–' => {
                        let (s, e) = (self.s[self.at].0, self.byte_end(self.at));
                        self.at += 1;
                        let t = self.tok(s, e, Kind::Minus, 1, 1);
                        items.push(Item { toks: vec![t], cls: Cls::Tight });
                    }
                    '*' | '×' | '·' | '÷' | '/' => return None,
                    _ => {
                        if self.relation_ahead() {
                            return None;
                        }
                        let (toks, cls, _) = self.factor()?;
                        items.push(Item { toks, cls });
                        operand = false;
                    }
                }
            }
        }
        Some(items)
    }

    /// `/` after the items so far: the numerator is what the checker
    /// pops (ordinary, tight and unit items since the last operator),
    /// the denominator is one factor with its optional sign.
    fn fraction(&mut self, items: &mut Vec<Item>) -> Option<()> {
        let (s, e) = (self.s[self.at].0, self.byte_end(self.at));
        self.at += 1;
        let mut popped: Vec<Item> = Vec::new();
        while matches!(items.last().map(|i| i.cls), Some(Cls::Ord | Cls::Tight | Cls::Unit)) {
            popped.push(items.pop()?);
        }
        if popped.is_empty() {
            return None;
        }
        popped.reverse();
        self.link(&popped);
        self.skip_ws();
        let mut den: Vec<usize> = Vec::new();
        match self.peek() {
            Some('+') => {
                let t = self.char_tok(self.at);
                self.at += 1;
                let (a, b) = (self.toks[t].start, self.toks[t].end);
                self.toks[t] = Tok { start: a, end: b, forms: vec![Form { kind: Kind::Plus, min: 2, max: 2 }] };
                den.push(t);
            }
            Some('-' | '−' | '–') => {
                let (a, b) = (self.s[self.at].0, self.byte_end(self.at));
                self.at += 1;
                den.push(self.tok(a, b, Kind::Minus, 1, 1));
            }
            _ => {}
        }
        let (den_toks, den_cls, bare) = self.factor()?;
        // `d/dx` written across the line is one operator shape, not a
        // fraction of d over dx: a lone d, a slash, d and a variable.
        let num0 = Self::flatten(&popped);
        let is_ch = |t: usize, want: char| {
            self.toks[t].forms.iter().any(|f| f.kind == Kind::Ch(want))
        };
        let is_var = |t: usize| {
            self.toks[t]
                .forms
                .iter()
                .any(|f| matches!(f.kind, Kind::Ch(c) if c.is_ascii_alphabetic()))
        };
        let is_deriv = den.is_empty()
            && num0.len() == 1
            && is_ch(num0[0], 'd')
            && den_toks.len() == 2
            && is_ch(den_toks[0], 'd')
            && is_var(den_toks[1]);
        if is_deriv {
            let slash = self.tok(s, e, Kind::Slash, 1, 1);
            let mut toks = num0;
            toks.push(slash);
            toks.extend(den_toks);
            self.link_toks(&toks);
            items.push(Item { toks, cls: Cls::Ord });
            return Some(());
        }
        if matches!(den_cls, Cls::Prefix | Cls::Big) || (bare && den_cls != Cls::Unit) {
            return None;
        }
        den.extend(den_toks);
        let bar = {
            let id = self.toks.len();
            self.toks.push(Tok { start: s, end: e, forms: vec![Form { kind: Kind::Bar, min: 1, max: 1 }, Form { kind: Kind::Slash, min: 1, max: 1 }] });
            id
        };
        let num = Self::flatten(&popped);
        for &t in &num {
            self.cons.push(Cons::Above { a: t, b: bar, cond: Some((bar, 0)) });
        }
        for &t in &den {
            self.cons.push(Cons::Below { a: t, b: bar, cond: Some((bar, 0)) });
        }
        self.cons.push(Cons::BarSpans { bar, num: num.clone(), den: den.clone() });
        if let Some(&last) = num.last() {
            self.cons.push(Cons::After { a: bar, b: last, seq: false, cond: Some((bar, 1)) });
        }
        if let Some(&first) = den.first() {
            self.cons.push(Cons::After { a: first, b: bar, seq: false, cond: Some((bar, 1)) });
        }
        let mut toks = num;
        toks.push(bar);
        toks.extend(den);
        items.push(Item { toks, cls: Cls::Ord });
        Some(())
    }

    /// One factor with its scripts and tight postfix marks. Returns the
    /// tokens, the class, and whether it was a bare multi-letter word.
    fn factor(&mut self) -> Option<(Vec<usize>, Cls, bool)> {
        self.enter()?;
        let out = self.factor_inner();
        self.leave();
        out
    }

    fn factor_inner(&mut self) -> Option<(Vec<usize>, Cls, bool)> {
        let (mut toks, cls, head, mut bare) = self.primary()?;
        loop {
            let save = self.at;
            self.skip_ws();
            match self.peek() {
                Some('^') => {
                    self.at += 1;
                    let sub = self.script_operand(Script::Sup)?;
                    for &t in &sub {
                        self.cons.push(Cons::ScriptAbove(t, head));
                    }
                    toks.extend(sub);
                    bare = false;
                }
                Some('_') => {
                    self.at += 1;
                    let sub = self.script_operand(Script::Sub)?;
                    for &t in &sub {
                        self.cons.push(Cons::ScriptBelow(t, head));
                    }
                    toks.extend(sub);
                    bare = false;
                }
                Some('\'') | Some('′') => {
                    while matches!(self.peek(), Some('\'') | Some('′')) {
                        let (s, e) = (self.s[self.at].0, self.byte_end(self.at));
                        self.at += 1;
                        let t = self.tok(s, e, Kind::Prime, 1, 1);
                        self.cons.push(Cons::ScriptAbove(t, head));
                        toks.push(t);
                    }
                    bare = false;
                }
                Some('!') if self.peek_at(1) != Some('=') => {
                    let at = self.at;
                    let (s, e) = (self.s[at].0, self.byte_end(at));
                    self.at += 1;
                    let t = self.tok(s, e, Kind::Bang, 1, 2);
                    if let Some(&last) = toks.last() {
                        self.after_seq(t, last);
                    }
                    toks.push(t);
                    bare = false;
                }
                Some('%') | Some('°') => {
                    let c = self.peek()?;
                    let at = self.at;
                    let (s, e) = (self.s[at].0, self.byte_end(at));
                    self.at += 1;
                    let t = self.tok(s, e, if c == '%' { Kind::Percent } else { Kind::Degree }, 1, if c == '%' { 3 } else { 1 });
                    if let Some(&last) = toks.last() {
                        self.after_seq(t, last);
                    }
                    toks.push(t);
                    bare = false;
                }
                Some(c) if superscript_digit(c).is_some() => {
                    let mut run = Vec::new();
                    while let Some(d) = self.peek().and_then(superscript_digit) {
                        let at = self.at;
                        let (s, e) = (self.s[at].0, self.byte_end(at));
                        self.at += 1;
                        let t = self.tok(s, e, Kind::Ch(d), 1, 1);
                        self.cons.push(Cons::ScriptAbove(t, head));
                        run.push(t);
                    }
                    self.link_toks(&run);
                    toks.extend(run);
                    bare = false;
                }
                Some(c) if subscript_digit(c).is_some() => {
                    let mut n = 0;
                    while let Some(d) = self.peek().and_then(subscript_digit) {
                        let at = self.at;
                        let (s, e) = (self.s[at].0, self.byte_end(at));
                        self.at += 1;
                        let t = self.tok(s, e, Kind::Ch(d), 1, 1);
                        self.cons.push(Cons::ScriptBelow(t, head));
                        toks.push(t);
                        n += 1;
                    }
                    if n > 1 {
                        return None;
                    }
                    bare = false;
                }
                _ => {
                    self.at = save;
                    break;
                }
            }
        }
        Some((toks, cls, bare))
    }

    fn script_operand(&mut self, kind: Script) -> Option<Vec<usize>> {
        self.skip_ws();
        match self.peek()? {
            '{' => {
                self.at += 1;
                let items = self.seq(&['}'])?;
                self.link(&items);
                if self.peek() != Some('}') {
                    return None;
                }
                self.at += 1;
                Some(Self::flatten(&items))
            }
            '(' | '[' => {
                let (toks, _) = self.delimited()?;
                Some(toks)
            }
            '+' => {
                let (s, e) = (self.s[self.at].0, self.byte_end(self.at));
                self.at += 1;
                let t = self.tok(s, e, Kind::Plus, 2, 2);
                let mut out = vec![t];
                out.extend(self.script_term(kind)?);
                Some(out)
            }
            '-' | '−' | '–' => {
                let (s, e) = (self.s[self.at].0, self.byte_end(self.at));
                self.at += 1;
                let t = self.tok(s, e, Kind::Minus, 1, 1);
                let mut out = vec![t];
                out.extend(self.script_term(kind)?);
                Some(out)
            }
            _ => self.script_term(kind),
        }
    }

    fn script_term(&mut self, kind: Script) -> Option<Vec<usize>> {
        self.skip_ws();
        let c = self.peek()?;
        match c {
            '0'..='9' | '.' => {
                let toks = self.number_toks()?;
                if kind == Script::Sub && toks.iter().filter(|&&t| matches!(self.toks[t].forms[0].kind, Kind::Ch(d) if d.is_ascii_digit())).count() > 1 {
                    return None;
                }
                Some(toks)
            }
            'π' => {
                let (s, e) = (self.s[self.at].0, self.byte_end(self.at));
                self.at += 1;
                Some(vec![self.tok(s, e, Kind::Pi, 1, 3)])
            }
            '∞' => {
                let (s, e) = (self.s[self.at].0, self.byte_end(self.at));
                self.at += 1;
                Some(vec![self.tok(s, e, Kind::Inf, 1, 2)])
            }
            c if c.is_ascii_alphabetic() => {
                let (lo, hi, w) = self.word();
                match w.as_str() {
                    "pi" => Some(vec![self.tok(lo, hi, Kind::Pi, 1, 3)]),
                    "inf" | "infinity" => Some(vec![self.tok(lo, hi, Kind::Inf, 1, 2)]),
                    _ if w.chars().count() == 1 => Some(vec![self.tok(lo, hi, Kind::Ch(w.chars().next()?), 1, if w == "i" || w == "x" || w == "t" { 2 } else if w == "F" { 3 } else { 1 })]),
                    _ => None,
                }
            }
            c if superscript_digit(c).is_some() || subscript_digit(c).is_some() => {
                let mut out = Vec::new();
                let mut n = 0;
                while let Some(d) = self.peek().and_then(|c| superscript_digit(c).or_else(|| subscript_digit(c))) {
                    let at = self.at;
                    let (s, e) = (self.s[at].0, self.byte_end(at));
                    self.at += 1;
                    out.push(self.tok(s, e, Kind::Ch(d), 1, 1));
                    n += 1;
                }
                if kind == Script::Sub && n > 1 {
                    return None;
                }
                Some(out)
            }
            _ => {
                let (toks, _, _, _) = self.primary()?;
                Some(toks)
            }
        }
    }

    fn number_toks(&mut self) -> Option<Vec<usize>> {
        let mut out = Vec::new();
        let mut dot_seen = false;
        let mut digits = 0;
        while let Some(c) = self.peek() {
            match c {
                '0'..='9' => {
                    let t = self.char_tok(self.at);
                    self.at += 1;
                    out.push(t);
                    digits += 1;
                }
                '.' if !dot_seen => {
                    dot_seen = true;
                    let at = self.at;
                    let (s, e) = (self.s[at].0, self.byte_end(at));
                    self.at += 1;
                    out.push(self.tok(s, e, Kind::Dot, 1, 1));
                }
                _ => break,
            }
        }
        if digits == 0 {
            return None;
        }
        self.link_toks(&out);
        Some(out)
    }

    /// A bracketed group at the cursor, delimiters included as tokens
    /// that may take no stroke (the transcript inserts some).
    fn delimited(&mut self) -> Option<(Vec<usize>, Vec<usize>)> {
        let open = self.peek()?;
        let close = match open {
            '(' => ')',
            '[' => ']',
            '{' => '}',
            '|' => '|',
            _ => return None,
        };
        let required = matches!(open, '{' | '|');
        let mut toks = Vec::new();
        let at = self.at;
        let (s, e) = (self.s[at].0, self.byte_end(at));
        self.at += 1;
        toks.push(self.tok(s, e, Kind::Delim(open), if required { 1 } else { 0 }, 1));
        let items = self.seq(&[close])?;
        self.link(&items);
        if self.peek() != Some(close) {
            return None;
        }
        let at = self.at;
        let (s, e) = (self.s[at].0, self.byte_end(at));
        self.at += 1;
        let inner = Self::flatten(&items);
        let body: Vec<usize> = inner.clone();
        let open_tok = *toks.first().unwrap();
        if let Some(&first) = inner.first() {
            self.after_seq(first, open_tok);
        }
        toks.extend(inner);
        let close_tok = self.tok(s, e, Kind::Delim(close), if required { 1 } else { 0 }, 1);
        if let Some(&last) = body.last() {
            self.after_seq(close_tok, last);
        }
        toks.push(close_tok);
        Some((toks, body))
    }

    fn root_index(&mut self) -> Option<Vec<usize>> {
        let save = self.at;
        self.skip_ws();
        if self.peek() != Some('[') {
            self.at = save;
            return Some(Vec::new());
        }
        self.at += 1;
        let items = self.seq(&[']'])?;
        self.link(&items);
        if self.peek() != Some(']') {
            return None;
        }
        self.at += 1;
        Some(Self::flatten(&items))
    }

    fn radical_body(&mut self) -> Option<Vec<usize>> {
        self.skip_ws();
        match self.peek()? {
            '(' | '[' => {
                let (toks, _) = self.delimited()?;
                Some(toks)
            }
            '{' => {
                self.at += 1;
                let items = self.seq(&['}'])?;
                self.link(&items);
                if self.peek() != Some('}') {
                    return None;
                }
                self.at += 1;
                Some(Self::flatten(&items))
            }
            _ => {
                let (toks, _, bare) = self.factor()?;
                if bare {
                    return None;
                }
                Some(toks)
            }
        }
    }

    fn radical(&mut self, root: usize, index: Vec<usize>) -> Option<(Vec<usize>, usize, bool)> {
        let body = self.radical_body()?;
        for &t in &index {
            self.cons.push(Cons::Above { a: t, b: root, cond: None });
            self.cons.push(Cons::After { a: root, b: t, seq: false, cond: None });
        }
        if let Some(&first) = body.iter().find(|&&t| self.toks[t].forms.iter().any(|f| f.min > 0)) {
            self.cons.push(Cons::RootBody { body: first, root });
        }
        let mut toks = vec![root];
        toks.extend(index);
        toks.extend(body);
        let head = *toks.last().unwrap_or(&root);
        Some((toks, head, false))
    }

    /// One primary: a group, a number, a word, a symbol or a root.
    /// Returns tokens, class, head token for scripts, and bare-word flag.
    fn primary(&mut self) -> Option<(Vec<usize>, Cls, usize, bool)> {
        self.skip_ws();
        let c = self.peek()?;
        match c {
            '(' | '[' => {
                let (toks, _) = self.delimited()?;
                let head = *toks.last()?;
                Some((toks, Cls::Ord, head, false))
            }
            '{' | '|' => {
                let (toks, _) = self.delimited()?;
                let head = *toks.last()?;
                Some((toks, Cls::Ord, head, false))
            }
            '√' => {
                let at = self.at;
                let (s, e) = (self.s[at].0, self.byte_end(at));
                self.at += 1;
                let root = self.tok(s, e, Kind::Root, 2, 2);
                let index = self.root_index()?;
                let (toks, head, _) = self.radical(root, index)?;
                Some((toks, Cls::Ord, head, false))
            }
            c if superscript_digit(c).is_some() => {
                let mut toks = Vec::new();
                while let Some(d) = self.peek().and_then(superscript_digit) {
                    let at = self.at;
                    let (s, e) = (self.s[at].0, self.byte_end(at));
                    self.at += 1;
                    toks.push(self.tok(s, e, Kind::Ch(d), 1, 1));
                }
                self.link_toks(&toks);
                if self.peek() != Some('√') {
                    return None;
                }
                let at = self.at;
                let (s, e) = (self.s[at].0, self.byte_end(at));
                self.at += 1;
                let root = self.tok(s, e, Kind::Root, 2, 2);
                let (mut body, head, _) = self.radical(root, Vec::new())?;
                toks.push(root);
                toks.append(&mut body);
                Some((toks, Cls::Ord, head, false))
            }
            '0'..='9' | '.' => {
                let toks = self.number_toks()?;
                let head = *toks.last()?;
                Some((toks, Cls::Ord, head, false))
            }
            'π' => {
                let at = self.at;
                let (s, e) = (self.s[at].0, self.byte_end(at));
                self.at += 1;
                let t = self.tok(s, e, Kind::Pi, 1, 3);
                Some((vec![t], Cls::Ord, t, false))
            }
            '∞' => {
                let at = self.at;
                let (s, e) = (self.s[at].0, self.byte_end(at));
                self.at += 1;
                let t = self.tok(s, e, Kind::Inf, 1, 2);
                Some((vec![t], Cls::Ord, t, false))
            }
            '∫' => {
                let at = self.at;
                let (s, e) = (self.s[at].0, self.byte_end(at));
                self.at += 1;
                let t = self.tok(s, e, Kind::Int, 1, 2);
                Some((vec![t], Cls::Big, t, false))
            }
            '∑' => {
                let at = self.at;
                let (s, e) = (self.s[at].0, self.byte_end(at));
                self.at += 1;
                let t = self.tok(s, e, Kind::Sum, 1, 3);
                Some((vec![t], Cls::Big, t, false))
            }
            '\\' => None,
            c if c.is_ascii_alphabetic() => {
                let (lo, hi, w) = self.word();
                self.named(lo, hi, &w)
            }
            c if c.is_alphabetic() => {
                let at = self.at;
                let (s, e) = (self.s[at].0, self.byte_end(at));
                self.at += 1;
                let hi = if c == 'θ' { 2 } else { 1 };
                let t = self.tok(s, e, Kind::Greek(c), 1, hi);
                Some((vec![t], Cls::Ord, t, false))
            }
            _ => None,
        }
    }

    fn named(&mut self, lo: usize, hi: usize, w: &str) -> Option<(Vec<usize>, Cls, usize, bool)> {
        match w {
            "sqrt" => {
                let root = self.tok(lo, hi, Kind::Root, 2, 2);
                let index = self.root_index()?;
                self.skip_ws();
                if !matches!(self.peek(), Some('(') | Some('{')) {
                    return None;
                }
                let (toks, head, _) = self.radical(root, index)?;
                let _ = head;
                let head = *toks.last().unwrap_or(&root);
                Some((toks, Cls::Ord, head, false))
            }
            "pi" => {
                let t = self.tok(lo, hi, Kind::Pi, 1, 3);
                Some((vec![t], Cls::Ord, t, false))
            }
            "inf" | "infinity" => {
                let t = self.tok(lo, hi, Kind::Inf, 1, 2);
                Some((vec![t], Cls::Ord, t, false))
            }
            "int" => {
                let t = self.tok(lo, hi, Kind::Int, 1, 2);
                Some((vec![t], Cls::Big, t, false))
            }
            "sum" => {
                let t = self.tok(lo, hi, Kind::Sum, 1, 3);
                Some((vec![t], Cls::Big, t, false))
            }
            "lim" => {
                let mut toks = Vec::new();
                for (i, ch) in w.char_indices() {
                    let t = self.tok(lo + i, lo + i + ch.len_utf8(), Kind::Ch(ch), 1, if ch == 'i' { 2 } else { 1 });
                    toks.push(t);
                }
                self.link_toks(&toks);
                let head = *toks.last().unwrap();
                let save = self.at;
                self.skip_ws();
                if self.peek() == Some('_') {
                    self.at += 1;
                    let sub = self.script_operand(Script::Sub)?;
                    let word = toks.clone();
                    for &t in &sub {
                        self.cons.push(Cons::Under { a: t, word: word.clone() });
                    }
                    toks.extend(sub);
                } else {
                    self.at = save;
                }
                Some((toks, Cls::Prefix, head, false))
            }
            "log" => {
                let mut toks = Vec::new();
                for (i, ch) in w.char_indices() {
                    let t = self.tok(lo + i, lo + i + ch.len_utf8(), Kind::Ch(ch), 1, 1);
                    toks.push(t);
                }
                self.link_toks(&toks);
                let head = *toks.last().unwrap();
                let save = self.at;
                self.skip_ws();
                let mut bare = true;
                if self.peek() == Some('_') {
                    self.at += 1;
                    let sub = self.script_operand(Script::LogSub)?;
                    for &t in &sub {
                        self.cons.push(Cons::ScriptBelow(t, head));
                    }
                    toks.extend(sub);
                    bare = false;
                } else {
                    self.at = save;
                }
                Some((toks, Cls::Ord, head, bare))
            }
            "abs" => {
                self.skip_ws();
                if self.peek() != Some('(') {
                    return None;
                }
                let (gtoks, _) = self.delimited()?;
                let bars = self.tok(lo, hi, Kind::AbsBars, 2, 2);
                let mut toks = vec![bars];
                toks.extend(gtoks);
                let head = *toks.last().unwrap();
                Some((toks, Cls::Ord, head, false))
            }
            "deg" | "degree" | "degrees" => {
                let t = self.tok(lo, hi, Kind::Degree, 1, 1);
                Some((vec![t], Cls::Tight, t, false))
            }
            // A differential: two letter shapes in a row, as written.
            "dx" | "dy" | "dz" | "dt" | "du" | "dv" | "dw" => {
                let mut toks = Vec::new();
                for (i, ch) in w.char_indices() {
                    let (_, mn, mx) = char_kind(ch);
                    let t = self.tok(lo + i, lo + i + ch.len_utf8(), Kind::Ch(ch), mn, mx);
                    toks.push(t);
                }
                self.link_toks(&toks);
                let head = *toks.last().unwrap();
                Some((toks, Cls::Ord, head, false))
            }
            _ => {
                let mut toks = Vec::new();
                for (i, ch) in w.char_indices() {
                    let (_, mn, mx) = char_kind(ch);
                    toks.push(self.tok(lo + i, lo + i + ch.len_utf8(), Kind::Ch(ch), mn, mx));
                }
                self.link_toks(&toks);
                let head = *toks.last().unwrap();
                let bare = toks.len() > 1;
                let cls = if FUNCTIONS.contains(&w) {
                    Cls::Ord
                } else if UNITS.contains(&w) {
                    Cls::Unit
                } else if toks.len() == 1 {
                    Cls::Ord
                } else {
                    Cls::Text
                };
                Some((toks, cls, head, bare))
            }
        }
    }
}

/// How many placings to try before giving a line up as too tangled to
/// tell. Ordinary lines take a few hundred; this runs while drawing.
const MOST_STEPS: usize = 4_000;

#[derive(Clone, Debug)]
struct Assign {
    form: usize,
    strokes: Vec<usize>,
}

struct Solver<'a> {
    toks: &'a [Tok],
    cons: &'a [Cons],
    starts: &'a [usize],
    strokes: &'a [Rect],
    h: f32,
    used: Vec<bool>,
    assign: Vec<Option<Assign>>,
    solutions: Vec<Vec<Assign>>,
    nodes: usize,
    aborted: bool,
}

fn combos(pool: &[usize], k: usize, out: &mut Vec<Vec<usize>>) {
    if k == 0 {
        out.push(Vec::new());
        return;
    }
    if pool.len() < k {
        return;
    }
    let mut idx: Vec<usize> = (0..k).collect();
    loop {
        out.push(idx.iter().map(|&i| pool[i]).collect());
        let mut i = k;
        loop {
            if i == 0 {
                return;
            }
            i -= 1;
            if idx[i] < pool.len() - (k - i) {
                idx[i] += 1;
                for j in (i + 1)..k {
                    idx[j] = idx[j - 1] + 1;
                }
                break;
            }
        }
    }
}

impl<'a> Solver<'a> {
    fn union_of(&self, ids: &[usize]) -> Option<Rect> {
        let mut it = ids.iter().map(|&i| self.strokes[i]);
        let mut u = it.next()?;
        for b in it {
            u = u.union(&b);
        }
        Some(u)
    }

    fn tok_union(&self, t: usize) -> Option<Rect> {
        self.assign[t].as_ref().and_then(|a| self.union_of(&a.strokes))
    }

    fn cond_ok(&self, cond: &Option<(usize, usize)>) -> bool {
        match *cond {
            None => true,
            Some((t, f)) => self.assign[t].as_ref().is_some_and(|a| a.form == f),
        }
    }

    fn check_after(&self, ua: &Rect, ub: &Rect, seq: bool) -> bool {
        cx(ua) > cx(ub) && ua.x >= ub.x - 0.20 * self.h && (!seq || overlap_x(ua, ub) <= 0.65 * ua.w.min(ub.w).max(0.5))
    }

    fn check_cons(&self, c: &Cons) -> bool {
        match c {
            Cons::After { a, b, seq: _, cond } if !self.cond_ok(cond) => true,
            Cons::After { a, b, seq, .. } => match (self.tok_union(*a), self.tok_union(*b)) {
                (Some(ua), Some(ub)) => self.check_after(&ua, &ub, *seq),
                _ => true,
            },
            Cons::Above { a, b, cond } if !self.cond_ok(cond) => true,
            Cons::Above { a, b, .. } => match (self.tok_union(*a), self.tok_union(*b)) {
                (Some(ua), Some(ub)) => cy(&ua) < cy(&ub) - 0.08 * self.h,
                _ => true,
            },
            Cons::Below { a, b, cond } if !self.cond_ok(cond) => true,
            Cons::Below { a, b, .. } => match (self.tok_union(*a), self.tok_union(*b)) {
                (Some(ua), Some(ub)) => cy(&ua) > cy(&ub) + 0.08 * self.h,
                _ => true,
            },
            Cons::ScriptAbove(a, b) => match (self.tok_union(*a), self.tok_union(*b)) {
                (Some(ua), Some(ub)) => cy(&ua) < cy(&ub) - 0.10 * self.h && ua.bottom() <= ub.y + 0.45 * ub.h + 0.10 * self.h && cx(&ua) > cx(&ub) && ua.x >= ub.x - 0.15 * self.h,
                _ => true,
            },
            Cons::ScriptBelow(a, b) => match (self.tok_union(*a), self.tok_union(*b)) {
                (Some(ua), Some(ub)) => cy(&ua) > cy(&ub) + 0.10 * self.h && ua.y >= ub.bottom() - 0.45 * ub.h - 0.10 * self.h && cx(&ua) > cx(&ub) && ua.x >= ub.x - 0.15 * self.h,
                _ => true,
            },
            Cons::Under { a, word } => {
                if word.iter().any(|&t| self.assign[t].is_none()) {
                    return true;
                }
                let Some(ua) = self.tok_union(*a) else { return true };
                let ids: Vec<usize> = word.iter().filter_map(|&t| self.assign[t].as_ref()).flat_map(|x| x.strokes.iter().copied()).collect();
                let Some(uw) = self.union_of(&ids) else { return true };
                word.iter().all(|&t| self.tok_union(t).is_none_or(|u| cy(&ua) > cy(&u) + 0.10 * self.h))
                    && ua.x < uw.right()
                    && ua.right() > uw.x
                    && cx(&ua) > uw.x - 0.25 * self.h
                    && cx(&ua) < uw.right() + 0.25 * self.h
            }
            Cons::BarSpans { bar, num, den } => {
                let Some(ba) = self.assign[*bar].as_ref() else { return true };
                if ba.form != 0 || num.iter().chain(den).any(|&t| self.assign[t].is_none()) {
                    return true;
                }
                let Some(ub) = self.tok_union(*bar) else { return true };
                for group in [num, den] {
                    let ids: Vec<usize> = group.iter().filter_map(|&t| self.assign[t].as_ref()).flat_map(|x| x.strokes.iter().copied()).collect();
                    let Some(u) = self.union_of(&ids) else { return false };
                    if !(ub.x <= u.x + 0.30 * u.w && ub.right() >= u.right() - 0.30 * u.w && ub.w >= 0.8 * u.w) {
                        return false;
                    }
                }
                true
            }
            Cons::RootBody { body, root } => {
                let (Some(ub), Some(ra)) = (self.tok_union(*body), self.assign[*root].as_ref()) else { return true };
                if ra.strokes.is_empty() {
                    return true;
                }
                let sign = ra.strokes.iter().copied().min_by(|&i, &j| self.strokes[i].x.partial_cmp(&self.strokes[j].x).unwrap_or(std::cmp::Ordering::Equal)).unwrap();
                let sb = &self.strokes[sign];
                if !(cx(&ub) > cx(sb) && ub.x > sb.x - 0.10 * self.h) {
                    return false;
                }
                if let Some(&v) = ra.strokes.iter().find(|&&i| flat(&self.strokes[i])) {
                    let vb = &self.strokes[v];
                    if !(ub.y > cy(vb) && ub.x <= vb.right() && ub.x >= vb.x - 0.35 * self.h) {
                        return false;
                    }
                }
                true
            }
        }
    }

    fn involves(c: &Cons, ti: usize) -> RefRole {
        match c {
            Cons::After { a, b, .. } => refof(*a, *b, ti),
            Cons::Above { a, b, .. } => refof(*a, *b, ti),
            Cons::Below { a, b, .. } => refof(*a, *b, ti),
            Cons::ScriptAbove(a, b) | Cons::ScriptBelow(a, b) => refof(*a, *b, ti),
            Cons::Under { a, word } => {
                if *a == ti {
                    RefRole::A
                } else if word.contains(&ti) {
                    RefRole::Word
                } else {
                    RefRole::None
                }
            }
            Cons::BarSpans { bar, num, den } => {
                if *bar == ti {
                    RefRole::A
                } else if num.contains(&ti) || den.contains(&ti) {
                    RefRole::Word
                } else {
                    RefRole::None
                }
            }
            Cons::RootBody { body, root } => refof(*body, *root, ti),
        }
    }

    /// A loose pre-filter for one stroke of token `ti` against tokens
    /// already assigned: the stroke must lie in the direction the
    /// relation needs, by centre. Relations tied to a form of `ti`
    /// itself cannot be judged yet and are skipped.
    fn stroke_dir_ok(&self, ti: usize, s: usize) -> bool {
        let b = &self.strokes[s];
        for c in self.cons {
            let cond = match c {
                Cons::After { cond, .. } | Cons::Above { cond, .. } | Cons::Below { cond, .. } => *cond,
                _ => None,
            };
            if let Some((t, f)) = cond {
                if t == ti {
                    continue;
                }
                if let Some(a) = &self.assign[t] {
                    if a.form != f {
                        continue;
                    }
                }
            }
            let ok = match c {
                Cons::After { a, b: other, cond, .. } => {
                    if cond.is_some_and(|(t, _)| t == ti) {
                        continue;
                    }
                    if *a == ti {
                        self.tok_union(*other).is_none_or(|u| cx(b) > u.x - 0.2 * self.h)
                    } else if *other == ti {
                        self.tok_union(*a).is_none_or(|u| cx(b) < u.right() + 0.2 * self.h)
                    } else {
                        true
                    }
                }
                Cons::Above { a, b: other, cond } => {
                    if cond.is_some_and(|(t, _)| t == ti) {
                        continue;
                    }
                    if *a == ti {
                        self.tok_union(*other).is_none_or(|u| cy(b) < cy(&u))
                    } else if *other == ti {
                        self.tok_union(*a).is_none_or(|u| cy(b) > cy(&u))
                    } else {
                        true
                    }
                }
                Cons::Below { a, b: other, cond } => {
                    if cond.is_some_and(|(t, _)| t == ti) {
                        continue;
                    }
                    if *a == ti {
                        self.tok_union(*other).is_none_or(|u| cy(b) > cy(&u))
                    } else if *other == ti {
                        self.tok_union(*a).is_none_or(|u| cy(b) < cy(&u))
                    } else {
                        true
                    }
                }
                Cons::ScriptAbove(a, other) => {
                    if *a == ti {
                        self.tok_union(*other).is_none_or(|u| cy(b) < cy(&u) && cx(b) > u.x)
                    } else if *other == ti {
                        self.tok_union(*a).is_none_or(|u| cy(b) > cy(&u))
                    } else {
                        true
                    }
                }
                Cons::ScriptBelow(a, other) => {
                    if *a == ti {
                        self.tok_union(*other).is_none_or(|u| cy(b) > cy(&u) && cx(b) > u.x)
                    } else if *other == ti {
                        self.tok_union(*a).is_none_or(|u| cy(b) < cy(&u))
                    } else {
                        true
                    }
                }
                Cons::Under { a, word } => {
                    if *a == ti {
                        let ids: Vec<usize> = word.iter().filter_map(|&t| self.assign[t].as_ref()).flat_map(|x| x.strokes.iter().copied()).collect();
                        self.union_of(&ids).is_none_or(|u| cy(b) > cy(&u))
                    } else {
                        true
                    }
                }
                Cons::RootBody { body, root } => {
                    if *body == ti {
                        self.assign[*root].as_ref().is_none_or(|ra| {
                            let sign = ra.strokes.iter().copied().min_by(|&i, &j| self.strokes[i].x.partial_cmp(&self.strokes[j].x).unwrap_or(std::cmp::Ordering::Equal));
                            sign.is_none_or(|i| cx(b) > cx(&self.strokes[i]))
                        })
                    } else {
                        true
                    }
                }
                Cons::BarSpans { .. } => true,
            };
            if !ok {
                return false;
            }
        }
        true
    }

    fn partial_ok(&self, ti: usize) -> bool {
        for c in self.cons {
            if Self::involves(c, ti) != RefRole::None && !self.check_cons(c) {
                return false;
            }
        }
        true
    }

    fn cohesive(&self, kind: Kind, ids: &[usize]) -> bool {
        if ids.len() <= 1 || kind == Kind::AbsBars {
            return true;
        }
        let eps = 0.35 * self.h;
        let near = |i: usize, j: usize| {
            let (a, b) = (&self.strokes[i], &self.strokes[j]);
            let dx = (a.x.max(b.x) - a.right().min(b.right())).max(0.0);
            let dy = (a.y.max(b.y) - a.bottom().min(b.bottom())).max(0.0);
            dx <= eps && dy <= eps
        };
        let mut seen = vec![false; ids.len()];
        let mut stack = vec![0];
        seen[0] = true;
        while let Some(i) = stack.pop() {
            for (j, _) in ids.iter().enumerate() {
                if !seen[j] && near(ids[i], ids[j]) {
                    seen[j] = true;
                    stack.push(j);
                }
            }
        }
        seen.iter().all(|&v| v)
    }

    fn small_dot(&self, b: &Rect) -> bool {
        b.w <= 0.35 * self.h && b.h <= 0.35 * self.h
    }

    fn predicate(&self, kind: Kind, ids: &[usize]) -> bool {
        let bs: Vec<Rect> = ids.iter().map(|&i| self.strokes[i]).collect();
        let n = bs.len();
        let both_flat = n == 2 && bs.iter().all(flat);
        match kind {
            Kind::Ch(c) => {
                if n == 1 && bs[0].w > 1.6 * self.h {
                    return false;
                }
                if n == 2 && matches!(c, 'i' | 'j') {
                    let (dot, stem) = if self.small_dot(&bs[0]) { (&bs[0], &bs[1]) } else { (&bs[1], &bs[0]) };
                    return self.small_dot(dot) && stem.h > stem.w && cy(dot) < cy(stem);
                }
                if n == 2 && matches!(c, 't' | 'f') {
                    return bs.iter().any(flat) && bs.iter().any(|b| b.h > b.w) && overlap_x(&bs[0], &bs[1]) > 0.0;
                }
                if n == 2 && c == 'x' {
                    return overlap_x(&bs[0], &bs[1]) > 0.0 && overlap_y(&bs[0], &bs[1]) > 0.0;
                }
                true
            }
            Kind::Greek('θ') | Kind::Greek(_) => true,
            Kind::Minus => n == 1 && flat(&bs[0]),
            Kind::Plus => n == 2 && bs.iter().any(flat) && bs.iter().any(|b| b.h > b.w) && overlap_x(&bs[0], &bs[1]) > 0.0,
            Kind::Times => n == 2 && overlap_x(&bs[0], &bs[1]) > 0.0 && overlap_y(&bs[0], &bs[1]) > 0.0,
            Kind::Divide => {
                if n != 3 {
                    return n == 2;
                }
                let bars: Vec<&Rect> = bs.iter().filter(|b| flat(b)).collect();
                bars.len() == 1 && bs.iter().filter(|b| self.small_dot(b)).count() == 2 && bs.iter().all(|b| flat(b) || (cx(b) >= bars[0].x && cx(b) <= bars[0].right()))
            }
            Kind::Equals => both_flat,
            Kind::Slash => n == 1 && tall(&bs[0]),
            Kind::Bar => n == 1 && flat(&bs[0]),
            Kind::Root => {
                if n != 2 {
                    return false;
                }
                let flats: Vec<&Rect> = bs.iter().filter(|b| flat(b)).collect();
                if flats.len() != 1 {
                    return false;
                }
                let v = flats[0];
                let s = if std::ptr::eq(v, &bs[0]) { &bs[1] } else { &bs[0] };
                cy(v) < cy(s) && cx(s) < cx(v) && v.w >= 0.8 * s.w && s.x <= v.x + 0.5 * s.w.max(1.0)
            }
            Kind::Le | Kind::Ge => {
                if n == 1 {
                    return true;
                }
                n == 2 && bs.iter().any(flat) && overlap_x(&bs[0], &bs[1]) > 0.25 * bs[0].w.min(bs[1].w).max(0.5)
            }
            Kind::Ne => {
                if n == 1 {
                    return true;
                }
                n == 2 && bs.iter().any(flat) && overlap_x(&bs[0], &bs[1]) > 0.0 && overlap_y(&bs[0], &bs[1]) > 0.0
            }
            Kind::Arrow => n == 1 || (n == 2 && bs.iter().any(flat)),
            Kind::Delim(_) => n == 1 && tall(&bs[0]),
            Kind::Dot => n == 1 && self.small_dot(&bs[0]),
            Kind::Comma => n == 1 && bs[0].h <= 0.6 * self.h && bs[0].w <= 0.6 * self.h,
            Kind::Colon => n == 2 && bs.iter().all(|b| self.small_dot(b)),
            Kind::Bang => n == 1 || (n == 2 && bs.iter().any(|b| self.small_dot(b))),
            Kind::Pi => {
                if n < 2 {
                    return true;
                }
                let Some(u) = self.union_of(ids) else { return false };
                bs.iter().any(|b| flat(b) && b.w >= 0.7 * u.w && b.y <= u.y + 0.4 * u.h)
            }
            Kind::Int => bs.iter().all(|b| b.h >= 0.8 * b.w.max(0.5)),
            Kind::AbsBars => n == 2 && bs.iter().all(tall),
            Kind::Degree => n == 1 && bs[0].w <= 0.5 * self.h && bs[0].h <= 0.5 * self.h,
            _ => true,
        }
    }

    fn score(&self, ids: &[usize]) -> f32 {
        let mut s = 0.0f32;
        for w in ids.windows(2) {
            let (a, b) = (&self.strokes[w[0]], &self.strokes[w[1]]);
            s += (cx(a) - cx(b)).abs() + (cy(a) - cy(b)).abs();
        }
        if let Some(u) = self.union_of(ids) {
            s += (u.w - self.h).max(0.0) + (u.h - self.h).max(0.0);
        }
        s
    }

    fn candidates(&self, ti: usize) -> Vec<(usize, Vec<usize>)> {
        let mut out: Vec<(usize, Vec<usize>)> = Vec::new();
        for (fi, form) in self.toks[ti].forms.iter().enumerate() {
            if form.max == 0 {
                continue;
            }
            let mut pool: Vec<usize> = (0..self.strokes.len()).filter(|&i| !self.used[i] && self.stroke_dir_ok(ti, i)).collect();
            pool.sort_by(|&a, &b| self.strokes[a].x.partial_cmp(&self.strokes[b].x).unwrap_or(std::cmp::Ordering::Equal).then_with(|| self.strokes[a].y.partial_cmp(&self.strokes[b].y).unwrap_or(std::cmp::Ordering::Equal)));
            for sz in form.min..=form.max {
                let mut subs = Vec::new();
                combos(&pool, sz as usize, &mut subs);
                for sub in subs {
                    if self.cohesive(form.kind, &sub) && self.predicate(form.kind, &sub) {
                        out.push((fi, sub));
                    }
                }
            }
            if form.min == 0 {
                out.push((fi, Vec::new()));
            }
        }
        out.sort_by(|a, b| self.score(&a.1).partial_cmp(&self.score(&b.1)).unwrap_or(std::cmp::Ordering::Equal));
        out.dedup();
        out
    }

    /// Whether every stroke not yet placed could still belong to items
    /// after the ones placed so far: a line runs left to right, so none
    /// may start before an earlier item or end short of its middle.
    fn rest_follows(&self, placed: usize) -> bool {
        let (mut left, mut middle) = (f32::MIN, f32::MIN);
        for k in self.starts.iter().take_while(|&&s| s < placed).enumerate().map(|(k, _)| k) {
            let end = self.starts.get(k + 1).copied().unwrap_or(self.toks.len());
            let ids: Vec<usize> = self.assign[self.starts[k]..end].iter().flatten().flat_map(|a| a.strokes.iter().copied()).collect();
            if let Some(u) = self.union_of(&ids) {
                (left, middle) = (left.max(u.x - 0.2 * self.h), middle.max(cx(&u)));
            }
        }
        self.strokes.iter().zip(&self.used).all(|(b, used)| *used || (b.x >= left && b.right() > middle))
    }

    fn dfs(&mut self, ti: usize) {
        if self.solutions.len() >= 2 || self.aborted {
            return;
        }
        self.nodes += 1;
        if self.nodes > MOST_STEPS {
            self.aborted = true;
            return;
        }
        if ti == self.toks.len() {
            if self.used.iter().all(|&u| u) && self.cons.iter().all(|c| self.check_cons(c)) {
                let sol: Vec<Assign> = self.assign.iter().map(|a| a.clone().unwrap_or(Assign { form: 0, strokes: Vec::new() })).collect();
                self.solutions.push(sol);
            }
            return;
        }
        if self.starts.contains(&ti) && !self.rest_follows(ti) {
            return;
        }
        let remaining: usize = self.used.iter().filter(|&&u| !u).count();
        let (mut lo, mut hi) = (0usize, 0usize);
        for t in &self.toks[ti..] {
            let (a, b) = t.forms.iter().fold((usize::MAX, 0usize), |(lo, hi), f| (lo.min(f.min as usize), hi.max(f.max as usize)));
            lo = lo.saturating_add(a);
            hi += b;
        }
        if remaining < lo || remaining > hi {
            return;
        }
        for (fi, sub) in self.candidates(ti) {
            if self.solutions.len() >= 2 || self.aborted {
                return;
            }
            for &s in &sub {
                self.used[s] = true;
            }
            self.assign[ti] = Some(Assign { form: fi, strokes: sub.clone() });
            if self.partial_ok(ti) {
                self.dfs(ti + 1);
            }
            self.assign[ti] = None;
            for &s in &sub {
                self.used[s] = false;
            }
        }
    }
}

#[derive(PartialEq)]
enum RefRole {
    None,
    A,
    Word,
}

fn refof(a: usize, b: usize, ti: usize) -> RefRole {
    if a == ti {
        RefRole::A
    } else if b == ti {
        RefRole::Word
    } else {
        RefRole::None
    }
}

fn solve(text: &str, strokes: &[Rect]) -> Option<Vec<(Tok, Assign)>> {
    if strokes.is_empty() || !strokes.iter().all(|b| b.x.is_finite() && b.y.is_finite() && b.w.is_finite() && b.h.is_finite() && b.w >= 0.0 && b.h >= 0.0) {
        return None;
    }
    let h = strokes.iter().map(|b| b.h).fold(0.0f32, f32::max);
    if h <= 0.0 || !h.is_finite() {
        return None;
    }
    let mut p = Parser {
        s: text.char_indices().collect(),
        len: text.len(),
        at: 0,
        depth: 0,
        toks: Vec::new(),
        cons: Vec::new(),
        starts: Vec::new(),
    };
    p.parse_all()?;
    let total_lo: usize = p.toks.iter().map(|t| t.forms.iter().map(|f| f.min as usize).min().unwrap_or(0)).sum();
    let total_hi: usize = p.toks.iter().map(|t| t.forms.iter().map(|f| f.max as usize).max().unwrap_or(0)).sum();
    if strokes.len() < total_lo || strokes.len() > total_hi {
        return None;
    }
    let n = p.toks.len();
    let mut solver = Solver {
        toks: &p.toks,
        cons: &p.cons,
        starts: &p.starts,
        strokes,
        h,
        used: vec![false; strokes.len()],
        assign: (0..n).map(|_| None).collect(),
        solutions: Vec::new(),
        nodes: 0,
        aborted: false,
    };
    solver.dfs(0);
    if solver.aborted || solver.solutions.len() != 1 {
        return None;
    }
    let sol = solver.solutions.into_iter().next()?;
    Some(p.toks.into_iter().zip(sol).collect())
}

/// The strokes that drew the characters in `span`, a byte range of `text`,
/// or None when they cannot be told apart for certain (see the module note).
pub fn strokes_of(text: &str, span: Range<usize>, strokes: &[Rect]) -> Option<Vec<usize>> {
    if span.start >= span.end || span.end > text.len() {
        return None;
    }
    let sol = solve(text, strokes)?;
    let mut out: Vec<usize> = Vec::new();
    for (tok, asg) in &sol {
        if tok.start < span.end && span.start < tok.end {
            out.extend(asg.strokes.iter().copied());
        }
    }
    out.sort_unstable();
    (!out.is_empty()).then_some(out)
}

/// Where a missing term belongs in `text` at byte `at`: a small rect in
/// the gap between the neighbouring tokens, when the whole line matched
/// for certain and `at` falls on a token boundary.
pub(crate) fn caret_of(text: &str, at: usize, strokes: &[Rect]) -> Option<Rect> {
    if at > text.len() {
        return None;
    }
    let sol = solve(text, strokes)?;
    if sol.iter().any(|(t, _)| t.start < at && at < t.end) {
        return None;
    }
    let h = strokes.iter().map(|b| b.h).fold(0.0f32, f32::max);
    let union = |ids: &[usize]| -> Option<Rect> {
        let mut it = ids.iter().map(|&i| strokes[i]);
        let mut u = it.next()?;
        for b in it {
            u = u.union(&b);
        }
        Some(u)
    };
    let mut prev: Option<Rect> = None;
    let mut next: Option<Rect> = None;
    for (tok, asg) in &sol {
        if asg.strokes.is_empty() {
            continue;
        }
        let u = union(&asg.strokes)?;
        if tok.end <= at {
            prev = Some(u);
        } else if tok.start >= at && next.is_none() {
            next = Some(u);
        }
    }
    let (x, y, hh) = match (prev, next) {
        (Some(p), Some(q)) => ((p.right() + q.x) / 2.0, p.y.min(q.y), p.bottom().max(q.bottom()) - p.y.min(q.y)),
        (Some(p), None) => (p.right() + 0.18 * h, p.y, p.h),
        (None, Some(q)) => (q.x - 0.18 * h, q.y, q.h),
        (None, None) => return None,
    };
    Some(crate::draw::rect(x - 0.04 * h, y, 0.08 * h, hh))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::draw::rect;
    use crate::hand::write;

    fn bounds(points: &[crate::model::Point]) -> Rect {
        let (mut a, mut b) = ([f32::MAX; 2], [f32::MIN; 2]);
        for p in points {
            a = [a[0].min(p.x), a[1].min(p.y)];
            b = [b[0].max(p.x), b[1].max(p.y)];
        }
        rect(a[0], a[1], b[0] - a[0], b[1] - a[1])
    }

    /// Straight-across handwriting and the character each stroke is in.
    fn line(s: &str, seed: u32) -> (Vec<Rect>, Vec<usize>) {
        let mut out = (Vec::new(), Vec::new());
        for (k, (_, made)) in write(&s.replace('-', "−"), 100.0, 300.0, 37.0, seed).into_iter().enumerate() {
            for points in made {
                out.0.push(bounds(&points));
                out.1.push(k);
            }
        }
        out
    }

    /// Strokes with the text range each was written for.
    #[derive(Default)]
    struct Built {
        strokes: Vec<Rect>,
        owner: Vec<Range<usize>>,
    }

    impl Built {
        fn piece(&mut self, text: &str, at: usize, x: f32, y: f32, size: f32, seed: u32) {
            let mut off = 0;
            for (c, made) in write(&text.replace('-', "−"), x, y, size, seed) {
                let _ = c;
                // `write` was fed the replaced text; byte offsets in the
                // original only differ at a minus, which is one char here.
                let start = at + off;
                off += made_owner_len(text, start - at);
                for points in made {
                    self.strokes.push(bounds(&points));
                    self.owner.push(start..at + off);
                }
            }
        }

        fn rect(&mut self, r: Rect, owner: Range<usize>) {
            self.strokes.push(r);
            self.owner.push(owner);
        }

        fn want(&self, span: &Range<usize>) -> Vec<usize> {
            (0..self.strokes.len()).filter(|&k| self.owner[k].start < span.end && span.start < self.owner[k].end).collect()
        }

        fn check(&self, text: &str, span: Range<usize>) {
            let want = self.want(&span);
            let got = strokes_of(text, span.clone(), &self.strokes);
            if want.is_empty() {
                assert_eq!(got, None, "{text:?} span {span:?}");
            } else {
                assert_eq!(got, Some(want), "{text:?} span {span:?}");
            }
        }

        fn property(&self, text: &str) {
            for (at, c) in text.char_indices() {
                let span = at..at + c.len_utf8();
                let want = self.want(&span);
                if let Some(got) = strokes_of(text, span.clone(), &self.strokes) {
                    assert_eq!(got, want, "{text:?} character {at}, sure must be right");
                }
            }
        }
    }

    fn made_owner_len(text: &str, off: usize) -> usize {
        text[off..].chars().next().map_or(1, |c| c.len_utf8())
    }

    #[test]
    fn a_sure_match_is_always_the_right_strokes() {
        let mut sure = 0;
        let texts = ["2x+3=7", "x-4=10", "3x-5=7", "x=4", "5x+2=12", "x+3-2x-2=0", "7-x=3"];
        for text in texts {
            for seed in 0..40 {
                let (strokes, owner) = line(text, seed);
                for at in 0..text.len() {
                    let Some(got) = strokes_of(text, at..at + 1, &strokes) else { continue };
                    let want: Vec<usize> = (0..owner.len()).filter(|&k| owner[k] == at).collect();
                    assert_eq!(got, want, "{text:?} character {at}, seed {seed}");
                    sure += 1;
                }
            }
        }
        assert!(sure > 800, "plain lines are usually sure: {sure}");
    }

    /// A long line is worked out within the step limit, so it neither
    /// holds a frame up nor goes unmarked.
    #[test]
    fn long_lines_are_told_apart_too() {
        for text in ["2x+6-4+3x-7+8=14+x", "123456+654321=777777", "4x+4+4x+4+4x+4=44x+44", "12x+45=3x+27"] {
            for seed in 0..10 {
                let (strokes, owner) = line(text, seed);
                for at in [0, text.len() / 2, text.len() - 1] {
                    let want: Vec<usize> = (0..owner.len()).filter(|&k| owner[k] == at).collect();
                    assert_eq!(strokes_of(text, at..at + 1, &strokes), Some(want), "{text:?} character {at}, seed {seed}");
                }
            }
        }
    }

    #[test]
    fn a_line_read_otherwise_than_written_is_refused() {
        for seed in 0..40 {
            let (strokes, _) = line("2x+3=7", seed);
            for wrong in ["2x+3=17", "2x-3=7", "2x3=7", "x+3=7", "2x+37=", "", "√x+3=7"] {
                assert_eq!(strokes_of(wrong, 0..1, &strokes), None, "{wrong:?}, seed {seed}");
            }
            assert_eq!(strokes_of("2x+3=7", 2..2, &strokes), None, "a missing term has no strokes");
        }
        // A stacked fraction: numerator, bar and denominator apart.
        let half = [rect(10.0, 0.0, 10.0, 20.0), rect(5.0, 25.0, 20.0, 1.0), rect(10.0, 30.0, 10.0, 20.0)];
        assert_eq!(strokes_of("1/2", 0..1, &half), Some(vec![0]));
        assert_eq!(strokes_of("1/2", 1..2, &half), Some(vec![1]));
        assert_eq!(strokes_of("1/2", 2..3, &half), Some(vec![2]));
        assert_eq!(strokes_of("1/2", 0..3, &half), Some(vec![0, 1, 2]));
    }

    #[test]
    fn superscripts_and_subscripts_sit_by_their_base() {
        let mut b = Built::default();
        b.piece("x", 0, 0.0, 80.0, 40.0, 3);
        b.piece("2", 2, 34.0, 52.0, 24.0, 3);
        b.piece("=", 3, 72.0, 80.0, 40.0, 3);
        b.piece("9", 4, 112.0, 80.0, 40.0, 3);
        for span in [0..1, 2..3, 3..4, 4..5, 0..5] {
            b.check("x^2=9", span);
        }
        assert_eq!(strokes_of("x^2=9", 1..2, &b.strokes), None, "the caret is not ink");
        b.property("x^2=9");

        let mut b = Built::default();
        b.piece("x", 0, 0.0, 80.0, 40.0, 5);
        b.piece("1", 2, 30.0, 108.0, 24.0, 5);
        b.piece("+", 3, 66.0, 80.0, 40.0, 5);
        b.piece("2", 4, 108.0, 80.0, 40.0, 5);
        b.piece("=", 5, 146.0, 80.0, 40.0, 5);
        b.piece("3", 6, 188.0, 80.0, 40.0, 5);
        for span in [0..1, 2..3, 3..4, 4..5, 5..6, 6..7] {
            b.check("x_1+2=3", span);
        }
        b.property("x_1+2=3");

        // A superscript left on the baseline could be the next character.
        let mut b = Built::default();
        b.piece("x", 0, 0.0, 80.0, 40.0, 3);
        b.piece("2", 2, 34.0, 80.0, 40.0, 3);
        b.piece("=", 3, 72.0, 80.0, 40.0, 3);
        b.piece("9", 4, 112.0, 80.0, 40.0, 3);
        assert_eq!(strokes_of("x^2=9", 2..3, &b.strokes), None);
    }

    #[test]
    fn stacked_fractions_are_numerator_bar_denominator() {
        for seed in [1, 7] {
            let mut b = Built::default();
            b.piece("1", 0, 20.0, 30.0, 28.0, seed);
            b.rect(rect(12.0, 34.0, 52.0, 2.0), 1..2);
            b.piece("2", 2, 20.0, 72.0, 28.0, seed);
            b.piece("+", 3, 82.0, 58.0, 30.0, seed);
            b.piece("x", 4, 120.0, 58.0, 30.0, seed);
            b.piece("=", 5, 158.0, 58.0, 30.0, seed);
            b.piece("3", 6, 196.0, 58.0, 30.0, seed);
            for span in [0..1, 1..2, 2..3, 3..4, 4..5, 0..3, 0..7] {
                b.check("1/2+x=3", span);
            }
            b.property("1/2+x=3");
        }

        // Parentheses the transcript adds around a fraction are not ink.
        let mut b = Built::default();
        b.piece("x+1", 1, 20.0, 30.0, 28.0, 4);
        b.rect(rect(10.0, 34.0, 64.0, 2.0), 5..6);
        b.piece("2", 7, 30.0, 72.0, 28.0, 4);
        b.piece("=", 9, 92.0, 58.0, 30.0, 4);
        b.piece("3", 10, 130.0, 58.0, 30.0, 4);
        for span in [1..4, 5..6, 7..8, 9..10, 0..11] {
            b.check("(x+1)/(2)=3", span);
        }
        b.property("(x+1)/(2)=3");

        // Written out on one line, the slash is a slash.
        let mut b = Built::default();
        b.piece("(1+2)/(3)", 0, 0.0, 66.0, 36.0, 2);
        for span in [0..1, 4..5, 5..6, 6..7, 8..9] {
            b.check("(1+2)/(3)", span);
        }
        b.property("(1+2)/(3)");

        // No bar and no slash stroke: nothing is left to tell the parts.
        let mut b = Built::default();
        b.piece("1", 0, 20.0, 30.0, 28.0, 1);
        b.piece("2", 2, 20.0, 72.0, 28.0, 1);
        assert_eq!(strokes_of("1/2", 0..1, &b.strokes), None);
    }

    #[test]
    fn written_parens_around_a_stacked_numerator() {
        let mut b = Built::default();
        b.piece("(x+3)", 0, 40.0, 202.0, 30.0, 22);
        b.piece("1", 6, 40.0, 242.0, 28.0, 23);
        let right = b.strokes.iter().map(|r| r.x + r.w).fold(0.0, f32::max);
        b.rect(rect(30.0, 210.0, right + 10.0 - 30.0, 0.0), 5..6);
        b.piece("=6", 7, right + 18.0, 236.0, 48.0, 24);
        for span in [0..1, 1..2, 2..3, 3..4, 4..5, 5..6, 6..7, 7..8, 8..9, 0..5, 0..9] {
            b.check("(x+3)/1=6", span);
        }
        b.property("(x+3)/1=6");
    }

    #[test]
    fn stacked_fraction_with_a_variable_rhs() {
        let mut b = Built::default();
        b.piece("(x+3)", 0, 40.0, 202.0, 30.0, 22);
        b.piece("2", 6, 40.0, 242.0, 28.0, 23);
        let right = b.strokes.iter().map(|r| r.x + r.w).fold(0.0, f32::max);
        b.rect(rect(30.0, 210.0, right + 10.0 - 30.0, 0.0), 5..6);
        b.piece("=x+x", 7, right + 18.0, 236.0, 48.0, 24);
        for span in [1..2, 2..3, 3..4, 6..7, 8..9, 10..11, 0..5, 0..7, 7..11, 0..11] {
            b.check("(x+3)/2=x+x", span);
        }
        b.property("(x+3)/2=x+x");
    }

    #[test]
    fn roots_carry_their_vinculum() {
        let mut b = Built::default();
        b.rect(rect(0.0, 10.0, 16.0, 34.0), 0..4);
        b.rect(rect(8.0, 6.0, 58.0, 2.5), 0..4);
        b.piece("x+1", 5, 20.0, 44.0, 30.0, 6);
        b.piece("=", 9, 92.0, 44.0, 30.0, 6);
        b.piece("2", 10, 130.0, 44.0, 30.0, 6);
        for span in [0..4, 5..6, 6..7, 7..9, 0..9, 0..11] {
            b.check("sqrt(x+1)=2", span);
        }
        b.property("sqrt(x+1)=2");

        // The √ character itself, sign and vinculum over one letter.
        let mut b = Built::default();
        b.rect(rect(0.0, 10.0, 16.0, 34.0), 0..3);
        b.rect(rect(8.0, 6.0, 34.0, 2.5), 0..3);
        b.piece("x", 3, 20.0, 44.0, 30.0, 6);
        b.piece("=", 4, 92.0, 44.0, 30.0, 6);
        b.piece("2", 5, 130.0, 44.0, 30.0, 6);
        b.check("√x=2", 0..3);
        b.check("√x=2", 3..4);
    }

    #[test]
    fn names_brackets_and_symbols() {
        // sin(x) written out, every letter and bracket accounted for.
        let mut b = Built::default();
        b.piece("sin(x)=1", 0, 0.0, 66.0, 36.0, 8);
        for span in [0..3, 3..4, 4..5, 5..6, 6..7, 7..8] {
            b.check("sin(x)=1", span);
        }
        b.property("sin(x)=1");

        // Square brackets are drawn by hand here, the hand cannot.
        let mut b = Built::default();
        b.rect(rect(0.0, 0.0, 6.0, 44.0), 0..1);
        b.piece("x+1", 1, 12.0, 40.0, 36.0, 9);
        b.rect(rect(96.0, 0.0, 6.0, 44.0), 4..5);
        b.piece("=", 5, 108.0, 40.0, 36.0, 9);
        b.piece("2", 6, 146.0, 40.0, 36.0, 9);
        for span in [0..1, 1..2, 4..5, 5..6, 6..7] {
            b.check("[x+1]=2", span);
        }

        // ≤, ≠ and ÷ are drawn as their strokes, pi as the symbol.
        let mut b = Built::default();
        b.piece("a", 0, 0.0, 40.0, 36.0, 1);
        b.rect(rect(44.0, 8.0, 20.0, 16.0), 1..4);
        b.rect(rect(42.0, 28.0, 24.0, 2.0), 1..4);
        b.piece("b", 4, 78.0, 40.0, 36.0, 1);
        b.check("a≤b", 1..4);
        b.property("a≤b");

        let mut b = Built::default();
        b.piece("a", 0, 0.0, 40.0, 36.0, 1);
        b.rect(rect(44.0, 18.0, 20.0, 2.0), 1..4);
        b.rect(rect(48.0, 6.0, 10.0, 30.0), 1..4);
        b.piece("b", 4, 78.0, 40.0, 36.0, 1);
        b.check("a≠b", 1..4);

        let mut b = Built::default();
        b.piece("a", 0, 0.0, 40.0, 36.0, 1);
        b.rect(rect(48.0, 6.0, 4.0, 4.0), 1..3);
        b.rect(rect(42.0, 18.0, 16.0, 2.0), 1..3);
        b.rect(rect(48.0, 30.0, 4.0, 4.0), 1..3);
        b.piece("b", 3, 78.0, 40.0, 36.0, 1);
        b.check("a÷b", 1..3);

        let mut b = Built::default();
        b.piece("3", 0, 0.0, 40.0, 36.0, 2);
        b.piece("π", 1, 44.0, 40.0, 34.0, 2);
        // The piece above owns bytes 1..3 of "3pi=9" by construction.
        b.piece("=", 3, 96.0, 40.0, 36.0, 2);
        b.piece("9", 4, 134.0, 40.0, 36.0, 2);
        b.check("3pi=9", 1..3);
        b.check("3pi=9", 3..4);
        b.property("3pi=9");
    }

    #[test]
    fn lim_keeps_its_subscript_underneath() {
        let mut b = Built::default();
        b.piece("lim", 0, 40.0, 56.0, 36.0, 11);
        // "x->0" under the word: x, a flat shaft with a head, then 0.
        let at = "lim_{x->0}".find("x").unwrap();
        b.piece("x", at, 34.0, 92.0, 26.0, 11);
        b.rect(rect(58.0, 84.0, 18.0, 2.0), at + 1..at + 3);
        b.rect(rect(76.0, 80.0, 8.0, 10.0), at + 1..at + 3);
        b.piece("0", at + 3, 88.0, 92.0, 26.0, 11);
        b.piece("sin(x)", "lim_{x->0} sin(x)".find("sin").unwrap(), 140.0, 56.0, 36.0, 11);
        let text = "lim_{x->0} sin(x)";
        for span in [0..3, at..at + 1, at + 1..at + 3, at + 3..at + 4] {
            b.check(text, span);
        }
        b.property(text);
    }

    #[test]
    fn slanted_and_touching_lines_still_match() {
        // Each character a step higher than the last.
        let text = "2x+3=7";
        let mut b = Built::default();
        for (k, c) in text.chars().enumerate() {
            b.piece(&c.to_string(), k, 40.0 * k as f32, 120.0 - 9.0 * k as f32, 36.0, 13);
        }
        for at in 0..text.len() {
            b.check(text, at..at + 1);
        }

        // Neighbours that touch: the second digit begins inside the
        // first one's width, but the strokes keep their own centres.
        let mut b = Built::default();
        b.piece("1", 0, 0.0, 20.0, 36.0, 14);
        b.piece("2", 1, 8.0, 20.0, 36.0, 14);
        b.piece("+", 2, 48.0, 20.0, 36.0, 14);
        b.piece("3", 3, 88.0, 20.0, 36.0, 14);
        b.piece("=", 4, 124.0, 20.0, 36.0, 14);
        b.piece("7", 5, 164.0, 20.0, 36.0, 14);
        b.check("12+3=7", 0..1);
        b.check("12+3=7", 1..2);
        b.property("12+3=7");

        // Digits led into each other past telling apart: refused.
        let mut b = Built::default();
        b.piece("1", 0, 0.0, 20.0, 36.0, 14);
        b.piece("2", 1, 3.0, 20.0, 36.0, 14);
        b.piece("+", 2, 48.0, 20.0, 36.0, 14);
        b.piece("3", 3, 88.0, 20.0, 36.0, 14);
        b.piece("=", 4, 124.0, 20.0, 36.0, 14);
        b.piece("7", 5, 164.0, 20.0, 36.0, 14);
        assert_eq!(strokes_of("12+3=7", 0..1, &b.strokes), None, "merged digits");
    }

    #[test]
    fn missing_extra_and_stray_strokes_are_refused() {
        // One bar of the equals sign gone.
        let (mut strokes, owner) = line("x=4", 3);
        let eq: Vec<usize> = owner.iter().enumerate().filter(|(_, &o)| o == 1).map(|(k, _)| k).collect();
        strokes.remove(*eq.last().unwrap());
        assert_eq!(strokes_of("x=4", 0..1, &strokes), None, "missing stroke, seed 3");

        // A whole character gone.
        let (mut strokes, owner) = line("2x+3=7", 3);
        let first_x: Vec<usize> = owner.iter().enumerate().filter(|(_, &o)| o == 1).map(|(k, _)| k).collect();
        for k in first_x.iter().rev() {
            strokes.remove(*k);
        }
        assert_eq!(strokes_of("2x+3=7", 0..1, &strokes), None, "missing character");

        // An extra stroke after the line, and a stray dot inside it.
        let (mut strokes, _) = line("2x+3=7", 3);
        let extra = strokes.last().copied().unwrap();
        strokes.push(rect(extra.x + 60.0, extra.y, 4.0, 20.0));
        assert_eq!(strokes_of("2x+3=7", 0..1, &strokes), None, "extra stroke");
        let (mut strokes, _) = line("2x+3=7", 3);
        strokes.push(rect(150.0, 330.0, 3.0, 3.0));
        assert_eq!(strokes_of("2x+3=7", 0..1, &strokes), None, "stray mark");
    }

    #[test]
    fn a_caret_falls_in_the_gap() {
        let (strokes, _) = line("2x=8", 3);
        // Inserting before the equals sign sits between x and =.
        let r = caret_of("2x=8", "2x=8".find('=').unwrap(), &strokes).expect("caret");
        assert!(r.w > 0.0 && r.h > 0.0);
        assert!(caret_of("2x=8", 1, &strokes).is_some());
        // Inside the two-byte symbol of pi is no token boundary.
        let mut b = Built::default();
        b.piece("3", 0, 0.0, 40.0, 36.0, 2);
        b.piece("π", 1, 44.0, 40.0, 34.0, 2);
        assert_eq!(caret_of("π", 1, &b.strokes[1..]), None);
    }

    /// Generated-ink measure: over a varied set of proved slips, how
    /// many get their wrong term tinted? A sure match must always be
    /// exactly the strokes written for that span, never ink outside it.
    #[test]
    fn slip_tints_are_measured_on_generated_ink() {
        fn right(b: &Built) -> f32 {
            b.strokes.iter().map(|r| r.x + r.w).fold(0.0, f32::max)
        }
        fn plain(b: &mut Built, text: &str, at: usize, seed: u32) {
            b.piece(text, at, 40.0, 80.0, 40.0, seed);
        }
        fn sup(b: &mut Built, text: &str, at: usize, x: f32, seed: u32) {
            b.piece(text, at, x, 52.0, 24.0, seed);
        }
        // (name, previous, line, builder)
        type MeasureCase = (&'static str, &'static str, &'static str, fn(&mut Built, u32));
        let cases: Vec<MeasureCase> = vec![
            ("linear", "2x+6=14", "2x+8=14", |b, s| plain(b, "2x+8=14", 0, s)),
            ("sign", "x+5=9", "x-5=9", |b, s| plain(b, "x-5=9", 0, s)),
            ("exponent", "x=2", "x^3=4", |b, s| {
                plain(b, "x", 0, s);
                let r = right(b);
                sup(b, "3", 2, r + 2.0, s);
                let r = right(b);
                b.piece("=4", 3, r + 4.0, 80.0, 40.0, s);
            }),
            ("inline-fraction", "1/2+x=3", "1/3+x=3", |b, s| plain(b, "1/3+x=3", 0, s)),
            ("stacked-fraction", "2x/2=4", "2x/2=5", |b, s| {
                b.piece("2x", 0, 20.0, 30.0, 28.0, s);
                b.rect(rect(12.0, 34.0, 52.0, 2.0), 2..3);
                b.piece("2", 3, 20.0, 72.0, 28.0, s);
                b.piece("=5", 4, 84.0, 58.0, 30.0, s);
            }),
            ("root", "sqrt(x+1)=3", "sqrt(x+1)=2", |b, s| {
                b.rect(rect(0.0, 10.0, 16.0, 34.0), 0..4);
                b.rect(rect(8.0, 6.0, 58.0, 2.5), 0..4);
                b.piece("x+1", 5, 20.0, 44.0, 30.0, s);
                b.piece("=2", 9, 92.0, 44.0, 30.0, s);
            }),
            ("root-answer", "sqrt(x+1)=3", "x+1=6", |b, s| plain(b, "x+1=6", 0, s)),
            ("fraction-numerator", "y=(2x+4)/2", "y=(2x+5)/2", |b, s| plain(b, "y=(2x+5)/2", 0, s)),
            ("rational", "x/(x+1)=2", "x=2x+1", |b, s| plain(b, "x=2x+1", 0, s)),
            ("inequality", "2x>6", "x>4", |b, s| {
                plain(b, "x", 0, s);
                b.rect(rect(84.0, 84.0, 22.0, 24.0), 1..2);
                b.piece("4", 2, 118.0, 80.0, 40.0, s);
            }),
            ("expansion", "y=(x+1)^2", "y=x^2+2x+2", |b, s| {
                b.piece("y=x", 0, 40.0, 80.0, 40.0, s);
                let r = right(b);
                sup(b, "2", 4, r + 2.0, s);
                let r = right(b);
                b.piece("+2x+2", 5, r + 4.0, 80.0, 40.0, s);
            }),
            ("quadratic", "x^2+3x+2=0", "x^2+3x+3=0", |b, s| {
                plain(b, "x", 0, s);
                let r = right(b);
                sup(b, "2", 2, r + 2.0, s);
                let r = right(b);
                b.piece("+3x+3=0", 3, r + 4.0, 80.0, 40.0, s);
            }),
            ("chain", "", "d/dx (e^(2x)) = e^(2x)", |b, s| {
                b.piece("d/dx (e", 0, 40.0, 100.0, 36.0, s);
                let r = right(b);
                b.piece("(2x)", 8, r + 2.0, 72.0, 22.0, s);
                let r = right(b);
                b.piece(") = e", 12, r + 2.0, 100.0, 36.0, s);
                let r = right(b);
                b.piece("(2x)", 18, r + 2.0, 72.0, 22.0, s);
            }),
            ("product", "", "d/dx (x^2 sin(x)) = 2x cos(x)", |b, s| {
                b.piece("d/dx (x", 0, 40.0, 100.0, 36.0, s);
                let r = right(b);
                b.piece("2", 8, r + 2.0, 72.0, 22.0, s);
                let r = right(b);
                b.piece(" sin(x)) = 2x cos(x)", 9, r + 2.0, 100.0, 36.0, s);
            }),
            ("integral", "f(x)=x^2", "int x^2 dx = 2x + C", |b, s| {
                b.rect(rect(42.0, 72.0, 16.0, 52.0), 0..3);
                b.piece("x", 4, 64.0, 100.0, 36.0, s);
                let r = right(b);
                b.piece("2", 6, r + 2.0, 72.0, 22.0, s);
                let r = right(b);
                b.piece(" dx = 2x + ", 7, r + 2.0, 100.0, 36.0, s);
                let r = right(b);
                b.rect(rect(r + 2.0, 100.0, 16.0, 30.0), 18..19);
            }),
            ("integral-denominator", "", "int x^2 dx = x^3/2 + C", |b, s| {
                b.rect(rect(42.0, 72.0, 16.0, 52.0), 0..3);
                b.piece("x", 4, 64.0, 100.0, 36.0, s);
                let r = right(b);
                b.piece("2", 6, r + 2.0, 72.0, 22.0, s);
                let r = right(b);
                b.piece(" dx = x", 7, r + 2.0, 100.0, 36.0, s);
                let r = right(b);
                b.piece("3", 15, r + 2.0, 72.0, 22.0, s);
                let r = right(b);
                b.piece("/2 + ", 16, r + 2.0, 100.0, 36.0, s);
                let r = right(b);
                b.rect(rect(r + 2.0, 100.0, 16.0, 30.0), 21..22);
            }),
            ("definite", "", "int_0^1 x^2 dx = 5/7", |b, s| {
                b.rect(rect(42.0, 72.0, 16.0, 52.0), 0..3);
                let r = right(b);
                b.piece("0", 4, r + 2.0, 122.0, 22.0, s);
                b.piece("1", 6, r + 2.0, 72.0, 22.0, s);
                let r2 = right(b);
                b.piece(" x", 7, r2 + 2.0, 100.0, 36.0, s);
                let r = right(b);
                b.piece("2", 10, r + 2.0, 72.0, 22.0, s);
                let r = right(b);
                b.piece(" dx = 5/7", 11, r + 2.0, 100.0, 36.0, s);
            }),
            ("limit", "", "lim_{x->0} sin(x)/x = 0", |b, s| {
                b.piece("lim", 0, 40.0, 56.0, 36.0, s);
                let at = "lim_{x->0} sin(x)/x = 0".find('x').unwrap();
                b.piece("x", at, 34.0, 92.0, 26.0, s);
                b.rect(rect(58.0, 84.0, 18.0, 2.0), at + 1..at + 3);
                b.rect(rect(76.0, 80.0, 8.0, 10.0), at + 1..at + 3);
                b.piece("0", at + 3, 88.0, 92.0, 26.0, s);
                b.piece(" sin(x)/x = 0", 10, 140.0, 56.0, 36.0, s);
            }),
            ("trig-value", "", "sin(pi/6) = sqrt(3)/2", |b, s| {
                b.piece("sin(pi/6) = ", 0, 40.0, 100.0, 36.0, s);
                let r = right(b);
                b.rect(rect(r, 76.0, 16.0, 34.0), 12..16);
                b.rect(rect(r + 8.0, 72.0, 58.0, 2.5), 12..16);
                let r2 = right(b);
                b.piece("(3)", 16, r2 - 46.0, 92.0, 30.0, s);
                let r3 = right(b);
                b.piece("/2", 19, r3 + 2.0, 100.0, 36.0, s);
            }),
            ("sum", "", "sum_{n=1}^10 n = 3", |b, s| {
                b.piece("sum", 0, 40.0, 100.0, 36.0, s);
                let r = right(b);
                b.piece("n=1", 5, r + 2.0, 124.0, 22.0, s);
                b.piece("10", 9, r + 2.0, 72.0, 22.0, s);
                let r2 = right(b);
                b.piece(" n = 3", 12, r2 + 2.0, 100.0, 36.0, s);
            }),
        ];
        let (mut tinted, mut sure_n, mut matched, mut total) = (0usize, 0usize, 0usize, 0usize);
        let mut violations = 0usize;
        for (name, prev, line, build) in &cases {
            let corr = crate::insight::correction(prev, line);
            let (mut t, mut su, mut ma) = (0usize, 0usize, 0usize);
            for seed in 0..4u32 {
                total += 1;
                let mut b = Built::default();
                build(&mut b, seed);
                let Some(c) = &corr else { continue };
                if c.sure {
                    su += 1;
                }
                let want = b.want(&c.wrong);
                let got = strokes_of(line, c.wrong.clone(), &b.strokes);
                if let Some(g) = &got {
                    if *g != want {
                        violations += 1;
                        eprintln!("SAFETY {name} seed {seed}: got {g:?} want {want:?} span {:?} owners {:?}", c.wrong, b.owner);
                    }
                    ma += 1;
                }
                if c.sure && got.as_deref() == Some(want.as_slice()) && !want.is_empty() {
                    t += 1;
                }
            }
            tinted += t;
            sure_n += su;
            matched += ma;
            eprintln!("measure {name}: tinted {t}/4 (sure {su}, matched {ma}, correction {corr:?})");
            if matches!(*name, "root-answer" | "fraction-numerator") {
                assert_eq!(t, 4, "{name}: {prev} -> {line} must tint all four seeds (sure {su}, matched {ma}, correction {corr:?})");
            }
        }
        eprintln!("measure total: tinted {tinted}/{total}, sure {sure_n}, matched {matched}, violations {violations}");
        assert_eq!(violations, 0, "a sure match never tints ink outside its span");
        assert!(tinted >= 60, "generated ink slips should mostly tint, got {tinted}/{total}");
    }
}
