use super::*;

/// Splits one exact `left = right` claim at the top level. Relation signs,
/// repeated equals, unbalanced brackets and empty sides are refused; callers
/// choose the lane-specific error for that refusal.
pub(super) fn split_exact_equality(text: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    let mut equals = None;
    for (at, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '<' | '>' | '≈' | '≤' | '≥' | '≠' if depth == 0 => return None,
            '=' if depth == 0 => {
                if equals.is_some() {
                    return None;
                }
                equals = Some(at);
            }
            _ => {}
        }
        if depth < 0 {
            return None;
        }
    }
    if depth != 0 {
        return None;
    }
    let at = equals?;
    let left = text[..at].trim();
    let right = text[at + 1..].trim();
    if left.is_empty() || right.is_empty() {
        return None;
    }
    Some((left, right))
}

/// Why an expression was not accepted. Every case is a refusal, never a guess.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParseError {
    Empty,
    UnexpectedEnd,
    Unexpected(char),
    UnsupportedVariable(char),
    MultipleVariables,
    NonIntegerPower,
    PowerTooLarge,
    DivisionByZero,
    Overflow,
    TooDeep,
    /// A bracketed root index, as in `sqrt[3](2)`, has no exact value for
    /// that radicand in this checker, so it stays grey.
    UnsupportedRoot,
}

pub(super) const DEEP: u8 = 64;

/// Total nodes one parse may build. `DEEP` bounds nesting, but a flat chain
/// such as `1+1+...` builds a left-deep tree as deep as its term count, and
/// evaluating, walking or dropping that tree recurses over its depth. The
/// cap stays far past any line that fits a page (graph equations stop at
/// 120 characters) while keeping that depth shallow.
pub(super) const MAX_NODES: usize = 1024;

/// Deepest tree one parse may return, counting every constructor on the
/// longest root-to-leaf path: flat binary chains, unary minus runs, powers
/// and parenthesis or call nesting all spend from this one budget. The
/// checker lanes walk parsed trees recursively, some with large frames in
/// the test profile, so this stays well under the depth where the deepest
/// lane would overflow a 1 MiB thread stack, while a hundred-term worked
/// line (depth 100) still parses.
pub(super) const MAX_TREE_DEPTH: usize = 128;

/// Whether `root` sits deeper than `limit`. Iterative, so measuring a deep
/// tree never recurses over it; stops as soon as the limit is passed.
pub(super) fn depth_over(root: &Expr, limit: usize) -> bool {
    let mut stack = vec![(root, 1usize)];
    while let Some((node, depth)) = stack.pop() {
        if depth > limit {
            return true;
        }
        match node {
            Expr::Neg(a)
            | Expr::Abs(a)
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
            | Expr::Angle(a, _) => stack.push((a, depth + 1)),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Exp(a, b) => {
                stack.push((a, depth + 1));
                stack.push((b, depth + 1));
            }
            Expr::Pow(a, _) => stack.push((a, depth + 1)),
            Expr::Log { base, arg } => {
                stack.push((base, depth + 1));
                stack.push((arg, depth + 1));
            }
            Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => {}
        }
    }
    false
}

/// Parses one-variable expressions in `x`, using exact rationals throughout.
pub fn parse(input: &str) -> Result<Expr, ParseError> {
    parse_var(input, 'x')
}

/// Parses with `var` as the variable letter, still producing `Expr::X`.
/// The fundamental-theorem lane reads an integrand over its dummy letter
/// through this so no second variable node is needed.
pub(crate) fn parse_var(input: &str, var: char) -> Result<Expr, ParseError> {
    let mut p = Parser {
        s: input.chars().collect(),
        at: 0,
        deep: 0,
        nodes: 0,
        saw_x: false,
        integer_end: None,
        var,
        abs_depth: 0,
    };
    p.space();
    if p.peek().is_none() {
        return Err(ParseError::Empty);
    }
    let out = p.expr()?;
    p.space();
    if let Some(c) = p.peek() {
        return Err(if c.is_alphabetic() {
            if p.saw_x {
                ParseError::MultipleVariables
            } else {
                ParseError::UnsupportedVariable(c)
            }
        } else {
            ParseError::Unexpected(c)
        });
    }
    if depth_over(&out, MAX_TREE_DEPTH) {
        return Err(ParseError::TooDeep);
    }
    Ok(out)
}

pub(super) struct Parser {
    pub(super) s: Vec<char>,
    pub(super) at: usize,
    pub(super) deep: u8,
    pub(super) nodes: usize,
    pub(super) saw_x: bool,
    /// The end of the last bare integer literal this parser read, when the
    /// primary it belongs to was that literal. A fraction directly after it
    /// is a mixed number, never a separate product.
    pub(super) integer_end: Option<usize>,
    /// The letter read as the variable. `x` everywhere except a lexed
    /// dummy integration variable, which the fundamental-theorem lane
    /// reads as `x` in the integrand.
    pub(super) var: char,
    /// Bars open inside bars: a closing bar must not be read as the
    /// opening of an implicit factor, so this counts the enclosing
    /// absolute values the inner expression is parsed under.
    pub(super) abs_depth: u8,
}

impl Parser {
    pub(super) fn peek(&self) -> Option<char> {
        self.s.get(self.at).copied()
    }

    pub(super) fn space(&mut self) {
        while self.peek().is_some_and(|c| c.is_whitespace()) {
            self.at += 1;
        }
    }

    pub(super) fn eat_var(&mut self) -> Option<char> {
        let v = self.var;
        self.eat(&v.to_string())
    }

    pub(super) fn eat(&mut self, any: &str) -> Option<char> {
        let c = self.peek().filter(|c| any.contains(*c))?;
        self.at += 1;
        Some(c)
    }

    /// Counts one built node, so a flat chain cannot grow the tree past
    /// `MAX_NODES` however many terms the line offers.
    pub(super) fn bump(&mut self) -> Result<(), ParseError> {
        self.nodes += 1;
        if self.nodes > MAX_NODES {
            return Err(ParseError::TooDeep);
        }
        Ok(())
    }

    pub(super) fn expr(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.term()?;
        loop {
            self.space();
            match self.peek() {
                Some('+') => {
                    self.at += 1;
                    let right = self.term()?;
                    self.bump()?;
                    left = Expr::Add(Box::new(left), Box::new(right));
                }
                Some(c) if "-−–".contains(c) => {
                    self.at += 1;
                    let right = self.term()?;
                    self.bump()?;
                    left = Expr::Sub(Box::new(left), Box::new(right));
                }
                _ => return Ok(left),
            }
        }
    }

    pub(super) fn term(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.unary()?;
        loop {
            self.space();
            match self.peek() {
                Some(c) if "*×·".contains(c) => {
                    self.at += 1;
                    let right = self.unary()?;
                    self.bump()?;
                    left = Expr::Mul(Box::new(left), Box::new(right));
                }
                Some(c) if "/÷".contains(c) => {
                    self.at += 1;
                    let right = self.unary()?;
                    if right.constant().is_some_and(|v| v.is_zero()) {
                        return Err(ParseError::DivisionByZero);
                    }
                    self.bump()?;
                    left = Expr::Div(Box::new(left), Box::new(right));
                }
                // Implicit multiplication only where it is unambiguous: 2x,
                // 2(x+1), (x+1)(x-2), 2pi, 2sin(x), 2sqrt(x). A number after a
                // number stays invalid.
                _ if self.at_implicit_factor() => {
                    let right = self.unary()?;
                    self.bump()?;
                    left = Expr::Mul(Box::new(left), Box::new(right));
                }
                _ => return Ok(left),
            }
        }
    }

    pub(super) fn unary(&mut self) -> Result<Expr, ParseError> {
        self.deep += 1;
        if self.deep > DEEP {
            self.deep -= 1;
            return Err(ParseError::TooDeep);
        }
        let out = self.unary_inner();
        self.deep -= 1;
        out
    }

    pub(super) fn unary_inner(&mut self) -> Result<Expr, ParseError> {
        self.space();
        match self.peek() {
            Some('+') => {
                self.at += 1;
                self.unary()
            }
            Some(c) if "-−–".contains(c) => {
                self.at += 1;
                self.bump()?;
                Ok(Expr::Neg(Box::new(self.unary()?)))
            }
            _ => self.power(),
        }
    }

    pub(super) fn power(&mut self) -> Result<Expr, ParseError> {
        let mut base = self.primary()?;
        let written_end = self.at;
        self.space();
        // An integer literal immediately followed by a fraction is a mixed
        // number: `2 1/2` is two and a half, never `2 * (1/2)`. A letter or
        // any other primary before the fraction keeps its usual meaning.
        if self.integer_end == Some(written_end)
            && self.peek().is_some_and(|c| c.is_ascii_digit())
        {
            if let Some(fraction) = self.mixed_fraction()? {
                self.bump()?;
                base = Expr::Add(Box::new(base), Box::new(fraction));
                self.integer_end = None;
                self.space();
            }
        }
        if self.eat("^").is_some() {
            return self.written_power(base);
        }
        if self.peek().is_some_and(is_superscript) {
            let by = self.superscript()?;
            self.bump()?;
            return Ok(Expr::Pow(Box::new(base), by));
        }
        if self.peek() == Some('%') && self.s.get(self.at + 1).is_none_or(|c| !c.is_ascii_digit()) {
            self.at += 1;
            self.bump()?;
            return Ok(Expr::Div(
                Box::new(base),
                Box::new(Expr::Number(Rational::from_int(100))),
            ));
        }
        Ok(base)
    }

    /// An integer exponent stays polynomial; a written one with a variable
    /// becomes `Exp`. A parenthesized constant exponent with denominator two
    /// desugars through the principal square root. A constant base with a
    /// constant fractional exponent whose exact value is rational, as in
    /// `8^(1/3)`, folds to that rational, and one whose value is not, as in
    /// `2^(1/3)`, stays a power. A negative base is refused there.
    pub(super) fn written_power(&mut self, base: Expr) -> Result<Expr, ParseError> {
        self.space();
        let start = self.at;
        // After a number or `e` the power may well be meant to run on, as in
        // `e^2(x+1)`; after anything else it ends where its digits do.
        let ends = !matches!(base, Expr::Number(_) | Expr::E | Expr::Pi);
        match self.exponent(ends) {
            Ok(by) => {
                self.bump()?;
                Ok(Expr::Pow(Box::new(base), by))
            }
            Err(ParseError::NonIntegerPower) => {
                self.at = start;
                self.space();
                // An unbracketed signed variable exponent (`e^-x`) reads as
                // the exponential of the negated variable. Only the bare
                // variable may follow the sign: a digit, bracket or further
                // power would extend the exponent ambiguously, so those stay
                // refused. The signed-integer path above is untouched, so
                // `2^-1` still parses as the exact rational one half.
                if matches!(self.peek(), Some('-' | '−')) {
                    let signed_at = self.at;
                    self.at += 1;
                    self.space();
                    if self.peek() == Some(self.var)
                        && !self.s.get(self.at + 1).is_some_and(|c| {
                            c.is_ascii_alphanumeric() || *c == '^' || *c == '(' || *c == '\'' || *c == '′'
                        })
                    {
                        self.at += 1;
                        return Ok(Expr::Exp(
                            Box::new(base),
                            Box::new(Expr::Neg(Box::new(Expr::X))),
                        ));
                    }
                    self.at = signed_at;
                }
                // A function call may be the whole exponent with no
                // brackets (`2^sin(x)`, `3^sqrt(x)`); another letter or
                // digit would leave the rest of the line unread.
                let callable = self.peek() == Some('(')
                    || self.peek() == Some(self.var)
                    || self.at_trig_name()
                    || self.at_log_name()
                    || self.word_at("sqrt")
                    || self.word_at("abs");
                let exponent = match self.peek() {
                    _ if callable => self.primary()?,
                    _ => return Err(ParseError::NonIntegerPower),
                };
                self.bump()?;
                match exponent.constant() {
                    Some(value) if value.denom() == 1 || value.denom() == 2 => {
                        let extra = if value.denom() == 2 {
                            let numer = value.numer();
                            if numer == 1 || numer == -1 {
                                2
                            } else {
                                expr_nodes_capped(&base, MAX_NODES + 1).saturating_add(3)
                            }
                        } else {
                            0
                        };
                        self.nodes = self.nodes.saturating_add(extra);
                        if self.nodes > MAX_NODES {
                            return Err(ParseError::TooDeep);
                        }
                        half_power(base, value)
                    }
                    Some(value) => match base
                        .constant()
                        .and_then(|known| rational_power(known, value))
                    {
                        Some(exact) => Ok(Expr::Number(exact)),
                        None if base.constant().is_none_or(|known| known.numer() > 0) => {
                            Ok(Expr::Exp(Box::new(base), Box::new(Expr::Number(value))))
                        }
                        None => Err(ParseError::NonIntegerPower),
                    },
                    None => Ok(Expr::Exp(Box::new(base), Box::new(exponent))),
                }
            }
            Err(e) => Err(e),
        }
    }

    pub(super) fn primary(&mut self) -> Result<Expr, ParseError> {
        self.bump()?;
        self.space();
        if self.eat("(").is_some() {
            let out = self.expr()?;
            self.space();
            if self.eat(")").is_none() {
                return Err(match self.peek() {
                    Some(c) => ParseError::Unexpected(c),
                    None => ParseError::UnexpectedEnd,
                });
            }
            return Ok(out);
        }
        if self.peek() == Some('√') {
            self.at += 1;
            self.space();
            if self.peek() == Some('[') {
                return self.indexed_root();
            }
            return Ok(Expr::Sqrt(Box::new(self.primary()?)));
        }
        if self.eat("|").is_some() {
            self.abs_depth = self.abs_depth.saturating_add(1);
            let inner = self.expr();
            self.abs_depth = self.abs_depth.saturating_sub(1);
            let out = inner?;
            self.space();
            if self.eat("|").is_none() {
                return Err(match self.peek() {
                    Some(c) => ParseError::Unexpected(c),
                    None => ParseError::UnexpectedEnd,
                });
            }
            self.bump()?;
            return Ok(Expr::Abs(Box::new(out)));
        }
        if self.keyword("abs") {
            return Ok(Expr::Abs(Box::new(self.call_arg()?)));
        }
        if self.keyword("sqrt") {
            self.space();
            if self.peek() == Some('[') {
                return self.indexed_root();
            }
            return Ok(Expr::Sqrt(Box::new(self.call_arg()?)));
        }
        if self.keyword("ln") {
            return Ok(Expr::Log {
                base: Box::new(Expr::E),
                arg: Box::new(self.call_arg()?),
            });
        }
        if self.keyword("log") {
            if self.eat("_").is_none() {
                return Err(ParseError::UnsupportedVariable('l'));
            }
            let base = self.primary()?;
            return Ok(Expr::Log {
                base: Box::new(base),
                arg: Box::new(self.call_arg()?),
            });
        }
        if self.keyword("arcsin") {
            return Ok(Expr::Asin(Box::new(self.inverse_arg()?)));
        }
        if self.keyword("arccos") {
            return Ok(Expr::Acos(Box::new(self.inverse_arg()?)));
        }
        if self.keyword("arctan") {
            return Ok(Expr::Atan(Box::new(self.inverse_arg()?)));
        }
        if self.keyword("asin") {
            return Ok(Expr::Asin(Box::new(self.inverse_arg()?)));
        }
        if self.keyword("acos") {
            return Ok(Expr::Acos(Box::new(self.inverse_arg()?)));
        }
        if self.keyword("atan") {
            return Ok(Expr::Atan(Box::new(self.inverse_arg()?)));
        }
        if self.keyword("sin") {
            if self.inverse_marker() {
                return Ok(Expr::Asin(Box::new(self.inverse_arg()?)));
            }
            let by = self.trig_power_marker()?;
            let node = Expr::Sin(Box::new(self.trig_arg()?));
            return self.trig_pow(node, by);
        }
        if self.keyword("cos") {
            if self.inverse_marker() {
                return Ok(Expr::Acos(Box::new(self.inverse_arg()?)));
            }
            let by = self.trig_power_marker()?;
            let node = Expr::Cos(Box::new(self.trig_arg()?));
            return self.trig_pow(node, by);
        }
        if self.keyword("tan") {
            if self.inverse_marker() {
                return Ok(Expr::Atan(Box::new(self.inverse_arg()?)));
            }
            let by = self.trig_power_marker()?;
            let node = Expr::Tan(Box::new(self.trig_arg()?));
            return self.trig_pow(node, by);
        }
        if self.keyword("sec") {
            let by = self.trig_power_marker()?;
            let node = Expr::Sec(Box::new(self.trig_arg()?));
            return self.trig_pow(node, by);
        }
        if self.keyword("csc") {
            let by = self.trig_power_marker()?;
            let node = Expr::Csc(Box::new(self.trig_arg()?));
            return self.trig_pow(node, by);
        }
        if self.keyword("cot") {
            let by = self.trig_power_marker()?;
            let node = Expr::Cot(Box::new(self.trig_arg()?));
            return self.trig_pow(node, by);
        }
        if self.keyword("pi") {
            return Ok(Expr::Pi);
        }
        if self.keyword("e") {
            return Ok(Expr::E);
        }
        if self.eat("π").is_some() {
            return Ok(Expr::Pi);
        }
        if self.eat("\\").is_some() {
            if self.keyword("pi") {
                return Ok(Expr::Pi);
            }
            return Err(ParseError::Unexpected('\\'));
        }
        if self.eat_var().is_some() {
            self.saw_x = true;
            return Ok(Expr::X);
        }
        if self.peek().is_some_and(|c| c.is_ascii_digit() || c == '.') {
            return self.number();
        }
        Err(match self.peek() {
            Some(c) if c.is_alphabetic() => {
                if self.saw_x {
                    ParseError::MultipleVariables
                } else {
                    ParseError::UnsupportedVariable(c)
                }
            }
            Some(c) => ParseError::Unexpected(c),
            None => ParseError::UnexpectedEnd,
        })
    }

    pub(super) fn keyword(&mut self, word: &str) -> bool {
        if !self.word_at(word) {
            return false;
        }
        self.at += word.chars().count();
        true
    }

    pub(super) fn word_at(&self, word: &str) -> bool {
        let mut at = self.at;
        for c in word.chars() {
            if self.s.get(at) != Some(&c) {
                return false;
            }
            at += 1;
        }
        !self.s.get(at).is_some_and(|c| c.is_ascii_alphanumeric())
    }

    pub(super) fn keyword_ci(&mut self, word: &str) -> bool {
        let len = word.chars().count();
        if self.s.len() < self.at + len {
            return false;
        }
        let same = self.s[self.at..self.at + len]
            .iter()
            .zip(word.chars())
            .all(|(left, right)| left.eq_ignore_ascii_case(&right));
        if !same {
            return false;
        }
        if self.s.get(self.at + len).is_some_and(|c| c.is_ascii_alphanumeric()) {
            return false;
        }
        self.at += len;
        true
    }

    pub(super) fn at_trig_name(&self) -> bool {
        [
            "sin", "cos", "tan", "sec", "csc", "cot", "asin", "acos", "atan", "arcsin",
            "arccos", "arctan",
        ]
        .iter()
        .any(|name| self.word_at(name))
    }

    /// The inverse-function marker after a trigonometric name: `^-1`,
    /// `^(-1)` or the superscript `⁻¹`. It only counts directly after the
    /// name, so `sin(x)^-1` keeps its reciprocal reading in `power`.
    pub(super) fn inverse_marker(&mut self) -> bool {
        self.space();
        let rest = &self.s[self.at..];
        let width = if rest.starts_with(&['⁻', '¹']) {
            2
        } else if rest.starts_with(&['^', '-', '1']) || rest.starts_with(&['^', '−', '1']) {
            3
        } else if rest.starts_with(&['^', '(', '-', '1', ')'])
            || rest.starts_with(&['^', '(', '−', '1', ')'])
        {
            5
        } else {
            return false;
        };
        self.at += width;
        true
    }

    pub(super) fn at_pi(&self) -> bool {
        self.word_at("pi")
            || self.peek() == Some('π')
            || (self.peek() == Some('\\')
                && self.s[self.at..].starts_with(&['\\', 'p', 'i'])
                && !self
                    .s
                    .get(self.at + 3)
                    .is_some_and(|c| c.is_ascii_alphanumeric()))
    }

    pub(super) fn at_implicit_factor(&self) -> bool {
        self.peek().is_some_and(|c| {
            c == self.var || c == '(' || (c == '|' && self.abs_depth == 0)
        })
            || self.at_pi()
            || self.at_trig_name()
            || self.at_log_name()
            || self.word_at("abs")
            || self.word_at("sqrt")
            || self.word_at("e")
    }

    pub(super) fn at_log_name(&self) -> bool {
        self.word_at("ln") || self.word_at("log")
    }

    pub(super) fn trig_arg(&mut self) -> Result<Expr, ParseError> {
        self.space();
        if self.peek() != Some('(') {
            return self.bare_arg(true);
        }
        let _ = self.eat("(");
        let value = self.expr()?;
        self.space();
        let unit = if self.eat("°").is_some()
            || self.keyword_ci("degrees")
            || self.keyword_ci("degree")
            || self.keyword_ci("deg")
        {
            Some(AngleUnit::Degrees)
        } else if self.keyword_ci("radians") || self.keyword_ci("radian") || self.keyword_ci("rad")
        {
            Some(AngleUnit::Radians)
        } else {
            None
        };
        self.space();
        if self.eat(")").is_none() {
            return Err(match self.peek() {
                Some(c) => ParseError::Unexpected(c),
                None => ParseError::UnexpectedEnd,
            });
        }
        if unit.is_some() {
            self.bump()?;
        }
        Ok(match unit {
            Some(unit) => Expr::Angle(Box::new(value), unit),
            None => value,
        })
    }

    pub(super) fn call_arg(&mut self) -> Result<Expr, ParseError> {
        self.space();
        if self.peek() != Some('(') {
            return self.bare_arg(false);
        }
        let _ = self.eat("(");
        let out = self.expr()?;
        self.space();
        if self.eat(")").is_none() {
            return Err(match self.peek() {
                Some(c) => ParseError::Unexpected(c),
                None => ParseError::UnexpectedEnd,
            });
        }
        Ok(out)
    }

    /// One bracketed root index and its parenthesized radicand, as in
    /// `sqrt[3](8)`. Index two is the ordinary square root. Any other index
    /// is read exactly only when the radicand is a perfect power of that
    /// degree, so `sqrt[3](8)` folds to the same exact value as `8^(1/3)`;
    /// an irrational root refuses instead of being approximated.
    fn indexed_root(&mut self) -> Result<Expr, ParseError> {
        self.at += 1;
        self.space();
        let start = self.at;
        let mut index = 0u32;
        while let Some(digit) = self.peek().and_then(|c| c.to_digit(10)) {
            index = index
                .checked_mul(10)
                .and_then(|value| value.checked_add(digit))
                .ok_or(ParseError::PowerTooLarge)?;
            self.at += 1;
        }
        if self.at == start {
            return Err(ParseError::UnsupportedRoot);
        }
        self.space();
        if self.eat("]").is_none() {
            return Err(ParseError::UnsupportedRoot);
        }
        let radicand = self.call_arg()?;
        match index {
            1 => Ok(radicand),
            2 => Ok(Expr::Sqrt(Box::new(radicand))),
            _ => match radicand.constant().and_then(|value| value.exact_root(index)) {
                Some(value) => Ok(Expr::Number(value)),
                None => Err(ParseError::UnsupportedRoot),
            },
        }
    }

    /// The fraction part of a mixed number at the current position, as
    /// `numerator/denominator`. Returns `None` without moving when the text
    /// is not a plain fraction, so `2 3` stays the invalid `2 3`.
    fn mixed_fraction(&mut self) -> Result<Option<Expr>, ParseError> {
        let start = self.at;
        let mut at = start;
        while self.s.get(at).is_some_and(|c| c.is_ascii_digit()) {
            at += 1;
        }
        if at == start {
            return Ok(None);
        }
        let slash = self.spaces_from(at);
        if !matches!(self.s.get(slash), Some('/' | '÷')) {
            return Ok(None);
        }
        if !self
            .s
            .get(self.spaces_from(slash + 1))
            .is_some_and(|c| c.is_ascii_digit())
        {
            return Ok(None);
        }
        let numerator = match self.number()? {
            Expr::Number(value) => value,
            _ => unreachable!("number builds a number"),
        };
        self.space();
        self.at += 1;
        self.space();
        let denominator = match self.number()? {
            Expr::Number(value) => value,
            _ => unreachable!("number builds a number"),
        };
        if denominator.is_zero() {
            return Err(ParseError::DivisionByZero);
        }
        Ok(Some(Expr::Div(
            Box::new(Expr::Number(numerator)),
            Box::new(Expr::Number(denominator)),
        )))
    }

    fn spaces_from(&self, mut at: usize) -> usize {
        while self.s.get(at).is_some_and(|c| c.is_whitespace()) {
            at += 1;
        }
        at
    }

    /// An inverse trigonometric argument: parenthesized as usual, or the
    /// bare form `asin 2x`, which reads only the coefficient and variable.
    pub(super) fn inverse_arg(&mut self) -> Result<Expr, ParseError> {
        self.space();
        if self.peek() == Some('(') {
            self.call_arg()
        } else {
            self.bare_arg(true)
        }
    }

    /// The optional power written on a trigonometric name, as in
    /// `sin^2(x)` or `sin\u{00b2}x`. It counts only directly after the
    /// name, before the argument, so `sin(x)^2` keeps its usual reading
    /// in `power` and `sin^-1` keeps the inverse marker handled first.
    pub(super) fn trig_power_marker(&mut self) -> Result<Option<i32>, ParseError> {
        self.space();
        if self.peek() == Some('^') {
            self.at += 1;
            self.space();
            let paren = self.eat("(").is_some();
            self.space();
            let negative = self.eat("-").is_some();
            self.space();
            let start = self.at;
            while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                self.at += 1;
            }
            if start == self.at {
                return Err(ParseError::NonIntegerPower);
            }
            let text: String = self.s[start..self.at].iter().collect();
            let magnitude: i32 = text.parse().map_err(|_| ParseError::Overflow)?;
            if paren {
                self.space();
                if self.eat(")").is_none() {
                    return Err(ParseError::NonIntegerPower);
                }
            }
            return Ok(Some(if negative { -magnitude } else { magnitude }));
        }
        if self.peek().is_some_and(is_superscript) {
            return Ok(Some(self.superscript()?));
        }
        Ok(None)
    }

    pub(super) fn trig_pow(&mut self, node: Expr, by: Option<i32>) -> Result<Expr, ParseError> {
        match by {
            None => Ok(node),
            Some(by) => {
                self.bump()?;
                Ok(Expr::Pow(Box::new(node), by))
            }
        }
    }

    /// A bracketless argument that is unambiguous: one variable, one
    /// number, `pi` or `e`, or, when `coeff` holds, a number times the
    /// variable as in `sin 2x`. A following power, slash or `pi` is
    /// refused rather than guessed, because `sin x^2`, `sin x/2` and
    /// `ln 2x` each carry a second usual reading. `ln` and `sqrt` pass
    /// no coefficient, so `ln 2x` stays refused as before.
    pub(super) fn bare_arg(&mut self, coeff: bool) -> Result<Expr, ParseError> {
        self.space();
        let out = match self.peek() {
            Some(c) if c.is_ascii_digit() || c == '.' => {
                let n = self.number()?;
                self.space();
                if self.peek() == Some(self.var) {
                    if !coeff {
                        return Err(ParseError::Unexpected(self.var));
                    }
                    self.at += 1;
                    self.saw_x = true;
                    Expr::Mul(Box::new(n), Box::new(Expr::X))
                } else if self.at_pi() {
                    return Err(ParseError::Unexpected('\u{03c0}'));
                } else {
                    n
                }
            }
            Some(c) if c == self.var => {
                self.at += 1;
                self.saw_x = true;
                Expr::X
            }
            Some('|') => {
                // `ln|x|`: an absolute value is one whole argument, never
                // a piece of a larger unread argument.
                self.primary()?
            }
            _ if self.at_pi() => {
                if self.keyword("pi") || self.eat("\u{03c0}").is_some() {
                    Expr::Pi
                } else {
                    let _ = self.eat("\\");
                    if self.keyword("pi") {
                        Expr::Pi
                    } else {
                        return Err(ParseError::Unexpected('\\'));
                    }
                }
            }
            _ if self.word_at("e") => {
                self.keyword("e");
                Expr::E
            }
            Some(c) => {
                return Err(match c {
                    c if c.is_alphabetic() => {
                        if self.saw_x {
                            ParseError::MultipleVariables
                        } else {
                            ParseError::UnsupportedVariable(c)
                        }
                    }
                    c => ParseError::Unexpected(c),
                });
            }
            None => return Err(ParseError::UnexpectedEnd),
        };
        self.space();
        match self.peek() {
            Some('^') => Err(ParseError::Unexpected('^')),
            Some('/') | Some('\u{00f7}') if !matches!(out, Expr::Abs(_)) => {
                Err(ParseError::Unexpected('/'))
            }
            _ => Ok(out),
        }
    }

    pub(super) fn number(&mut self) -> Result<Expr, ParseError> {
        let (mut n, mut d) = (0i128, 1i128);
        let (mut digits, mut dot, mut places) = (0, false, 0);
        while let Some(c) = self.peek() {
            match c {
                '0'..='9' => {
                    n = n
                        .checked_mul(10)
                        .and_then(|v| v.checked_add(c as i128 - '0' as i128))
                        .ok_or(ParseError::Overflow)?;
                    if dot {
                        d = d.checked_mul(10).ok_or(ParseError::Overflow)?;
                        places += 1;
                    }
                    digits += 1;
                    self.at += 1;
                }
                '.' if !dot => {
                    dot = true;
                    self.at += 1;
                }
                _ => break,
            }
        }
        if digits == 0 {
            return Err(ParseError::Unexpected('.'));
        }
        if dot && places == 0 {
            return Err(ParseError::Unexpected('.'));
        }
        let value = Rational::new(n, d).ok_or(ParseError::Overflow)?;
        self.integer_end = (!dot).then_some(self.at);
        Ok(Expr::Number(value))
    }

    /// A whole power. `ends` says that a bracket or a named function touching
    /// its last digit starts a new factor, as in `x^2(x+1)` and `x^2sin(x)`.
    pub(super) fn exponent(&mut self, ends: bool) -> Result<i32, ParseError> {
        self.space();
        let paren = self.eat("(").is_some();
        self.space();
        let sign = if self.eat("+").is_some() {
            1
        } else if self.eat("-−–").is_some() {
            -1
        } else {
            1
        };
        self.space();
        let mut n = 0i64;
        let mut any = false;
        while let Some(c) = self.peek() {
            let Some(v) = c.to_digit(10) else { break };
            n = n
                .checked_mul(10)
                .and_then(|n| n.checked_add(v as i64))
                .ok_or(ParseError::PowerTooLarge)?;
            any = true;
            self.at += 1;
        }
        if !any {
            return Err(if self.peek().is_none() {
                ParseError::UnexpectedEnd
            } else {
                ParseError::NonIntegerPower
            });
        }
        // Only a character touching the exponent makes it non-integer. A
        // space can start implicit multiplication, as in `2^3 x`.
        let next = self.peek();
        self.space();
        if paren {
            if self.peek() != Some(')') {
                return Err(ParseError::NonIntegerPower);
            }
            self.at += 1;
        } else if !(ends && self.starts_factor())
            && next.is_some_and(|c| c == '.' || c == '(' || c == '^' || c.is_alphabetic())
        {
            return Err(ParseError::NonIntegerPower);
        }
        i32::try_from(sign * n).map_err(|_| ParseError::PowerTooLarge)
    }

    /// Whether a bracket, a power of `e` or the name of a function comes next.
    fn starts_factor(&self) -> bool {
        const NAMES: [&str; 13] = [
            "sin", "cos", "tan", "sec", "csc", "cot", "asin", "acos", "atan", "arc", "ln", "log",
            "sqrt",
        ];
        let rest: String = self.s[self.at..].iter().take(4).collect();
        rest.starts_with('(') || rest.starts_with("e^") || NAMES.iter().any(|name| rest.starts_with(name))
    }

    pub(super) fn superscript(&mut self) -> Result<i32, ParseError> {
        let mut n = 0i64;
        let mut any = false;
        while let Some(v) = self.peek().and_then(superscript_digit) {
            n = n
                .checked_mul(10)
                .and_then(|n| n.checked_add(v as i64))
                .ok_or(ParseError::PowerTooLarge)?;
            any = true;
            self.at += 1;
        }
        if !any {
            return Err(ParseError::NonIntegerPower);
        }
        i32::try_from(n).map_err(|_| ParseError::PowerTooLarge)
    }
}

/// Counts AST nodes iteratively up to `limit`, preventing exponential
/// duplication in desugarings like `half_power` from bypassing `MAX_NODES`.
fn expr_nodes_capped(expr: &Expr, limit: usize) -> usize {
    let mut stack = vec![expr];
    let mut count = 0usize;
    while let Some(node) = stack.pop() {
        count += 1;
        if count >= limit {
            return limit;
        }
        match node {
            Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => {}
            Expr::Neg(a)
            | Expr::Pow(a, _)
            | Expr::Sqrt(a)
            | Expr::Abs(a)
            | Expr::Sin(a)
            | Expr::Cos(a)
            | Expr::Tan(a)
            | Expr::Sec(a)
            | Expr::Csc(a)
            | Expr::Cot(a)
            | Expr::Asin(a)
            | Expr::Acos(a)
            | Expr::Atan(a)
            | Expr::Angle(a, _) => stack.push(a),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Exp(a, b)
            | Expr::Log { base: a, arg: b } => {
                stack.push(a);
                stack.push(b);
            }
        }
    }
    count
}

/// Desugars a constant exponent with denominator one or two. An integer
/// exponent stays an integer power with its usual domain; an odd half
/// exponent is the matching integer power of the principal square root, so
/// the written domain is exactly the square root's domain.
pub(super) fn half_power(base: Expr, value: Rational) -> Result<Expr, ParseError> {
    let (numer, denom) = (value.numer(), value.denom());
    if denom == 1 {
        let by = i32::try_from(numer).map_err(|_| ParseError::PowerTooLarge)?;
        return Ok(Expr::Pow(Box::new(base), by));
    }
    if numer != 1 && numer != -1 && expr_nodes_capped(&base, MAX_NODES) * 2 > MAX_NODES {
        return Err(ParseError::TooDeep);
    }
    let root = Expr::Sqrt(Box::new(base.clone()));
    if numer == 1 {
        return Ok(root);
    }
    if numer == -1 {
        return Ok(Expr::Div(
            Box::new(Expr::Number(Rational::ONE)),
            Box::new(root),
        ));
    }
    if numer > 1 {
        let by = i32::try_from((numer - 1) / 2).map_err(|_| ParseError::PowerTooLarge)?;
        return Ok(Expr::Mul(
            Box::new(Expr::Pow(Box::new(base), by)),
            Box::new(root),
        ));
    }
    let by = i32::try_from((-numer - 1) / 2).map_err(|_| ParseError::PowerTooLarge)?;
    Ok(Expr::Div(
        Box::new(Expr::Number(Rational::ONE)),
        Box::new(Expr::Mul(
            Box::new(Expr::Pow(Box::new(base), by)),
            Box::new(root),
        )),
    ))
}

pub(super) fn is_superscript(c: char) -> bool {
    superscript_digit(c).is_some()
}

pub(super) fn superscript_digit(c: char) -> Option<u32> {
    Some(match c {
        '⁰' => 0,
        '¹' => 1,
        '²' => 2,
        '³' => 3,
        '⁴' => 4,
        '⁵' => 5,
        '⁶' => 6,
        '⁷' => 7,
        '⁸' => 8,
        '⁹' => 9,
        _ => return None,
    })
}
