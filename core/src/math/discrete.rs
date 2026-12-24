use std::collections::{BTreeSet, HashMap, HashSet};

use super::*;

/// The exact work bounds of the discrete lane. Anything past a bound stays
/// grey; no bound is ever crossed by sampling or by a float.
const MAX_LOGIC_VARS: usize = 10;
const MAX_SET_NAMES: usize = 8;
const MAX_LITERAL_ELEMENTS: usize = 64;
const MAX_COUNT_ARG: i128 = 10_000;
const MAX_MODULUS: i128 = 1_000_000_000;
/// Moduli up to this size are decided over every residue class.
const FULL_RESIDUE_MODULUS: i128 = 512;
const MAX_DEPTH: usize = 64;
/// Binary operators in one written chain. The counting evaluator folds
/// left-deep spines iteratively, but dropping still recurses over the tree,
/// so a chain past this many nodes stays grey instead of recursing without
/// bound.
const MAX_CHAIN_NODES: usize = 512;
/// Characters in one congruence or Big-O side, and in a congruence
/// modulus, before any of it reaches the shared parser. Conversion through
/// `Polynomial::from_expr` and `RationalFunction::from_expr` recurses per
/// written operator, and a flat side written cheapest (`x+`, `x*`, `1+`)
/// spends two characters per operator, so 128 characters bounds the
/// conversion recursion to about 64 levels: measured on a 1 MiB thread in
/// the test profile, flat addition, multiplication and division chains
/// judge exactly at 128 terms (both conversions), while the review found
/// aborts from 240 Big-O terms before the shared parser depth cap. A
/// longer side or modulus stays grey here, on its own terms.
const MAX_POLY_SIDE_CHARS: usize = 128;

/// Bounds one congruence or Big-O side for the shared parser conversion:
/// total length and bracket nesting alike.
fn check_poly_side(text: &str) -> Result<(), StepError> {
    if text.chars().count() > MAX_POLY_SIDE_CHARS {
        return Err(StepError::DiscreteRange);
    }
    let mut depth = 0usize;
    for c in text.chars() {
        match c {
            '(' | '{' | '[' => {
                depth += 1;
                if depth > MAX_DEPTH {
                    return Err(StepError::DiscreteRange);
                }
            }
            ')' | '}' | ']' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    Ok(())
}

/// Whether a line belongs to the bounded discrete-math lane. Detection is
/// deliberately narrow: ordinary algebra, numeric, limit, series, trig and
/// given lines keep their own lanes and are never claimed here.
pub fn is_discrete_claim(input: &str) -> bool {
    let text = input.trim();
    if text.is_empty() {
        return false;
    }
    // A probability claim keeps the probability lane even when its
    // formula writes `binom(5,2)` or `C(5,2)`, modeled or not.
    if super::probability::is_claim(text) {
        return false;
    }
    // A statistics claim keeps the statistics lane even when its inline
    // data list writes braces, as in `mean of [{}] = 1`.
    if super::stats::is_stats_claim(text) {
        return false;
    }
    big_o_parts(text).is_some()
        || text.contains('≡')
        || has_iff(text)
        || is_definition_shape(text)
        || is_set_shape(text)
        || is_counting_shape(text)
}

fn has_iff(text: &str) -> bool {
    text.contains('↔') || text.contains('⇔') || text.contains("<->")
}

/// Splits `lhs ∈ O(rhs)` or `lhs in O(rhs)` into its two written sides.
fn big_o_parts(text: &str) -> Option<(&str, &str)> {
    let text = text.trim();
    if !text.ends_with(')') {
        return None;
    }
    let open = text.rfind("O(")?;
    let close = matching_close(text, open + 1)?;
    if close != text.len() - 1 {
        return None;
    }
    let before = text[..open].trim_end();
    let lhs = if let Some(lhs) = before.strip_suffix('∈') {
        lhs.trim_end()
    } else {
        let lhs = before.strip_suffix(" in")?;
        lhs.trim_end()
    };
    if lhs.is_empty() {
        return None;
    }
    Some((lhs, &text[open + 2..close]))
}

/// The byte index of the bracket matching the one at `open`, if any.
fn matching_close(text: &str, open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (at, c) in text.char_indices().skip_while(|(at, _)| *at < open) {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(at);
                }
            }
            _ => {}
        }
    }
    None
}

/// Whether a line opens like `A = {…}`: one set name defined by a literal.
/// A parenthesised literal such as `A = ({1,2})` counts; a point such as
/// `A = (1,2)` does not.
fn is_definition_shape(text: &str) -> bool {
    let mut chars = text.trim_start().chars();
    let Some(name) = chars.next() else {
        return false;
    };
    if !name.is_ascii_uppercase() {
        return false;
    }
    let rest: String = chars.collect();
    let Some(rest) = rest.trim_start().strip_prefix('=') else {
        return false;
    };
    let rest = rest.trim_start();
    match rest.chars().next() {
        Some('{' | '∅') => true,
        Some('(') => matches!(rest[1..].trim_start().chars().next(), Some('{' | '∅')),
        _ => false,
    }
}

/// Whether a line is a finite-set definition: one uppercase name defined by
/// a literal expression.
pub fn is_discrete_definition(input: &str) -> bool {
    is_definition_shape(input.trim())
}

/// Whether a line is a finite-set claim that may use definitions from its
/// own typed box. This is an entry path of its own in both the typed and
/// reader checkers, so it mirrors the lane exclusions of
/// `is_discrete_claim`: a probability claim such as `E[X] = {}` and a
/// statistics claim such as `mean of [{}] = 1` keep their own lanes.
pub fn is_discrete_set_claim(input: &str) -> bool {
    let text = input.trim();
    if super::probability::is_claim(text) || super::stats::is_stats_claim(text) {
        return false;
    }
    is_set_shape(text)
}

fn is_set_shape(text: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    let inside_call = inside_call_parens(&chars);
    for (at, c) in chars.iter().enumerate() {
        if inside_call[at] {
            continue;
        }
        if matches!(c, '∪' | '∩' | '∖' | '⊆' | '⊂' | '∅') {
            return true;
        }
    }
    if has_complement_postfix(text) {
        return true;
    }
    has_literal_claim(text)
}

/// Whether each position sits inside the parentheses of a function call,
/// such as `P(A ∪ B)` or `f({1,2})`. Set triggers there belong to the call,
/// not to a set claim: the set parser cannot parse calls, so a line whose
/// only triggers sit inside a call keeps its own lane.
fn inside_call_parens(chars: &[char]) -> Vec<bool> {
    let mut out = vec![false; chars.len()];
    let mut stack: Vec<bool> = Vec::new();
    for (at, c) in chars.iter().enumerate() {
        out[at] = stack.iter().any(|call| *call);
        match c {
            '(' => {
                let prev = (0..at).rev().find(|&i| !chars[i].is_whitespace());
                let call = prev.is_some_and(|i| chars[i].is_ascii_alphabetic());
                stack.push(call);
            }
            ')' => {
                stack.pop();
            }
            _ => {}
        }
    }
    out
}

/// The index of the bracket matching the `)` at `close`, if any.
fn matching_open_idx(chars: &[char], close: usize) -> Option<usize> {
    let mut depth = 0i32;
    for at in (0..=close).rev() {
        match chars[at] {
            ')' => depth += 1,
            '(' => {
                depth -= 1;
                if depth == 0 {
                    return Some(at);
                }
            }
            _ => {}
        }
    }
    None
}

/// Whether the brace group opening at `open` can be a set literal. A
/// group that follows a LaTeX command or another group, as in
/// `\frac{1}{2}` or `\binom{5}{2}`, or a limit-style `_`/`^`, is never a
/// set literal: its preceding character is a letter, `}`, `_` or `^`.
fn brace_is_literal(chars: &[char], open: usize) -> bool {
    let prev = (0..open).rev().find(|&i| !chars[i].is_whitespace());
    prev.and_then(|i| chars.get(i)).is_none_or(|p| {
        !p.is_ascii_alphabetic() && *p != '}' && *p != '_' && *p != '^'
    })
}

/// Whether the inside of a parenthesised complement operand looks like a
/// set expression, as in `(A ∪ B)'` or `({1,2})'`. `(x+1)'` does not: a
/// prime on an ordinary expression stays with its own lane.
fn paren_contents_set_shaped(chars: &[char], open: usize, close: usize) -> bool {
    let mut has_brace = false;
    let mut has_name = false;
    for at in open + 1..close {
        match chars[at] {
            '∪' | '∩' | '∖' | '⊆' | '⊂' | '∅' => return true,
            '{' if brace_is_literal(chars, at) => has_brace = true,
            c if c.is_ascii_uppercase() => has_name = true,
            _ => {}
        }
    }
    has_brace || has_name
}

/// A complement written `A'`, `{1}'`, `A^c` or `A^{c}`. The operand must
/// be set-shaped (an uppercase set name, a literal or a parenthesised set),
/// so prime notation such as `f'(x)` and powers such as `x^c` or `x^{2}`
/// stay with their own lanes. A prime after a name and before `(` is
/// function-prime notation, and triggers inside a function call's
/// parentheses do not count.
fn has_complement_postfix(text: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    let inside_call = inside_call_parens(&chars);
    let prev_at = |at: usize| (0..at).rev().find(|&i| !chars[i].is_whitespace());
    let next_at = |at: usize| (at + 1..chars.len()).find(|&i| !chars[i].is_whitespace());
    // Whether the operand ending just before `at` is a set operand.
    let operand_is_set = |at: usize| -> bool {
        let Some((pi, pc)) = prev_at(at).and_then(|i| chars.get(i).map(|c| (i, *c))) else {
            return false;
        };
        match pc {
            // `F'(x)` is a prime on a function call, not a complement.
            c if c.is_ascii_uppercase() => !(chars.get(at) == Some(&'\'')
                && next_at(at).is_some_and(|n| chars[n] == '(')),
            '}' => {
                // The opening `{` of this literal: a letter before it
                // (`\frac{d}`) or a limit-style `_`/`^` keeps its lane.
                let mut depth = 0i32;
                let mut open = None;
                for i in (0..=pi).rev() {
                    match chars[i] {
                        '}' => depth += 1,
                        '{' => {
                            depth -= 1;
                            if depth == 0 {
                                open = Some(i);
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                open.is_some_and(|oi| brace_is_literal(&chars, oi))
            }
            ')' => matching_open_idx(&chars, pi)
                .is_some_and(|open| paren_contents_set_shaped(&chars, open, pi)),
            _ => false,
        }
    };
    for (at, c) in chars.iter().enumerate() {
        if inside_call[at] {
            continue;
        }
        if *c == '\'' && operand_is_set(at) {
            return true;
        }
        if *c == '^' && operand_is_set(at) {
            match chars.get(at + 1).copied() {
                Some('c' | 'C')
                    if !chars
                        .get(at + 2)
                        .is_some_and(|n| n.is_ascii_alphanumeric()) =>
                {
                    return true;
                }
                Some('{')
                    if matches!(chars.get(at + 2).copied(), Some('c' | 'C'))
                        && chars.get(at + 3).copied() == Some('}') =>
                {
                    return true;
                }
                _ => {}
            }
        }
    }
    false
}

/// A finite literal in claim position, as in `{1,2} = {1,2}`. Limit and
/// series headers put braces after `_` or `^`; those stay with their lanes.
/// A `{` after a letter, as in `\frac{d}{dx}`, after another group, as in
/// the second group of `\frac{1}{2}` or `\binom{5}{2}`, or inside a
/// function call's parentheses is not a literal claim either.
fn has_literal_claim(text: &str) -> bool {
    if !text.contains('=') && !text.contains('⊆') {
        return false;
    }
    let chars: Vec<char> = text.chars().collect();
    let inside_call = inside_call_parens(&chars);
    for (at, c) in chars.iter().enumerate() {
        if *c != '{' || inside_call[at] {
            continue;
        }
        if !brace_is_literal(&chars, at) {
            continue;
        }
        let Some(end) = (at + 1..chars.len()).find(|&i| chars[i] == '}') else {
            continue;
        };
        let inside: String = chars[at + 1..end].iter().collect();
        if inside.contains('{') {
            continue;
        }
        let valid = inside.trim().is_empty()
            || inside.split(',').all(|part| {
                let part = part.trim();
                !part.is_empty()
                    && (part.bytes().all(|b| b.is_ascii_digit())
                        || part.strip_prefix('-').is_some_and(|rest| {
                            !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit())
                        })
                        || part.strip_prefix('−').is_some_and(|rest| {
                            !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit())
                        })
                        || (part.chars().count() == 1 && part.chars().next().is_some_and(|c| c.is_ascii_alphabetic())))
            });
        if valid {
            return true;
        }
    }
    false
}

fn is_counting_shape(text: &str) -> bool {
    if split_exact_equality(text).is_none() {
        return false;
    }
    let chars: Vec<char> = text.chars().collect();
    for (at, c) in chars.iter().enumerate() {
        if *c != '!' {
            continue;
        }
        let prev = (0..at).rev().find(|&i| !chars[i].is_whitespace());
        let postfix = prev
            .and_then(|i| chars.get(i))
            .is_some_and(|p| p.is_ascii_alphanumeric() || *p == ')' || *p == '}');
        // `3! = 7` is a factorial equality; `3! != 7` and `3!=7` are
        // inequalities, whose `!` is not a factorial claim here.
        let mut next = at + 1;
        while chars.get(next).is_some_and(|c| c.is_whitespace()) {
            next += 1;
        }
        let inequality = (next == at + 1 && chars.get(next).copied() == Some('='))
            || (chars.get(next).copied() == Some('!')
                && chars.get(next + 1).copied() == Some('='));
        if postfix && !inequality {
            return true;
        }
    }
    for word in ["factorial(", "binom(", "choose(", "perm("] {
        if text.contains(word) {
            return true;
        }
    }
    for name in ["C(", "P("] {
        for (at, _) in text.match_indices(name) {
            let prev = text[..at].chars().next_back();
            if prev.is_some_and(|p| p.is_ascii_alphabetic()) {
                continue;
            }
            if let Some(close) = matching_close(text, at + 1) {
                if text[at + 2..close].contains(',') {
                    return true;
                }
            }
        }
    }
    false
}

/// Checks one bounded discrete claim exactly. The lane is chosen by the
/// written markers, so one line is never judged by two lanes.
pub fn discrete_claim(input: &str) -> Result<DiscreteCheck, StepError> {
    let text = input.trim();
    if big_o_parts(text).is_some() {
        return check_big_o(text);
    }
    if text.contains('≡') {
        return check_congruence(text);
    }
    if has_iff(text) {
        return check_logic(text);
    }
    if is_definition_shape(text) {
        parse_definition(text)?;
        return Ok(DiscreteCheck::Right);
    }
    if is_set_shape(text) {
        return check_sets(text, &HashMap::new(), &HashSet::new());
    }
    if is_counting_shape(text) || has_counting_call(text) {
        return check_counting(text);
    }
    Err(StepError::UnsupportedDiscrete)
}

/// Judges a typed line of numbers such as `4!=24`, where `!=` is either not
/// equal or a factorial with no space after it. One that is right as a
/// factorial is right. Which one any other means isn't written down.
pub fn glued_factorial_claim(input: &str) -> Option<Result<DiscreteCheck, StepError>> {
    let text = input.trim();
    let glued = text.match_indices("!=").any(|(at, _)| text[..at].ends_with(|c: char| c.is_ascii_digit() || c == ')'));
    if !glued || text.contains(|c: char| !(c.is_ascii_digit() || c == ' ' || "+-−*/^().!=".contains(c))) {
        return None;
    }
    Some(match check_counting(&text.replace("!=", "! =")) {
        Ok(DiscreteCheck::Right) => Ok(DiscreteCheck::Right),
        _ => Err(StepError::DiscreteForm),
    })
}

/// A counting call spelling, even a malformed one-argument `C(5)`. Lane
/// detection stays stricter (two arguments) so one-argument given calls
/// like `P(2)` are never stolen; direct checks still answer in-lane.
fn has_counting_call(text: &str) -> bool {
    ["factorial(", "binom(", "choose(", "perm(", "C(", "P("]
        .iter()
        .any(|word| text.contains(word))
        || text.contains('!')
}

// ---------------------------------------------------------------------------
// Propositional logic

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PropToken {
    Var(char),
    Const(bool),
    Not,
    And,
    Or,
    Implies,
    Iff,
    LParen,
    RParen,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Prop {
    Var(char),
    Const(bool),
    Not(Box<Prop>),
    And(Box<Prop>, Box<Prop>),
    Or(Box<Prop>, Box<Prop>),
    Implies(Box<Prop>, Box<Prop>),
    Iff(Box<Prop>, Box<Prop>),
}

fn logic_tokens(text: &str) -> Result<Vec<PropToken>, StepError> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut at = 0;
    while at < chars.len() {
        let c = chars[at];
        at += 1;
        match c {
            c if c.is_whitespace() => {}
            '¬' | '~' => out.push(PropToken::Not),
            '∧' | '&' => out.push(PropToken::And),
            '∨' | '|' => out.push(PropToken::Or),
            '⊤' => out.push(PropToken::Const(true)),
            '⊥' => out.push(PropToken::Const(false)),
            '→' => out.push(PropToken::Implies),
            '↔' | '⇔' => out.push(PropToken::Iff),
            '(' => out.push(PropToken::LParen),
            ')' => out.push(PropToken::RParen),
            '-' if chars.get(at).copied() == Some('>') => {
                at += 1;
                out.push(PropToken::Implies);
            }
            '<' if chars.get(at).copied() == Some('-') && chars.get(at + 1).copied() == Some('>') => {
                at += 2;
                out.push(PropToken::Iff);
            }
            c if c.is_ascii_alphabetic() => {
                let start = at - 1;
                while chars.get(at).is_some_and(|next| next.is_ascii_alphabetic()) {
                    at += 1;
                }
                let word: String = chars[start..at].iter().collect();
                out.push(match word.as_str() {
                    "not" => PropToken::Not,
                    "true" => PropToken::Const(true),
                    "false" => PropToken::Const(false),
                    _ if word.chars().count() == 1 => PropToken::Var(word.chars().next().unwrap()),
                    _ => return Err(StepError::DiscreteForm),
                });
            }
            _ => return Err(StepError::DiscreteForm),
        }
    }
    Ok(out)
}

struct PropParser {
    tokens: Vec<PropToken>,
    at: usize,
    deep: usize,
    nodes: usize,
}

impl PropParser {
    fn peek(&self) -> Option<PropToken> {
        self.tokens.get(self.at).copied()
    }

    fn bump(&mut self) -> Result<(), StepError> {
        self.nodes += 1;
        if self.nodes > MAX_CHAIN_NODES {
            return Err(StepError::DiscreteRange);
        }
        Ok(())
    }

    fn parse(&mut self) -> Result<Prop, StepError> {
        let out = self.iff()?;
        if self.at != self.tokens.len() {
            return Err(StepError::DiscreteForm);
        }
        Ok(out)
    }

    fn iff(&mut self) -> Result<Prop, StepError> {
        let mut left = self.implies()?;
        while self.peek() == Some(PropToken::Iff) {
            self.at += 1;
            self.bump()?;
            let right = self.implies()?;
            left = Prop::Iff(Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn implies(&mut self) -> Result<Prop, StepError> {
        let left = self.or()?;
        if self.peek() == Some(PropToken::Implies) {
            self.at += 1;
            self.bump()?;
            self.deep += 1;
            if self.deep > MAX_DEPTH {
                return Err(StepError::DiscreteForm);
            }
            let right = self.implies()?;
            self.deep -= 1;
            return Ok(Prop::Implies(Box::new(left), Box::new(right)));
        }
        Ok(left)
    }

    fn or(&mut self) -> Result<Prop, StepError> {
        let mut left = self.and()?;
        while self.peek() == Some(PropToken::Or) {
            self.at += 1;
            self.bump()?;
            let right = self.and()?;
            left = Prop::Or(Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn and(&mut self) -> Result<Prop, StepError> {
        let mut left = self.not()?;
        while self.peek() == Some(PropToken::And) {
            self.at += 1;
            self.bump()?;
            let right = self.not()?;
            left = Prop::And(Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn not(&mut self) -> Result<Prop, StepError> {
        if self.peek() == Some(PropToken::Not) {
            self.at += 1;
            self.bump()?;
            self.deep += 1;
            if self.deep > MAX_DEPTH {
                return Err(StepError::DiscreteForm);
            }
            let inner = self.not()?;
            self.deep -= 1;
            return Ok(Prop::Not(Box::new(inner)));
        }
        self.atom()
    }

    fn atom(&mut self) -> Result<Prop, StepError> {
        match self.peek() {
            Some(PropToken::Var(name)) => {
                self.at += 1;
                Ok(Prop::Var(name))
            }
            Some(PropToken::Const(value)) => {
                self.at += 1;
                Ok(Prop::Const(value))
            }
            Some(PropToken::LParen) => {
                self.at += 1;
                self.deep += 1;
                if self.deep > MAX_DEPTH {
                    return Err(StepError::DiscreteForm);
                }
                let inner = self.iff()?;
                self.deep -= 1;
                if self.peek() != Some(PropToken::RParen) {
                    return Err(StepError::DiscreteForm);
                }
                self.at += 1;
                Ok(inner)
            }
            _ => Err(StepError::DiscreteForm),
        }
    }
}

fn prop_vars(prop: &Prop, out: &mut BTreeSet<char>) {
    match prop {
        Prop::Var(name) => {
            out.insert(*name);
        }
        Prop::Const(_) => {}
        Prop::Not(inner) => prop_vars(inner, out),
        Prop::And(a, b) | Prop::Or(a, b) | Prop::Implies(a, b) | Prop::Iff(a, b) => {
            prop_vars(a, out);
            prop_vars(b, out);
        }
    }
}

fn prop_value(prop: &Prop, assignment: &[(char, bool)]) -> bool {
    match prop {
        Prop::Var(name) => assignment
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, v)| *v)
            .unwrap_or(false),
        Prop::Const(value) => *value,
        Prop::Not(inner) => !prop_value(inner, assignment),
        Prop::And(a, b) => prop_value(a, assignment) && prop_value(b, assignment),
        Prop::Or(a, b) => prop_value(a, assignment) || prop_value(b, assignment),
        Prop::Implies(a, b) => !prop_value(a, assignment) || prop_value(b, assignment),
        Prop::Iff(a, b) => prop_value(a, assignment) == prop_value(b, assignment),
    }
}

fn check_logic(text: &str) -> Result<DiscreteCheck, StepError> {
    let mut parser = PropParser {
        tokens: logic_tokens(text)?,
        at: 0,
        deep: 0,
        nodes: 0,
    };
    let root = parser.parse()?;
    let Prop::Iff(left, right) = &root else {
        return Err(StepError::UnsupportedDiscrete);
    };
    let mut vars = BTreeSet::new();
    prop_vars(&root, &mut vars);
    if vars.len() > MAX_LOGIC_VARS {
        return Err(StepError::DiscreteRange);
    }
    let vars: Vec<char> = vars.into_iter().collect();
    for mask in 0..(1usize << vars.len()) {
        let assignment: Vec<(char, bool)> = vars
            .iter()
            .enumerate()
            .map(|(at, name)| (*name, mask >> at & 1 == 1))
            .collect();
        let left_value = prop_value(left, &assignment);
        let right_value = prop_value(right, &assignment);
        if left_value != right_value {
            return Ok(DiscreteCheck::Wrong {
                evidence: DiscreteEvidence::Logic {
                    assignment,
                    left: left_value,
                    right: right_value,
                },
            });
        }
    }
    Ok(DiscreteCheck::Right)
}

// ---------------------------------------------------------------------------
// Finite sets

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SetToken {
    LBrace,
    RBrace,
    Comma,
    LParen,
    RParen,
    Eq,
    Subset,
    Union,
    Inter,
    Diff,
    Complement,
    Name(char),
    Integer(i128),
    Letter(char),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SetExpr {
    Literal(BTreeSet<DiscreteElement>),
    Name(char),
    Union(Box<SetExpr>, Box<SetExpr>),
    Inter(Box<SetExpr>, Box<SetExpr>),
    Diff(Box<SetExpr>, Box<SetExpr>),
    Complement(Box<SetExpr>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SetRelation {
    Eq,
    Subset,
}

fn set_tokens(text: &str) -> Result<Vec<SetToken>, StepError> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut at = 0;
    while at < chars.len() {
        let c = chars[at];
        at += 1;
        match c {
            c if c.is_whitespace() => {}
            '{' => out.push(SetToken::LBrace),
            '}' => out.push(SetToken::RBrace),
            ',' => out.push(SetToken::Comma),
            '(' => out.push(SetToken::LParen),
            ')' => out.push(SetToken::RParen),
            '=' => out.push(SetToken::Eq),
            '∪' => out.push(SetToken::Union),
            '∩' => out.push(SetToken::Inter),
            '∖' => out.push(SetToken::Diff),
            '⊆' => out.push(SetToken::Subset),
            '⊂' => return Err(StepError::UnsupportedDiscrete),
            '⊇' | '⊃' => return Err(StepError::UnsupportedDiscrete),
            '∅' => {
                out.push(SetToken::LBrace);
                out.push(SetToken::RBrace);
            }
            '\'' => out.push(SetToken::Complement),
            '^' => {
                match chars.get(at).copied() {
                    Some('c' | 'C') => {
                        at += 1;
                        out.push(SetToken::Complement);
                    }
                    Some('{') => {
                        let suffix = chars.get(at + 1).copied();
                        let close = chars.get(at + 2).copied();
                        if matches!(suffix, Some('c' | 'C')) && close == Some('}') {
                            at += 3;
                            out.push(SetToken::Complement);
                        } else {
                            return Err(StepError::DiscreteForm);
                        }
                    }
                    _ => return Err(StepError::DiscreteForm),
                }
            }
            '-' | '−' => {
                if !chars.get(at).is_some_and(|n| n.is_ascii_digit()) {
                    return Err(StepError::DiscreteForm);
                }
                let (value, next) = read_integer(&chars, at)?;
                out.push(SetToken::Integer(-value));
                at = next;
            }
            c if c.is_ascii_digit() => {
                let (value, next) = read_integer(&chars, at - 1)?;
                out.push(SetToken::Integer(value));
                at = next;
            }
            c if c.is_ascii_uppercase() => out.push(SetToken::Name(c)),
            c if c.is_ascii_lowercase() => out.push(SetToken::Letter(c)),
            _ => return Err(StepError::DiscreteForm),
        }
    }
    Ok(out)
}

fn read_integer(chars: &[char], start: usize) -> Result<(i128, usize), StepError> {
    let mut value: i128 = 0;
    let mut at = start;
    while let Some(c) = chars.get(at).copied() {
        let Some(digit) = c.to_digit(10) else { break };
        value = value
            .checked_mul(10)
            .and_then(|v| v.checked_add(i128::from(digit)))
            .ok_or(StepError::DiscreteRange)?;
        at += 1;
    }
    if at == start {
        return Err(StepError::DiscreteForm);
    }
    Ok((value, at))
}

struct SetParser {
    tokens: Vec<SetToken>,
    at: usize,
    deep: usize,
    nodes: usize,
}

impl SetParser {
    fn peek(&self) -> Option<SetToken> {
        self.tokens.get(self.at).copied()
    }

    fn bump(&mut self) -> Result<(), StepError> {
        self.nodes += 1;
        if self.nodes > MAX_CHAIN_NODES {
            return Err(StepError::DiscreteRange);
        }
        Ok(())
    }

    /// Parses `expr`, optionally followed by one equality or subset claim.
    fn claim(&mut self) -> Result<(SetExpr, Option<SetRelation>, Option<SetExpr>), StepError> {
        let left = self.union()?;
        let relation = match self.peek() {
            Some(SetToken::Eq) => Some(SetRelation::Eq),
            Some(SetToken::Subset) => Some(SetRelation::Subset),
            _ => None,
        };
        let right = if relation.is_some() {
            self.at += 1;
            Some(self.union()?)
        } else {
            None
        };
        if self.at != self.tokens.len() {
            return Err(StepError::DiscreteForm);
        }
        Ok((left, relation, right))
    }

    fn union(&mut self) -> Result<SetExpr, StepError> {
        let mut left = self.inter()?;
        while self.peek() == Some(SetToken::Union) {
            self.at += 1;
            self.bump()?;
            let right = self.inter()?;
            left = SetExpr::Union(Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn inter(&mut self) -> Result<SetExpr, StepError> {
        let mut left = self.postfix()?;
        loop {
            let right = match self.peek() {
                Some(SetToken::Inter) => {
                    self.at += 1;
                    self.bump()?;
                    self.postfix()?
                }
                Some(SetToken::Diff) => {
                    self.at += 1;
                    self.bump()?;
                    let right = self.postfix()?;
                    left = SetExpr::Diff(Box::new(left), Box::new(right));
                    continue;
                }
                _ => return Ok(left),
            };
            left = SetExpr::Inter(Box::new(left), Box::new(right));
        }
    }

    fn postfix(&mut self) -> Result<SetExpr, StepError> {
        let mut out = self.primary()?;
        while self.peek() == Some(SetToken::Complement) {
            self.at += 1;
            self.bump()?;
            out = SetExpr::Complement(Box::new(out));
        }
        Ok(out)
    }

    fn primary(&mut self) -> Result<SetExpr, StepError> {
        match self.peek() {
            Some(SetToken::Name(name)) => {
                self.at += 1;
                Ok(SetExpr::Name(name))
            }
            Some(SetToken::LParen) => {
                self.at += 1;
                self.deep += 1;
                if self.deep > MAX_DEPTH {
                    return Err(StepError::DiscreteForm);
                }
                let inner = self.union()?;
                self.deep -= 1;
                if self.peek() != Some(SetToken::RParen) {
                    return Err(StepError::DiscreteForm);
                }
                self.at += 1;
                Ok(inner)
            }
            Some(SetToken::LBrace) => {
                self.at += 1;
                let mut elements = BTreeSet::new();
                if self.peek() == Some(SetToken::RBrace) {
                    self.at += 1;
                    return Ok(SetExpr::Literal(elements));
                }
                loop {
                    let element = match self.peek() {
                        Some(SetToken::Integer(value)) => DiscreteElement::Integer(value),
                        Some(SetToken::Letter(name)) => DiscreteElement::Letter(name),
                        _ => return Err(StepError::DiscreteForm),
                    };
                    self.at += 1;
                    elements.insert(element);
                    if elements.len() > MAX_LITERAL_ELEMENTS {
                        return Err(StepError::DiscreteRange);
                    }
                    match self.peek() {
                        Some(SetToken::Comma) => self.at += 1,
                        Some(SetToken::RBrace) => {
                            self.at += 1;
                            return Ok(SetExpr::Literal(elements));
                        }
                        _ => return Err(StepError::DiscreteForm),
                    }
                }
            }
            _ => Err(StepError::DiscreteForm),
        }
    }
}

fn parse_set_claim(text: &str) -> Result<(SetExpr, Option<SetRelation>, Option<SetExpr>), StepError> {
    SetParser {
        tokens: set_tokens(text)?,
        at: 0,
        deep: 0,
        nodes: 0,
    }
    .claim()
}

fn set_names(expr: &SetExpr, out: &mut BTreeSet<char>) {
    match expr {
        SetExpr::Literal(_) => {}
        SetExpr::Name(name) => {
            out.insert(*name);
        }
        SetExpr::Union(a, b) | SetExpr::Inter(a, b) | SetExpr::Diff(a, b) => {
            set_names(a, out);
            set_names(b, out);
        }
        SetExpr::Complement(inner) => set_names(inner, out),
    }
}

fn set_has_complement(expr: &SetExpr) -> bool {
    match expr {
        SetExpr::Complement(_) => true,
        SetExpr::Literal(_) | SetExpr::Name(_) => false,
        SetExpr::Union(a, b) | SetExpr::Inter(a, b) | SetExpr::Diff(a, b) => {
            set_has_complement(a) || set_has_complement(b)
        }
    }
}

fn set_literal_elements(expr: &SetExpr, out: &mut BTreeSet<DiscreteElement>) {
    match expr {
        SetExpr::Literal(elements) => out.extend(elements.iter().copied()),
        SetExpr::Name(_) => {}
        SetExpr::Union(a, b) | SetExpr::Inter(a, b) | SetExpr::Diff(a, b) => {
            set_literal_elements(a, out);
            set_literal_elements(b, out);
        }
        SetExpr::Complement(inner) => set_literal_elements(inner, out),
    }
}

/// Evaluates a literal-only expression to its finite elements.
fn finite_literal_set(expr: &SetExpr) -> Option<BTreeSet<DiscreteElement>> {
    match expr {
        SetExpr::Literal(elements) => Some(elements.clone()),
        SetExpr::Union(a, b) => {
            let mut out = finite_literal_set(a)?;
            out.extend(finite_literal_set(b)?);
            Some(out)
        }
        SetExpr::Inter(a, b) => {
            let left = finite_literal_set(a)?;
            let right = finite_literal_set(b)?;
            Some(left.intersection(&right).copied().collect())
        }
        SetExpr::Diff(a, b) => {
            let left = finite_literal_set(a)?;
            let right = finite_literal_set(b)?;
            Some(left.difference(&right).copied().collect())
        }
        SetExpr::Name(_) | SetExpr::Complement(_) => None,
    }
}

/// Parses `Name = literal-expression`, the one definition shape a box may
/// use. The right side names no set and takes no complement.
fn parse_definition(text: &str) -> Result<(char, BTreeSet<DiscreteElement>), StepError> {
    let (left, relation, right) = parse_set_claim(text)?;
    if relation != Some(SetRelation::Eq) {
        return Err(StepError::DiscreteForm);
    }
    let SetExpr::Name(name) = left else {
        return Err(StepError::DiscreteForm);
    };
    let Some(right) = right else {
        return Err(StepError::DiscreteForm);
    };
    finite_literal_set(&right).map(|set| (name, set)).ok_or(StepError::DiscreteForm)
}

/// Membership of one candidate element under one assignment. Undefined
/// names are the assignment's variables; defined names and literals are
/// concrete. Complement is relative to the stated universe `U`.
fn set_membership(
    expr: &SetExpr,
    element: DiscreteElement,
    definitions: &HashMap<char, BTreeSet<DiscreteElement>>,
    universe: &BTreeSet<DiscreteElement>,
    assignment: &[(char, bool)],
) -> bool {
    match expr {
        SetExpr::Literal(elements) => elements.contains(&element),
        SetExpr::Name(name) => match definitions.get(name) {
            Some(set) => set.contains(&element),
            None => assignment
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, v)| *v)
                .unwrap_or(false),
        },
        SetExpr::Union(a, b) => {
            set_membership(a, element, definitions, universe, assignment)
                || set_membership(b, element, definitions, universe, assignment)
        }
        SetExpr::Inter(a, b) => {
            set_membership(a, element, definitions, universe, assignment)
                && set_membership(b, element, definitions, universe, assignment)
        }
        SetExpr::Diff(a, b) => {
            set_membership(a, element, definitions, universe, assignment)
                && !set_membership(b, element, definitions, universe, assignment)
        }
        SetExpr::Complement(inner) => {
            universe.contains(&element)
                && !set_membership(inner, element, definitions, universe, assignment)
        }
    }
}

fn check_sets(
    text: &str,
    definitions: &HashMap<char, BTreeSet<DiscreteElement>>,
    conflicts: &HashSet<char>,
) -> Result<DiscreteCheck, StepError> {
    let (left, relation, right) = parse_set_claim(text)?;
    let (Some(relation), Some(right)) = (relation, right) else {
        return Err(StepError::UnsupportedDiscrete);
    };
    let mut referenced = BTreeSet::new();
    set_names(&left, &mut referenced);
    set_names(&right, &mut referenced);
    let needs_complement = set_has_complement(&left) || set_has_complement(&right);
    if needs_complement && conflicts.contains(&'U') {
        return Err(StepError::ConflictingDiscreteSet);
    }
    if referenced.iter().any(|name| conflicts.contains(name)) {
        return Err(StepError::ConflictingDiscreteSet);
    }
    let universe = if needs_complement {
        match definitions.get(&'U') {
            Some(set) => set.clone(),
            None => return Err(StepError::UnsupportedDiscrete),
        }
    } else {
        BTreeSet::new()
    };
    let undefined: Vec<char> = referenced
        .iter()
        .copied()
        .filter(|name| !definitions.contains_key(name))
        .collect();
    if undefined.len() > MAX_SET_NAMES {
        return Err(StepError::DiscreteRange);
    }
    let mut candidates = BTreeSet::new();
    set_literal_elements(&left, &mut candidates);
    set_literal_elements(&right, &mut candidates);
    for name in &referenced {
        if let Some(set) = definitions.get(name) {
            candidates.extend(set.iter().copied());
        }
    }
    if needs_complement {
        candidates.extend(universe.iter().copied());
    }
    if candidates.len() > MAX_LITERAL_ELEMENTS {
        return Err(StepError::DiscreteRange);
    }
    // When `U` is defined and active in this claim (via complement or explicit
    // reference to `U`), unknown sets range over subsets of `U`; testing an
    // outside `Fresh` element would falsely refute `(A')' = A` and `A ∩ U = A`.
    let bounded_by_universe =
        definitions.contains_key(&'U') && (needs_complement || referenced.contains(&'U'));
    if !bounded_by_universe {
        candidates.insert(DiscreteElement::Fresh);
    }
    let mut undecidable_subset = false;
    for element in &candidates {
        for mask in 0..(1usize << undefined.len()) {
            let assignment: Vec<(char, bool)> = undefined
                .iter()
                .enumerate()
                .map(|(at, name)| (*name, mask >> at & 1 == 1))
                .collect();
            let in_left = set_membership(&left, *element, definitions, &universe, &assignment);
            let in_right = set_membership(&right, *element, definitions, &universe, &assignment);
            match relation {
                SetRelation::Eq => {
                    if in_left != in_right {
                        return Ok(DiscreteCheck::Wrong {
                            evidence: DiscreteEvidence::SetWitness {
                                element: *element,
                                assignment,
                                in_left,
                                in_right,
                            },
                        });
                    }
                }
                SetRelation::Subset => {
                    if in_left && !in_right {
                        if undefined.is_empty() {
                            return Ok(DiscreteCheck::Wrong {
                                evidence: DiscreteEvidence::SetWitness {
                                    element: *element,
                                    assignment,
                                    in_left,
                                    in_right,
                                },
                            });
                        }
                        undecidable_subset = true;
                    }
                }
            }
        }
    }
    if undecidable_subset {
        // The inclusion can fail for some sets, so as a claim about
        // particular unknown sets it is undecidable, not refuted.
        return Err(StepError::UnsupportedDiscrete);
    }
    Ok(DiscreteCheck::Right)
}

/// Finite-set definitions written in one typed box, and the set claims that
/// use them. A scope never crosses a box, exactly like `given` functions.
#[derive(Clone, Debug, Default)]
pub struct DiscreteScope {
    definitions: HashMap<char, BTreeSet<DiscreteElement>>,
    conflicts: HashSet<char>,
    definition_lines: Vec<bool>,
    names: Vec<Option<char>>,
    /// The name each definition-shaped line tried to define, kept even
    /// when the definition is malformed and never entered `names`.
    attempted: Vec<Option<char>>,
    issues: Vec<Option<StepError>>,
}

impl DiscreteScope {
    pub fn new(lines: &[&str]) -> Self {
        let mut scope = DiscreteScope {
            definition_lines: vec![false; lines.len()],
            names: vec![None; lines.len()],
            attempted: vec![None; lines.len()],
            issues: vec![None; lines.len()],
            ..Default::default()
        };
        for (at, line) in lines.iter().enumerate() {
            if !is_definition_shape(line) {
                continue;
            }
            scope.definition_lines[at] = true;
            scope.attempted[at] = line.trim_start().chars().next().filter(|c| c.is_ascii_uppercase());
            match parse_definition(line) {
                Ok((name, set)) => {
                    scope.names[at] = Some(name);
                    match scope.definitions.get(&name) {
                        Some(existing) if *existing != set => {
                            scope.conflicts.insert(name);
                        }
                        _ => {
                            scope.definitions.insert(name, set);
                        }
                    }
                }
                Err(error) => scope.issues[at] = Some(error),
            }
        }
        for at in 0..lines.len() {
            if let Some(name) = scope.names[at] {
                if scope.conflicts.contains(&name) {
                    scope.issues[at] = Some(StepError::ConflictingDiscreteSet);
                }
            }
        }
        scope
    }

    /// Whether this paragraph is a finite-set definition, valid or not.
    pub fn is_definition(&self, at: usize) -> bool {
        self.definition_lines.get(at).copied().unwrap_or(false)
    }

    /// Why a finite-set definition cannot be used, or None when it is valid.
    pub fn definition_error(&self, at: usize) -> Option<StepError> {
        self.issues.get(at).copied().flatten()
    }

    /// Every set name this scope defines or tried to define.
    pub fn names(&self) -> HashSet<char> {
        let mut out: HashSet<char> = self.names.iter().flatten().copied().collect();
        out.extend(self.attempted.iter().flatten().copied());
        out
    }

    /// The definition lines a set claim's verdict used: the lines defining
    /// every name the claim references (before or after the claim), plus
    /// the universe definition when the claim takes a complement. A line
    /// whose malformed definition tried to define a referenced name counts
    /// too, because the claim was judged without that definition. A claim
    /// that cannot be parsed as a set claim uses no definition lines.
    pub fn used_definition_lines(&self, line: &str) -> Vec<usize> {
        let Ok((left, relation, right)) = parse_set_claim(line.trim()) else {
            return Vec::new();
        };
        let Some(right) = right else {
            return Vec::new();
        };
        if relation.is_none() {
            return Vec::new();
        }
        let mut used_names = BTreeSet::new();
        set_names(&left, &mut used_names);
        set_names(&right, &mut used_names);
        if set_has_complement(&left) || set_has_complement(&right) {
            used_names.insert('U');
        }
        (0..self.names.len())
            .filter(|at| {
                let name = self.names[*at].or(self.attempted[*at]);
                name.is_some_and(|name| {
                    used_names.contains(&name)
                        && (self.definitions.contains_key(&name) || self.issues[*at].is_some())
                })
            })
            .collect()
    }

    /// Checks one claim that may use definitions from this scope. Set
    /// claims are judged with the box's definitions; every other discrete
    /// claim is self-contained and judged as written.
    pub fn check(&self, line: &str) -> Result<DiscreteCheck, StepError> {
        let text = line.trim();
        if is_definition_shape(text) {
            let (name, _) = parse_definition(text)?;
            if self.conflicts.contains(&name) {
                return Err(StepError::ConflictingDiscreteSet);
            }
            return Ok(DiscreteCheck::Right);
        }
        if is_set_shape(text) {
            return check_sets(text, &self.definitions, &self.conflicts);
        }
        discrete_claim(line)
    }
}

// ---------------------------------------------------------------------------
// Integer congruences

/// Rewrites a standalone index letter to the parser's variable `x`, without
/// touching letters inside words.
fn rewrite_standalone(text: &str, from: char) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    for (at, c) in chars.iter().copied().enumerate() {
        let previous = at.checked_sub(1).and_then(|i| chars.get(i)).copied();
        let next = chars.get(at + 1).copied();
        let replace = c == from
            && previous.is_none_or(|p| !p.is_alphabetic() && p != '_')
            && next.is_none_or(|n| !n.is_ascii_alphanumeric() && n != '_');
        out.push(if replace { 'x' } else { c });
    }
    out
}

fn has_standalone(text: &str, needle: char) -> bool {
    let chars: Vec<char> = text.chars().collect();
    chars.iter().copied().enumerate().any(|(at, c)| {
        c == needle
            && at
                .checked_sub(1)
                .and_then(|i| chars.get(i))
                .copied()
                .is_none_or(|p| !p.is_alphabetic() && p != '_')
            && chars
                .get(at + 1)
                .copied()
                .is_none_or(|n| !n.is_ascii_alphanumeric() && n != '_')
    })
}

/// One congruence side as an integer polynomial in `x` (written `x` or `n`).
fn integer_polynomial(text: &str) -> Result<Polynomial, StepError> {
    check_poly_side(text)?;
    let rewritten = if has_standalone(text, 'n') {
        if has_standalone(text, 'x') {
            return Err(StepError::UnsupportedDiscrete);
        }
        rewrite_standalone(text, 'n')
    } else {
        text.to_string()
    };
    let expr = parse(rewritten.trim()).map_err(|_| StepError::UnsupportedDiscrete)?;
    if expr.has_special() {
        return Err(StepError::UnsupportedDiscrete);
    }
    let poly = Polynomial::from_expr(&expr).map_err(|_| StepError::UnsupportedDiscrete)?;
    if !poly.coeffs.iter().all(|c| c.denom() == 1) {
        return Err(StepError::UnsupportedDiscrete);
    }
    Ok(poly)
}

/// The exact residue of an integer polynomial at `at` modulo `modulus`.
fn residue_at(poly: &Polynomial, at: i128, modulus: i128) -> i128 {
    let mut power = 1i128;
    let mut total = 0i128;
    for coeff in &poly.coeffs {
        let term = (coeff.numer() % modulus) * power % modulus;
        total = (total + term) % modulus;
        power = power * (at % modulus) % modulus;
    }
    (total + modulus) % modulus
}

fn check_congruence(text: &str) -> Result<DiscreteCheck, StepError> {
    let trimmed = text.trim();
    if !trimmed.ends_with(')') {
        return Err(StepError::DiscreteForm);
    }
    let Some(open) = trimmed.rfind('(') else {
        return Err(StepError::DiscreteForm);
    };
    let inside = &trimmed[open + 1..trimmed.len() - 1];
    let Some(after_mod) = inside.trim_start().strip_prefix("mod") else {
        return Err(StepError::DiscreteForm);
    };
    // `mod` must be its own word, as in `(mod 6)`.
    if !after_mod.starts_with(|c: char| c.is_whitespace()) {
        return Err(StepError::DiscreteForm);
    }
    let modulus_text = after_mod.trim();
    if modulus_text.is_empty() {
        return Err(StepError::DiscreteForm);
    }
    // The modulus reaches the shared parser too, so it spends from the
    // same side bound as the congruence sides themselves.
    check_poly_side(modulus_text)?;
    let body = &trimmed[..open];
    let Some((left_text, right_text)) = body.split_once('≡') else {
        return Err(StepError::DiscreteForm);
    };
    if right_text.contains('≡') {
        return Err(StepError::DiscreteForm);
    }
    let modulus_expr = parse(modulus_text).map_err(|_| StepError::UnsupportedDiscrete)?;
    let modulus_value = modulus_expr.constant().ok_or(StepError::UnsupportedDiscrete)?;
    if modulus_value.denom() != 1 {
        return Err(StepError::UnsupportedDiscrete);
    }
    let modulus = modulus_value.numer();
    if !(1..=MAX_MODULUS).contains(&modulus) {
        return Err(StepError::UnsupportedDiscrete);
    }
    if (has_standalone(left_text, 'n') || has_standalone(right_text, 'n'))
        && (has_standalone(left_text, 'x') || has_standalone(right_text, 'x'))
    {
        return Err(StepError::UnsupportedDiscrete);
    }
    let left = integer_polynomial(left_text)?;
    let right = integer_polynomial(right_text)?;
    let difference = left.sub(&right).map_err(StepError::Canon)?;
    let witness = |at: i128| {
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::Congruence {
                at,
                modulus,
                left: residue_at(&left, at, modulus),
                right: residue_at(&right, at, modulus),
            },
        })
    };
    if modulus <= FULL_RESIDUE_MODULUS {
        for at in 0..modulus {
            if residue_at(&difference, at, modulus) != 0 {
                return witness(at);
            }
        }
        return Ok(DiscreteCheck::Right);
    }
    // A large modulus is proven by divisible coefficients, refuted by a
    // small residue witness, and otherwise left grey.
    if difference.coeffs.iter().all(|c| c.numer() % modulus == 0) {
        return Ok(DiscreteCheck::Right);
    }
    for at in 0..=FULL_RESIDUE_MODULUS {
        if residue_at(&difference, at, modulus) != 0 {
            return witness(at);
        }
    }
    Err(StepError::UnsupportedDiscrete)
}

// ---------------------------------------------------------------------------
// Counting arithmetic

#[derive(Clone, Debug, PartialEq, Eq)]
enum CountExpr {
    Number(Rational),
    Neg(Box<CountExpr>),
    Add(Box<CountExpr>, Box<CountExpr>),
    Sub(Box<CountExpr>, Box<CountExpr>),
    Mul(Box<CountExpr>, Box<CountExpr>),
    Div(Box<CountExpr>, Box<CountExpr>),
    Pow(Box<CountExpr>, Box<CountExpr>),
    Factorial(Box<CountExpr>),
    Binom(Box<CountExpr>, Box<CountExpr>),
    Perm(Box<CountExpr>, Box<CountExpr>),
}

struct CountParser {
    chars: Vec<char>,
    at: usize,
    deep: usize,
    nodes: usize,
}

impl CountParser {
    fn peek(&mut self) -> Option<char> {
        while self.chars.get(self.at).is_some_and(|c| c.is_whitespace()) {
            self.at += 1;
        }
        self.chars.get(self.at).copied()
    }

    fn eat(&mut self, want: char) -> bool {
        if self.peek() == Some(want) {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn enter(&mut self) -> Result<(), StepError> {
        self.deep += 1;
        if self.deep > MAX_DEPTH {
            return Err(StepError::DiscreteForm);
        }
        Ok(())
    }

    fn bump(&mut self) -> Result<(), StepError> {
        self.nodes += 1;
        if self.nodes > MAX_CHAIN_NODES {
            return Err(StepError::DiscreteRange);
        }
        Ok(())
    }

    fn expr(&mut self) -> Result<CountExpr, StepError> {
        let mut left = self.term()?;
        loop {
            left = if self.eat('+') {
                self.bump()?;
                CountExpr::Add(Box::new(left), Box::new(self.term()?))
            } else if self.eat('-') || self.eat('−') || self.eat('–') {
                self.bump()?;
                CountExpr::Sub(Box::new(left), Box::new(self.term()?))
            } else {
                return Ok(left);
            };
        }
    }

    fn term(&mut self) -> Result<CountExpr, StepError> {
        let mut left = self.factor()?;
        loop {
            left = if self.eat('*') || self.eat('×') || self.eat('·') {
                self.bump()?;
                CountExpr::Mul(Box::new(left), Box::new(self.factor()?))
            } else if self.eat('/') || self.eat('÷') {
                self.bump()?;
                CountExpr::Div(Box::new(left), Box::new(self.factor()?))
            } else {
                return Ok(left);
            };
        }
    }

    fn factor(&mut self) -> Result<CountExpr, StepError> {
        if self.eat('-') || self.eat('−') || self.eat('–') {
            self.enter()?;
            let inner = self.factor()?;
            self.deep -= 1;
            return Ok(CountExpr::Neg(Box::new(inner)));
        }
        if self.eat('+') {
            self.enter()?;
            let inner = self.factor()?;
            self.deep -= 1;
            return Ok(inner);
        }
        let base = self.postfix()?;
        if self.eat('^') {
            self.enter()?;
            let exponent = self.factor()?;
            self.deep -= 1;
            return Ok(CountExpr::Pow(Box::new(base), Box::new(exponent)));
        }
        Ok(base)
    }

    fn postfix(&mut self) -> Result<CountExpr, StepError> {
        let mut out = self.primary()?;
        if self.eat('!') {
            self.bump()?;
            out = CountExpr::Factorial(Box::new(out));
            // A second consecutive `!` is the standard double-factorial
            // spelling, not an iterated factorial. Refuse it (grey) rather
            // than claim either reading; write `(3!)!` for the iteration.
            if self.peek() == Some('!') {
                return Err(StepError::DiscreteForm);
            }
        }
        Ok(out)
    }

    fn primary(&mut self) -> Result<CountExpr, StepError> {
        match self.peek() {
            Some('(') => {
                self.at += 1;
                self.enter()?;
                let inner = self.expr()?;
                self.deep -= 1;
                if !self.eat(')') {
                    return Err(StepError::DiscreteForm);
                }
                Ok(inner)
            }
            Some(c) if c.is_ascii_digit() => self.number(),
            Some(c) if c.is_ascii_alphabetic() => self.function(),
            _ => Err(StepError::DiscreteForm),
        }
    }

    fn number(&mut self) -> Result<CountExpr, StepError> {
        let mut text = String::new();
        let mut dot = false;
        while let Some(c) = self.chars.get(self.at).copied() {
            if c.is_ascii_digit() || (c == '.' && !dot) {
                dot |= c == '.';
                text.push(c);
                self.at += 1;
            } else {
                break;
            }
        }
        if text.ends_with('.') {
            return Err(StepError::DiscreteForm);
        }
        let (int_part, frac_part) = match text.split_once('.') {
            Some((whole, frac)) => (whole, frac),
            None => (text.as_str(), ""),
        };
        let mut numer: i128 = 0;
        for c in int_part.chars().chain(frac_part.chars()) {
            numer = numer
                .checked_mul(10)
                .and_then(|n| n.checked_add(i128::from(c.to_digit(10).unwrap())))
                .ok_or(StepError::Overflow)?;
        }
        let mut denom: i128 = 1;
        for _ in frac_part.chars() {
            denom = denom.checked_mul(10).ok_or(StepError::Overflow)?;
        }
        Ok(CountExpr::Number(
            Rational::new(numer, denom).ok_or(StepError::Overflow)?,
        ))
    }

    fn function(&mut self) -> Result<CountExpr, StepError> {
        let start = self.at;
        while self
            .chars
            .get(self.at)
            .is_some_and(|c| c.is_ascii_alphabetic())
        {
            self.at += 1;
        }
        let word: String = self.chars[start..self.at].iter().collect();
        let two_args = matches!(word.as_str(), "binom" | "choose" | "perm" | "C" | "P");
        if !two_args && word != "factorial" {
            return Err(StepError::UnsupportedDiscrete);
        }
        if !self.eat('(') {
            return Err(StepError::DiscreteForm);
        }
        self.enter()?;
        let first = self.expr()?;
        if word == "factorial" {
            self.deep -= 1;
            if !self.eat(')') {
                return Err(StepError::DiscreteForm);
            }
            return Ok(CountExpr::Factorial(Box::new(first)));
        }
        if !self.eat(',') {
            return Err(StepError::DiscreteForm);
        }
        let second = self.expr()?;
        self.deep -= 1;
        if !self.eat(')') {
            return Err(StepError::DiscreteForm);
        }
        Ok(if word == "perm" || word == "P" {
            CountExpr::Perm(Box::new(first), Box::new(second))
        } else {
            CountExpr::Binom(Box::new(first), Box::new(second))
        })
    }
}

fn parse_counting(text: &str) -> Result<CountExpr, StepError> {
    let mut parser = CountParser {
        chars: text.chars().collect(),
        at: 0,
        deep: 0,
        nodes: 0,
    };
    let out = parser.expr()?;
    if parser.peek().is_some() {
        return Err(StepError::DiscreteForm);
    }
    Ok(out)
}

/// A counting argument as a nonnegative integer, or grey when the value is
/// fractional, negative or symbolic.
fn count_argument(value: Rational) -> Result<i128, StepError> {
    if value.denom() != 1 || value.numer() < 0 {
        return Err(StepError::UnsupportedDiscrete);
    }
    Ok(value.numer())
}

fn eval_counting(expr: &CountExpr) -> Result<Rational, StepError> {
    match expr {
        CountExpr::Add(..)
        | CountExpr::Sub(..)
        | CountExpr::Mul(..)
        | CountExpr::Div(..) => {
            // Fold a left-deep spine iteratively. Recursive evaluation of a
            // just-under-cap chain (400 additions) overflowed the stack in
            // debug builds; the fold visits operands in the same order.
            let mut ops: Vec<char> = Vec::new();
            let mut rights: Vec<&CountExpr> = Vec::new();
            let mut cur = expr;
            loop {
                match cur {
                    CountExpr::Add(left, right) => {
                        ops.push('+');
                        rights.push(right);
                        cur = left;
                    }
                    CountExpr::Sub(left, right) => {
                        ops.push('-');
                        rights.push(right);
                        cur = left;
                    }
                    CountExpr::Mul(left, right) => {
                        ops.push('*');
                        rights.push(right);
                        cur = left;
                    }
                    CountExpr::Div(left, right) => {
                        ops.push('/');
                        rights.push(right);
                        cur = left;
                    }
                    _ => break,
                }
            }
            let mut acc = eval_counting(cur)?;
            for (op, right) in ops.iter().rev().zip(rights.iter().rev()) {
                let value = eval_counting(right)?;
                acc = match op {
                    '+' => acc.plus(value).ok_or(StepError::Overflow)?,
                    '-' => acc.minus(value).ok_or(StepError::Overflow)?,
                    '*' => acc.times(value).ok_or(StepError::Overflow)?,
                    _ => {
                        if value.is_zero() {
                            return Err(StepError::UnsupportedDiscrete);
                        }
                        acc.over(value).ok_or(StepError::Overflow)?
                    }
                };
            }
            Ok(acc)
        }
        CountExpr::Neg(_) => {
            let mut depth = 0usize;
            let mut cur = expr;
            while let CountExpr::Neg(inner) = cur {
                depth += 1;
                cur = inner;
            }
            let value = eval_counting(cur)?;
            if depth % 2 == 1 {
                value.negated().ok_or(StepError::Overflow)
            } else {
                Ok(value)
            }
        }
        CountExpr::Number(value) => Ok(*value),
        CountExpr::Pow(base, exponent) => {
            let exponent = count_argument_signed(eval_counting(exponent)?)?;
            let base = eval_counting(base)?;
            // `0^0` is not defined here, exactly as in the main checker.
            if base.is_zero() && exponent == 0 {
                return Err(StepError::Undefined);
            }
            base.pow(exponent).ok_or(StepError::Overflow)
        }
        CountExpr::Factorial(inner) => {
            let n = count_argument(eval_counting(inner)?)?;
            if n > MAX_COUNT_ARG {
                return Err(StepError::DiscreteRange);
            }
            let mut out = Rational::ONE;
            for k in 2..=n {
                out = out
                    .times(Rational::from_int(k))
                    .ok_or(StepError::Overflow)?;
            }
            Ok(out)
        }
        CountExpr::Binom(a, b) => {
            let n = count_argument(eval_counting(a)?)?;
            let k = count_argument(eval_counting(b)?)?;
            if k > n {
                return Ok(Rational::ZERO);
            }
            let k = k.min(n - k);
            if k > MAX_COUNT_ARG {
                return Err(StepError::DiscreteRange);
            }
            let mut out = Rational::ONE;
            for i in 1..=k {
                out = out
                    .times(Rational::from_int(n - k + i))
                    .ok_or(StepError::Overflow)?
                    .over(Rational::from_int(i))
                    .ok_or(StepError::Overflow)?;
            }
            Ok(out)
        }
        CountExpr::Perm(a, b) => {
            let n = count_argument(eval_counting(a)?)?;
            let k = count_argument(eval_counting(b)?)?;
            if k > n {
                return Ok(Rational::ZERO);
            }
            if k > MAX_COUNT_ARG {
                return Err(StepError::DiscreteRange);
            }
            let mut out = Rational::ONE;
            for i in 1..=k {
                out = out
                    .times(Rational::from_int(n - k + i))
                    .ok_or(StepError::Overflow)?;
            }
            Ok(out)
        }
    }
}

fn count_argument_signed(value: Rational) -> Result<i32, StepError> {
    if value.denom() != 1 {
        return Err(StepError::UnsupportedDiscrete);
    }
    if value.numer().abs() > 1000 {
        return Err(StepError::DiscreteRange);
    }
    i32::try_from(value.numer()).map_err(|_| StepError::DiscreteRange)
}

fn check_counting(text: &str) -> Result<DiscreteCheck, StepError> {
    let (left, right) = split_exact_equality(text).ok_or(StepError::DiscreteForm)?;
    let left_value = eval_counting(&parse_counting(left.trim())?)?;
    let right_value = eval_counting(&parse_counting(right.trim())?)?;
    if left_value == right_value {
        Ok(DiscreteCheck::Right)
    } else {
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::Values {
                left: left_value,
                right: right_value,
            },
        })
    }
}

// ---------------------------------------------------------------------------
// Big-O for polynomial and rational terms

/// One Big-O side as a rational function in `x` (written `x` or `n`).
fn big_o_function(text: &str) -> Result<RationalFunction, StepError> {
    check_poly_side(text)?;
    let rewritten = if has_standalone(text, 'n') {
        if has_standalone(text, 'x') {
            return Err(StepError::UnsupportedDiscrete);
        }
        rewrite_standalone(text, 'n')
    } else {
        text.to_string()
    };
    let expr = parse(rewritten.trim()).map_err(|_| StepError::UnsupportedDiscrete)?;
    RationalFunction::from_expr(&expr).map_err(|error| match error {
        CanonError::Overflow => StepError::Overflow,
        _ => StepError::UnsupportedDiscrete,
    })
}

fn check_big_o(text: &str) -> Result<DiscreteCheck, StepError> {
    let Some((lhs, rhs)) = big_o_parts(text) else {
        return Err(StepError::DiscreteForm);
    };
    let lhs_var = if has_standalone(lhs, 'n') {
        Some('n')
    } else if has_standalone(lhs, 'x') {
        Some('x')
    } else {
        None
    };
    let rhs_var = if has_standalone(rhs, 'n') {
        Some('n')
    } else if has_standalone(rhs, 'x') {
        Some('x')
    } else {
        None
    };
    if lhs_var.is_some() && rhs_var.is_some() && lhs_var != rhs_var {
        return Err(StepError::UnsupportedDiscrete);
    }
    let f = big_o_function(lhs)?;
    let g = big_o_function(rhs)?;
    let f_zero = f.numerator.coeffs.iter().all(|c| c.is_zero());
    let g_zero = g.numerator.coeffs.iter().all(|c| c.is_zero());
    if g_zero {
        // `O(0)` admits only the zero term; a nonzero term against it
        // turns on the eventual convention, so it stays grey.
        return if f_zero {
            Ok(DiscreteCheck::Right)
        } else {
            Err(StepError::UnsupportedDiscrete)
        };
    }
    if f_zero {
        return Ok(DiscreteCheck::Right);
    }
    // The ratio f/g tends to a finite limit exactly when its numerator
    // degree does not exceed its denominator degree.
    let numerator_degree = f.numerator.degree().unwrap_or(0) + g.denominator.degree().unwrap_or(0);
    let denominator_degree = f.denominator.degree().unwrap_or(0) + g.numerator.degree().unwrap_or(0);
    if numerator_degree <= denominator_degree {
        Ok(DiscreteCheck::Right)
    } else {
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::BigO {
                numerator_degree: i64::try_from(numerator_degree).unwrap_or(i64::MAX),
                denominator_degree: i64::try_from(denominator_degree).unwrap_or(i64::MAX),
            },
        })
    }
}
