//! Exact named quantities inside one box: value lines such as `r = 3`, formula
//! lines such as `A = pi*r^2`, and later claims such as `A = 9*pi`.
//!
//! A name with a fully resolved earlier definition is replaced by its exact
//! value. If one name is still unresolved, its earlier formula is substituted
//! once. The resulting claim must be a plain constant equality, so nothing is
//! sampled and no proposed answer becomes a given. Two or more unresolved
//! names, two written values for one name, calls and the structured lanes
//! above this one are refused, never guessed.
//!
//! A box with no quantity claim is untouched; the scope never crosses a box.

use std::collections::{HashMap, HashSet};

use super::units::{has_glued_unit, has_known_unit};
use super::*;

/// Largest expanded text one definition may produce.
const MAX_EXPANDED: usize = 16_384;
/// Deepest chain of definitions this slice unfolds.
const MAX_DEPTH: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// The body holds no quantity name, so it states an exact value.
    Value,
    /// The body still names a quantity, so it states a formula.
    Formula,
}

/// One scanned scalar equality: its left name, both sides, and whether the
/// line began with `given`.
type ScalarLine<'a> = Option<(Option<char>, &'a str, &'a str, bool)>;

#[derive(Clone, Debug)]
struct Definition {
    body: String,
    kind: Kind,
    /// Paragraph that first defined the name, for a conflict mark.
    line: usize,
}

/// What one paragraph is to the quantity lane.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuantityLine {
    /// A value or formula definition. It supplies context and is not graded.
    Context,
    /// A later claim that follows from the definitions exactly.
    Right,
    /// A later claim that contradicts them, with exact evidence.
    Wrong { counterexample: Counterexample },
    /// A definition or claim this lane refuses, always grey.
    Grey(StepError),
}

/// The quantity lines in one box. `QuantityScope::new` reads the whole box in
/// order, because a claim may use only definitions written above it.
#[derive(Clone, Debug, Default)]
pub struct QuantityScope {
    lines: Vec<Option<QuantityLine>>,
}

impl QuantityScope {
    pub fn new(lines: &[&str]) -> Self {
        Self::with_reserved(lines, &HashSet::new())
    }

    /// Reads the box with names owned by other lanes kept out of this one.
    /// A set, given function, model variable or coordinate point is not a
    /// scalar quantity, even when a later line gives it a scalar shape.
    pub fn with_reserved(lines: &[&str], reserved: &HashSet<char>) -> Self {
        // Ordinary algebra boxes have no scalar line. Exit before any
        // allocation so they pay only this cheap scan.
        if !lines.iter().any(|raw| {
            let text = raw.trim();
            !text.is_empty() && text.len() <= MAX_LINE_BYTES && maybe_scalar(text)
        }) {
            return Self::default();
        }
        let mut reserved = reserved.clone();
        let mut blocked: HashSet<char> = HashSet::new();
        for raw in lines {
            if let Some(name) = coordinate_name(raw.trim()) {
                reserved.insert(name);
            }
        }
        let count = lines.len();
        let mut out = vec![None; count];
        let mut defs: HashMap<char, Definition> = HashMap::new();
        let mut conflicts: HashSet<char> = HashSet::new();
        let mut active = false;
        // One cheap scalar scan serves both the reference set and the main
        // pass. A line that is not plain scalar arithmetic is refused before
        // any lane predicate runs, so ordinary algebra adds no checker work.
        let scanned: Vec<ScalarLine<'_>> = lines
            .iter()
            .map(|raw| {
                let text = raw.trim();
                if text.is_empty() || text.len() > MAX_LINE_BYTES || !maybe_scalar(text) {
                    None
                } else {
                    read_line(text)
                }
            })
            .collect();
        // A relation whose left side is not one scalar name is an algebra
        // equation, a call or another lane's shape. Its letters are not
        // quantities, so `a^2 + 3^2 = 5^2` and `2n + 3 = 11` keep their
        // written unknowns instead of turning `a = 4` or `n = 4` into a
        // quantity conflict.
        for (raw, entry) in lines.iter().zip(scanned.iter()) {
            let text = raw.trim();
            if text.is_empty() || text.len() > MAX_LINE_BYTES {
                continue;
            }
            if entry.is_some_and(|(name, _, _, _)| name.is_some()) {
                continue;
            }
            let Some((left, right)) = split_exact_equality(text) else {
                continue;
            };
            // A single-name line that the scalar reader refused is a blocked
            // definition, not an algebra variable; keep its grey state. A
            // written solution set such as `a = 4 or a = -4` is algebra and
            // owns its names.
            if single_name(left).is_some() && !text.contains(" or ") {
                continue;
            }
            reserved.extend(names(left));
            reserved.extend(names(right));
        }
        // A single-name definition this lane cannot read still gives the name
        // another meaning. Keep it out instead of falling back to an earlier
        // scalar value, as in `r=3`, then `r=log(2)`.
        for (raw, entry) in lines.iter().zip(scanned.iter()) {
            let text = raw.trim();
            if let Some((Some(name), left, right, _)) = entry {
                let unreadable = names(right).is_empty() && same_exact(right, right) != Some(true);
                if is_unit_claim(text) || unit_value(text, left, right) || right.contains('√') || unreadable {
                    blocked.insert(*name);
                }
            } else if entry.is_none() {
                if let Some(name) = blocked_definition_name(text) {
                    blocked.insert(name);
                }
            }
        }
        // A plain value such as `r = 3` can also read as sequence context.
        // It belongs to the quantity lane only when another scalar line uses
        // the name, as in `A = pi*r^2`. Sequence context stays visible to its
        // own scope either way.
        let referenced = referenced_names(&scanned);
        let repeated = repeated_values(&scanned);
        for (at, entry) in scanned.iter().enumerate() {
            let Some((name, left, right, given)) = *entry else {
                continue;
            };
            let text = lines[at].trim();
            let right_names = names(right);
            let mut used = names(left);
            used.extend(right_names.iter().copied());
            // A name owned by another lane is left to that lane, not marked.
            if name.is_some_and(|n| reserved.contains(&n))
                || used.iter().any(|n| reserved.contains(n))
            {
                continue;
            }
            if given && name.is_none() {
                continue;
            }
            let plain = name.is_some_and(valid_name) && right_names.is_empty();
            let sequence = plain && is_sequence_claim(text);
            let used_by_formula = sequence
                && name.is_some_and(|name| referenced.contains(&name) || defs.contains_key(&name));
            let sequence_conflict = name.is_some_and(|name| repeated.contains(&name));
            // Only a unit-shaped line needs the unit lane's exact predicate.
            let unit = is_unit_claim(text) || unit_value(text, left, right);
            // A set complement is the one discrete shape that still fits the
            // scalar grammar; every other discrete shape has a rejected
            // bracket or symbol.
            let complement = text.contains("^c") || text.contains("^C");
            if unit || complement || (sequence && !used_by_formula && !sequence_conflict) {
                continue;
            }
            // Another meaning blocks formulas and claims, including the
            // formula's own name, so `A=36*pi` is grey.
            if name.is_some_and(|n| blocked.contains(&n))
                || used.iter().any(|n| blocked.contains(n))
            {
                blocked.extend(name);
                out[at] = Some(QuantityLine::Grey(StepError::UnsupportedQuantity));
                active = true;
                continue;
            }
            if let Some(name) = name {
                if !valid_name(name) {
                    continue;
                }
                if given && conflicts.contains(&name) {
                    out[at] = Some(QuantityLine::Grey(StepError::ConflictingQuantity));
                    active = true;
                    continue;
                }
                if let Some(old) = defs.get(&name) {
                    if given {
                        // A given is a definition, never a proposed answer.
                        // An identical repeat is context; a different one is
                        // a definition conflict, even when it agrees for the
                        // values written so far.
                        let same = old.body.trim() == right.trim()
                            || (old.kind == Kind::Value
                                && same_exact(&old.body, right) == Some(true));
                        if same {
                            out[at] = Some(QuantityLine::Context);
                            continue;
                        }
                        conflicts.insert(name);
                        out[old.line] = Some(QuantityLine::Grey(StepError::ConflictingQuantity));
                        out[at] = Some(QuantityLine::Grey(StepError::ConflictingQuantity));
                        active = true;
                        continue;
                    }
                    // A second written value for a name that already states
                    // one is a conflict, not a false claim. An unresolvable
                    // second value is a conflict too: no earlier value may be
                    // used once another meaning is written.
                    if old.kind == Kind::Value && !conflicts.contains(&name) {
                        let same = old.body.trim() == right.trim()
                            || known_value(right, &defs, &conflicts)
                                .and_then(|value| same_exact(&old.body, &value))
                                == Some(true);
                        if !same {
                            conflicts.insert(name);
                            out[old.line] =
                                Some(QuantityLine::Grey(StepError::ConflictingQuantity));
                            out[at] = Some(QuantityLine::Grey(StepError::ConflictingQuantity));
                            active = true;
                            continue;
                        }
                        // A repeated value falls through as a true claim.
                    }
                } else if !conflicts.contains(&name) {
                    let kind = if right_names.is_empty() {
                        Kind::Value
                    } else {
                        Kind::Formula
                    };
                    defs.insert(
                        name,
                        Definition {
                            body: right.to_string(),
                            kind,
                            line: at,
                        },
                    );
                    out[at] = Some(QuantityLine::Context);
                    continue;
                }
            }
            // A claim has to use a name that an earlier line defined.
            // Numbers alone never start this lane.
            if !uses_known(left, right, &defs) {
                continue;
            }
            active = true;
            out[at] = Some(check_claim(left, right, &defs, &conflicts));
        }
        if active {
            Self { lines: out }
        } else {
            Self::default()
        }
    }

    /// Whether this paragraph belongs to the quantity lane.
    pub fn owns(&self, at: usize) -> bool {
        self.lines.get(at).is_some_and(Option::is_some)
    }

    /// The quantity reading of one paragraph, if this lane owns it.
    pub fn line(&self, at: usize) -> Option<&QuantityLine> {
        self.lines.get(at).and_then(Option::as_ref)
    }
}

/// Names with two different written values. A bare `r = 3` can be sequence
/// context, but a second value for `r` is a quantity conflict.
fn repeated_values(scanned: &[ScalarLine<'_>]) -> HashSet<char> {
    let mut seen: HashMap<char, &str> = HashMap::new();
    let mut out = HashSet::new();
    for &(name, _, right, _) in scanned.iter().flatten() {
        let Some(name) = name else { continue };
        if names(right).is_empty()
            && seen
                .insert(name, right)
                .is_some_and(|old| same_exact(old, right) != Some(true))
        {
            out.insert(name);
        }
    }
    out
}

/// Names used by the scanned scalar lines. Only a right side can use a
/// quantity name, because the left side of a scalar definition is the name it
/// defines. A plain value line contributes nothing, so a sequence ratio is not
/// mistaken for a quantity just because it is written `r = 3`, and an algebra
/// unknown in `a^2 + 3^2 = 5^2` does not turn `a = 4` into a quantity.
fn referenced_names(scanned: &[ScalarLine<'_>]) -> HashSet<char> {
    let mut out = HashSet::new();
    for &(_, _, right, _) in scanned.iter().flatten() {
        if right.contains("^c") || right.contains("^C") {
            continue;
        }
        out.extend(names(right));
    }
    out
}

/// A cheap first filter before the scalar reader. The quantity lane never
/// reads `x` or `y`, so an algebra line is refused without a parse. A line
/// with no `=` or no letter cannot start a quantity.
fn maybe_scalar(text: &str) -> bool {
    text.contains('=')
        && !text.contains('x')
        && !text.contains('y')
        && text.chars().any(|c| c.is_ascii_alphabetic())
}

/// The one valid quantity name on a left side, or None.
fn single_name(left: &str) -> Option<char> {
    let mut chars = left.chars().filter(|c| !c.is_whitespace());
    match (chars.next(), chars.next()) {
        (Some(name), None) if valid_name(name) => Some(name),
        _ => None,
    }
}

/// The name of a parenthesised pair definition such as `A = (3, 4)`. That is
/// a coordinate point, so the name is not a scalar quantity.
fn coordinate_name(text: &str) -> Option<char> {
    if !text.contains('(') || !text.contains(',') {
        return None;
    }
    let (left, right) = split_exact_equality(text)?;
    if !right.trim_start().starts_with('(') {
        return None;
    }
    single_name(left)
}

/// A single-name definition this lane cannot read. Its body is another lane's
/// shape (a call, a matrix, a counting claim, a differential), so the name
/// must not fall back to an earlier scalar value.
fn blocked_definition_name(text: &str) -> Option<char> {
    let text = strip_given(text).unwrap_or(text);
    let (left, right) = split_exact_equality(text)?;
    let name = single_name(left)?;
    let right = right.trim();
    if (right.starts_with('(') && right.contains(',')) || right.starts_with('{') {
        return None;
    }
    Some(name)
}

/// A unit is written with a space or glued to the number (`r = 3 m`,
/// `r = 3m`, `2 m = 10`). The unit lane owns those shapes on either side;
/// a unit letter that also names a quantity is not a scalar product there.
/// Explicit `*` keeps the scalar reading: `A = 2*m` still works.
fn unit_value(text: &str, left: &str, right: &str) -> bool {
    (has_known_unit(left) || has_known_unit(right))
        && (looks_like_unit(text) || has_glued_unit(left) || has_glued_unit(right))
}

/// One scalar equality, with the name when the left side is exactly one and
/// whether it was written as a `given`.
fn read_line(text: &str) -> Option<(Option<char>, &str, &str, bool)> {
    let (given, text) = match strip_given(text) {
        Some(rest) => (true, rest),
        None => (false, text),
    };
    let (left, right) = split_exact_equality(text)?;
    if !valid_side(left) || !valid_side(right) {
        return None;
    }
    Some((single_name(left), left, right, given))
}

/// The body after an optional `given`, as in `given r = 3`.
fn strip_given(text: &str) -> Option<&str> {
    let rest = text.strip_prefix("given")?;
    rest.chars().next().filter(|c| c.is_whitespace())?;
    Some(rest.trim())
}

/// A quantity name: one letter that is not the algebra variable, a coordinate
/// variable, Euler's number or the imaginary unit.
fn valid_name(name: char) -> bool {
    name.is_ascii_alphabetic()
        && !name.eq_ignore_ascii_case(&'x')
        && !name.eq_ignore_ascii_case(&'y')
        && name != 'e'
        && name != 'i'
}

/// One piece of a scalar side. A single letter is a name unless it is a call;
/// `pi` and punctuation stay raw text.
#[derive(Clone, Copy)]
enum Token<'a> {
    Name(char, &'a str),
    Raw(&'a str),
}

/// The one token scanner for scalar sides. It refuses a single-letter call and
/// every word except `pi`; a byte walk keeps ordinary algebra allocation-free.
fn walk<'a>(
    text: &'a str,
    mut on: impl FnMut(Token<'a>) -> Result<(), StepError>,
) -> Result<(), StepError> {
    let mut at = 0;
    while at < text.len() {
        let start = at;
        let c = text[at..].chars().next().unwrap();
        if c.is_ascii_alphabetic() {
            while let Some(c) = text[at..].chars().next().filter(|c| c.is_ascii_alphabetic()) {
                at += c.len_utf8();
            }
            let word = &text[start..at];
            match word {
                "pi" => on(Token::Raw(word))?,
                _ if word.len() > 1 => return Err(StepError::UnsupportedQuantity),
                _ if text[at..].trim_start().starts_with('(') => {
                    return Err(StepError::UnsupportedQuantity)
                }
                _ => on(Token::Name(word.chars().next().unwrap(), word))?,
            }
            continue;
        }
        while let Some(c) = text[at..].chars().next().filter(|c| !c.is_ascii_alphabetic()) {
            if !(c.is_ascii_digit() || c.is_whitespace() || "+-−–*×·/÷^().π√²³".contains(c)) {
                return Err(StepError::UnsupportedQuantity);
            }
            at += c.len_utf8();
        }
        on(Token::Raw(&text[start..at]))?;
    }
    Ok(())
}

/// Whether one side is plain exact arithmetic with quantity names and `pi`.
/// Calls, tuples, sets, units, subscripts, relation signs and function words
/// such as `sqrt`, `log` and `exp` are other lanes' shapes.
fn valid_side(side: &str) -> bool {
    walk(side, |token| match token {
        Token::Name(name, _)
            if name.eq_ignore_ascii_case(&'x') || name.eq_ignore_ascii_case(&'y') =>
        {
            Err(StepError::UnsupportedQuantity)
        }
        _ => Ok(()),
    })
    .is_ok()
}

/// The quantity names in one side, in written order and without repeats.
fn names(side: &str) -> Vec<char> {
    let mut out = Vec::new();
    let _ = walk(side, |token| {
        if let Token::Name(name, _) = token {
            if valid_name(name) && !out.contains(&name) {
                out.push(name);
            }
        }
        Ok(())
    });
    out
}

/// Whether a number is followed by a space and a letter, the spelling this
/// app treats as a unit. A unit line is left to the unit lane.
fn looks_like_unit(text: &str) -> bool {
    let mut digit = false;
    let mut space = false;
    for c in text.chars() {
        if c.is_ascii_digit() {
            digit = true;
            space = false;
        } else if digit && c.is_whitespace() {
            space = true;
        } else if digit && space && c.is_ascii_alphabetic() {
            return true;
        } else {
            digit = false;
            space = false;
        }
    }
    false
}

fn uses_known(left: &str, right: &str, defs: &HashMap<char, Definition>) -> bool {
    let mut found = names(left);
    found.extend(names(right));
    found.iter().any(|name| defs.contains_key(name))
}

/// A fully expanded body, or None when a quantity name remains.
fn known_value(
    text: &str,
    defs: &HashMap<char, Definition>,
    conflicts: &HashSet<char>,
) -> Option<String> {
    let mut resolver = Resolver::new(defs, conflicts);
    let out = resolver.expand(text).ok()?;
    names(&out).is_empty().then_some(out)
}

/// Whether two fully resolved bodies are the same exact value. None means the
/// pair is outside the exact slice, so the caller refuses rather than guesses.
fn same_exact(left: &str, right: &str) -> Option<bool> {
    Some(resolved_difference(left, right).ok()?.is_none())
}

fn check_claim(
    left: &str,
    right: &str,
    defs: &HashMap<char, Definition>,
    conflicts: &HashSet<char>,
) -> QuantityLine {
    let mut written = names(left);
    written.extend(names(right));
    if written.iter().any(|name| conflicts.contains(name)) {
        return QuantityLine::Grey(StepError::ConflictingQuantity);
    }
    let mut resolver = Resolver::new(defs, conflicts);
    let left = match resolver.expand(left) {
        Ok(left) => left,
        Err(error) => return QuantityLine::Grey(error),
    };
    let right = match resolver.expand(right) {
        Ok(right) => right,
        Err(error) => return QuantityLine::Grey(error),
    };
    let mut remaining = names(&left);
    remaining.extend(names(&right));
    remaining.sort_unstable();
    remaining.dedup();
    if remaining.len() > 1 {
        return QuantityLine::Grey(StepError::UnresolvedQuantity);
    }
    let Some(&unknown) = remaining.first() else {
        return judge(&left, &right);
    };
    // The one name without a value must have its own earlier formula. That
    // formula is substituted once; if another name remains, the claim is
    // refused instead of solved.
    let Some(def) = defs.get(&unknown) else {
        return QuantityLine::Grey(StepError::UnresolvedQuantity);
    };
    let body = match resolver.expand(&def.body) {
        Ok(body) => body,
        Err(error) => return QuantityLine::Grey(error),
    };
    let left = replace_name(&left, unknown, &body);
    let right = replace_name(&right, unknown, &body);
    let left = match resolver.expand(&left) {
        Ok(left) => left,
        Err(error) => return QuantityLine::Grey(error),
    };
    let right = match resolver.expand(&right) {
        Ok(right) => right,
        Err(error) => return QuantityLine::Grey(error),
    };
    let mut remaining = names(&left);
    remaining.extend(names(&right));
    remaining.sort_unstable();
    remaining.dedup();
    if !remaining.is_empty() {
        return QuantityLine::Grey(StepError::UnresolvedQuantity);
    }
    judge(&left, &right)
}

/// Judges two resolved sides once. `Ok(None)` means equal, `Ok(Some)` carries
/// the exact counterexample, and an error is refused.
fn resolved_difference(
    left: &str,
    right: &str,
) -> Result<Option<Counterexample>, StepError> {
    let (Ok(left_expr), Ok(right_expr)) = (parse(left), parse(right)) else {
        return Err(StepError::UnsupportedQuantity);
    };
    if let (Some(left_value), Some(right_value)) =
        (left_expr.constant(), right_expr.constant())
    {
        return Ok((left_value != right_value)
            .then(|| Counterexample::numbers(left_value, right_value)));
    }
    let claim = format!("{left} = {right}");
    if !is_constant_claim(&claim) {
        return Err(StepError::UnsupportedQuantity);
    }
    match constants::claim(&claim) {
        Step::Right => Ok(None),
        Step::Wrong { counterexample } => Ok(Some(counterexample)),
        Step::Unsupported(error) => Err(error),
    }
}

/// Judges a claim with no quantity names left.
fn judge(left: &str, right: &str) -> QuantityLine {
    match resolved_difference(left, right) {
        Ok(None) => QuantityLine::Right,
        Ok(Some(counterexample)) => QuantityLine::Wrong { counterexample },
        Err(error) => QuantityLine::Grey(error),
    }
}

fn replace_name(text: &str, name: char, replacement: &str) -> String {
    let mut out = String::new();
    let result = walk(text, |token| {
        match token {
            Token::Name(found, _) if found == name => {
                out.push('(');
                out.push_str(replacement);
                out.push(')');
            }
            Token::Name(_, raw) | Token::Raw(raw) => out.push_str(raw),
        }
        Ok(())
    });
    if result.is_err() { text.to_string() } else { out }
}

/// Expands definitions with a memo and a cycle check. An unresolved name is
/// left in the text, so the caller can count it.
struct Resolver<'a> {
    defs: &'a HashMap<char, Definition>,
    conflicts: &'a HashSet<char>,
    memo: HashMap<char, Option<String>>,
    stack: Vec<char>,
}

impl<'a> Resolver<'a> {
    fn new(defs: &'a HashMap<char, Definition>, conflicts: &'a HashSet<char>) -> Self {
        Self {
            defs,
            conflicts,
            memo: HashMap::new(),
            stack: Vec::new(),
        }
    }

    fn value(&mut self, name: char) -> Result<Option<String>, StepError> {
        if self.conflicts.contains(&name) {
            return Err(StepError::ConflictingQuantity);
        }
        if let Some(value) = self.memo.get(&name) {
            return Ok(value.clone());
        }
        let Some(def) = self.defs.get(&name) else {
            return Ok(None);
        };
        if self.stack.contains(&name) {
            return Err(StepError::CircularQuantity);
        }
        if self.stack.len() >= MAX_DEPTH {
            return Err(StepError::UnsupportedQuantity);
        }
        let body = def.body.clone();
        self.stack.push(name);
        let expanded = self.expand(&body);
        self.stack.pop();
        let expanded = expanded?;
        let value = names(&expanded).is_empty().then_some(expanded);
        self.memo.insert(name, value.clone());
        Ok(value)
    }

    fn expand(&mut self, text: &str) -> Result<String, StepError> {
        let mut out = String::new();
        walk(text, |token| {
            match token {
                Token::Name(name, raw) => {
                    if valid_name(name) {
                        if let Some(value) = self.value(name)? {
                            out.push('(');
                            out.push_str(&value);
                            out.push(')');
                        } else {
                            out.push_str(raw);
                        }
                    } else {
                        out.push_str(raw);
                    }
                }
                Token::Raw(raw) => out.push_str(raw),
            }
            if out.len() > MAX_EXPANDED {
                Err(StepError::UnsupportedQuantity)
            } else {
                Ok(())
            }
        })?;
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scope(lines: &[&str]) -> QuantityScope {
        QuantityScope::new(lines)
    }

    #[test]
    fn exact_values_make_later_formula_claims_green() {
        let s = scope(&["A=pi*r^2", "r=3", "A=9*pi"]);
        assert_eq!(s.line(0), Some(&QuantityLine::Context));
        assert_eq!(s.line(1), Some(&QuantityLine::Context));
        assert_eq!(s.line(2), Some(&QuantityLine::Right));

        let s = scope(&["C=2*pi*r", "r=3", "C=6*pi"]);
        assert_eq!(s.line(2), Some(&QuantityLine::Right));

        let s = scope(&["V=l*w*h", "l=2", "w=3", "h=4", "V=24"]);
        assert_eq!(s.line(4), Some(&QuantityLine::Right));

        // Uppercase E and I are everyday physics names; lowercase e and i
        // stay the exact constants.
        let s = scope(&["E=m*c^2", "m=2", "c=3", "E=18"]);
        assert_eq!(s.line(3), Some(&QuantityLine::Right));
        let s = scope(&["I=V/R", "V=12", "R=4", "I=3"]);
        assert_eq!(s.line(3), Some(&QuantityLine::Right));
        let s = scope(&["e=2", "2*e=4"]);
        assert_eq!(s.line(0), None);
    }

    #[test]
    fn a_wrong_formula_claim_is_red_with_exact_values() {
        for lines in [
            &["A=pi*r^2", "r=3", "A=18*pi"][..],
            &["V=l*w*h", "l=2", "w=3", "h=4", "V=25"][..],
        ] {
            let s = scope(lines);
            assert!(
                matches!(s.line(lines.len() - 1), Some(QuantityLine::Wrong { .. })),
                "{lines:?}"
            );
        }
    }

    #[test]
    fn two_unresolved_names_and_conflicting_values_stay_grey() {
        let s = scope(&["V=l*w*h", "l=2", "V=24"]);
        assert_eq!(
            s.line(2),
            Some(&QuantityLine::Grey(StepError::UnresolvedQuantity))
        );

        let s = scope(&["r=3", "r=4", "A=pi*r^2", "A=9*pi"]);
        assert_eq!(
            s.line(0),
            Some(&QuantityLine::Grey(StepError::ConflictingQuantity))
        );
        assert_eq!(
            s.line(1),
            Some(&QuantityLine::Grey(StepError::ConflictingQuantity))
        );
        assert_eq!(
            s.line(3),
            Some(&QuantityLine::Grey(StepError::ConflictingQuantity))
        );
    }

    #[test]
    fn a_given_value_supplies_context_and_calls_keep_their_lane() {
        let s = scope(&["given r = 3", "A=pi*r^2", "A=9*pi"]);
        assert_eq!(s.line(0), Some(&QuantityLine::Context));
        assert_eq!(s.line(2), Some(&QuantityLine::Right));

        // A counting call with the reserved C keeps the discrete lane.
        let s = scope(&["C(5,2) = 10"]);
        assert_eq!(s.line(0), None);
        // A coordinate point with A keeps the coordinate lane.
        let s = scope(&["A = (1, 2)"]);
        assert_eq!(s.line(0), None);
        // Reserved C and P stay in their structured lanes: a point pair, a
        // distance call and a system are not scalar quantity lines.
        let s = scope(&["C = (3, 4)", "P = (0, 0)", "distance(C, P) = 5"]);
        assert_eq!(s.line(0), None);
        assert_eq!(s.line(1), None);
        assert_eq!(s.line(2), None);
        let s = scope(&["C+P=5 and C-P=1", "C=3 and P=2"]);
        assert_eq!(s.line(0), None);
        assert_eq!(s.line(1), None);
        // A reserved name is not solved as this lane's unknown: with no
        // earlier formula for C, the claim stays grey instead of guessing.
        let s = scope(&["A=pi*r^2", "r=3", "A=C*r^2"]);
        assert_eq!(
            s.line(2),
            Some(&QuantityLine::Grey(StepError::UnresolvedQuantity))
        );
    }

    #[test]
    fn a_box_with_no_claim_is_untouched() {
        let s = scope(&["A=pi*r^2", "r=3"]);
        assert_eq!(s.line(0), None);
        assert_eq!(s.line(1), None);
        assert!(!s.owns(0));
    }

    #[test]
    fn a_given_is_a_definition_even_after_a_formula() {
        let s = scope(&["A=pi*r^2", "r=3", "A=9*pi", "given A=18*pi"]);
        assert_eq!(s.line(2), Some(&QuantityLine::Right));
        assert_eq!(
            s.line(3),
            Some(&QuantityLine::Grey(StepError::ConflictingQuantity))
        );
        let s = scope(&["A=pi*r^2", "r=3", "given A=18*pi", "A=9*pi"]);
        assert_eq!(
            s.line(2),
            Some(&QuantityLine::Grey(StepError::ConflictingQuantity))
        );
        assert_eq!(
            s.line(3),
            Some(&QuantityLine::Grey(StepError::ConflictingQuantity))
        );
        let s = scope(&["A=pi*r^2", "r=3", "given A=pi*r^2", "A=9*pi"]);
        assert_eq!(s.line(2), Some(&QuantityLine::Context));
        assert_eq!(s.line(3), Some(&QuantityLine::Right));
    }

    #[test]
    fn an_unreadable_second_value_blocks_the_earlier_value() {
        for lines in [
            &["r=3", "r=e", "A=pi*r^2", "A=9*pi"][..],
            &["r=3", "r=2^(1/2)", "A=pi*r^2", "A=9*pi"][..],
        ] {
            let s = scope(lines);
            assert!(matches!(s.line(0), Some(QuantityLine::Grey(_))), "{lines:?}");
            assert!(matches!(s.line(1), Some(QuantityLine::Grey(_))), "{lines:?}");
            assert!(matches!(s.line(3), Some(QuantityLine::Grey(_))), "{lines:?}");
        }
        let s = scope(&["r=3", "r=log(2)", "A=pi*r^2", "A=9*pi"]);
        assert!(matches!(s.line(0), Some(QuantityLine::Grey(_))));
        assert_eq!(s.line(1), None);
        assert!(matches!(s.line(2), Some(QuantityLine::Grey(_))));
        assert!(matches!(s.line(3), Some(QuantityLine::Grey(_))));
    }

    #[test]
    fn names_owned_by_other_lanes_are_not_quantities() {
        let mut reserved = HashSet::new();
        reserved.insert('U');
        reserved.insert('A');
        reserved.insert('B');
        for lines in [
            &["U={1,2,3}", "r=3", "U=pi*r^2", "U=9*pi"][..],
            &["given A(x)=x^2", "r=3", "A=pi*r^2", "A=9*pi"][..],
            &["B ~ Bernoulli(1/3)", "r=3", "B=pi*r^2", "B=9*pi"][..],
        ] {
            let s = QuantityScope::with_reserved(lines, &reserved);
            assert_eq!(s.line(2), None, "{lines:?}");
            assert_eq!(s.line(3), None, "{lines:?}");
        }
    }

    #[test]
    fn a_coordinate_point_name_is_not_a_quantity() {
        let s = scope(&["C = (3, 4)", "C=2*pi*r", "r=3", "C=6*pi"]);
        assert_eq!(s.line(1), None);
        assert_eq!(s.line(3), None);
    }

    #[test]
    fn an_algebra_body_blocks_a_later_scalar_formula() {
        for lines in [
            &["A=2x+1", "A=pi*r^2", "r=3", "A=9*pi"][..],
            &["A=(x+1)^2", "A=pi*r^2", "r=3", "A=9*pi"][..],
            &["A=exp(2)", "A=pi*r^2", "r=3", "A=9*pi"][..],
            &["A=log(2)", "A=pi*r^2", "r=3", "A=9*pi"][..],
            &["A=sqrt(2)", "A=pi*r^2", "r=3", "A=9*pi"][..],
            &["A=2x+1 m", "A=pi*r^2", "r=3", "A=9*pi"][..],
            &["A=2 m x", "A=pi*r^2", "r=3", "A=9*pi"][..],
            &["A=2 m log(2)", "A=pi*r^2", "r=3", "A=9*pi"][..],
        ] {
            let s = scope(lines);
            assert_eq!(s.line(0), None, "{lines:?}");
            assert!(matches!(s.line(1), Some(QuantityLine::Grey(_))), "{lines:?}");
            assert!(matches!(s.line(3), Some(QuantityLine::Grey(_))), "{lines:?}");
        }
        let s = scope(&["A=√(4)", "A=pi*r^2", "r=3", "A=9*pi"]);
        for at in [0, 1, 3] {
            assert!(matches!(s.line(at), Some(QuantityLine::Grey(_))));
        }
    }

    #[test]
    fn a_unit_valued_definition_is_not_a_scalar_product() {
        for lines in [
            &["r=3 m", "m=2", "A=pi*r^2", "A=36*pi"][..],
            &["r=3m", "m=2", "A=pi*r^2", "A=36*pi"][..],
            &["r=3 m/s", "m=2", "A=pi*r^2", "A=36*pi"][..],
        ] {
            let s = scope(lines);
            assert_eq!(s.line(0), None, "{lines:?}");
            assert!(matches!(s.line(2), Some(QuantityLine::Grey(_))), "{lines:?}");
            assert!(matches!(s.line(3), Some(QuantityLine::Grey(_))), "{lines:?}");
        }
        // Explicit multiplication is still a scalar product.
        let s = scope(&["r=3*m", "m=2", "A=pi*r^2", "A=36*pi"]);
        assert_eq!(s.line(3), Some(&QuantityLine::Right));
        // A unit-shaped line with no single name on the left is not a red
        // quantity claim: the unit lane owns it.
        let s = scope(&["m=2", "2 m=10"]);
        assert_eq!(s.line(1), None);
        // A mixed unit/algebra line written after a claim still blocks it.
        let s = scope(&["A=pi*r^2", "r=3", "A=9*pi", "A=2x+1 m"]);
        assert!(matches!(s.line(0), Some(QuantityLine::Grey(_))));
        assert!(matches!(s.line(2), Some(QuantityLine::Grey(_))));
    }

}
