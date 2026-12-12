use std::collections::{HashMap, HashSet};

use super::*;

const MAX_DEPTH: usize = 24;
const MAX_EXPANDED: usize = 16_384;

/// A written branch for a definition, as in `given f(x) = x^2, x >= 0`. Only
/// one side of one exact rational point is expressed, which is all this slice
/// can prove a single inverse branch on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Restriction {
    bound: Rational,
    /// True for a strict endpoint (`x > a` or `x < a`).
    strict: bool,
    /// True for `x >= a` or `x > a`; false for `x <= a` or `x < a`.
    above: bool,
}

impl Restriction {
    /// Whether the exact value is on the written side, or None on overflow.
    fn contains(self, value: Rational) -> Option<bool> {
        let order = compare(value, self.bound).ok()?;
        Some(match (self.above, self.strict) {
            (true, false) => order != Ordering::Less,
            (true, true) => order == Ordering::Greater,
            (false, false) => order != Ordering::Greater,
            (false, true) => order == Ordering::Less,
        })
    }
}

/// The `given` definitions in one typed box, and the exact checks that use
/// them. A scope never crosses a box: changing or removing a definition
/// recomputes only its own box.
#[derive(Clone, Debug, Default)]
pub struct GivenScope {
    definitions: HashMap<char, String>,
    /// The written branch of each definition, when it has one.
    restrictions: HashMap<char, Option<Restriction>>,
    /// Names whose body calls a restricted definition, so their value is only
    /// defined where that branch reaches. Such a claim stays grey: the branch
    /// is carried by another function, not by the arguments written here.
    reaches_limit: HashSet<char>,
    conflicts: HashSet<char>,
    /// Two-argument definitions, `given f(x, y) = ...`, kept apart from the
    /// one-variable table so neither can change the other's verdicts.
    two_var: HashMap<char, String>,
    two_var_conflicts: HashSet<char>,
    given_lines: Vec<bool>,
    names: Vec<Option<char>>,
    issues: Vec<Option<StepError>>,
}

impl GivenScope {
    pub fn new(lines: &[&str]) -> Self {
        let mut scope = GivenScope {
            given_lines: vec![false; lines.len()],
            names: vec![None; lines.len()],
            issues: vec![None; lines.len()],
            ..Default::default()
        };
        for (at, line) in lines.iter().enumerate() {
            if !is_definition_line(line) {
                continue;
            }
            scope.given_lines[at] = true;
            // A two-argument definition is read by the two-variable slice. Its
            // body must be one rational function in `x` and `y` with no call,
            // so a cycle or an unknown function is refused, never guessed.
            if let Some(parsed) = multivar::definition(line) {
                match parsed {
                    Ok((name, body)) => {
                        let changed = scope
                            .two_var
                            .get(&name)
                            .is_some_and(|old| old.trim() != body.trim());
                        if changed || scope.definitions.contains_key(&name) {
                            scope.two_var_conflicts.insert(name);
                        } else if multivar::body_is_supported(&body) {
                            scope.two_var.insert(name, body);
                        } else {
                            scope.issues[at] = Some(StepError::UnsupportedGiven);
                        }
                    }
                    Err(error) => scope.issues[at] = Some(error),
                }
                continue;
            }
            match parse_definition(line) {
                Ok((name, body, branch)) => {
                    scope.names[at] = Some(name);
                    let changed = scope
                        .definitions
                        .get(&name)
                        .is_some_and(|old| old.trim() != body.trim())
                        || scope
                            .restrictions
                            .get(&name)
                            .is_some_and(|old| *old != branch);
                    if changed {
                        scope.conflicts.insert(name);
                    } else {
                        scope.definitions.insert(name, body);
                        scope.restrictions.insert(name, branch);
                    }
                }
                Err(error) => scope.issues[at] = Some(error),
            }
        }
        // A definition that calls a restricted name is limited by that name's
        // branch, transitively, so a claim about it cannot be decided here.
        let mut limited: HashSet<char> = scope
            .restrictions
            .iter()
            .filter(|(_, branch)| branch.is_some())
            .map(|(name, _)| *name)
            .collect();
        loop {
            let bodies: Vec<(char, Vec<char>)> = scope
                .definitions
                .iter()
                .map(|(name, body)| (*name, called_names(body)))
                .collect();
            let mut grown = false;
            for (name, calls) in bodies {
                if calls.iter().any(|called| limited.contains(called)) && limited.insert(name) {
                    scope.reaches_limit.insert(name);
                    grown = true;
                }
            }
            if !grown {
                break;
            }
        }
        // A name defined both ways has no decided meaning, so both its
        // definitions stay grey and every claim about it stays grey.
        let both: Vec<char> = scope
            .two_var
            .keys()
            .filter(|name| scope.definitions.contains_key(name))
            .copied()
            .collect();
        for name in both {
            scope.two_var_conflicts.insert(name);
            scope.conflicts.insert(name);
        }
        for at in 0..lines.len() {
            if !scope.given_lines[at] {
                continue;
            }
            if let Some(Ok((name, _))) = multivar::definition(lines[at]) {
                if scope.two_var_conflicts.contains(&name) {
                    scope.issues[at] = Some(StepError::ConflictingGiven);
                }
            }
        }
        for at in 0..lines.len() {
            let Some(name) = scope.names[at] else {
                continue;
            };
            if scope.conflicts.contains(&name) {
                scope.issues[at] = Some(StepError::ConflictingGiven);
                continue;
            }
            let Some(body) = scope.definitions.get(&name).cloned() else {
                continue;
            };
            let mut stack = vec![name];
            if let Err(error) = scope.validate(&body, &mut stack) {
                scope.issues[at] = Some(error);
            }
        }
        scope
    }

    fn validate(&self, body: &str, stack: &mut Vec<char>) -> Result<(), StepError> {
        let expanded = expand(body, &self.definitions, &self.conflicts, stack, 0)?;
        let expr = parse(&expanded).map_err(StepError::Parse)?;
        if expr.has_special() {
            return Err(StepError::UnsupportedGiven);
        }
        Ok(())
    }

    /// Whether this paragraph is a `given` declaration, valid or not.
    pub fn is_definition(&self, at: usize) -> bool {
        self.given_lines.get(at).copied().unwrap_or(false)
    }

    /// Why a `given` declaration cannot be used, or None when it is valid.
    pub fn definition_error(&self, at: usize) -> Option<StepError> {
        self.issues.get(at).copied().flatten()
    }

    /// Checks one claim that uses a function from this scope. The expression
    /// is fully expanded before it is judged, so definitions cannot smuggle a
    /// proposed answer into the checker as if it were a fresh fact.
    pub fn check(&self, line: &str) -> Result<Step, StepError> {
        // A two-argument call is judged here, exactly, when this box defines
        // it. A name this table does not hold falls through to the
        // one-variable path, which refuses an unknown or mismatched one.
        if let Some((name, at_x, at_y, written)) = multivar::call(line) {
            if self.two_var_conflicts.contains(&name) {
                return Err(StepError::ConflictingGiven);
            }
            if let Some(body) = self.two_var.get(&name) {
                let Some(value) = multivar::evaluate(body, at_x, at_y)? else {
                    // The written point is outside the written domain.
                    return Err(StepError::UnsupportedGiven);
                };
                let claimed = multivar::value(&written)?;
                return Ok(if value == claimed {
                    Step::Right
                } else {
                    Step::Wrong {
                        counterexample: Counterexample::numbers(value, claimed),
                    }
                });
            }
        }
        if let Some(claim) = parse_symbolic_inverse_claim(line) {
            return self.check_symbolic_inverse(claim?);
        }
        if let Some(claim) = parse_inverse_claim(line) {
            return self.check_inverse(claim?);
        }
        // A half-written line is not a claim, so the split comes first.
        let (left, right) = split_exact_equality(line).ok_or(StepError::GivenForm)?;
        // A value at a point outside the written branch has no value, so the
        // claim is wrong with that exact point, not green by evaluation. Both
        // sides are scanned, so a restricted name cannot earn a colour
        // compositely, as in `2*f(-3) = 18`.
        let point = match outside_branch(
            left,
            &self.restrictions,
            &self.reaches_limit,
            &self.conflicts,
        )? {
            Some(point) => Some(point),
            None => outside_branch(
                right,
                &self.restrictions,
                &self.reaches_limit,
                &self.conflicts,
            )?,
        };
        if let Some(point) = point {
            return Ok(Step::Wrong {
                counterexample: Counterexample::domain(point),
            });
        }
        let nested = has_nested_call(left) || has_nested_call(right);
        let arithmetic = is_function_arithmetic(left) || is_function_arithmetic(right);
        let mut stack = Vec::new();
        let left = expand(left, &self.definitions, &self.conflicts, &mut stack, 0)?;
        let right = expand(right, &self.definitions, &self.conflicts, &mut stack, 0)?;
        let left = parse(&left).map_err(StepError::Parse)?;
        let right = parse(&right).map_err(StepError::Parse)?;
        if left.has_special() || right.has_special() {
            return Err(StepError::UnsupportedGiven);
        }
        // A value at a rational point gets exact numeric evidence, while an
        // expression with x is compared as a rational function over its
        // written domain. One side with x and one without is an equation in x,
        // not a function identity; solving equations is outside this slice,
        // so it stays grey instead of becoming a false red.
        match (left.names_x(), right.names_x()) {
            (false, false) => {
                let (Some(actual), Some(claimed)) = (left.constant(), right.constant()) else {
                    return Err(StepError::UnsupportedGiven);
                };
                Ok(if actual == claimed {
                    Step::Right
                } else {
                    Step::Wrong {
                        counterexample: Counterexample::numbers(actual, claimed),
                    }
                })
            }
            (true, true) if nested || arithmetic => check_function_expressions(&left, &right),
            // A single call with x on both sides is an equation such as
            // `f(x) = x`, not a composition identity. Solving it is outside
            // this slice, and calling it unequal would be a false red.
            _ => Err(StepError::UnsupportedGiven),
        }
    }

    /// Checks `f^-1(value) = value` for one given function. The claim is
    /// green only when the claimed value is on the written branch, the body
    /// maps it to the written argument, and the branch makes the body
    /// one-to-one. Anything the slice cannot prove stays grey.
    fn check_inverse(&self, claim: InverseClaim) -> Result<Step, StepError> {
        if self.conflicts.contains(&claim.name) {
            return Err(StepError::ConflictingGiven);
        }
        // A body that calls a restricted name inherits a limit this lane does
        // not carry through the call, so the claim stays grey.
        if self.reaches_limit.contains(&claim.name) {
            return Err(StepError::UnsupportedGiven);
        }
        let Some(body) = self.definitions.get(&claim.name) else {
            return Err(StepError::UnknownGiven);
        };
        let branch = self.restrictions.get(&claim.name).copied().flatten();
        let mut stack = Vec::new();
        let expanded = expand(body, &self.definitions, &self.conflicts, &mut stack, 0)?;
        let expr = parse(&expanded).map_err(StepError::Parse)?;
        if expr.has_special() {
            return Err(StepError::UnsupportedGiven);
        }
        let body = Polynomial::from_expr(&expr).map_err(|_| StepError::UnsupportedGiven)?;
        // The claimed inverse value must sit in the written domain.
        if let Some(branch) = branch {
            match branch.contains(claim.claimed) {
                Some(true) => {}
                Some(false) => {
                    return Ok(Step::Wrong {
                        counterexample: Counterexample::domain(claim.claimed),
                    });
                }
                None => return Err(StepError::Overflow),
            }
        }
        // The body must map the claimed value to the written argument, or
        // the claim is wrong with both exact values.
        let value = poly_value(&body, claim.claimed).ok_or(StepError::Overflow)?;
        if value != claim.argument {
            return Ok(Step::Wrong {
                counterexample: Counterexample::numbers(value, claim.argument),
            });
        }
        if inverse_is_unique(&body, branch)? {
            Ok(Step::Right)
        } else {
            Err(StepError::UnsupportedGiven)
        }
    }

    /// Checks `f^-1(x) = expression` for one given function. The claim is
    /// green only when the body is a polynomial (the same slice as the
    /// numeric inverse check), the written branch proves it one-to-one, and
    /// both compositions with the claimed expression are the identity as
    /// exact rational functions on their written domains. A proven
    /// one-to-one body with a provably wrong expression is red with the
    /// exact composition witness; every unproven case stays grey.
    fn check_symbolic_inverse(&self, claim: SymbolicInverseClaim) -> Result<Step, StepError> {
        if self.conflicts.contains(&claim.name) {
            return Err(StepError::ConflictingGiven);
        }
        // A body that calls a restricted name inherits a limit this lane does
        // not carry through the call, so the claim stays grey.
        if self.reaches_limit.contains(&claim.name) {
            return Err(StepError::UnsupportedGiven);
        }
        let Some(body_text) = self.definitions.get(&claim.name) else {
            return Err(StepError::UnknownGiven);
        };
        let branch = self.restrictions.get(&claim.name).copied().flatten();
        let mut stack = Vec::new();
        let body_expanded = expand(body_text, &self.definitions, &self.conflicts, &mut stack, 0)?;
        let body_expr = parse(&body_expanded).map_err(StepError::Parse)?;
        if body_expr.has_special() {
            return Err(StepError::UnsupportedGiven);
        }
        let body = Polynomial::from_expr(&body_expr).map_err(|_| StepError::UnsupportedGiven)?;
        if !inverse_is_unique(&body, branch)? {
            return Err(StepError::UnsupportedGiven);
        }
        if contains_inverse_call(&claim.claimed) {
            return Err(StepError::UnsupportedGiven);
        }
        let mut stack = Vec::new();
        let claimed_expanded = expand(
            &claim.claimed,
            &self.definitions,
            &self.conflicts,
            &mut stack,
            0,
        )?;
        let claimed_expr = parse(&claimed_expanded).map_err(StepError::Parse)?;
        if claimed_expr.has_special() || !claimed_expr.names_x() {
            return Err(StepError::UnsupportedGiven);
        }
        let variable = parse("x").map_err(StepError::Parse)?;
        for (outer, inner) in [
            (&body_expanded, &claimed_expanded),
            (&claimed_expanded, &body_expanded),
        ] {
            let composed = substitute_variable(outer, inner)?;
            let composed_expr = parse(&composed).map_err(StepError::Parse)?;
            if composed_expr.has_special() {
                return Err(StepError::UnsupportedGiven);
            }
            match check_function_expressions(&composed_expr, &variable) {
                Ok(Step::Right) => {}
                Ok(Step::Wrong { counterexample }) => {
                    return Ok(Step::Wrong { counterexample });
                }
                _ => return Err(StepError::UnsupportedGiven),
            }
        }
        Ok(Step::Right)
    }
}

/// One written inverse claim, `f^-1(argument) = claimed`.
struct InverseClaim {
    name: char,
    argument: Rational,
    claimed: Rational,
}

/// The one-letter names called in a definition body, as in `f(g(x))`.
fn called_names(body: &str) -> Vec<char> {
    let chars: Vec<char> = body.chars().collect();
    let mut names = Vec::new();
    for (at, c) in chars.iter().enumerate() {
        if !c.is_ascii_alphabetic() || *c == 'x' || names.contains(c) {
            continue;
        }
        let mut next = at + 1;
        while next < chars.len() && chars[next].is_whitespace() {
            next += 1;
        }
        if chars.get(next) == Some(&'(') {
            names.push(*c);
        }
    }
    names
}

/// The first written point of a restricted name that lies outside its own
/// branch, or a refusal when a restricted call cannot be read as one exact
/// point. Every call in the line is scanned, on both sides.
fn outside_branch(
    line: &str,
    restrictions: &HashMap<char, Option<Restriction>>,
    reaches_limit: &HashSet<char>,
    conflicts: &HashSet<char>,
) -> Result<Option<Rational>, StepError> {
    let chars: Vec<char> = line.chars().collect();
    let mut at = 0;
    let mut outside = None;
    while at < chars.len() {
        if !chars[at].is_ascii_alphabetic() {
            at += 1;
            continue;
        }
        let start = at;
        while at < chars.len() && chars[at].is_ascii_alphabetic() {
            at += 1;
        }
        // Only a one-letter name is this lane's function, and an inverse call
        // such as `f^-1(` is read by its own path.
        if at - start != 1 || chars[start] == 'x' || chars.get(at) == Some(&'^') {
            continue;
        }
        let name = chars[start];
        let mut open = at;
        while open < chars.len() && chars[open].is_whitespace() {
            open += 1;
        }
        if chars.get(open) != Some(&'(') {
            continue;
        }
        // A conflicting name has no decided definition, and a name limited by
        // another definition's branch cannot be judged from here.
        if conflicts.contains(&name) {
            return Err(StepError::ConflictingGiven);
        }
        if reaches_limit.contains(&name) {
            return Err(StepError::UnsupportedGiven);
        }
        let Some(branch) = restrictions.get(&name).copied().flatten() else {
            continue;
        };
        let Some(close) = matching_close(&chars, open) else {
            return Err(StepError::GivenForm);
        };
        let argument: String = chars[open + 1..close].iter().collect();
        // Scan inside the argument too, so a nested restricted call is seen.
        at = open + 1;
        // An argument with x belongs to the exact function comparison, which
        // judges it as an identity in x.
        if argument.contains('x') {
            continue;
        }
        let Some(point) = read_rational(&argument) else {
            return Err(StepError::UnsupportedGiven);
        };
        match branch.contains(point) {
            Some(true) => {}
            Some(false) => outside = outside.or(Some(point)),
            None => return Err(StepError::Overflow),
        }
    }
    Ok(outside)
}

/// Reads an inverse call at the start of a claim, or None when the left side
/// is some other shape.
fn parse_inverse_claim(line: &str) -> Option<Result<InverseClaim, StepError>> {
    let (left, right) = split_exact_equality(line)?;
    let left = left.trim();
    let chars: Vec<char> = left.chars().collect();
    let name = *chars.first()?;
    if !name.is_ascii_alphabetic() || name == 'x' {
        return None;
    }
    let open = inverse_argument_open(&chars, 1)?;
    let close = matching_close(&chars, open)?;
    if chars[close + 1..].iter().any(|c| !c.is_whitespace()) {
        return None;
    }
    let argument_text: String = chars[open + 1..close].iter().collect();
    let Some(argument) = read_rational(&argument_text) else {
        return Some(Err(StepError::UnsupportedGiven));
    };
    let Some(claimed) = read_rational(right) else {
        return Some(Err(StepError::UnsupportedGiven));
    };
    Some(Ok(InverseClaim {
        name,
        argument,
        claimed,
    }))
}

/// One written symbolic inverse claim, `f^-1(x) = expression` or the same
/// claim reversed. The claimed side is kept as written and expanded later.
struct SymbolicInverseClaim {
    name: char,
    claimed: String,
}

/// Reads a whole-side inverse call whose argument names `x`, on either side
/// of the equality. An argument that is not exactly `x` is refused here
/// rather than falling through to be guessed at; an argument without `x`
/// belongs to the numeric inverse claim above.
fn parse_symbolic_inverse_claim(line: &str) -> Option<Result<SymbolicInverseClaim, StepError>> {
    let (left, right) = split_exact_equality(line)?;
    for (side, other) in [(left, right), (right, left)] {
        let Some((name, argument)) = inverse_call(side) else {
            continue;
        };
        if !argument.contains('x') {
            return None;
        }
        if argument.trim() != "x" {
            return Some(Err(StepError::UnsupportedGiven));
        }
        return Some(Ok(SymbolicInverseClaim {
            name,
            claimed: other.trim().to_string(),
        }));
    }
    None
}

/// A whole side that is one inverse call, `f^-1(argument)`, with its name
/// and argument text.
fn inverse_call(side: &str) -> Option<(char, String)> {
    let chars: Vec<char> = side.trim().chars().collect();
    let name = *chars.first()?;
    if !name.is_ascii_alphabetic() || name == 'x' {
        return None;
    }
    let open = inverse_argument_open(&chars, 1)?;
    let close = matching_close(&chars, open)?;
    if chars[close + 1..].iter().any(|c| !c.is_whitespace()) {
        return None;
    }
    Some((name, chars[open + 1..close].iter().collect()))
}

/// Whether the text uses an inverse call anywhere, as in `f^-1(9) + x`.
/// Inverse calls are judged only as the standalone claims above, never as
/// atoms inside arithmetic.
fn contains_inverse_call(text: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            if at - start == 1 && chars[start] != 'x' && inverse_argument_open(&chars, at).is_some()
            {
                return true;
            }
        } else {
            at += 1;
        }
    }
    false
}

/// The index of the argument bracket of an inverse call starting after the
/// function letter: `^-1(` or `^(-1)(`, with optional spaces.
fn inverse_argument_open(chars: &[char], from: usize) -> Option<usize> {
    let mut at = from;
    let skip = |at: &mut usize| {
        while *at < chars.len() && chars[*at].is_whitespace() {
            *at += 1;
        }
    };
    skip(&mut at);
    if chars.get(at) != Some(&'^') {
        return None;
    }
    at += 1;
    skip(&mut at);
    if chars.get(at) == Some(&'(') {
        at += 1;
        skip(&mut at);
        if chars.get(at) != Some(&'-') {
            return None;
        }
        at += 1;
        if chars.get(at) != Some(&'1') {
            return None;
        }
        at += 1;
        skip(&mut at);
        if chars.get(at) != Some(&')') {
            return None;
        }
        at += 1;
    } else {
        if chars.get(at) != Some(&'-') {
            return None;
        }
        at += 1;
        if chars.get(at) != Some(&'1') {
            return None;
        }
        at += 1;
    }
    skip(&mut at);
    (chars.get(at) == Some(&'(')).then_some(at)
}

/// One exact rational written in the shared grammar, or None.
fn read_rational(text: &str) -> Option<Rational> {
    let expr = parse(text.trim()).ok()?;
    if expr.names_x() {
        return None;
    }
    rational_constant(&expr)
}

/// The exact value of a polynomial at one rational point, by Horner's rule.
fn poly_value(poly: &Polynomial, at: Rational) -> Option<Rational> {
    let degree = poly.degree().unwrap_or(0);
    let mut value = Rational::ZERO;
    for power in (0..=degree).rev() {
        value = value.times(at)?.plus(poly.coeff(power))?;
    }
    Some(value)
}

/// Whether the body is one-to-one on the written branch. Only a linear body,
/// or a quadratic body on the side of its vertex, can be proven so; anything
/// else is not judged. A quadratic with no written branch is two branches, so
/// its inverse is ambiguous and stays grey.
fn inverse_is_unique(body: &Polynomial, branch: Option<Restriction>) -> Result<bool, StepError> {
    match body.degree() {
        Some(1) => Ok(!body.coeff(1).is_zero()),
        Some(2) => {
            let Some(branch) = branch else {
                return Ok(false);
            };
            let doubled = body.coeff(2).times(Rational::from_int(2)).ok_or(StepError::Overflow)?;
            let vertex = body
                .coeff(1)
                .negated()
                .ok_or(StepError::Overflow)?
                .over(doubled)
                .ok_or(StepError::Overflow)?;
            let order = compare(vertex, branch.bound)?;
            Ok(if branch.above {
                order != Ordering::Greater
            } else {
                order != Ordering::Less
            })
        }
        _ => Ok(false),
    }
}

/// Whether a paragraph is a `given` declaration. A malformed declaration is
/// still claimed by this lane so it cannot fall through and be guessed at.
pub fn is_definition_line(line: &str) -> bool {
    let text = line.trim_start();
    let Some(rest) = text.strip_prefix("given") else {
        return false;
    };
    rest.is_empty() || rest.chars().next().is_some_and(|c| c.is_whitespace())
}

/// Whether a paragraph names a one-letter function call. That shape belongs
/// to this lane even when the function has no definition, so a missing given
/// stays grey instead of becoming an algebra verdict.
pub fn is_claim(line: &str) -> bool {
    let chars: Vec<char> = line.chars().collect();
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let word: String = chars[start..at].iter().collect();
            if word.chars().count() == 1 && word != "x" {
                let mut open = at;
                while open < chars.len() && chars[open].is_whitespace() {
                    open += 1;
                }
                if chars.get(open) == Some(&'(') {
                    return true;
                }
                // An inverse call, `f^-1(` or `f^(-1)(`.
                if inverse_argument_open(&chars, at).is_some() {
                    return true;
                }
            }
        } else {
            at += 1;
        }
    }
    false
}

/// Whether a side is arithmetic in given calls, as in `f(x) + g(x)`,
/// `f(x)/g(x)` or `2*f(x)`. Such a side makes an identity claim beside a
/// nested call. A bare single call is an equation to solve and stays grey,
/// and an inverse call inside arithmetic is never judged here.
fn is_function_arithmetic(side: &str) -> bool {
    if contains_inverse_call(side) || !is_claim(side) {
        return false;
    }
    !is_single_call(&strip_outer_parens(side))
}

/// The side with whole-side brackets removed, repeatedly.
fn strip_outer_parens(side: &str) -> String {
    let mut text = side.trim().to_string();
    loop {
        let chars: Vec<char> = text.chars().collect();
        if chars.first() != Some(&'(')
            || matching_close(&chars, 0) != Some(chars.len().saturating_sub(1))
        {
            return text;
        }
        text = chars[1..chars.len() - 1]
            .iter()
            .collect::<String>()
            .trim()
            .to_string();
    }
}

/// Whether the side is exactly one call, as in `f(x)` or `f (x)`.
fn is_single_call(side: &str) -> bool {
    let chars: Vec<char> = side.trim().chars().collect();
    let Some(&name) = chars.first() else {
        return false;
    };
    if !name.is_ascii_alphabetic() || name == 'x' {
        return false;
    }
    let mut at = 1;
    while at < chars.len() && chars[at].is_whitespace() {
        at += 1;
    }
    if chars.get(at) != Some(&'(') {
        return false;
    }
    matching_close(&chars, at) == Some(chars.len() - 1)
}

/// Whether a call contains another function call in its argument, as in
/// `f(g(x))`. That shape is a composition identity; a single `f(x)` on both
/// sides is more likely an equation to solve and stays grey.
fn has_nested_call(line: &str) -> bool {
    let chars: Vec<char> = line.chars().collect();
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let word: String = chars[start..at].iter().collect();
            if word.chars().count() == 1 && word != "x" {
                let mut open = at;
                while open < chars.len() && chars[open].is_whitespace() {
                    open += 1;
                }
                if chars.get(open) == Some(&'(') {
                    let Some(close) = matching_close(&chars, open) else {
                        return false;
                    };
                    let argument: String = chars[open + 1..close].iter().collect();
                    if is_claim(&argument) {
                        return true;
                    }
                    at = close + 1;
                    continue;
                }
            }
        } else {
            at += 1;
        }
    }
    false
}

fn parse_definition(line: &str) -> Result<(char, String, Option<Restriction>), StepError> {
    let text = line
        .trim_start()
        .strip_prefix("given")
        .ok_or(StepError::GivenForm)?
        .trim();
    let (left, right) = split_definition(text).ok_or(StepError::GivenForm)?;
    let left: String = left.chars().filter(|c| !c.is_whitespace()).collect();
    let mut chars = left.chars();
    let name = chars.next().ok_or(StepError::GivenForm)?;
    if !name.is_ascii_alphabetic() || name == 'x' {
        return Err(StepError::GivenForm);
    }
    if chars.next() != Some('(')
        || chars.next() != Some('x')
        || chars.next() != Some(')')
        || chars.next().is_some()
    {
        return Err(StepError::GivenForm);
    }
    if right.trim().is_empty() {
        return Err(StepError::GivenForm);
    }
    let (body, branch) = split_restriction(right.trim())?;
    if body.trim().is_empty() {
        return Err(StepError::GivenForm);
    }
    Ok((name, body.trim().to_string(), branch))
}

/// Splits a definition at its first top-level `=` and keeps everything after
/// it, so a written branch such as `x >= 0` is not read as a second equality.
fn split_definition(text: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    for (at, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '=' if depth == 0 => {
                let left = text[..at].trim();
                let right = text[at + 1..].trim();
                return (!left.is_empty() && !right.is_empty()).then_some((left, right));
            }
            _ => {}
        }
        if depth < 0 {
            return None;
        }
    }
    None
}

/// Splits `body, x >= a` into the body and its written branch. A top-level
/// comma introduces the branch; a branch that is not an exact relation in `x`
/// refuses the whole definition instead of being ignored.
fn split_restriction(right: &str) -> Result<(&str, Option<Restriction>), StepError> {
    let mut depth = 0i32;
    let mut split = None;
    // A byte offset, so a multi-byte character in the body cannot cut it.
    for (at, c) in right.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => split = Some(at),
            _ => {}
        }
        if depth < 0 {
            return Err(StepError::GivenForm);
        }
    }
    let Some(at) = split else {
        return Ok((right, None));
    };
    Ok((&right[..at], Some(parse_restriction(&right[at + 1..])?)))
}

/// One written branch, `x >= a`, `x > a`, `x <= a` or `x < a`, with an exact
/// rational bound.
fn parse_restriction(text: &str) -> Result<Restriction, StepError> {
    let folded: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    let rest = folded.strip_prefix('x').ok_or(StepError::GivenForm)?;
    let (above, strict, bound) = if let Some(rest) = rest.strip_prefix(">=") {
        (true, false, rest)
    } else if let Some(rest) = rest.strip_prefix('≥') {
        (true, false, rest)
    } else if let Some(rest) = rest.strip_prefix('>') {
        (true, true, rest)
    } else if let Some(rest) = rest.strip_prefix("<=") {
        (false, false, rest)
    } else if let Some(rest) = rest.strip_prefix('≤') {
        (false, false, rest)
    } else if let Some(rest) = rest.strip_prefix('<') {
        (false, true, rest)
    } else {
        return Err(StepError::GivenForm);
    };
    let Some(bound) = read_rational(bound) else {
        return Err(StepError::GivenForm);
    };
    Ok(Restriction {
        bound,
        strict,
        above,
    })
}

/// Expands every defined one-letter call to its definition, substituting the
/// written argument for x. Undefined names, conflicts and cycles are errors;
/// they are never treated as unknown functions that might cancel.
fn expand(
    text: &str,
    definitions: &HashMap<char, String>,
    conflicts: &HashSet<char>,
    stack: &mut Vec<char>,
    depth: usize,
) -> Result<String, StepError> {
    if depth > MAX_DEPTH {
        return Err(StepError::GivenForm);
    }
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let word: String = chars[start..at].iter().collect();
            if word.chars().count() == 1 && word != "x" {
                let mut open = at;
                while open < chars.len() && chars[open].is_whitespace() {
                    open += 1;
                }
                if chars.get(open) == Some(&'(') {
                    let close = matching_close(&chars, open).ok_or(StepError::GivenForm)?;
                    let name = word.chars().next().unwrap_or('x');
                    if conflicts.contains(&name) {
                        return Err(StepError::ConflictingGiven);
                    }
                    let Some(body) = definitions.get(&name) else {
                        return Err(StepError::UnknownGiven);
                    };
                    if stack.contains(&name) {
                        return Err(StepError::CircularGiven);
                    }
                    let argument: String = chars[open + 1..close].iter().collect();
                    let argument = expand(&argument, definitions, conflicts, stack, depth + 1)?;
                    stack.push(name);
                    let body = expand(body, definitions, conflicts, stack, depth + 1)?;
                    stack.pop();
                    // Refuse on the estimated substituted length before
                    // building it: a body with thousands of `x`s times a
                    // long argument would otherwise allocate megabytes
                    // past the cap before the check below could refuse.
                    let copies = count_x(&body);
                    let substituted = body.len() + copies * (argument.len() + 2);
                    if out.len() + 2 + substituted > MAX_EXPANDED {
                        return Err(StepError::GivenForm);
                    }
                    let body = replace_x(&body, &argument);
                    out.push('(');
                    out.push_str(&body);
                    out.push(')');
                    if out.len() > MAX_EXPANDED {
                        return Err(StepError::GivenForm);
                    }
                    at = close + 1;
                    continue;
                }
            }
            out.push_str(&word);
            continue;
        }
        out.push(chars[at]);
        at += 1;
    }
    if out.len() > MAX_EXPANDED {
        Err(StepError::GivenForm)
    } else {
        Ok(out)
    }
}

/// How many standalone `x` words `replace_x` would substitute. Mirrors the
/// word scan there so the caller can bound the product before building it.
fn count_x(text: &str) -> usize {
    let chars: Vec<char> = text.chars().collect();
    let mut count = 0;
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            if chars[start..at] == ['x'] {
                count += 1;
            }
        } else {
            at += 1;
        }
    }
    count
}

/// Substitutes one expression for every standalone `x` in another, as in
/// a composition `f(claimed(x))`, refusing on the estimated substituted
/// length before building it, exactly as expansion does.
fn substitute_variable(text: &str, replacement: &str) -> Result<String, StepError> {
    let copies = count_x(text);
    if text.len() + copies * (replacement.len() + 2) > MAX_EXPANDED {
        return Err(StepError::GivenForm);
    }
    let out = replace_x(text, replacement);
    if out.len() > MAX_EXPANDED {
        Err(StepError::GivenForm)
    } else {
        Ok(out)
    }
}

fn replace_x(text: &str, argument: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let word: String = chars[start..at].iter().collect();
            if word == "x" {
                out.push('(');
                out.push_str(argument);
                out.push(')');
            } else {
                out.push_str(&word);
            }
        } else {
            out.push(chars[at]);
            at += 1;
        }
    }
    out
}

fn matching_close(chars: &[char], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (at, c) in chars.iter().enumerate().skip(open) {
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
