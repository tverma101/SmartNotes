//! Exact named quantities inside one box: value lines such as `r = 3`, formula
//! lines such as `A = pi*r^2`, later claims such as `A = 9*pi`, and one exact
//! trigonometric given for a named angle such as `sin(a) = 3/5`.
//!
//! A name with a fully resolved earlier definition is replaced by its exact
//! value. If one name is still unresolved, its earlier formula is substituted
//! once. The resulting claim must be a plain constant equality, so nothing is
//! sampled and no proposed answer becomes a given. Two or more unresolved
//! names, two written values for one name, calls and the structured lanes
//! above this one are refused, never guessed. A trig given fixes the exact
//! magnitudes of the other five functions of its angle; a sign the quadrant
//! decides stays grey, because one magnitude does not choose a quadrant.
//!
//! A box with no quantity claim is untouched; the scope never crosses a box.

use std::cmp::Ordering;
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
    /// For a wrong trig claim, the one definition line it was judged
    /// against. The reader applies its red bar to the given as well as to
    /// the claim; scalar quantities keep their existing dependency
    /// behaviour.
    judged_against: Option<Vec<Option<usize>>>,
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
        // A trig line is another definition kind in this lane: it is read
        // here, only when the scalar reader refuses a scalar-shaped line, and
        // its structures are allocated only once such a line exists.
        let mut scanned: Vec<ScalarLine<'_>> = Vec::with_capacity(count);
        let mut trig: Vec<Option<TrigLine<'_>>> = Vec::new();
        let mut any_trig = false;
        for (at, raw) in lines.iter().enumerate() {
            let text = raw.trim();
            let entry = if text.is_empty() || text.len() > MAX_LINE_BYTES || !maybe_scalar(text) {
                None
            } else {
                read_line(text)
            };
            if entry.is_none() && maybe_trig(text) {
                if let Some(line) = trig_line(text) {
                    if !any_trig {
                        trig = vec![None; count];
                        any_trig = true;
                    }
                    trig[at] = Some(line);
                }
            }
            scanned.push(entry);
        }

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
        let mut trig = any_trig.then(|| TrigScope::new(trig));
        let mut judged_against = any_trig.then(|| vec![None; count]);
        let owned = trig.as_ref().map(|_| reserved.clone());
        if let Some(scope) = &trig {
            // A named angle is not a scalar quantity. Reserve the written
            // case only: `sin(a)` must not take an unrelated `A`, while
            // `sin(A)` does own the written `A`.
            for line in scope.lines.iter().flatten() {
                if let Some(name) = line.written {
                    reserved.insert(name);
                }
            }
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
        // A scalar line that uses an angle letter, or a name another lane
        // owns, gives that written name another meaning. The whole angle is
        // refused rather than judging a claim from an ambiguous letter.
        if let (Some(scope), Some(owned)) = (trig.as_mut(), owned) {
            let mut used = HashSet::new();
            for (_, left, right, _) in scanned.iter().flatten() {
                used.extend(names(left));
                used.extend(names(right));
            }
            scope.block_scalar_conflicts(&used, &blocked, &owned);
        }
        // A plain value such as `r = 3` can also read as sequence context.
        // It belongs to the quantity lane only when another scalar line uses
        // the name, as in `A = pi*r^2`. Sequence context stays visible to its
        // own scope either way.
        let referenced = referenced_names(&scanned);
        let repeated = repeated_values(&scanned);
        for (at, entry) in scanned.iter().enumerate() {
            if let Some(scope) = trig.as_mut() {
                if scope.lines.get(at).is_some_and(Option::is_some) {
                    if let Some((quantity, used)) = scope.judge(at) {
                        if let (Some(used), Some(judged)) = (used, judged_against.as_mut()) {
                            judged[at] = Some(used);
                        }
                        out[at] = Some(quantity);
                        active = true;
                    }
                    continue;
                }
            }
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
            Self {
                lines: out,
                judged_against,
            }
        } else {
            Self::default()
        }
    }

    /// The definition line a wrong trig claim was judged against, for the
    /// reader's red bar. None for every other quantity line.
    pub fn judged_against(&self, at: usize) -> Option<usize> {
        self.judged_against.as_ref()?.get(at).copied().flatten()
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

/// One trigonometric function a given value can fix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TrigFn {
    Sin,
    Cos,
    Tan,
    Sec,
    Csc,
    Cot,
}

impl TrigFn {
    /// Reads a function name without allocating, so an ordinary line pays
    /// only a few byte comparisons when this lane looks at it.
    fn read(word: &str) -> Option<Self> {
        if word.eq_ignore_ascii_case("sin") {
            Some(Self::Sin)
        } else if word.eq_ignore_ascii_case("cos") {
            Some(Self::Cos)
        } else if word.eq_ignore_ascii_case("tan") {
            Some(Self::Tan)
        } else if word.eq_ignore_ascii_case("sec") {
            Some(Self::Sec)
        } else if word.eq_ignore_ascii_case("csc") {
            Some(Self::Csc)
        } else if word.eq_ignore_ascii_case("cot") {
            Some(Self::Cot)
        } else {
            None
        }
    }

    fn index(self) -> usize {
        match self {
            Self::Sin => 0,
            Self::Cos => 1,
            Self::Tan => 2,
            Self::Sec => 3,
            Self::Csc => 4,
            Self::Cot => 5,
        }
    }
}

/// One trig line this lane owns: a function of one named angle and its
/// written value. It is read from the same equality as a scalar line, so a
/// trig given is another definition kind, not a second lane.
#[derive(Clone, Debug)]
struct TrigLine<'a> {
    function: TrigFn,
    angle: String,
    /// The angle letter as written, so reserving `a` does not take an
    /// unrelated `A`. None for a word angle such as `theta`.
    written: Option<char>,
    value: &'a str,
    exact: Option<Surd>,
    given: bool,
}

/// The one definition of an angle and the verdicts for its later claims.
/// A definition is read once, before any claim, because a second different
/// definition invalidates the whole angle.
struct TrigScope<'a> {
    lines: Vec<Option<TrigLine<'a>>>,
    first: HashMap<String, usize>,
    claims: HashSet<String>,
    blocked: HashMap<String, StepError>,
    defs: HashMap<String, (TrigFn, Surd, usize)>,
    /// Every written letter that refers to each angle, for conflicts with a
    /// scalar name in the same box.
    written: HashMap<String, HashSet<char>>,
}

/// The magnitudes of sine and cosine fixed by one definition, plus the signs
/// that definition decides. A `None` sign is for the quadrant to decide.
struct TrigParts {
    sin: Surd,
    cos: Surd,
    signs: [Option<i8>; 6],
}

impl<'a> TrigScope<'a> {
    fn new(lines: Vec<Option<TrigLine<'a>>>) -> Self {
        let mut first = HashMap::new();
        for (at, line) in lines.iter().enumerate() {
            if let Some(line) = line {
                first.entry(line.angle.clone()).or_insert(at);
            }
        }
        let mut claims = HashSet::new();
        let mut blocked = HashMap::new();
        let mut written: HashMap<String, HashSet<char>> = HashMap::new();
        for line in lines.iter().flatten() {
            if let Some(name) = line.written {
                written.entry(line.angle.clone()).or_default().insert(name);
            }
        }
        let mut seen: HashMap<String, (TrigFn, Surd)> = HashMap::new();
        for (at, line) in lines.iter().enumerate() {
            let Some(line) = line else { continue };
            if !line.given && first.get(line.angle.as_str()) != Some(&at) {
                claims.insert(line.angle.clone());
                continue;
            }
            let Some(value) = line.exact else {
                blocked.entry(line.angle.clone()).or_insert(StepError::UnsupportedQuantity);
                continue;
            };
            if !valid_trig_definition(line.function, value) {
                blocked.entry(line.angle.clone()).or_insert(StepError::UnsupportedQuantity);
                continue;
            }
            match seen.get(line.angle.as_str()) {
                Some(&(function, old)) if function == line.function && old == value => {}
                Some(_) => {
                    blocked.entry(line.angle.clone()).or_insert(StepError::ConflictingQuantity);
                }
                None => {
                    seen.insert(line.angle.clone(), (line.function, value));
                }
            }
        }
        Self {
            lines,
            first,
            claims,
            blocked,
            defs: HashMap::new(),
            written,
        }
    }

    /// Refuses an angle whose written letter is also a scalar name or a name
    /// another lane owns.
    fn block_scalar_conflicts(
        &mut self,
        used: &HashSet<char>,
        blocked: &HashSet<char>,
        owned: &HashSet<char>,
    ) {
        for (angle, letters) in &self.written {
            if letters
                .iter()
                .any(|name| used.contains(name) || blocked.contains(name) || owned.contains(name))
            {
                self.blocked
                    .entry(angle.clone())
                    .or_insert(StepError::ConflictingQuantity);
            }
        }
    }

    /// The lane's reading of one line, or None when a valid definition has no
    /// claim to serve and must keep its old verdicts. A wrong claim also
    /// returns the definition line it was judged against.
    fn judge(&mut self, at: usize) -> Option<(QuantityLine, Option<usize>)> {
        let line = self.lines.get(at)?.as_ref()?;
        let angle = line.angle.as_str();
        if let Some(error) = self.blocked.get(angle) {
            return Some((QuantityLine::Grey(*error), None));
        }
        if line.given || self.first.get(angle) == Some(&at) {
            if !self.claims.contains(angle) {
                return None;
            }
            let value = line.exact?;
            self.defs
                .insert(line.angle.clone(), (line.function, value, at));
            return Some((QuantityLine::Context, None));
        }
        let &(function, value, definition) = self.defs.get(angle)?;
        let state = judge_trig(line.function, line.value, line.exact, function, value);
        let used = matches!(state, QuantityLine::Wrong { .. }).then_some(definition);
        Some((state, used))
    }
}

/// Whether a line can possibly start with a trig function name. This is the
/// whole pre-filter; a box with no trig line allocates nothing for this lane.
fn maybe_trig(text: &str) -> bool {
    if text.len() > MAX_LINE_BYTES {
        return false;
    }
    let text = strip_given(text).unwrap_or(text).trim_start();
    let bytes = text.as_bytes();
    bytes.len() >= 3
        && matches!(bytes[0].to_ascii_lowercase(), b's' | b'c' | b't')
        && matches!(bytes[1].to_ascii_lowercase(), b'i' | b'o' | b'a' | b'e' | b's')
        && matches!(bytes[2].to_ascii_lowercase(), b'n' | b's' | b'c' | b't')
}

/// One trig line: a function of one named angle on the left and an exact value
/// on the right. The equality is the same split the scalar reader uses.
fn trig_line(text: &str) -> Option<TrigLine<'_>> {
    let (given, text) = match strip_given(text) {
        Some(rest) => (true, rest),
        None => (false, text),
    };
    let (left, right) = split_exact_equality(text)?;
    let (function, angle, written) = trig_side(left)?;
    Some(TrigLine {
        function,
        angle,
        written,
        value: right,
        exact: trig_value(right),
        given,
    })
}

/// The function and named angle of a trig left side: `sin(a)`, `sin A`,
/// `sin theta` and `sin θ` all read. A product, power or sum is refused.
fn trig_side(side: &str) -> Option<(TrigFn, String, Option<char>)> {
    let side = side.trim();
    let end = side.find(|c: char| !c.is_ascii_alphabetic()).unwrap_or(side.len());
    let function = TrigFn::read(&side[..end])?;
    let rest = side[end..].trim();
    let inner = match rest.strip_prefix('(') {
        Some(rest) => rest.strip_suffix(')')?.trim(),
        None => rest,
    };
    let (angle, written) = angle_name(inner)?;
    Some((function, angle, written))
}

/// One named angle: a single letter other than `x`, `y`, `e` or `i`, or
/// `theta` in either script. Letters compare without case, and the angle is
/// stored lowercase, so `sin A` and `cos a` are the same angle.
fn angle_name(text: &str) -> Option<(String, Option<char>)> {
    let text = text.trim();
    if text.eq_ignore_ascii_case("theta") || text == "θ" || text == "Θ" {
        return Some(("θ".to_string(), None));
    }
    let mut chars = text.chars();
    let name = chars.next()?;
    if chars.next().is_some()
        || !name.is_ascii_alphabetic()
        || name.eq_ignore_ascii_case(&'x')
        || name.eq_ignore_ascii_case(&'y')
        || name.eq_ignore_ascii_case(&'e')
        || name.eq_ignore_ascii_case(&'i')
    {
        return None;
    }
    Some((name.to_ascii_lowercase().to_string(), Some(name)))
}

/// The exact value one written side denotes in the bounded surd slice the
/// quadratic lane already reads. A decimal is an exact rational here; a
/// non-exact or non-constant side is None.
fn trig_value(text: &str) -> Option<Surd> {
    super::quadratic::from_expr(&parse(text).ok()?)
}

/// Whether one definition fixes a real angle in this slice: a sine or cosine
/// in `[-1, 1]`, a secant or cosecant outside `(-1, 1)`, and any tangent or
/// cotangent. The value must also be a single rational or rational square
/// root, so every derived magnitude stays exact.
fn valid_trig_definition(function: TrigFn, value: Surd) -> bool {
    let Some(squared) = value.pow(2).and_then(|value| value.rational()) else {
        return false;
    };
    let squared = Surd::of_rational(squared);
    match function {
        TrigFn::Sin | TrigFn::Cos => squared
            .compare(Surd::ONE)
            .is_some_and(|order| order != Ordering::Greater),
        TrigFn::Sec | TrigFn::Csc => squared
            .compare(Surd::ONE)
            .is_some_and(|order| order != Ordering::Less),
        TrigFn::Tan | TrigFn::Cot => true,
    }
}

/// The exact magnitude of `target`, when the given fixes it. None means the
/// function is undefined at this angle or the value is outside the slice.
fn trig_magnitude(target: TrigFn, parts: &TrigParts) -> Option<Surd> {
    match target {
        TrigFn::Sin => Some(parts.sin),
        TrigFn::Cos => Some(parts.cos),
        TrigFn::Tan => ratio(parts.sin, parts.cos),
        TrigFn::Cot => ratio(parts.cos, parts.sin),
        TrigFn::Sec => ratio(Surd::ONE, parts.cos),
        TrigFn::Csc => ratio(Surd::ONE, parts.sin),
    }
}

/// Both magnitudes and the signs one definition decides. A sign whose value
/// depends on the quadrant stays None; a zero magnitude always decides its
/// own sign.
fn trig_parts(given: TrigFn, value: Surd) -> Option<TrigParts> {
    let squared = Surd::of_rational(value.pow(2)?.rational()?);
    let one = Surd::ONE;
    let (sin, cos) = match given {
        TrigFn::Sin => (abs_surd(value)?, root(one.sub(squared)?)?),
        TrigFn::Cos => (root(one.sub(squared)?)?, abs_surd(value)?),
        TrigFn::Tan => {
            let scale = root(one.add(squared)?)?;
            (ratio(abs_surd(value)?, scale)?, ratio(one, scale)?)
        }
        TrigFn::Cot => {
            let scale = root(one.add(squared)?)?;
            (ratio(one, scale)?, ratio(abs_surd(value)?, scale)?)
        }
        TrigFn::Sec => {
            let cos = ratio(one, abs_surd(value)?)?;
            (root(one.sub(ratio(one, squared)?)?)?, cos)
        }
        TrigFn::Csc => {
            let sin = ratio(one, abs_surd(value)?)?;
            (sin, root(one.sub(ratio(one, squared)?)?)?)
        }
    };
    Some(TrigParts {
        signs: trig_signs(given, value, sin.is_zero(), cos.is_zero()),
        sin,
        cos,
    })
}

/// Which signs the one definition decides. The six signs form a small
/// closure: a known sine and cosine decide all four derived functions, and a
/// zero magnitude decides its own sign even when the other is unknown.
fn trig_signs(given: TrigFn, value: Surd, sin_zero: bool, cos_zero: bool) -> [Option<i8>; 6] {
    let mut out = [None; 6];
    let sign = sign_of(value);
    if sin_zero {
        out[TrigFn::Sin.index()] = Some(0);
    }
    if cos_zero {
        out[TrigFn::Cos.index()] = Some(0);
    }
    out[given.index()] = sign;
    match given {
        TrigFn::Sin => {
            out[TrigFn::Csc.index()] = sign;
            if sin_zero {
                out[TrigFn::Tan.index()] = Some(0);
            }
        }
        TrigFn::Cos => {
            out[TrigFn::Sec.index()] = sign;
            if cos_zero {
                out[TrigFn::Cot.index()] = Some(0);
            }
        }
        TrigFn::Tan => {
            out[TrigFn::Cot.index()] = sign;
            if sign == Some(0) {
                out[TrigFn::Sin.index()] = Some(0);
            }
        }
        TrigFn::Cot => {
            out[TrigFn::Tan.index()] = sign;
            if sign == Some(0) {
                out[TrigFn::Cos.index()] = Some(0);
            }
        }
        TrigFn::Sec => {
            out[TrigFn::Cos.index()] = sign;
            if cos_zero {
                out[TrigFn::Sin.index()] = Some(0);
                out[TrigFn::Tan.index()] = Some(0);
            }
        }
        TrigFn::Csc => {
            out[TrigFn::Sin.index()] = sign;
            if sin_zero {
                out[TrigFn::Cos.index()] = Some(0);
                out[TrigFn::Cot.index()] = Some(0);
            }
        }
    }
    if let (Some(sin), Some(cos)) = (out[TrigFn::Sin.index()], out[TrigFn::Cos.index()]) {
        out[TrigFn::Tan.index()] = Some(sin * cos);
        out[TrigFn::Cot.index()] = Some(sin * cos);
        out[TrigFn::Sec.index()] = Some(cos);
        out[TrigFn::Csc.index()] = Some(sin);
    }
    out
}

/// Judges one claim against the one definition above it. A wrong magnitude or
/// a sign the definition fixes is red. A sign the quadrant decides is grey,
/// never green and never red, for either sign.
fn judge_trig(
    target: TrigFn,
    raw: &str,
    claimed: Option<Surd>,
    given: TrigFn,
    value: Surd,
) -> QuantityLine {
    let Some(claim) = claimed else {
        return QuantityLine::Grey(StepError::UnsupportedQuantity);
    };
    // The given function's own value needs no identity, so an exact repeat
    // stays green even when the derived radical would exceed the surd cap.
    if target == given {
        if !value.is_rational() && super::trig::has_decimal(raw) {
            return QuantityLine::Grey(StepError::UnsupportedQuantity);
        }
        return if claim == value {
            QuantityLine::Right
        } else {
            trig_wrong(value, claim)
        };
    }
    let Some(parts) = trig_parts(given, value) else {
        return QuantityLine::Grey(StepError::UnsupportedQuantity);
    };
    let Some(magnitude) = trig_magnitude(target, &parts) else {
        return QuantityLine::Grey(StepError::UnsupportedQuantity);
    };
    if !magnitude.is_rational() && super::trig::has_decimal(raw) {
        return QuantityLine::Grey(StepError::UnsupportedQuantity);
    }
    let sign = if magnitude.is_zero() {
        Some(0)
    } else {
        parts.signs[target.index()]
    };
    if let Some(sign) = sign {
        let expected = if sign < 0 {
            match magnitude.neg() {
                Some(value) => value,
                None => return QuantityLine::Grey(StepError::UnsupportedQuantity),
            }
        } else {
            magnitude
        };
        return if expected == claim {
            QuantityLine::Right
        } else {
            trig_wrong(expected, claim)
        };
    }
    let Some(claimed_magnitude) = abs_surd(claim) else {
        return QuantityLine::Grey(StepError::UnsupportedQuantity);
    };
    if claimed_magnitude != magnitude {
        return trig_wrong(magnitude, claimed_magnitude);
    }
    match sign_of(claim) {
        Some(_) => QuantityLine::Grey(StepError::UnresolvedQuantity),
        None => QuantityLine::Grey(StepError::UnsupportedQuantity),
    }
}

/// The nonnegative exact value of a surd, or None on overflow.
fn abs_surd(value: Surd) -> Option<Surd> {
    match value.compare(Surd::ZERO)? {
        Ordering::Less => value.neg(),
        _ => Some(value),
    }
}

fn sign_of(value: Surd) -> Option<i8> {
    Some(match value.compare(Surd::ZERO)? {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    })
}

/// The nonnegative exact square root of a rational surd.
fn root(value: Surd) -> Option<Surd> {
    Surd::sqrt(value.rational()?)
}

/// The nonnegative ratio of two magnitudes. Squaring first keeps a quotient
/// of two different radicals exact, which the surd slice cannot divide
/// directly.
fn ratio(left: Surd, right: Surd) -> Option<Surd> {
    let squared = left.pow(2)?.div(right.pow(2)?)?;
    Surd::sqrt(squared.rational()?)
}

/// A wrong trig claim, with both exact values kept. Rational pairs use the
/// compact numeric evidence; any radical uses the quadratic form, never a
/// decimal.
fn trig_wrong(left: Surd, right: Surd) -> QuantityLine {
    let counterexample = match (left.rational(), right.rational()) {
        (Some(left), Some(right)) => Counterexample::numbers(left, right),
        _ => Counterexample::quadratic(AlgebraicEvidence::Values { left, right }),
    };
    QuantityLine::Wrong { counterexample }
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

    #[test]
    fn one_trig_given_checks_magnitudes_and_refuses_quadrant_signs() {
        let s = scope(&["sin(a)=3/5", "cos(a)=4/5", "tan(a)=3/4", "cot(a)=4/3"]);
        assert_eq!(s.line(0), Some(&QuantityLine::Context));
        for at in 1..=3 {
            assert_eq!(
                s.line(at),
                Some(&QuantityLine::Grey(StepError::UnresolvedQuantity)),
                "{at}"
            );
        }
        // A wrong magnitude is red, not a definition conflict.
        let s = scope(&["sin(a)=3/5", "cos(a)=3/5"]);
        assert!(matches!(s.line(1), Some(QuantityLine::Wrong { .. })));
        // A negative sign the quadrant decides is grey, never red.
        let s = scope(&["sin(a)=3/5", "cos(a)=-4/5", "tan(a)=-3/4"]);
        assert_eq!(s.line(1), Some(&QuantityLine::Grey(StepError::UnresolvedQuantity)));
        assert_eq!(s.line(2), Some(&QuantityLine::Grey(StepError::UnresolvedQuantity)));
        // The reciprocal of the given fixes both sign and value.
        let s = scope(&["sin(a)=3/5", "csc(a)=5/3"]);
        assert_eq!(s.line(1), Some(&QuantityLine::Right));
        let s = scope(&["sin(a)=3/5", "csc(a)=-5/3"]);
        assert!(matches!(s.line(1), Some(QuantityLine::Wrong { .. })));
        // Exact radicals, spelling, and a decimal that would be an
        // approximation of an irrational value.
        let s = scope(&["sin(a)=1/2", "cos(a)=sqrt(3)/2", "tan(a)=sqrt(3)/3"]);
        assert_eq!(
            s.line(1),
            Some(&QuantityLine::Grey(StepError::UnresolvedQuantity))
        );
        assert_eq!(
            s.line(2),
            Some(&QuantityLine::Grey(StepError::UnresolvedQuantity))
        );
        let s = scope(&["sin θ = 3/5", "cos(theta)=4/5"]);
        assert_eq!(
            s.line(1),
            Some(&QuantityLine::Grey(StepError::UnresolvedQuantity))
        );
        let s = scope(&["sin A = 3/5", "cos(a)=4/5"]);
        assert_eq!(
            s.line(1),
            Some(&QuantityLine::Grey(StepError::UnresolvedQuantity))
        );
        let s = scope(&["sin(a)=1/2", "cos(a)=0.866"]);
        assert_eq!(s.line(1), Some(&QuantityLine::Grey(StepError::UnsupportedQuantity)));
        // A different angle is not guessed at from this one.
        let s = scope(&["sin(a)=3/5", "cos(b)=4/5"]);
        assert_eq!(s.line(1), None);
        // A valid given alone keeps its old lane; a second different
        // definition blocks the angle.
        let s = scope(&["sin(a)=3/5"]);
        assert_eq!(s.line(0), None);
        let s = scope(&["sin(a)=3/5", "given cos(a)=3/5", "tan(a)=3/4"]);
        for at in [0, 1, 2] {
            assert!(matches!(s.line(at), Some(QuantityLine::Grey(_))), "{at}");
        }
        // `x` keeps the trig-equation lane.
        let s = scope(&["sin(x)=3/5", "cos(x)=4/5"]);
        assert_eq!(s.line(0), None);
        assert_eq!(s.line(1), None);
    }

    #[test]
    fn a_lowercase_angle_does_not_take_an_unrelated_uppercase_quantity() {
        let s = scope(&[
            "sin(a)=3/5",
            "A=pi*r^2",
            "r=3",
            "A=9*pi",
            "cos(a)=4/5",
        ]);
        assert_eq!(s.line(1), Some(&QuantityLine::Context));
        assert_eq!(s.line(3), Some(&QuantityLine::Right));
        assert_eq!(
            s.line(4),
            Some(&QuantityLine::Grey(StepError::UnresolvedQuantity))
        );
        // The same written letter is an ambiguity, not two meanings.
        for lines in [
            &["sin(a)=3/5", "a=sqrt(2)", "cos(a)=4/5"][..],
            &["sin(a)=3/5", "a=3", "cos(a)=4/5"][..],
            &["sin A=3/5", "A=3", "cos(a)=4/5"][..],
        ] {
            let s = scope(lines);
            assert!(matches!(s.line(0), Some(QuantityLine::Grey(_))), "{lines:?}");
            assert!(matches!(s.line(2), Some(QuantityLine::Grey(_))), "{lines:?}");
        }
    }

    #[test]
    fn sec_and_cot_refuse_a_quadrant_sign() {
        let s = scope(&["sin(a)=3/5", "sec(a)=5/4", "cot(a)=4/3"]);
        for at in [1, 2] {
            assert_eq!(
                s.line(at),
                Some(&QuantityLine::Grey(StepError::UnresolvedQuantity)),
                "{at}"
            );
        }
        let s = scope(&["sin(a)=3/5", "sec(a)=-5/4", "cot(a)=-4/3"]);
        for at in [1, 2] {
            assert_eq!(
                s.line(at),
                Some(&QuantityLine::Grey(StepError::UnresolvedQuantity)),
                "{at}"
            );
        }
    }

    #[test]
    fn a_large_given_function_compares_without_the_derived_radical() {
        let s = scope(&["tan(a)=1000", "tan(a)=1000"]);
        assert_eq!(s.line(1), Some(&QuantityLine::Right));
        let s = scope(&["tan(a)=1000", "tan(a)=999"]);
        assert!(matches!(s.line(1), Some(QuantityLine::Wrong { .. })));
        // A decimal against an irrational given value is still grey.
        let s = scope(&["sin(a)=sqrt(3)/2", "sin(a)=0.866"]);
        assert_eq!(
            s.line(1),
            Some(&QuantityLine::Grey(StepError::UnsupportedQuantity))
        );
        let s = scope(&["sin(a)=sqrt(3)/2", "sin(a)=sqrt(3)/3"]);
        assert!(matches!(s.line(1), Some(QuantityLine::Wrong { .. })));
        assert_eq!(s.judged_against(1), Some(0));
    }

    #[test]
    fn an_over_budget_trig_line_is_not_context() {
        let long = format!("sin(a)=3{}/5", " ".repeat(MAX_LINE_BYTES));
        let s = scope(&[long.as_str(), "cos(a)=4/5"]);
        assert_eq!(s.line(1), None);
    }

}
