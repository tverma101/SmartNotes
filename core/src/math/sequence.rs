use std::collections::HashSet;

use super::*;

/// How many listed terms one listed start may state. A longer written list is
/// not sequence context; it is never guessed at either.
const MAX_LIST_TERMS: usize = 64;

/// Exact widening steps searched for one differing index when a general
/// claim and the stated term are not already in one comparable form. A found
/// index is a proof; finding none stays grey.
const WITNESS_STEPS: i32 = 16;

/// The verdict for one sequence-context or nth-term line in a box. `Right`
/// carries the sequence name for the proven result; `Wrong` carries the
/// context lines the verdict rests on, for dependency reporting.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub enum SequenceVerdict {
    Right {
        name: char,
    },
    Wrong {
        evidence: SeriesEvidence,
        used: Vec<usize>,
    },
    /// The line only states context: a listed start, or a stated term or
    /// parameter that no other line decides.
    Context,
}

/// A stated exact general term: a polynomial in the index, or one geometric
/// form `coefficient * ratio^n` with a nonzero coefficient and ratio. A
/// constant geometric form is stored as a constant polynomial, and the zero
/// sequence as the zero polynomial, so equal sequences compare equal.
#[derive(Clone, Debug, PartialEq, Eq)]
enum GeneralTerm {
    Poly(Polynomial),
    Geometric {
        coefficient: Rational,
        ratio: Rational,
    },
}

/// One candidate general term from one context source, with the lines that
/// state it.
struct Candidate {
    term: GeneralTerm,
    first: i32,
    used: Vec<usize>,
}

/// The combined stated general term for one name.
enum Combined {
    One {
        term: GeneralTerm,
        first: i32,
        used: Vec<usize>,
    },
    Conflict,
    None,
}

/// The index written in a subscript claim.
#[derive(Clone, Copy, Debug)]
enum ClaimIndex {
    /// A general claim, as in `a_n`.
    Letter(char),
    /// A point claim, as in `a_3`.
    Point(i32),
    /// A subscript that is neither one letter nor one integer.
    Malformed,
    /// An integer subscript past the exact bounds.
    Range,
}

/// What one box line states for this lane.
#[derive(Clone, Debug)]
enum SeqDef {
    List {
        terms: Vec<Rational>,
    },
    Parameter {
        ratio: bool,
        value: Option<Rational>,
    },
    Claim {
        name: char,
        index: ClaimIndex,
        rhs: String,
        /// The exact value of a point claim's right side, when it is a
        /// rational constant. This is what makes a point line a stated term.
        stated: Option<Result<Rational, StepError>>,
    },
    Given {
        name: char,
        term: GeneralTerm,
        first: i32,
    },
    Other,
}

/// Whether a line is a listed sequence start (`2, 5, 8, 11`).
pub(crate) fn is_sequence_list(input: &str) -> bool {
    parse_list(input).is_some()
}

/// Whether a line is a sequence subscript claim (`a_1 = 2`, `a_n = 3n - 1`).
/// Unlike bare `d = ...` / `r = ...`, this shape is unambiguously sequence
/// notation even without other sequence lines in the box.
pub fn is_sequence_subscript(input: &str) -> bool {
    parse_subscript(input).is_some()
}

/// Whether a line is a sequence nth-term claim or a stated-parameter line.
/// The shape is syntactic; unreadable claims of this shape are refused by
/// the lane rather than judged as algebra.
pub fn is_sequence_claim(input: &str) -> bool {
    parse_subscript(input).is_some() || parse_parameter_shape(input).is_some()
}

/// The sequence context in one typed box or question: listed starts, stated
/// terms, `d` and `r` parameter lines, and branch-free `given` definitions
/// whose bodies are exact general terms. A scope never crosses a box.
#[derive(Clone, Debug)]
pub struct SequenceScope {
    defs: Vec<SeqDef>,
    errors: Vec<Option<StepError>>,
}

impl SequenceScope {
    pub fn new(lines: &[&str]) -> Self {
        let mut defs = Vec::with_capacity(lines.len());
        let mut errors = Vec::with_capacity(lines.len());
        for line in lines {
            if line.trim().len() > MAX_LINE_BYTES {
                defs.push(SeqDef::Other);
                errors.push(None);
                continue;
            }
            let (def, error) = parse_line(line);
            defs.push(def);
            errors.push(error);
        }
        SequenceScope { defs, errors }
    }

    /// Whether a parameter line (`d = ...` or `r = ...`) belongs to sequence
    /// context in this box. A bare `r = 4` in an algebra box with no listed
    /// start, subscript claim, or sequence `given` is an ordinary unknown, not
    /// a sequence ratio.
    pub fn claims_line(&self, at: usize) -> bool {
        match self.defs.get(at) {
            Some(SeqDef::Claim { .. }) => true,
            Some(SeqDef::Parameter { .. }) => self.defs.iter().enumerate().any(|(i, d)| {
                i != at && matches!(d, SeqDef::List { .. } | SeqDef::Claim { .. } | SeqDef::Given { .. })
            }),
            _ => false,
        }
    }

    /// Whether this line is a listed start, valid or conflicting.
    pub fn is_list(&self, at: usize) -> bool {
        matches!(self.defs.get(at), Some(SeqDef::List { .. }))
    }

    /// Why a listed start cannot be used, or None when it can. Two different
    /// lists in one box state two different starts, so both stay grey.
    pub fn list_error(&self, at: usize) -> Option<StepError> {
        if !self.is_list(at) {
            return None;
        }
        (self.distinct_lists(None).len() > 1).then_some(StepError::ConflictingSequence)
    }

    /// Checks the line at `at`: a general or point claim against the context
    /// of the whole box, or a stated term or parameter line against the
    /// context stated by the other lines. A line that only states context
    /// returns `Context`.
    pub fn check_at(&self, at: usize, line: &str) -> Result<SequenceVerdict, StepError> {
        let Some(def) = self.defs.get(at) else {
            // A caller-built pair always supplies its own lines; anything
            // else is read fresh here so the verdict never depends on stale
            // scope state.
            let (fresh, error) = parse_line(line);
            return self.check_def(at, &fresh, error);
        };
        self.check_def(at, def, self.errors.get(at).copied().flatten())
    }

    fn check_def(
        &self,
        at: usize,
        def: &SeqDef,
        error: Option<StepError>,
    ) -> Result<SequenceVerdict, StepError> {
        match def {
            SeqDef::List { .. } => Ok(SequenceVerdict::Context),
            SeqDef::Parameter { ratio, value } => {
                if let Some(error) = error {
                    return Err(error);
                }
                let Some(value) = value else {
                    return Err(StepError::SeriesForm);
                };
                self.check_parameter(at, *ratio, *value)
            }
            SeqDef::Claim {
                name,
                index,
                rhs,
                stated,
            } => match index {
                ClaimIndex::Letter(letter) => self.check_general(at, *name, *letter, rhs),
                ClaimIndex::Point(point) => self.check_point(at, *name, *point, stated),
                ClaimIndex::Malformed => Err(StepError::SeriesForm),
                ClaimIndex::Range => Err(StepError::SeriesRange),
            },
            SeqDef::Given { .. } | SeqDef::Other => Err(StepError::SeriesForm),
        }
    }

    /// A point line is judged by the term stated at its index by the other
    /// lines: a stated term, its listed position, or the general term
    /// evaluated exactly. Without an independent term it only states that
    /// term itself, so it is context.
    fn check_point(
        &self,
        at: usize,
        name: char,
        point: i32,
        stated: &Option<Result<Rational, StepError>>,
    ) -> Result<SequenceVerdict, StepError> {
        let value = match stated {
            Some(Ok(value)) => *value,
            Some(Err(error)) => return Err(*error),
            None => return Err(StepError::SeriesForm),
        };
        match self.term_at(name, point, Some(at))? {
            Some((actual, used)) => {
                if actual == value {
                    Ok(SequenceVerdict::Right { name })
                } else {
                    Ok(SequenceVerdict::Wrong {
                        evidence: SeriesEvidence::NthTerm {
                            at: i128::from(point),
                            actual,
                            claimed: value,
                        },
                        used,
                    })
                }
            }
            None => Ok(SequenceVerdict::Context),
        }
    }

    /// A `d` or `r` line is judged when the other lines state a sequence
    /// whose exact common difference or ratio is known; otherwise it is the
    /// context that states the parameter.
    fn check_parameter(
        &self,
        at: usize,
        ratio: bool,
        value: Rational,
    ) -> Result<SequenceVerdict, StepError> {
        let name = if ratio { 'r' } else { 'd' };
        let lists = self.distinct_lists(Some(at));
        if lists.len() == 1 {
            let (terms, line) = &lists[0];
            let implied = if ratio {
                list_ratio(terms)
            } else {
                list_difference(terms)
            };
            if let Some(actual) = implied {
                return Ok(judge_parameter(ratio, name, actual, value, vec![*line]));
            }
        }
        let names = self.scope_names(Some(at));
        if names.len() == 1 {
            let seq_name = names[0];
            if let Combined::One { term, used, .. } = self.combined(seq_name, Some(at)) {
                let implied = implied_parameter(&term, ratio);
                if let Some(actual) = implied {
                    return Ok(judge_parameter(ratio, name, actual, value, used));
                }
            }
        }
        Ok(SequenceVerdict::Context)
    }

    /// A general claim is green only on exact identity with the stated
    /// general term. A wrong claim is red at the first index from the
    /// sequence start where the exact values differ.
    fn check_general(
        &self,
        at: usize,
        name: char,
        letter: char,
        rhs: &str,
    ) -> Result<SequenceVerdict, StepError> {
        let _ = at;
        let index = letter.to_ascii_lowercase();
        if matches!(index, 'x' | 'e') {
            return Err(StepError::SeriesVariable);
        }
        let rewritten = rewrite_index(rhs, index)?;
        let claimed_expr = parse(&rewritten).map_err(|_| StepError::UnsupportedSeries)?;
        let (term, first, used) = match self.combined(name, None) {
            Combined::One { term, first, used } => (term, first, used),
            Combined::Conflict => return Err(StepError::ConflictingSequence),
            Combined::None => return Err(StepError::UnsupportedSeries),
        };
        judge_general(&claimed_expr, &term, first, used, name)
    }

    /// The exact term of one sequence at one index, from the listed start and
    /// the stated general term, checking that independent sources do not
    /// conflict. A bare duplicate `a_k = v` with no sequence definition stays
    /// context rather than proving itself green; conflicting values stay grey.
    fn term_at(
        &self,
        name: char,
        point: i32,
        exclude: Option<usize>,
    ) -> Result<Option<(Rational, Vec<usize>)>, StepError> {
        let lists = self.lists_for(name, exclude);
        if lists.len() > 1 {
            return Err(StepError::ConflictingSequence);
        }
        let mut found: Option<(Rational, Vec<usize>)> = None;
        if let Some((terms, line)) = lists.first() {
            if point >= 1 && usize::try_from(point).is_ok_and(|at| at <= terms.len()) {
                let at = usize::try_from(point).unwrap_or(0);
                found = Some((terms[at - 1], vec![*line]));
            }
        }
        match self.combined(name, exclude) {
            Combined::Conflict => return Err(StepError::ConflictingSequence),
            Combined::One { term, used, .. } => {
                if let Some(value) = eval_general(&term, point) {
                    if let Some((existing, _)) = &found {
                        if *existing != value {
                            return Err(StepError::ConflictingSequence);
                        }
                    } else {
                        found = Some((value, used));
                    }
                }
            }
            Combined::None => {}
        }
        for (index, value, _line) in self.stated_entries(name, exclude) {
            if index != point {
                continue;
            }
            if let Some((existing, _)) = &found {
                if *existing != value {
                    return Err(StepError::ConflictingSequence);
                }
            }
        }
        Ok(found)
    }

    /// Every general-term candidate for one name from the context lines,
    /// except any line at `exclude`.
    fn candidates(&self, name: char, exclude: Option<usize>) -> Vec<Candidate> {
        let mut out = Vec::new();
        for (terms, line) in self.lists_for(name, exclude) {
            if let Some(term) = list_general(&terms) {
                out.push(Candidate {
                    term,
                    first: 1,
                    used: vec![line],
                });
            }
        }
        for (start, value, line) in self.stated_entries(name, exclude) {
            if start != 0 && start != 1 || !self.counts_terms(name) {
                continue;
            }
            for (difference, d_line) in self.distinct_parameters(false, exclude) {
                if let Some(term) = arithmetic_term(value, start, difference) {
                    out.push(Candidate {
                        term,
                        first: start,
                        used: vec![line, d_line],
                    });
                }
            }
            for (ratio, r_line) in self.distinct_parameters(true, exclude) {
                if ratio.is_zero() {
                    continue;
                }
                let coefficient = if start == 0 {
                    Some(value)
                } else {
                    value.over(ratio)
                };
                if let Some(coefficient) = coefficient {
                    out.push(Candidate {
                        term: geometric_term(coefficient, ratio),
                        first: start,
                        used: vec![line, r_line],
                    });
                }
            }
        }
        for (term, first, line) in self.given_entries(name, exclude) {
            out.push(Candidate {
                term,
                first,
                used: vec![line],
            });
        }
        out
    }

    /// The one stated general term for a name when every context source
    /// agrees exactly. Disagreement is conflicting context, never a choice.
    fn combined(&self, name: char, exclude: Option<usize>) -> Combined {
        let candidates = self.candidates(name, exclude);
        let Some(first) = candidates.first() else {
            return Combined::None;
        };
        if candidates
            .iter()
            .any(|candidate| candidate.term != first.term)
        {
            return Combined::Conflict;
        }
        let start = candidates
            .iter()
            .map(|candidate| candidate.first)
            .min()
            .unwrap_or(1);
        let mut used: Vec<usize> = candidates
            .iter()
            .flat_map(|candidate| candidate.used.iter().copied())
            .collect::<HashSet<_>>()
            .into_iter()
            .collect();
        used.sort_unstable();
        Combined::One {
            term: first.term.clone(),
            first: start,
            used,
        }
    }

    /// The listed starts that give the terms of one name. A list belongs to
    /// the first name written with a subscript, and never to `S` or `Q`:
    /// `S_10` adds up ten terms, and `Q_1` is a quartile.
    fn lists_for(&self, name: char, exclude: Option<usize>) -> Vec<(Vec<Rational>, usize)> {
        let owner = self.scope_names(None).into_iter().find(|name| !matches!(name, 'S' | 'Q'));
        if owner == Some(name) { self.distinct_lists(exclude) } else { Vec::new() }
    }

    /// Whether `d` or `r` steps from one term of this name to the next.
    /// `m_1`, `m_2` and `r = 3` can as well be two masses and a distance, so
    /// a name other than the usual `a` or `u` needs a list, a general term or
    /// a later term beside it.
    fn counts_terms(&self, name: char) -> bool {
        matches!(name, 'a' | 'u')
            || !self.lists_for(name, None).is_empty()
            || !matches!(name, 'S' | 'Q') && self.defs.iter().any(|def| match def {
                SeqDef::Claim { name: other, index, .. } => {
                    *other == name && matches!(index, ClaimIndex::Letter(_) | ClaimIndex::Point(4..))
                }
                _ => false,
            })
    }

    /// Distinct listed starts with their first line each, except `exclude`.
    fn distinct_lists(&self, exclude: Option<usize>) -> Vec<(Vec<Rational>, usize)> {
        let mut out: Vec<(Vec<Rational>, usize)> = Vec::new();
        for (at, def) in self.defs.iter().enumerate() {
            if Some(at) == exclude {
                continue;
            }
            if let SeqDef::List { terms } = def {
                if !out.iter().any(|(seen, _)| seen == terms) {
                    out.push((terms.clone(), at));
                }
            }
        }
        out
    }

    /// Distinct stated values of one parameter line kind, except `exclude`.
    fn distinct_parameters(&self, ratio: bool, exclude: Option<usize>) -> Vec<(Rational, usize)> {
        let mut out: Vec<(Rational, usize)> = Vec::new();
        for (at, def) in self.defs.iter().enumerate() {
            if Some(at) == exclude {
                continue;
            }
            if let SeqDef::Parameter {
                ratio: is_ratio,
                value: Some(value),
            } = def
            {
                if *is_ratio == ratio && !out.iter().any(|(seen, _)| seen == value) {
                    out.push((*value, at));
                }
            }
        }
        out
    }

    /// Every stated term of one sequence name, except `exclude`.
    fn stated_entries(&self, name: char, exclude: Option<usize>) -> Vec<(i32, Rational, usize)> {
        let mut out = Vec::new();
        for (at, def) in self.defs.iter().enumerate() {
            if Some(at) == exclude {
                continue;
            }
            if let SeqDef::Claim {
                name: claim_name,
                index: ClaimIndex::Point(point),
                stated: Some(Ok(value)),
                ..
            } = def
            {
                if *claim_name == name {
                    out.push((*point, *value, at));
                }
            }
        }
        out
    }

    /// Every branch-free `given` general term of one name, except `exclude`.
    fn given_entries(&self, name: char, exclude: Option<usize>) -> Vec<(GeneralTerm, i32, usize)> {
        let mut out = Vec::new();
        for (at, def) in self.defs.iter().enumerate() {
            if Some(at) == exclude {
                continue;
            }
            if let SeqDef::Given {
                name: given_name,
                term,
                first,
            } = def
            {
                if *given_name == name {
                    out.push((term.clone(), *first, at));
                }
            }
        }
        out
    }

    /// The sequence names stated anywhere except `exclude`.
    fn scope_names(&self, exclude: Option<usize>) -> Vec<char> {
        let mut names: Vec<char> = Vec::new();
        for (at, def) in self.defs.iter().enumerate() {
            if Some(at) == exclude {
                continue;
            }
            let name = match def {
                SeqDef::Claim { name, .. } => Some(*name),
                SeqDef::Given { name, .. } => Some(*name),
                _ => None,
            };
            if let Some(name) = name {
                if !names.contains(&name) {
                    names.push(name);
                }
            }
        }
        names
    }
}

/// One judged `d` or `r` line against the exact implied parameter.
fn judge_parameter(
    ratio: bool,
    name: char,
    actual: Rational,
    claimed: Rational,
    used: Vec<usize>,
) -> SequenceVerdict {
    if actual == claimed {
        SequenceVerdict::Right { name }
    } else {
        SequenceVerdict::Wrong {
            evidence: SeriesEvidence::NthTermParameter {
                ratio,
                actual,
                claimed,
            },
            used,
        }
    }
}

/// The exact common difference or ratio of a stated general term, when the
/// term form carries one. A nonzero constant term has ratio 1; a zero term
/// has neither parameter.
fn implied_parameter(term: &GeneralTerm, ratio: bool) -> Option<Rational> {
    match term {
        GeneralTerm::Poly(poly) => {
            if ratio {
                let constant = poly.coeff(0);
                (poly.degree().unwrap_or(0) == 0 && !constant.is_zero()).then_some(Rational::ONE)
            } else if poly.degree().unwrap_or(0) <= 1 {
                Some(poly.coeff(1))
            } else {
                None
            }
        }
        // A geometric term carries a ratio, never a common difference,
        // unless it is constant, which is stored as a polynomial.
        GeneralTerm::Geometric { ratio: value, .. } => ratio.then_some(*value),
    }
}

/// Judges one general claim: exact identity is green, one exact differing
/// index is red, and anything else stays grey. Two polynomials are compared
/// by coefficients and witnessed inside the difference degree; every other
/// pairing is witnessed only by an exact differing evaluation.
fn judge_general(
    claimed_expr: &Expr,
    general: &GeneralTerm,
    first: i32,
    used: Vec<usize>,
    name: char,
) -> Result<SequenceVerdict, StepError> {
    let claimed = canonical(claimed_expr);
    if let (GeneralTerm::Poly(stated), Some(GeneralTerm::Poly(written))) = (general, &claimed) {
        if stated == written {
            return Ok(SequenceVerdict::Right { name });
        }
        let difference = stated.sub(written).map_err(|_| StepError::Overflow)?;
        let degree = difference.degree().unwrap_or(0);
        for step in 0..=degree + 1 {
            let at = first
                .checked_add(i32::try_from(step).map_err(|_| StepError::Overflow)?)
                .ok_or(StepError::Overflow)?;
            let actual = eval_general(general, at).ok_or(StepError::Overflow)?;
            let claimed_value = eval_poly(written, at).ok_or(StepError::Overflow)?;
            if actual != claimed_value {
                return Ok(SequenceVerdict::Wrong {
                    evidence: SeriesEvidence::NthTerm {
                        at: i128::from(at),
                        actual,
                        claimed: claimed_value,
                    },
                    used,
                });
            }
        }
        return Err(StepError::UnsupportedSeries);
    }
    if let Some(term) = &claimed {
        if term == general {
            return Ok(SequenceVerdict::Right { name });
        }
    }
    // No symbolic identity was proven. One exact differing index still
    // disproves the claim; without one it stays grey, never green.
    for step in 0..=WITNESS_STEPS {
        let Some(at) = first.checked_add(step) else {
            break;
        };
        let Some(actual) = eval_general(general, at) else {
            continue;
        };
        let claimed_value = match &claimed {
            Some(term) => eval_general(term, at),
            None => evaluate_term(claimed_expr, at),
        };
        let Some(claimed_value) = claimed_value else {
            continue;
        };
        if actual != claimed_value {
            return Ok(SequenceVerdict::Wrong {
                evidence: SeriesEvidence::NthTerm {
                    at: i128::from(at),
                    actual,
                    claimed: claimed_value,
                },
                used,
            });
        }
    }
    Err(StepError::UnsupportedSeries)
}

/// The exact value of a stated general term at one integer index.
fn eval_general(term: &GeneralTerm, at: i32) -> Option<Rational> {
    match term {
        GeneralTerm::Poly(poly) => eval_poly(poly, at),
        GeneralTerm::Geometric { coefficient, ratio } => coefficient.times(ratio.pow(at)?),
    }
}

/// One exact polynomial value at an integer index, by Horner's rule.
fn eval_poly(poly: &Polynomial, at: i32) -> Option<Rational> {
    let point = Rational::from_int(i128::from(at));
    let degree = poly.degree().unwrap_or(0);
    let mut value = Rational::ZERO;
    for power in (0..=degree).rev() {
        value = value.times(point)?.plus(poly.coeff(power))?;
    }
    Some(value)
}

/// The canonical exact form of one written expression: its polynomial when
/// it is one, else its geometric form, else None.
fn canonical(expression: &Expr) -> Option<GeneralTerm> {
    if let Ok(poly) = Polynomial::from_expr(expression) {
        return Some(GeneralTerm::Poly(poly));
    }
    let (coefficient, ratio) = geometric_form(expression)?;
    Some(geometric_term(coefficient, ratio))
}

/// One geometric form in canonical storage: zero and constant ratios are
/// polynomials, so equal constant sequences compare equal.
fn geometric_term(coefficient: Rational, ratio: Rational) -> GeneralTerm {
    if coefficient.is_zero() {
        GeneralTerm::Poly(Polynomial::constant(Rational::ZERO))
    } else if ratio == Rational::ONE {
        GeneralTerm::Poly(Polynomial::constant(coefficient))
    } else {
        GeneralTerm::Geometric { coefficient, ratio }
    }
}

/// The arithmetic general term through one stated term: value `start_value`
/// at index `start`, with common difference `difference`.
fn arithmetic_term(start_value: Rational, start: i32, difference: Rational) -> Option<GeneralTerm> {
    let base = if start == 0 {
        start_value
    } else {
        start_value.minus(difference)?
    };
    let monomial = Polynomial::monomial(1, difference).ok()?;
    let poly = Polynomial::constant(base).add(&monomial).ok()?;
    Some(GeneralTerm::Poly(poly))
}

/// The common difference of a listed start, when at least three listed terms
/// share the exact same step. Two terms never uniquely fix a family.
fn list_difference(terms: &[Rational]) -> Option<Rational> {
    if terms.len() < 3 {
        return None;
    }
    let first = terms.first()?;
    let second = terms.get(1)?;
    let difference = second.minus(*first)?;
    terms
        .windows(2)
        .all(|pair| pair[1].minus(pair[0]) == Some(difference))
        .then_some(difference)
}

/// The common ratio of a listed start, when at least three listed terms share
/// the exact same nonzero multiple. Two terms never uniquely fix a family.
fn list_ratio(terms: &[Rational]) -> Option<Rational> {
    if terms.len() < 3 {
        return None;
    }
    let first = *terms.first()?;
    let second = *terms.get(1)?;
    if first.is_zero() || second.is_zero() {
        return None;
    }
    let ratio = second.over(first)?;
    terms
        .windows(2)
        .all(|pair| pair[0].times(ratio) == Some(pair[1]))
        .then_some(ratio)
}

/// The general term a listed start states, when at least three listed terms fit
/// exactly one family. Two terms, a list fitting both families with different
/// continuations, or neither family, state no general term.
fn list_general(terms: &[Rational]) -> Option<GeneralTerm> {
    if terms.len() < 3 {
        return None;
    }
    let arithmetic =
        list_difference(terms).and_then(|difference| arithmetic_term(terms[0], 1, difference));
    let geometric = list_ratio(terms).map(|ratio| {
        // `terms[0]` is nonzero when a ratio exists, so the division holds.
        let coefficient = terms[0].over(ratio).unwrap_or(Rational::ZERO);
        geometric_term(coefficient, ratio)
    });
    match (arithmetic, geometric) {
        (Some(term), None) | (None, Some(term)) => Some(term),
        (Some(left), Some(right)) => (left == right).then_some(left),
        (None, None) => None,
    }
}

/// One exact rational written in the shared grammar, with no variable.
fn const_rational(text: &str) -> Option<Rational> {
    let expression = parse(text.trim()).ok()?;
    if expression.names_x() {
        return None;
    }
    expression.constant()
}

/// Rewrites one written index letter in a general claim to the parser's
/// variable. Standalone occurrences only: a letter inside a word such as
/// `sin` is untouched. A literal `x` anywhere, or any other standalone
/// letter but Euler's `e`, refuses the claim.
fn rewrite_index(rhs: &str, index: char) -> Result<String, StepError> {
    if rhs.chars().any(|c| c == 'x' || c == 'X') {
        return Err(StepError::SeriesVariable);
    }
    let chars: Vec<char> = rhs.chars().collect();
    let mut out = String::with_capacity(rhs.len());
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            if at - start == 1 {
                let letter = chars[start];
                let lower = letter.to_ascii_lowercase();
                if lower == index {
                    out.push('x');
                    continue;
                }
                if lower != 'e' {
                    return Err(StepError::SeriesVariable);
                }
            }
            out.extend(&chars[start..at]);
        } else {
            out.push(chars[at]);
            at += 1;
        }
    }
    Ok(out)
}

/// Rewrites every standalone occurrence of one definition parameter to the
/// parser's variable, for reading a `given` body as a general term.
fn rewrite_param_word(text: &str, param: char) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            if at - start == 1 && chars[start].to_ascii_lowercase() == param {
                out.push('x');
            } else {
                out.extend(&chars[start..at]);
            }
        } else {
            out.push(chars[at]);
            at += 1;
        }
    }
    out
}

/// A parsed subscript claim: one-letter name, the written subscript token,
/// and the right side as written.
struct Subscript {
    name: char,
    token: String,
    rhs: String,
}

/// Reads `name_subscript = rhs` with optional spaces and braces around the
/// subscript. The name is one letter other than `x`; the token itself is
/// validated when the claim is judged.
fn parse_subscript(input: &str) -> Option<Subscript> {
    let (left, right) = split_exact_equality(input)?;
    let chars: Vec<char> = left.chars().collect();
    let name = *chars.first()?;
    if !name.is_ascii_alphabetic() || name.eq_ignore_ascii_case(&'x') {
        return None;
    }
    let mut at = 1;
    while at < chars.len() && chars[at].is_whitespace() {
        at += 1;
    }
    if chars.get(at) != Some(&'_') {
        return None;
    }
    at += 1;
    while at < chars.len() && chars[at].is_whitespace() {
        at += 1;
    }
    let token: String = if chars.get(at) == Some(&'{') {
        let end = chars[at..].iter().position(|c| *c == '}')? + at;
        if chars[end + 1..].iter().any(|c| !c.is_whitespace()) {
            return None;
        }
        chars[at + 1..end]
            .iter()
            .collect::<String>()
            .trim()
            .to_string()
    } else {
        chars[at..].iter().collect::<String>().trim().to_string()
    };
    if token.is_empty()
        || !token
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '+')
    {
        return None;
    }
    Some(Subscript {
        name,
        token,
        rhs: right.trim().to_string(),
    })
}

/// Reads a stated-parameter shape: exactly `d` or `r` on the left of the
/// equality, with the value text as written.
fn parse_parameter_shape(input: &str) -> Option<(bool, String)> {
    let (left, right) = split_exact_equality(input)?;
    match left.trim() {
        "d" => Some((false, right.trim().to_string())),
        "r" => Some((true, right.trim().to_string())),
        _ => None,
    }
}

/// The exact value of a written constant, with the refusal named when the
/// value cannot be read exactly.
fn stated_value(rhs: &str) -> Result<Rational, StepError> {
    let expression = parse(rhs).map_err(|_| StepError::SeriesForm)?;
    if expression.names_x() {
        return Err(StepError::SeriesForm);
    }
    expression.constant().ok_or(StepError::UnsupportedSeries)
}

/// What one box line states for this lane, with its refusal when a claimed
/// shape cannot be read exactly.
fn parse_line(line: &str) -> (SeqDef, Option<StepError>) {
    if let Some((name, param, body)) = one_var_definition(line) {
        let rewritten = rewrite_param_word(&body, param);
        if let Ok(expression) = parse(&rewritten) {
            if let Some(term) = canonical(&expression) {
                return (
                    SeqDef::Given {
                        name,
                        term,
                        first: 0,
                    },
                    None,
                );
            }
        }
        return (SeqDef::Other, None);
    }
    if let Some(terms) = parse_list(line) {
        return (SeqDef::List { terms }, None);
    }
    if let Some((ratio, rhs)) = parse_parameter_shape(line) {
        return match stated_value(&rhs) {
            Ok(value) => (
                SeqDef::Parameter {
                    ratio,
                    value: Some(value),
                },
                None,
            ),
            Err(error) => (SeqDef::Parameter { ratio, value: None }, Some(error)),
        };
    }
    if let Some(subscript) = parse_subscript(line) {
        let index = subscript_index(&subscript.token);
        let stated = match index {
            ClaimIndex::Point(_) => Some(stated_value(&subscript.rhs)),
            _ => None,
        };
        return (
            SeqDef::Claim {
                name: subscript.name,
                index,
                rhs: subscript.rhs,
                stated,
            },
            None,
        );
    }
    (SeqDef::Other, None)
}

/// A listed start: at least two comma-separated exact rationals, bounded in
/// count. Anything else on the line is not a list.
fn parse_list(line: &str) -> Option<Vec<Rational>> {
    let text = line.trim();
    if !text.contains(',') {
        return None;
    }
    let mut terms = Vec::new();
    for part in text.split(',') {
        if part.trim().is_empty() || terms.len() >= MAX_LIST_TERMS {
            return None;
        }
        terms.push(const_rational(part)?);
    }
    (terms.len() >= 2).then_some(terms)
}

/// The written subscript token as a claim index.
fn subscript_index(token: &str) -> ClaimIndex {
    let mut chars = token.chars();
    if let Some(letter) = chars.next() {
        if chars.next().is_none() && letter.is_ascii_alphabetic() {
            return ClaimIndex::Letter(letter);
        }
    }
    let digits = token
        .strip_prefix('-')
        .or_else(|| token.strip_prefix('+'))
        .unwrap_or(token);
    if !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit()) {
        return match token.parse::<i32>() {
            Ok(point) => ClaimIndex::Point(point),
            Err(_) => ClaimIndex::Range,
        };
    }
    ClaimIndex::Malformed
}
