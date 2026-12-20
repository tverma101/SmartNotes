use std::collections::HashMap;

use super::*;

/// The largest trial count this lane certifies exactly. Larger counts stay
/// grey; no approximation replaces the bound.
const MAX_TRIALS: i128 = 64;
const MAX_EXPONENT: i128 = 256;
const MAX_DEPTH: usize = 24;
/// The longest claimed side read here. A real line is far shorter, and the
/// bound keeps a long flat chain from overflowing the exact evaluator.
const MAX_SIDE_CHARS: usize = 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Family {
    Bernoulli,
    Binomial,
}

/// One resolved distribution for a random variable in a typed box.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Model {
    family: Family,
    var: char,
    /// Trial count; `None` for Bernoulli, which behaves as one trial for
    /// event probabilities but has its own moment formulas.
    n: Option<i128>,
    p: Rational,
}

impl Model {
    fn trials(self) -> i128 {
        self.n.unwrap_or(1)
    }

    fn q(self) -> Option<Rational> {
        Rational::ONE.minus(self.p)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EventOp {
    Eq,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Event {
    var: char,
    op: EventOp,
    k: i128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Moment {
    Mean,
    Variance,
}

/// The Bernoulli and binomial models in one typed box, and the exact checks
/// that use them. Like function givens, a model applies only inside its own
/// box, may be written before or after its claims, and never turns a
/// proposed answer into a given.
#[derive(Clone, Debug, Default)]
pub struct ProbabilityScope {
    models: HashMap<char, Model>,
    bad: HashMap<char, StepError>,
    model_lines: Vec<bool>,
    issues: Vec<Option<StepError>>,
}

impl ProbabilityScope {
    pub fn new(lines: &[&str]) -> Self {
        let mut scope = ProbabilityScope {
            model_lines: vec![false; lines.len()],
            issues: vec![None; lines.len()],
            ..Default::default()
        };
        let mut parsed: HashMap<char, Vec<Model>> = HashMap::new();
        let mut parse_errors: Vec<Option<(char, StepError)>> = vec![None; lines.len()];
        for (at, line) in lines.iter().enumerate() {
            if line.trim().len() > MAX_LINE_BYTES || !is_model_line(line) {
                continue;
            }
            scope.model_lines[at] = true;
            let var = model_variable(line);
            match parse_model(line) {
                Ok(model) => {
                    parsed.entry(model.var).or_default().push(model);
                }
                Err(error) => {
                    if let Some(var) = var {
                        scope.bad.entry(var).or_insert(error);
                    }
                    parse_errors[at] = Some((var.unwrap_or('?'), error));
                }
            }
        }
        for (var, models) in &parsed {
            if scope.bad.contains_key(var) {
                continue;
            }
            if models.iter().all(|model| model == &models[0]) {
                scope.models.insert(*var, models[0]);
            } else {
                scope.bad.insert(*var, StepError::ConflictingProbability);
            }
        }
        for at in 0..lines.len() {
            if let Some((_, error)) = parse_errors[at] {
                scope.issues[at] = Some(error);
            } else if scope.model_lines[at] {
                if let Some(var) = model_variable(lines[at]) {
                    scope.issues[at] = scope.bad.get(&var).copied();
                }
            }
        }
        scope
    }

    /// Whether this paragraph is a Bernoulli or binomial model declaration,
    /// valid or not.
    pub fn is_model(&self, at: usize) -> bool {
        self.model_lines.get(at).copied().unwrap_or(false)
    }

    /// Why a model declaration cannot be used, or None when it is valid.
    pub fn model_error(&self, at: usize) -> Option<StepError> {
        self.issues.get(at).copied().flatten()
    }

    /// Every random-variable name this scope models or refuses.
    pub fn names(&self) -> std::collections::HashSet<char> {
        let mut out: std::collections::HashSet<char> =
            self.models.keys().copied().collect();
        out.extend(self.bad.keys().copied());
        out
    }

    /// Whether this scope actually declares (valid or conflicting) a model for
    /// the random variable named by `line`.
    pub fn has_model_for_line(&self, line: &str) -> bool {
        locate_claim(line).is_ok_and(|located| {
            self.models.contains_key(&located.var) || self.bad.contains_key(&located.var)
        })
    }

    /// Whether this scope should claim this line at all. A claim for a
    /// variable with a model (or a refused model) is always claimed here.
    /// Without one, a bare `E(x)` or `P(x)` call is left to the givens lane,
    /// which reads it as a function call; every other probability form
    /// (`E[X]`, `Var(X)`, an event such as `P(X = 2)`) still needs this lane
    /// and stays grey here rather than being judged as a given.
    pub fn claims_line(&self, line: &str) -> bool {
        let Ok(located) = locate_claim(line) else {
            return false;
        };
        if self.models.contains_key(&located.var) || self.bad.contains_key(&located.var) {
            return true;
        }
        match located.kind {
            ClaimKind::Event(inner) => {
                let inner = inner.trim();
                !(inner.chars().count() == 1
                    && inner.chars().next().is_some_and(|c| c.is_ascii_alphabetic()))
            }
            ClaimKind::Moment(Moment::Mean) => claim_opens_with_bracket(line),
            ClaimKind::Moment(Moment::Variance) => true,
        }
    }

    fn model_for(&self, var: char) -> Result<Model, StepError> {
        if let Some(error) = self.bad.get(&var) {
            return Err(*error);
        }
        self.models.get(&var).copied().ok_or(StepError::UnknownProbability)
    }

    /// Checks one expectation, variance or event-probability claim against
    /// this box's models. `Err` is a refusal: the claim stays grey.
    pub fn check(&self, line: &str) -> Result<ProbabilityCheck, StepError> {
        let located = locate_claim(line)?;
        if located.rhs.trim().is_empty() {
            return Err(StepError::ProbabilityForm);
        }
        if has_top_level_equals(&located.rhs) {
            return Err(StepError::ProbabilityForm);
        }
        let model = self.model_for(located.var)?;
        let (expected, expected_formal, expected_display) = match located.kind {
            ClaimKind::Moment(moment) => {
                let expected = expected_moment(model, moment)?;
                let (formal, display) = moment_formulas(model, moment);
                (expected, Some(formal), display)
            }
            ClaimKind::Event(text) => {
                let event = parse_event(&text, model, 0)?;
                let expected = event_probability(model, event)?;
                (
                    expected,
                    event_formal_text(model, event),
                    event_display(model, event),
                )
            }
        };
        let prepared = prepare_rhs(located.rhs.trim(), model, 0)?;
        let claimed = prepared.value()?;
        if claimed != expected {
            return Ok(ProbabilityCheck::Wrong {
                evidence: ProbabilityEvidence::Values {
                    actual: expected,
                    claimed,
                },
            });
        }
        if !prepared.has_pq {
            return Ok(ProbabilityCheck::Right);
        }
        // The claim is symbolic in p and right at the stated probability.
        // It is proven only when it is also the right formula in p, so a
        // coincidence at p = 1/2 cannot pass for a swapped formula. A form
        // that also uses nested events is mixed evidence and stays grey.
        let Some(formal_text) = prepared.formal else {
            return Err(StepError::UnsupportedProbability);
        };
        let Some(expected_text) = expected_formal else {
            return Err(StepError::UnsupportedProbability);
        };
        let claimed_expr = parse(&formal_text).map_err(|_| StepError::UnsupportedProbability)?;
        let expected_expr =
            parse(&expected_text).map_err(|_| StepError::UnsupportedProbability)?;
        match equivalent(&expected_expr, &claimed_expr) {
            Ok(true) => Ok(ProbabilityCheck::Right),
            Ok(false) if !prepared.has_nested => Ok(ProbabilityCheck::Wrong {
                evidence: ProbabilityEvidence::Formula {
                    expected: expected_display,
                    claimed: located.rhs.trim().to_string(),
                },
            }),
            _ => Err(StepError::UnsupportedProbability),
        }
    }
}

#[derive(Clone, Debug)]
enum ClaimKind {
    Moment(Moment),
    Event(String),
}

struct Located {
    var: char,
    kind: ClaimKind,
    rhs: String,
}

/// Whether a paragraph is a Bernoulli or binomial model declaration such as
/// `X ~ Binomial(10, 1/2)`. A malformed declaration still counts, so it is
/// refused by this lane rather than judged as algebra.
pub fn is_model_line(line: &str) -> bool {
    model_variable(line).is_some()
}

fn model_variable(line: &str) -> Option<char> {
    let chars: Vec<char> = line.trim_start().chars().collect();
    let var = *chars.first()?;
    if !var.is_ascii_alphabetic() {
        return None;
    }
    let mut at = 1;
    while chars.get(at).is_some_and(|c| c.is_whitespace()) {
        at += 1;
    }
    if chars.get(at) != Some(&'~') {
        return None;
    }
    at += 1;
    while chars.get(at).is_some_and(|c| c.is_whitespace()) {
        at += 1;
    }
    let start = at;
    while chars.get(at).is_some_and(|c| c.is_ascii_alphabetic()) {
        at += 1;
    }
    let word: String = chars[start..at].iter().collect();
    (word.eq_ignore_ascii_case("Bernoulli") || word.eq_ignore_ascii_case("Binomial"))
        .then_some(var)
}

/// Whether a paragraph is an expectation, variance or event-probability
/// claim. Malformed claims still count so they stay grey in this lane.
/// `P(t) = 100e^(2t)` is a function: an event has a capital letter.
pub fn is_claim(line: &str) -> bool {
    locate_claim(line).is_ok_and(|found| !matches!(found.kind, ClaimKind::Event(inner) if matches!(*inner.trim().as_bytes(), [b'a'..=b'z'])))
}

fn locate_claim(line: &str) -> Result<Located, StepError> {
    let chars: Vec<char> = line.chars().collect();
    let start = skip_ws(&chars, 0);
    if start >= chars.len() {
        return Err(StepError::ProbabilityForm);
    }
    let (var, kind, after) = if word_at(&chars, start, "Var") {
        let open = skip_ws(&chars, start + 3);
        let close = bracket_at(&chars, open, '(', ')')
            .or_else(|| bracket_at(&chars, open, '[', ']'))
            .ok_or(StepError::ProbabilityForm)?;
        (single_var(&chars, open, close)?, ClaimKind::Moment(Moment::Variance), close + 1)
    } else if chars[start] == 'E' {
        let open = skip_ws(&chars, start + 1);
        let close = bracket_at(&chars, open, '(', ')')
            .or_else(|| bracket_at(&chars, open, '[', ']'))
            .ok_or(StepError::ProbabilityForm)?;
        (single_var(&chars, open, close)?, ClaimKind::Moment(Moment::Mean), close + 1)
    } else if chars[start] == 'P' {
        let open = skip_ws(&chars, start + 1);
        let close = bracket_at(&chars, open, '(', ')').ok_or(StepError::ProbabilityForm)?;
        let inner: String = chars[open + 1..close].iter().collect();
        let var = event_variable(&inner)?;
        (var, ClaimKind::Event(inner), close + 1)
    } else {
        return Err(StepError::ProbabilityForm);
    };
    let at = skip_ws(&chars, after);
    if chars.get(at) != Some(&'=') {
        return Err(StepError::ProbabilityForm);
    }
    let rhs: String = chars[at + 1..].iter().collect();
    Ok(Located { var, kind, rhs })
}

fn event_variable(inner: &str) -> Result<char, StepError> {
    let chars: Vec<char> = inner.chars().collect();
    let at = skip_ws(&chars, 0);
    let var = chars.get(at).copied().ok_or(StepError::ProbabilityForm)?;
    if !var.is_ascii_alphabetic() {
        return Err(StepError::ProbabilityForm);
    }
    Ok(var)
}

fn single_var(chars: &[char], open: usize, close: usize) -> Result<char, StepError> {
    let inside: Vec<char> = chars[open + 1..close]
        .iter()
        .filter(|c| !c.is_whitespace())
        .copied()
        .collect();
    match inside.as_slice() {
        [var] if var.is_ascii_alphabetic() => Ok(*var),
        _ => Err(StepError::ProbabilityForm),
    }
}

fn claim_opens_with_bracket(line: &str) -> bool {
    let chars: Vec<char> = line.chars().collect();
    let mut at = skip_ws(&chars, 0);
    while chars.get(at).is_some_and(|c| c.is_ascii_alphabetic()) {
        at += 1;
    }
    chars.get(skip_ws(&chars, at)) == Some(&'[')
}

fn word_at(chars: &[char], at: usize, word: &str) -> bool {
    let len = word.chars().count();
    chars.len() >= at + len
        && chars[at..at + len].iter().copied().eq(word.chars())
        && !chars.get(at + len).is_some_and(|c| c.is_ascii_alphabetic())
}

fn parse_model(line: &str) -> Result<Model, StepError> {
    let chars: Vec<char> = line.chars().collect();
    let var = model_variable(line).ok_or(StepError::ProbabilityForm)?;
    let mut at = skip_ws(&chars, 0) + 1;
    at = skip_ws(&chars, at);
    if chars.get(at) != Some(&'~') {
        return Err(StepError::ProbabilityForm);
    }
    at = skip_ws(&chars, at + 1);
    let start = at;
    while chars.get(at).is_some_and(|c| c.is_ascii_alphabetic()) {
        at += 1;
    }
    let family_word: String = chars[start..at].iter().collect();
    let family = if family_word.eq_ignore_ascii_case("Bernoulli") {
        Family::Bernoulli
    } else if family_word.eq_ignore_ascii_case("Binomial") {
        Family::Binomial
    } else {
        return Err(StepError::ProbabilityForm);
    };
    at = skip_ws(&chars, at);
    let open = at;
    if chars.get(open) != Some(&'(') {
        return Err(StepError::ProbabilityForm);
    }
    let close = matching_any(&chars, open).ok_or(StepError::ProbabilityForm)?;
    if skip_ws(&chars, close + 1) != chars.len() {
        return Err(StepError::ProbabilityForm);
    }
    let inner: String = chars[open + 1..close].iter().collect();
    let args = split_top_commas(&inner);
    if args.iter().any(|arg| arg.trim().is_empty()) {
        return Err(StepError::ProbabilityForm);
    }
    let probability = |text: &str| -> Result<Rational, StepError> {
        let value = rational_arg(text).ok_or(StepError::UnsupportedProbability)?;
        if value.numer() < 0 || value.numer() > value.denom() {
            return Err(StepError::ProbabilityRange);
        }
        Ok(value)
    };
    match family {
        Family::Bernoulli => {
            if args.len() != 1 {
                return Err(StepError::ProbabilityForm);
            }
            Ok(Model {
                family,
                var,
                n: None,
                p: probability(&args[0])?,
            })
        }
        Family::Binomial => {
            if args.len() != 2 {
                return Err(StepError::ProbabilityForm);
            }
            let trials = rational_arg(&args[0]).ok_or(StepError::UnsupportedProbability)?;
            if trials.denom() != 1 {
                return Err(StepError::ProbabilityRange);
            }
            let n = trials.numer();
            if !(0..=MAX_TRIALS).contains(&n) {
                return Err(StepError::ProbabilityRange);
            }
            Ok(Model {
                family,
                var,
                n: Some(n),
                p: probability(&args[1])?,
            })
        }
    }
}

fn rational_arg(text: &str) -> Option<Rational> {
    parse(text.trim()).ok()?.constant()
}

fn parse_event(inner: &str, model: Model, depth: usize) -> Result<Event, StepError> {
    if depth > MAX_DEPTH {
        return Err(StepError::UnsupportedProbability);
    }
    let chars: Vec<char> = inner.chars().collect();
    let at = skip_ws(&chars, 0);
    let var = chars.get(at).copied().ok_or(StepError::UnsupportedProbability)?;
    if !var.is_ascii_alphabetic() || var != model.var {
        return Err(StepError::UnsupportedProbability);
    }
    let mut at = skip_ws(&chars, at + 1);
    let (op, width) = match (chars.get(at), chars.get(at + 1)) {
        (Some('<'), Some('=')) => (EventOp::Le, 2),
        (Some('>'), Some('=')) => (EventOp::Ge, 2),
        (Some('<'), _) => (EventOp::Lt, 1),
        (Some('>'), _) => (EventOp::Gt, 1),
        (Some('='), _) => (EventOp::Eq, 1),
        (Some('≤'), _) => (EventOp::Le, 1),
        (Some('≥'), _) => (EventOp::Ge, 1),
        _ => return Err(StepError::UnsupportedProbability),
    };
    at += width;
    let rest: String = chars[at..].iter().collect();
    if rest.trim().is_empty() {
        return Err(StepError::UnsupportedProbability);
    }
    let prepared = prepare_rhs(rest.trim(), model, depth)?;
    // An event bound is an exact count. A bound written with `p`, `q` or a
    // nested event is not read as its value at the stated model.
    if prepared.has_pq || prepared.has_nested {
        return Err(StepError::UnsupportedProbability);
    }
    let value = prepared.value()?;
    if value.denom() != 1 {
        return Err(StepError::UnsupportedProbability);
    }
    Ok(Event {
        var,
        op,
        k: value.numer(),
    })
}

fn expected_moment(model: Model, moment: Moment) -> Result<Rational, StepError> {
    let p = model.p;
    let q = model.q().ok_or(StepError::Overflow)?;
    match moment {
        Moment::Mean => Rational::from_int(model.trials())
            .times(p)
            .ok_or(StepError::Overflow),
        Moment::Variance => Rational::from_int(model.trials())
            .times(p)
            .and_then(|value| value.times(q))
            .ok_or(StepError::Overflow),
    }
}

/// The formal formula in `p` (written with `x` for the shared parser) and
/// the display formula reported as evidence.
fn moment_formulas(model: Model, moment: Moment) -> (String, String) {
    match (model.family, moment) {
        (Family::Bernoulli, Moment::Mean) => ("x".to_string(), "p".to_string()),
        (Family::Bernoulli, Moment::Variance) => {
            ("x*(1-x)".to_string(), "p(1-p)".to_string())
        }
        (Family::Binomial, Moment::Mean) => {
            (format!("({})*x", model.trials()), "np".to_string())
        }
        (Family::Binomial, Moment::Variance) => (
            format!("({})*x*(1-x)", model.trials()),
            "np(1-p)".to_string(),
        ),
    }
}

/// The inclusive trial range an event covers, clamped to `0..=n`. An empty
/// range is reported with `lo > hi`.
fn event_range(n: i128, event: Event) -> (i128, i128) {
    let k = event.k;
    match event.op {
        EventOp::Eq => {
            if (0..=n).contains(&k) {
                (k, k)
            } else {
                (1, 0)
            }
        }
        EventOp::Lt => (0, k.saturating_sub(1).min(n)),
        EventOp::Le => (0, k.min(n)),
        EventOp::Gt => (k.saturating_add(1).max(0), n),
        EventOp::Ge => (k.max(0), n),
    }
}

fn event_probability(model: Model, event: Event) -> Result<Rational, StepError> {
    let (lo, hi) = event_range(model.trials(), event);
    let mut sum = Rational::ZERO;
    let mut k = lo;
    while k <= hi {
        sum = sum
            .plus(binom_pmf(model, k)?)
            .ok_or(StepError::Overflow)?;
        k += 1;
    }
    Ok(sum)
}

fn binom_pmf(model: Model, k: i128) -> Result<Rational, StepError> {
    let n = model.trials();
    if !(0..=n).contains(&k) {
        return Ok(Rational::ZERO);
    }
    let coefficient = Rational::from_int(binom_checked(n, k)?);
    let q = model.q().ok_or(StepError::Overflow)?;
    let success = model
        .p
        .pow(i32::try_from(k).map_err(|_| StepError::Overflow)?)
        .ok_or(StepError::Overflow)?;
    let failure = q
        .pow(i32::try_from(n - k).map_err(|_| StepError::Overflow)?)
        .ok_or(StepError::Overflow)?;
    coefficient
        .times(success)
        .and_then(|value| value.times(failure))
        .ok_or(StepError::Overflow)
}

fn event_formal_text(model: Model, event: Event) -> Option<String> {
    let n = model.trials();
    let (lo, hi) = event_range(n, event);
    if lo > hi {
        return Some("0".to_string());
    }
    if lo == 0 && hi == n {
        return Some("1".to_string());
    }
    let mut terms = Vec::new();
    let mut k = lo;
    while k <= hi {
        let coefficient = binom_checked(n, k).ok()?;
        terms.push(format!("({coefficient})*x^{k}*(1-x)^{}", n - k));
        k += 1;
    }
    Some(terms.join("+"))
}

fn event_display(model: Model, event: Event) -> String {
    let n = model.trials();
    let (lo, hi) = event_range(n, event);
    if lo > hi {
        return "0".to_string();
    }
    if lo == 0 && hi == n {
        return "1".to_string();
    }
    let mut terms = Vec::new();
    let mut k = lo;
    while k <= hi {
        match binom_checked(n, k) {
            Ok(_) => terms.push(format!("binom({n},{k})*p^{k}*(1-p)^{}", n - k)),
            Err(_) => terms.push("binom(n,k)*p^k*(1-p)^(n-k)".to_string()),
        }
        k += 1;
    }
    terms.join("+")
}

/// The exact binomial coefficient. Invalid indices are unsupported; a
/// coefficient beyond exact `i128` arithmetic is overflow, never rounded.
fn binom_checked(n: i128, k: i128) -> Result<i128, StepError> {
    if n < 0 || k < 0 || k > n {
        return Err(StepError::UnsupportedProbability);
    }
    let kk = k.min(n - k);
    if kk > 512 || (n > 10_000 && kk > 64) {
        return Err(StepError::Overflow);
    }
    let mut result = Rational::ONE;
    let mut i = 1;
    while i <= kk {
        result = result
            .times(Rational::from_int(n - kk + i))
            .and_then(|value| value.over(Rational::from_int(i)))
            .ok_or(StepError::Overflow)?;
        i += 1;
    }
    if result.denom() != 1 {
        return Err(StepError::UnsupportedProbability);
    }
    Ok(result.numer())
}

/// A right-hand side prepared for exact judging: the same expression with
/// the model's values substituted, and (when it uses `p` or `q`) the same
/// expression as a formal formula in `p`, written with `x`.
struct Prepared {
    concrete: String,
    formal: Option<String>,
    has_pq: bool,
    has_nested: bool,
}

impl Prepared {
    fn value(&self) -> Result<Rational, StepError> {
        let expr = parse(&self.concrete).map_err(|error| match error {
            ParseError::Overflow | ParseError::PowerTooLarge => StepError::Overflow,
            _ => StepError::UnsupportedProbability,
        })?;
        // `0^0` or a division by zero has no value, so it is never judged.
        if expr.has_hidden_domain() {
            return Err(StepError::Undefined);
        }
        expr.constant().ok_or(StepError::UnsupportedProbability)
    }
}

/// Pushes an exact binom coefficient as its own factor, so a digit or an
/// exponent immediately before it can never fuse with its digits.
fn push_coefficient(out: &mut String, coefficient: i128) {
    let previous = out.chars().rev().find(|c| !c.is_whitespace());
    match previous {
        None | Some('(' | '+' | '-' | '*' | '/' | '%' | '^') => {
            out.push_str(&format!("({coefficient})"));
        }
        _ => out.push_str(&format!("*({coefficient})")),
    }
}

fn rational_literal(value: Rational) -> String {
    if value.denom() == 1 {
        format!("({})", value.numer())
    } else {
        format!("({}/{})", value.numer(), value.denom())
    }
}

/// Rewrites a claimed expression exactly: `n`, `p` and `q` take the model's
/// values, `binom(a, b)` takes its exact coefficient, nested `P(event)`
/// terms take their exact probabilities, and exponents are evaluated so the
/// shared parser sees integer powers. Anything else is unreadable here.
fn prepare_rhs(text: &str, model: Model, depth: usize) -> Result<Prepared, StepError> {
    if depth > MAX_DEPTH || text.chars().count() > MAX_SIDE_CHARS {
        return Err(StepError::UnsupportedProbability);
    }
    let chars: Vec<char> = text.chars().collect();
    let mut concrete = String::new();
    let mut formal = String::new();
    let mut formal_ok = true;
    let mut has_pq = false;
    let mut has_nested = false;
    let mut at = 0;
    while at < chars.len() {
        let c = chars[at];
        match c {
            c if c.is_whitespace() => {
                // Whitespace stays as a separator: digits on either side
                // must never fuse into one number.
                concrete.push(' ');
                formal.push(' ');
                at += 1;
            }
            '0'..='9' | '.' => {
                let start = at;
                while at < chars.len() && (chars[at].is_ascii_digit() || chars[at] == '.') {
                    at += 1;
                }
                let token: String = chars[start..at].iter().collect();
                concrete.push_str(&token);
                formal.push_str(&token);
            }
            '(' => {
                concrete.push('(');
                formal.push('(');
                at += 1;
            }
            ')' => {
                concrete.push(')');
                formal.push(')');
                at += 1;
            }
            // Only parentheses group here, as in the shared parser; square
            // and curly brackets are refused rather than normalised.
            '[' | '{' | ']' | '}' => return Err(StepError::UnsupportedProbability),
            '+' => {
                concrete.push('+');
                formal.push('+');
                at += 1;
            }
            '-' | '−' | '–' => {
                concrete.push('-');
                formal.push('-');
                at += 1;
            }
            '*' | '×' | '·' => {
                concrete.push('*');
                formal.push('*');
                at += 1;
            }
            '/' | '÷' => {
                concrete.push('/');
                formal.push('/');
                at += 1;
            }
            '%' => {
                concrete.push('%');
                formal.push('%');
                at += 1;
            }
            '⁰'..='⁹' => {
                concrete.push(c);
                formal.push(c);
                at += 1;
            }
            '^' => {
                let (operand, next) = capture_exponent(&chars, at + 1)?;
                let sub = prepare_rhs(&operand, model, depth + 1)?;
                let value = sub.value()?;
                if value.denom() != 1 {
                    return Err(StepError::UnsupportedProbability);
                }
                let exponent = value.numer();
                if exponent.unsigned_abs() > MAX_EXPONENT as u128 {
                    return Err(StepError::Overflow);
                }
                if sub.has_pq {
                    formal_ok = false;
                }
                has_pq |= sub.has_pq;
                has_nested |= sub.has_nested;
                concrete.push_str(&format!("^({exponent})"));
                formal.push_str(&format!("^({exponent})"));
                at = next;
            }
            c if c.is_ascii_alphabetic() => {
                let start = at;
                while at < chars.len() && chars[at].is_ascii_alphabetic() {
                    at += 1;
                }
                let word: String = chars[start..at].iter().collect();
                if word.eq_ignore_ascii_case("binom") {
                    let open = skip_ws(&chars, at);
                    if chars.get(open) != Some(&'(') {
                        return Err(StepError::UnsupportedProbability);
                    }
                    let close = matching_any(&chars, open)
                        .ok_or(StepError::UnsupportedProbability)?;
                    let inner: String = chars[open + 1..close].iter().collect();
                    let args = split_top_commas(&inner);
                    if args.len() != 2 {
                        return Err(StepError::UnsupportedProbability);
                    }
                    let mut values = [0i128; 2];
                    for (slot, arg) in values.iter_mut().zip(&args) {
                        let sub = prepare_rhs(arg.trim(), model, depth + 1)?;
                        let value = sub.value()?;
                        if value.denom() != 1 {
                            return Err(StepError::UnsupportedProbability);
                        }
                        if sub.has_pq {
                            formal_ok = false;
                        }
                        has_pq |= sub.has_pq;
                        has_nested |= sub.has_nested;
                        *slot = value.numer();
                    }
                    let coefficient = binom_checked(values[0], values[1])?;
                    push_coefficient(&mut concrete, coefficient);
                    push_coefficient(&mut formal, coefficient);
                    at = close + 1;
                } else if word == "P" {
                    let open = skip_ws(&chars, at);
                    if chars.get(open) != Some(&'(') {
                        return Err(StepError::UnsupportedProbability);
                    }
                    let close = matching_any(&chars, open)
                        .ok_or(StepError::UnsupportedProbability)?;
                    let inner: String = chars[open + 1..close].iter().collect();
                    let event = parse_event(&inner, model, depth + 1)?;
                    let probability = event_probability(model, event)?;
                    let literal = rational_literal(probability);
                    concrete.push_str(&literal);
                    formal.push_str(&literal);
                    has_nested = true;
                    at = close + 1;
                } else if word.chars().all(|c| matches!(c, 'n' | 'p' | 'q')) {
                    // Compact products such as `np` and `npq` are implicit
                    // multiplication of the single-letter parameters.
                    for symbol in word.chars() {
                        match symbol {
                            'n' => {
                                let trials =
                                    model.n.ok_or(StepError::UnsupportedProbability)?;
                                let token = format!("({trials})");
                                concrete.push_str(&token);
                                formal.push_str(&token);
                            }
                            'p' => {
                                has_pq = true;
                                concrete.push_str(&rational_literal(model.p));
                                formal.push('x');
                            }
                            _ => {
                                has_pq = true;
                                let q = model.q().ok_or(StepError::Overflow)?;
                                concrete.push_str(&rational_literal(q));
                                formal.push_str("(1-x)");
                            }
                        }
                    }
                } else {
                    return Err(StepError::UnsupportedProbability);
                }
            }
            _ => return Err(StepError::UnsupportedProbability),
        }
    }
    Ok(Prepared {
        concrete,
        formal: formal_ok.then_some(formal),
        has_pq,
        has_nested,
    })
}

fn capture_exponent(chars: &[char], from: usize) -> Result<(String, usize), StepError> {
    let start = skip_ws(chars, from);
    let mut at = start;
    if matches!(chars.get(at), Some('(' | '[' | '{')) {
        let close = matching_any(chars, at).ok_or(StepError::UnsupportedProbability)?;
        return Ok((chars[start..=close].iter().collect(), close + 1));
    }
    if matches!(chars.get(at), Some('+' | '-' | '−' | '–')) {
        at += 1;
    }
    match chars.get(at) {
        Some(c) if c.is_ascii_digit() || *c == '.' => {
            while at < chars.len() && (chars[at].is_ascii_digit() || chars[at] == '.') {
                at += 1;
            }
        }
        Some(c) if c.is_ascii_alphabetic() => {
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let probe = skip_ws(chars, at);
            if matches!(chars.get(probe), Some('(' | '[' | '{')) {
                let close =
                    matching_any(chars, probe).ok_or(StepError::UnsupportedProbability)?;
                at = close + 1;
            }
        }
        Some('(' | '[' | '{') => {
            let close = matching_any(chars, at).ok_or(StepError::UnsupportedProbability)?;
            at = close + 1;
        }
        _ => return Err(StepError::UnsupportedProbability),
    }
    if at == start {
        return Err(StepError::UnsupportedProbability);
    }
    Ok((chars[start..at].iter().collect(), at))
}

fn skip_ws(chars: &[char], mut at: usize) -> usize {
    while chars.get(at).is_some_and(|c| c.is_whitespace()) {
        at += 1;
    }
    at
}

fn bracket_at(chars: &[char], at: usize, open: char, close: char) -> Option<usize> {
    if chars.get(at) != Some(&open) {
        return None;
    }
    let mut depth = 0i32;
    for (index, c) in chars.iter().enumerate().skip(at) {
        match c {
            c if *c == open => depth += 1,
            c if *c == close => {
                depth -= 1;
                if depth == 0 {
                    return Some(index);
                }
            }
            _ => {}
        }
        if depth < 0 {
            return None;
        }
    }
    None
}

fn matching_any(chars: &[char], open: usize) -> Option<usize> {
    let mut stack: Vec<char> = Vec::new();
    for (index, c) in chars.iter().enumerate().skip(open) {
        match c {
            '(' | '[' | '{' => stack.push(*c),
            ')' | ']' | '}' => {
                let opener = stack.pop()?;
                if !matches!((opener, c), ('(', ')') | ('[', ']') | ('{', '}')) {
                    return None;
                }
                if stack.is_empty() {
                    return Some(index);
                }
            }
            _ => {}
        }
    }
    None
}

fn split_top_commas(text: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut current = String::new();
    for c in text.chars() {
        match c {
            '(' | '[' | '{' => {
                depth += 1;
                current.push(c);
            }
            ')' | ']' | '}' => {
                depth -= 1;
                current.push(c);
            }
            ',' if depth == 0 => {
                parts.push(current.clone());
                current.clear();
            }
            _ => current.push(c),
        }
    }
    parts.push(current);
    parts
}

fn has_top_level_equals(text: &str) -> bool {
    let mut depth = 0i32;
    for c in text.chars() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '=' if depth == 0 => return true,
            _ => {}
        }
    }
    false
}
