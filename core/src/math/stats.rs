use super::*;
use super::check::check_step;

/// How many values one explicit data list may hold. The bound keeps every
/// exact sum and sort inside small, predictable work.
const MAX_DATA: usize = 512;

/// Every statistic name, longest first so `lower fence` wins over a shorter
/// prefix and `weighted mean` wins over `mean` when a head is matched.
/// Matching is case-insensitive.
const HEADS: [(&str, StatKind); 16] = [
    (
        "population standard deviation",
        StatKind::PopulationStdDev,
    ),
    ("sample standard deviation", StatKind::SampleStdDev),
    ("population variance", StatKind::PopulationVariance),
    ("sample variance", StatKind::SampleVariance),
    ("standard deviation", StatKind::StdDev),
    ("weighted mean", StatKind::WeightedMean),
    ("lower fence", StatKind::LowerFence),
    ("upper fence", StatKind::UpperFence),
    ("variance", StatKind::Variance),
    ("median", StatKind::Median),
    ("range", StatKind::Range),
    ("mean", StatKind::Mean),
    ("mode", StatKind::Mode),
    ("iqr", StatKind::Iqr),
    ("q1", StatKind::Q1),
    ("q3", StatKind::Q3),
];

/// The one declaration keyword a line writes, if any. `weights` is checked
/// before `data` so a list of weights is never read as the data.
fn declaration_keyword(line: &str) -> Option<&'static str> {
    let text = line.trim_start();
    for keyword in ["weights", "data"] {
        let Some(head) = text.get(..keyword.len()) else {
            continue;
        };
        if !head.eq_ignore_ascii_case(keyword) {
            continue;
        }
        let rest = &text[keyword.len()..];
        if rest.is_empty()
            || rest.starts_with('=')
            || rest.chars().next().is_some_and(|c| c.is_whitespace())
        {
            return Some(keyword);
        }
    }
    None
}

fn three_halves() -> Rational {
    Rational::new(3, 2).expect("3/2 is a valid rational")
}

/// The `data` declarations in one box or question, and the exact claims
/// that use them. A scope never crosses a box: changing or removing the
/// declaration recomputes only its own box or question. Exactly one list
/// must be readable; a missing, malformed or conflicting declaration
/// leaves dependent claims grey.
#[derive(Clone, Debug, Default)]
pub struct StatsScope {
    data: Option<Vec<Rational>>,
    /// Every valid `data` declaration line, in order. They all name the
    /// same list or the scope is conflicting and data is None.
    data_lines: Vec<usize>,
    /// The one `weights` list of this scope, when it is readable and not
    /// conflicting. Only a `weighted mean` claim may use it.
    weights: Option<Vec<Rational>>,
    weights_lines: Vec<usize>,
    declaration_lines: Vec<bool>,
    declaration_errors: Vec<Option<StepError>>,
}

impl StatsScope {
    pub fn new(lines: &[&str]) -> Self {
        let mut scope = StatsScope {
            declaration_lines: vec![false; lines.len()],
            declaration_errors: vec![None; lines.len()],
            ..Default::default()
        };
        let mut data: Vec<(usize, Vec<Rational>)> = Vec::new();
        let mut weights: Vec<(usize, Vec<Rational>)> = Vec::new();
        let (mut data_malformed, mut weights_malformed) = (false, false);
        for (at, line) in lines.iter().enumerate() {
            let Some(keyword) = declaration_keyword(line) else {
                continue;
            };
            scope.declaration_lines[at] = true;
            let is_weights = keyword == "weights";
            match parse_declaration(line, keyword) {
                Ok(list) if is_weights => weights.push((at, list)),
                Ok(list) => data.push((at, list)),
                Err(error) => {
                    scope.declaration_errors[at] = Some(error);
                    if is_weights {
                        weights_malformed = true;
                    } else {
                        data_malformed = true;
                    }
                }
            }
        }
        let data_conflict = data.windows(2).any(|pair| pair[0].1 != pair[1].1);
        let weights_conflict = weights.windows(2).any(|pair| pair[0].1 != pair[1].1);
        scope.data_lines = data.iter().map(|(at, _)| *at).collect();
        scope.weights_lines = weights.iter().map(|(at, _)| *at).collect();
        if data_conflict {
            for (at, _) in &data {
                scope.declaration_errors[*at] = Some(StepError::StatsContext);
            }
        }
        if weights_conflict {
            for (at, _) in &weights {
                scope.declaration_errors[*at] = Some(StepError::StatsContext);
            }
        }
        if !data_conflict && !data_malformed {
            if let Some((_, list)) = data.into_iter().next() {
                scope.data = Some(list);
            }
        }
        if !weights_conflict && !weights_malformed {
            if let Some((_, list)) = weights.into_iter().next() {
                scope.weights = Some(list);
            }
        }
        scope
    }

    /// Whether this line is a `data` declaration, valid or not.
    pub fn is_declaration(&self, at: usize) -> bool {
        self.declaration_lines.get(at).copied().unwrap_or(false)
    }

    /// Why a `data` declaration cannot be used, or None when it is valid.
    pub fn declaration_error(&self, at: usize) -> Option<StepError> {
        self.declaration_errors.get(at).copied().flatten()
    }

    /// The declaration lines a claim's verdict used: every valid `data`
    /// declaration when the claim is scoped (its list comes from this
    /// scope, before or after the claim), and none when the claim carries
    /// its own inline list or cannot be parsed at all.
    pub fn claim_data_lines(&self, line: &str) -> Vec<usize> {
        match parse_claim(line) {
            Ok(claim) if claim.data().is_none() => {
                let mut lines = self.data_lines.clone();
                if claim.statistic.needs_weights() {
                    lines.extend(self.weights_lines.iter().copied());
                    lines.sort_unstable();
                }
                lines
            }
            _ => Vec::new(),
        }
    }

    /// Checks one claim against this scope. An inline claim carries its own
    /// list and ignores the scope data; a scoped claim needs the scope's
    /// one readable list.
    pub fn check(&self, line: &str) -> Result<StatsCheck, StepError> {
        let claim = parse_claim(line)?;
        let data = match claim.data() {
            Some(data) => data,
            None => self.data.as_deref().ok_or(StepError::StatsContext)?,
        };
        judge(
            claim.statistic,
            data,
            self.weights.as_deref(),
            &claim.links,
        )
    }
}

/// Whether a line is a `data` declaration. A malformed declaration is
/// still claimed by this lane so it cannot fall through and be guessed at.
pub fn is_stats_declaration(line: &str) -> bool {
    declaration_keyword(line).is_some()
}

/// Whether a line names a descriptive statistic with a value chain. That
/// shape belongs to this lane even when its list or chain is malformed, so
/// a broken claim stays grey instead of becoming an algebra verdict.
pub fn is_stats_claim(line: &str) -> bool {
    if is_stats_declaration(line) {
        return false;
    }
    let Some((statistic, rest)) = claim_head(line) else {
        return false;
    };
    let rest = rest.trim_start();
    if rest.starts_with('=') {
        return true;
    }
    // The parenthesised inline form: `mean(3, 5, 7) = 5`. Only mean and
    // median are named this way. A list with an unknown value is not a
    // self-contained claim: it is a mean equation for an algebra step.
    if rest.starts_with('(') {
        return matches!(statistic, StatKind::Mean | StatKind::Median)
            && parse_claim(line).is_ok();
    }
    // The bracket inline form: `<statistic> of [<data>] = <chain>`. The list
    // bracket is required, so prose such as `range of motion = 5` stays with
    // the other lanes.
    let mut chars = rest.chars();
    chars.next().is_some_and(|c| c.eq_ignore_ascii_case(&'o'))
        && chars.next().is_some_and(|c| c.eq_ignore_ascii_case(&'f'))
        && chars.as_str().trim_start().starts_with('[')
}

/// Checks one self-contained inline claim. A scoped claim has no box here,
/// so it stays grey with `StatsContext` rather than guessing its data.
pub fn stats_claim(line: &str) -> Result<StatsCheck, StepError> {
    let claim = parse_claim(line)?;
    match claim.data() {
        Some(data) => judge(claim.statistic, data, None, &claim.links),
        None => Err(StepError::StatsContext),
    }
}

/// The statistic named at the head of a line, and the rest of the line
/// after it. The head must end at a word boundary.
fn claim_head(line: &str) -> Option<(StatKind, &str)> {
    let text = line.trim();
    let flat: Vec<char> = text.chars().collect();
    for (phrase, kind) in HEADS {
        let phrase_chars: Vec<char> = phrase.chars().collect();
        if flat.len() < phrase_chars.len() {
            continue;
        }
        let head: String = flat[..phrase_chars.len()].iter().collect();
        if !head.eq_ignore_ascii_case(phrase) {
            continue;
        }
        let rest: String = flat[phrase_chars.len()..].iter().collect();
        let boundary = rest.is_empty()
            || rest.starts_with(|c: char| c.is_whitespace() || c == '=' || c == '(');
        if !boundary {
            continue;
        }
        // Return the rest of the trimmed line after the matched head. The
        // head characters are ASCII, so byte and char counts agree here.
        return Some((kind, text[phrase.len()..].trim_start()));
    }
    None
}

struct Claim {
    statistic: StatKind,
    inline: Option<Vec<Rational>>,
    links: Vec<String>,
}

impl Claim {
    fn data(&self) -> Option<&[Rational]> {
        self.inline.as_deref()
    }
}

/// Splits one claim into its statistic, optional inline list and value
/// chain. Only top-level `=` links are accepted; any other relation,
/// an unbalanced bracket or an empty link is malformed.
fn parse_claim(line: &str) -> Result<Claim, StepError> {
    let (statistic, rest) = claim_head(line).ok_or(StepError::StatsForm)?;
    let pieces = split_links(rest)?;
    let first = pieces[0].trim();
    let (inline, chain) = if first.is_empty() {
        (None, &pieces[1..])
    } else if let Some(inner) = paren_list(first) {
        if !matches!(statistic, StatKind::Mean | StatKind::Median) {
            return Err(StepError::StatsForm);
        }
        (Some(parse_data(inner)?), &pieces[1..])
    } else if is_of_word(first) {
        let list = first[2..].trim();
        let inner = list
            .strip_prefix('[')
            .and_then(|text| text.strip_suffix(']'))
            .ok_or(StepError::StatsForm)?;
        (Some(parse_data(inner)?), &pieces[1..])
    } else {
        return Err(StepError::StatsForm);
    };
    if chain.is_empty() {
        return Err(StepError::StatsForm);
    }
    Ok(Claim {
        statistic,
        inline,
        links: chain.iter().map(|piece| piece.trim().to_string()).collect(),
    })
}

fn is_of_word(text: &str) -> bool {
    let mut chars = text.chars();
    chars.next().is_some_and(|c| c.eq_ignore_ascii_case(&'o'))
        && chars.next().is_some_and(|c| c.eq_ignore_ascii_case(&'f'))
        && chars.next().is_none_or(|c| c.is_whitespace() || c == '[')
}

/// The inside of one outer pair of parentheses, when the whole text is
/// exactly one balanced parenthesised list. Brackets may nest.
fn paren_list(text: &str) -> Option<&str> {
    let inner = text.strip_prefix('(')?.strip_suffix(')')?;
    let mut depth = 0i32;
    for c in inner.chars() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                depth -= 1;
                if depth < 0 {
                    return None;
                }
            }
            _ => {}
        }
    }
    (depth == 0).then_some(inner)
}

/// Splits at top-level `=` signs. Brackets nest; any other relation at the
/// top level, unbalanced brackets or an empty piece refuse the claim.
fn split_links(text: &str) -> Result<Vec<String>, StepError> {
    let mut pieces = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    for (at, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '<' | '>' | '≈' | '≤' | '≥' | '≠' if depth == 0 => {
                return Err(StepError::StatsForm);
            }
            '=' if depth == 0 => {
                pieces.push(text[start..at].to_string());
                start = at + 1;
            }
            _ => {}
        }
        if depth < 0 {
            return Err(StepError::StatsForm);
        }
    }
    if depth != 0 {
        return Err(StepError::StatsForm);
    }
    pieces.push(text[start..].to_string());
    // The first piece may be empty: that is the scoped form, whose head
    // was already consumed. Every later link must carry a value.
    if pieces.iter().skip(1).any(|piece| piece.trim().is_empty()) {
        return Err(StepError::StatsForm);
    }
    Ok(pieces)
}

fn parse_declaration(line: &str, keyword: &str) -> Result<Vec<Rational>, StepError> {
    let text = line.trim();
    let rest = text
        .get(keyword.len()..)
        .ok_or(StepError::StatsForm)?
        .trim_start()
        .strip_prefix('=')
        .ok_or(StepError::StatsForm)?
        .trim();
    let inner = rest
        .strip_prefix('[')
        .and_then(|text| text.strip_suffix(']'))
        .ok_or(StepError::StatsForm)?;
    parse_data(inner)
}

/// Reads one comma-separated list of exact rational values. Every element
/// is bounded exact arithmetic; a variable, an unreadable element, an
/// empty slot or more than `MAX_DATA` values refuses the whole list.
fn parse_data(inner: &str) -> Result<Vec<Rational>, StepError> {
    if inner.trim().is_empty() {
        return Err(StepError::StatsForm);
    }
    let mut data = Vec::new();
    for part in inner.split(',') {
        let part = part.trim();
        if part.is_empty() || data.len() >= MAX_DATA {
            return Err(StepError::StatsForm);
        }
        let expr = parse(part).map_err(|_| StepError::StatsForm)?;
        if has_zero_pow_zero(&expr) {
            return Err(StepError::StatsForm);
        }
        data.push(rational_constant(&expr).ok_or(StepError::StatsForm)?);
    }
    if data.is_empty() {
        return Err(StepError::StatsForm);
    }
    Ok(data)
}

/// The one free unknown in a parenthesised mean list, and the exact value
/// that makes the mean equal the written constant. Only one missing slot is
/// solved; a second unknown, a coefficient or a nonconstant right side
/// refuses the line.
pub(super) fn mean_equation(line: &str) -> Option<(char, Rational)> {
    let text = line.trim_start();
    let head = text.get(..4)?;
    if !head.eq_ignore_ascii_case("mean") {
        return None;
    }
    let rest = text[4..].trim_start();
    let (inner, after) = split_paren_body(rest)?;
    let rhs = after.trim_start().strip_prefix('=')?.trim();
    if rhs.is_empty() {
        return None;
    }
    let target = parse(rhs).ok()?;
    if has_zero_pow_zero(&target) {
        return None;
    }
    let target = rational_constant(&target)?;
    let mut unknown = None;
    let mut sum = Rational::ZERO;
    let mut count = 0i128;
    for part in inner.split(',') {
        let part = part.trim();
        if part.is_empty() || count >= MAX_DATA as i128 {
            return None;
        }
        count += 1;
        if let Some(letter) = unknown_token(part) {
            if unknown.replace(letter).is_some() {
                return None;
            }
            continue;
        }
        let expression = parse(part).ok()?;
        if has_zero_pow_zero(&expression) {
            return None;
        }
        sum = sum.plus(rational_constant(&expression)?)?;
    }
    let unknown = unknown?;
    let total = target.times(Rational::from_int(count))?;
    Some((unknown, total.minus(sum)?))
}

/// Judges a pair where one side solves a mean list for its one missing
/// value. Both lines are rewritten to the parser's `x` and compared as
/// ordinary equations; the written unknown is put back in the evidence.
pub(super) fn mean_equation_step(previous: &str, current: &str) -> Option<Step> {
    let previous_mean = mean_equation(previous);
    let current_mean = mean_equation(current);
    if previous_mean.is_none() && current_mean.is_none() {
        return None;
    }
    let letter = match (previous_mean, current_mean) {
        (Some((before, _)), Some((after, _))) if before != after => {
            return Some(Step::Unsupported(StepError::MixedForms));
        }
        (Some((letter, _)), _) => letter,
        (None, Some((letter, _))) => letter,
        (None, None) => return None,
    };
    let previous = match previous_mean {
        Some((_, value)) => solved_equation(value),
        None => {
            if !uses_unknown(previous, letter) {
                return Some(Step::Unsupported(StepError::MixedForms));
            }
            rewrite_unknown(previous, letter)
        }
    };
    let current = match current_mean {
        Some((_, value)) => solved_equation(value),
        None => {
            if !uses_unknown(current, letter) {
                return Some(Step::Unsupported(StepError::MixedForms));
            }
            rewrite_unknown(current, letter)
        }
    };
    Some(named_step(check_step(&previous, &current), letter))
}

/// Splits `text` after its opening `(` at the matching `)`. `text` starts
/// with `(`. Returns the inner list and the rest after the closing `)`.
fn split_paren_body(text: &str) -> Option<(&str, &str)> {
    if !text.starts_with('(') {
        return None;
    }
    let mut depth = 0i32;
    for (at, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                depth -= 1;
                if depth == 0 {
                    return Some((&text[1..at], &text[at + 1..]));
                }
                if depth < 0 {
                    return None;
                }
            }
            _ => {}
        }
    }
    None
}

/// One free unknown written as a list slot: one ASCII letter other than
/// Euler's `e` or the imaginary `i`, or the word `theta` and the letter `θ`.
fn unknown_token(text: &str) -> Option<char> {
    let text = text.trim();
    if text.eq_ignore_ascii_case("theta") || text == "θ" {
        return Some('θ');
    }
    let mut chars = text.chars();
    let letter = chars.next()?;
    if chars.next().is_some() || !is_unknown_letter(letter) {
        return None;
    }
    Some(letter)
}

/// Whether a name span `start..end` is a free unknown: not adjacent to a
/// letter or subscript underscore, and not followed by a call or index opener.
fn free_unknown_span(chars: &[char], start: usize, end: usize) -> bool {
    if start > 0 && (chars[start - 1].is_ascii_alphabetic() || chars[start - 1] == '_') {
        return false;
    }
    if end < chars.len() && (chars[end].is_ascii_alphabetic() || chars[end] == '_') {
        return false;
    }
    let mut at = end;
    while at < chars.len() && chars[at] == ' ' {
        at += 1;
    }
    !matches!(chars.get(at), Some('(' | '['))
}

/// Rewrites the one written unknown to the parser's `x`, so an answer line
/// spells the same value however the student named it.
pub(super) fn rewrite_unknown(line: &str, letter: char) -> String {
    if letter == 'x' {
        return line.to_string();
    }
    let chars: Vec<char> = line.chars().collect();
    let mut out = String::with_capacity(line.len());
    let mut at = 0;
    while at < chars.len() {
        if letter == 'θ' {
            if chars[at] == 'θ' && free_unknown_span(&chars, at, at + 1) {
                out.push('x');
                at += 1;
                continue;
            }
            if chars[at..].len() >= 5
                && chars[at..at + 5]
                    .iter()
                    .zip("theta".chars())
                    .all(|(left, right)| left.eq_ignore_ascii_case(&right))
                && free_unknown_span(&chars, at, at + 5)
            {
                out.push('x');
                at += 5;
                continue;
            }
        } else if chars[at] == letter && free_unknown_span(&chars, at, at + 1) {
            out.push('x');
            at += 1;
            continue;
        }
        out.push(chars[at]);
        at += 1;
    }
    out
}

/// Whether an answer line names the written unknown. A different letter is
/// a different variable, never an answer in the checker's internal `x`.
pub(super) fn uses_unknown(line: &str, letter: char) -> bool {
    if letter == 'x' {
        return has_free_letter(line, 'x');
    }
    // The parser reads one variable, `x`. A line with both the written
    // letter and `x` is a two-variable relation, so it must stay grey.
    !has_free_letter(line, 'x') && !has_free_letter(line, 'X') && rewrite_unknown(line, letter) != line
}

fn has_free_letter(line: &str, letter: char) -> bool {
    let chars: Vec<char> = line.chars().collect();
    chars
        .iter()
        .enumerate()
        .any(|(at, c)| *c == letter && free_unknown_span(&chars, at, at + 1))
}

/// The solved mean equation, in the parser's one-variable form.
pub(super) fn solved_equation(value: Rational) -> String {
    format!("x = ({}/{})", value.numer(), value.denom())
}

/// Keeps the student's written unknown in the counterexample a wrong
/// answer earns. A solved mean equation has exactly one variable.
pub(super) fn named_step(step: Step, letter: char) -> Step {
    let Step::Wrong { counterexample } = step else {
        return step;
    };
    let values = counterexample.values();
    if letter == 'x' || values.len() != 1 {
        return Step::Wrong { counterexample };
    }
    let value = values[0].1;
    Step::Wrong {
        counterexample: Counterexample::point(vec![(letter, value)]),
    }
}

/// Whether an expression writes `0^0` anywhere inside it. That power has
/// no accepted exact value in this checker, so any form containing it is
/// unreadable rather than silently worth one.
fn has_zero_pow_zero(expr: &Expr) -> bool {
    match expr {
        Expr::Pow(base, by) => {
            (*by == 0 && base.constant() == Some(Rational::ZERO))
                || has_zero_pow_zero(base)
        }
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
        Expr::Neg(a) | Expr::Sqrt(a) | Expr::Abs(a) | Expr::Angle(a, _) => has_zero_pow_zero(a),
        Expr::Add(a, b)
        | Expr::Sub(a, b)
        | Expr::Mul(a, b)
        | Expr::Div(a, b)
        | Expr::Exp(a, b) => has_zero_pow_zero(a) || has_zero_pow_zero(b),
        Expr::Log { base, arg } => has_zero_pow_zero(base) || has_zero_pow_zero(arg),
        Expr::Sin(a)
        | Expr::Cos(a)
        | Expr::Tan(a)
        | Expr::Sec(a)
        | Expr::Csc(a)
        | Expr::Cot(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a) => has_zero_pow_zero(a),
    }
}

/// The exact statistics of one data list. Quartiles use the
/// median-of-halves convention: with an odd count the overall median is
/// in neither half, and fewer than four values have no quartiles at all.
struct Summary {
    mean: Rational,
    median: Rational,
    mode: Option<Rational>,
    range: Rational,
    q1: Option<Rational>,
    q3: Option<Rational>,
    iqr: Option<Rational>,
    lower_fence: Option<Rational>,
    upper_fence: Option<Rational>,
    /// The population variance, divided by the exact count.
    population_variance: Rational,
    /// The sample variance, divided by the exact `n - 1`. None with fewer
    /// than two values, where the divisor would be zero.
    sample_variance: Option<Rational>,
}

impl Summary {
    fn value(&self, statistic: StatKind) -> Option<Rational> {
        match statistic {
            StatKind::Mean => Some(self.mean),
            StatKind::Median => Some(self.median),
            StatKind::Mode => self.mode,
            StatKind::Range => Some(self.range),
            StatKind::Q1 => self.q1,
            StatKind::Q3 => self.q3,
            StatKind::Iqr => self.iqr,
            StatKind::LowerFence => self.lower_fence,
            StatKind::UpperFence => self.upper_fence,
            // The spread statistics need the list or the weights as well,
            // so they are computed by `expected_value` instead.
            StatKind::PopulationVariance
            | StatKind::SampleVariance
            | StatKind::Variance
            | StatKind::PopulationStdDev
            | StatKind::SampleStdDev
            | StatKind::StdDev
            | StatKind::WeightedMean => None,
        }
    }
}

fn summarize(data: &[Rational]) -> Result<Summary, StepError> {
    if data.is_empty() {
        return Err(StepError::UnsupportedStats);
    }
    let mut sorted = data.to_vec();
    sorted.sort_by(|a, b| compare(*a, *b).unwrap_or(Ordering::Equal));
    // A comparison that overflowed may have misordered its pair; verify
    // the order exactly before any middle value is trusted.
    for pair in sorted.windows(2) {
        if compare(pair[0], pair[1])? == Ordering::Greater {
            return Err(StepError::Overflow);
        }
    }
    let count = i128::try_from(sorted.len()).map_err(|_| StepError::Overflow)?;
    let mut sum = Rational::ZERO;
    for value in &sorted {
        sum = sum.plus(*value).ok_or(StepError::Overflow)?;
    }
    let mean = sum.over(Rational::from_int(count)).ok_or(StepError::Overflow)?;
    let median = median_of(&sorted)?.ok_or(StepError::UnsupportedStats)?;
    let population_variance =
        exact_variance(&sorted, mean, count).ok_or(StepError::Overflow)?;
    let sample_variance = if count >= 2 {
        Some(exact_variance(&sorted, mean, count - 1).ok_or(StepError::Overflow)?)
    } else {
        None
    };
    // The mode is the one value occurring most often, and only when it
    // occurs more than once; ties and all-distinct data have none.
    let mut mode = None;
    let mut best = 0usize;
    let mut tied = false;
    let mut at = 0;
    while at < sorted.len() {
        let mut end = at + 1;
        while end < sorted.len() && sorted[end] == sorted[at] {
            end += 1;
        }
        let frequency = end - at;
        if frequency > best {
            best = frequency;
            mode = Some(sorted[at]);
            tied = false;
        } else if frequency == best {
            tied = true;
        }
        at = end;
    }
    if tied || best < 2 {
        mode = None;
    }
    let range = sorted[sorted.len() - 1]
        .minus(sorted[0])
        .ok_or(StepError::Overflow)?;
    let (mut q1, mut q3, mut iqr, mut lower, mut upper) = (None, None, None, None, None);
    if sorted.len() >= 4 {
        let middle = sorted.len() / 2;
        let lower_half = &sorted[..middle];
        let upper_half = if sorted.len().is_multiple_of(2) {
            &sorted[middle..]
        } else {
            &sorted[middle + 1..]
        };
        q1 = median_of(lower_half)?;
        q3 = median_of(upper_half)?;
        if let (Some(q1_value), Some(q3_value)) = (q1, q3) {
            let spread = q3_value.minus(q1_value).ok_or(StepError::Overflow)?;
            let scaled = three_halves().times(spread).ok_or(StepError::Overflow)?;
            iqr = Some(spread);
            lower = Some(q1_value.minus(scaled).ok_or(StepError::Overflow)?);
            upper = Some(q3_value.plus(scaled).ok_or(StepError::Overflow)?);
        }
    }
    Ok(Summary {
        mean,
        median,
        mode,
        range,
        q1,
        q3,
        iqr,
        lower_fence: lower,
        upper_fence: upper,
        population_variance,
        sample_variance,
    })
}

/// The exact sum of squared deviations from the mean, divided by the exact
/// divisor. None on overflow. The non-positive guard is defensive only:
/// `summarize` passes `n` or `n - 1` with `n >= 2`, so no caller can divide
/// by zero, and a zero divisor would divide nothing rather than invent a
/// value.
fn exact_variance(data: &[Rational], mean: Rational, divisor: i128) -> Option<Rational> {
    if divisor <= 0 {
        return None;
    }
    let mut total = Rational::ZERO;
    for value in data {
        let difference = value.minus(mean)?;
        total = total.plus(difference.times(difference)?)?;
    }
    total.over(Rational::from_int(divisor))
}

/// The exact mean of the data weighted by one same-length list of rational
/// weights. A missing list, a different length, an unreadable list or a zero
/// total weight is not judged; only the named cases are proven.
fn weighted_mean(data: &[Rational], weights: Option<&[Rational]>) -> Result<Rational, StepError> {
    let weights = weights.ok_or(StepError::StatsContext)?;
    if weights.len() != data.len() {
        return Err(StepError::StatsContext);
    }
    let (mut numerator, mut denominator) = (Rational::ZERO, Rational::ZERO);
    for (value, weight) in data.iter().zip(weights) {
        let term = value.times(*weight).ok_or(StepError::Overflow)?;
        numerator = numerator.plus(term).ok_or(StepError::Overflow)?;
        denominator = denominator.plus(*weight).ok_or(StepError::Overflow)?;
    }
    if denominator.is_zero() {
        return Err(StepError::UnsupportedStats);
    }
    numerator.over(denominator).ok_or(StepError::Overflow)
}

/// The exact value a claim names, or a grey refusal when this slice does
/// not prove it: an unstated divisor convention, a one-value sample
/// variance, an irrational standard deviation, or a missing weights list.
fn expected_value(
    statistic: StatKind,
    data: &[Rational],
    weights: Option<&[Rational]>,
    summary: &Summary,
) -> Result<Rational, StepError> {
    match statistic {
        StatKind::PopulationVariance => Ok(summary.population_variance),
        StatKind::SampleVariance => summary.sample_variance.ok_or(StepError::UnsupportedStats),
        StatKind::PopulationStdDev => summary
            .population_variance
            .exact_sqrt()
            .ok_or(StepError::UnsupportedStats),
        StatKind::SampleStdDev => summary
            .sample_variance
            .ok_or(StepError::UnsupportedStats)?
            .exact_sqrt()
            .ok_or(StepError::UnsupportedStats),
        StatKind::WeightedMean => weighted_mean(data, weights),
        other => summary.value(other).ok_or(StepError::UnsupportedStats),
    }
}

fn median_of(values: &[Rational]) -> Result<Option<Rational>, StepError> {
    if values.is_empty() {
        return Ok(None);
    }
    let middle = values.len() / 2;
    if !values.len().is_multiple_of(2) {
        return Ok(Some(values[middle]));
    }
    let pair = values[middle - 1]
        .plus(values[middle])
        .ok_or(StepError::Overflow)?;
    Ok(Some(pair.over(Rational::from_int(2)).ok_or(StepError::Overflow)?))
}

/// Judges one parsed claim against one data list. Every readable link in
/// the chain must equal the exact statistic; the first readable mismatch
/// is the claimed value. Quartile-family mismatches stay grey, since
/// another convention could explain them, except a fence written with
/// the wrong IQR multiple, which is wrong under every convention.
fn judge(
    statistic: StatKind,
    data: &[Rational],
    weights: Option<&[Rational]>,
    links: &[String],
) -> Result<StatsCheck, StepError> {
    // A bare `variance` or `standard deviation` does not state whether the
    // divisor is `n` or `n - 1`, so it stays grey instead of guessing.
    if !statistic.has_stated_divisor() {
        return Err(StepError::StatsForm);
    }
    let summary = summarize(data)?;
    let expected = expected_value(statistic, data, weights, &summary)?;
    if matches!(statistic, StatKind::LowerFence | StatKind::UpperFence) {
        // The multiple matters only when the spread is nonzero: with
        // `IQR = 0` every multiple names the same fence, so the value
        // alone decides below. A wrong multiple is red only when it is
        // derived exactly from the parsed expression and that link's
        // value differs from the exact fence.
        if let Some(spread) = summary.iqr {
            if !spread.is_zero() {
                let (base, wanted) = match statistic {
                    StatKind::LowerFence => (
                        summary.q1.ok_or(StepError::UnsupportedStats)?,
                        three_halves().negated().ok_or(StepError::Overflow)?,
                    ),
                    _ => (
                        summary.q3.ok_or(StepError::UnsupportedStats)?,
                        three_halves(),
                    ),
                };
                for link in links {
                    if let Some(claimed) = fence_coefficient(link, &summary, base) {
                        if claimed != wanted
                            && evaluate_link(link, &summary).is_some_and(|value| value != expected)
                        {
                            return Ok(StatsCheck::Wrong {
                                evidence: StatsEvidence::FenceMultiplier {
                                    statistic,
                                    expected: wanted,
                                    claimed,
                                    fence: expected,
                                },
                            });
                        }
                    }
                }
            }
        }
    }
    let mut unreadable = false;
    for link in links {
        match evaluate_link(link, &summary) {
            None => unreadable = true,
            Some(value) if value != expected => {
                if statistic.is_quartile_family() {
                    return Err(StepError::UnsupportedStats);
                }
                return Ok(StatsCheck::Wrong {
                    evidence: StatsEvidence::Value {
                        statistic,
                        actual: expected,
                        claimed: value,
                    },
                });
            }
            Some(_) => {}
        }
    }
    if unreadable {
        return Err(StepError::StatsForm);
    }
    Ok(StatsCheck::Right)
}

/// Evaluates one chain link after substituting any `Q1`, `Q3` or `IQR`
/// token with its exact value from this data. None when the link cannot
/// be read as bounded exact arithmetic.
fn evaluate_link(link: &str, summary: &Summary) -> Option<Rational> {
    let substituted = substitute(link, summary)?;
    let expr = parse(&substituted).ok()?;
    if has_zero_pow_zero(&expr) {
        return None;
    }
    rational_constant(&expr)
}

fn substitute(link: &str, summary: &Summary) -> Option<String> {
    let chars: Vec<char> = link.chars().collect();
    let mut out = String::new();
    let mut at = 0;
    while at < chars.len() {
        if let Some((token, value)) = token_value(&chars, at, summary) {
            out.push_str(&format!("({}/{})", value.numer(), value.denom()));
            at += token;
            continue;
        }
        if find_token(&chars, at).is_some() {
            return None;
        }
        out.push(chars[at]);
        at += 1;
    }
    Some(out)
}

/// Whether any quartile token starts at `at`, usable or not.
fn find_token(chars: &[char], at: usize) -> Option<usize> {
    for token in ["iqr", "q1", "q3"] {
        if word_at(chars, at, token) {
            return Some(token.len());
        }
    }
    None
}

fn token_value(chars: &[char], at: usize, summary: &Summary) -> Option<(usize, Rational)> {
    for (token, value) in [
        ("iqr", summary.iqr),
        ("q1", summary.q1),
        ("q3", summary.q3),
    ] {
        if word_at(chars, at, token) {
            return Some((token.len(), value?));
        }
    }
    None
}

/// Whether `token` starts at `at` as a whole word, case-insensitively.
/// A letter before it joins it to a longer word; a digit or a decimal
/// point is the token's own coefficient, as in `1.5IQR`.
fn word_at(chars: &[char], at: usize, token: &str) -> bool {
    if at > 0 && chars[at - 1].is_ascii_alphabetic() {
        return false;
    }
    let token_chars: Vec<char> = token.chars().collect();
    if chars.len() < at + token_chars.len() {
        return false;
    }
    for (offset, expected) in token_chars.iter().enumerate() {
        if !chars[at + offset].eq_ignore_ascii_case(expected) {
            return false;
        }
    }
    let after = at + token_chars.len();
    after >= chars.len() || !chars[after].is_ascii_alphanumeric()
}

/// The exact multiple of `IQR` in one fence link, derived from the
/// parsed expression. `IQR` is held as a symbol (the parser's `x`) while
/// `Q1` and `Q3` take their exact values, so the link must reduce to one
/// exact linear form whose constant term is the fence base (`Q1` or
/// `Q3`). None when the link does not mention `IQR`, or cannot be reduced
/// exactly; such a link never earns a fence-multiple verdict.
fn fence_coefficient(link: &str, summary: &Summary, base: Rational) -> Option<Rational> {
    let chars: Vec<char> = link.chars().collect();
    if !(0..chars.len()).any(|at| word_at(&chars, at, "iqr")) {
        return None;
    }
    // A written `x` would be read as the symbol, so refuse it here; the
    // value check below still judges the link on its own terms.
    if chars.iter().any(|c| c.eq_ignore_ascii_case(&'x')) {
        return None;
    }
    let substituted = substitute_symbol(&chars, summary)?;
    let expr = parse(&substituted).ok()?;
    if has_zero_pow_zero(&expr) {
        return None;
    }
    let form = linear_form(&expr)?;
    (form.constant == base).then_some(form.coeff)
}

/// Replaces `IQR` with the symbol `x` and `Q1`/`Q3` with their exact
/// values. None when a token has no exact value in this data.
fn substitute_symbol(chars: &[char], summary: &Summary) -> Option<String> {
    let mut out = String::new();
    let mut at = 0;
    while at < chars.len() {
        if word_at(chars, at, "iqr") {
            summary.iqr?;
            out.push('x');
            at += 3;
            continue;
        }
        if let Some((token, value)) = token_value(chars, at, summary) {
            out.push_str(&format!("({}/{})", value.numer(), value.denom()));
            at += token;
            continue;
        }
        if find_token(chars, at).is_some() {
            return None;
        }
        out.push(chars[at]);
        at += 1;
    }
    Some(out)
}

/// An exact linear form `coeff * x + constant` over the rationals.
struct Linear {
    coeff: Rational,
    constant: Rational,
}

impl Linear {
    fn constant(value: Rational) -> Self {
        Linear {
            coeff: Rational::ZERO,
            constant: value,
        }
    }

    fn scaled(self, by: Rational) -> Option<Self> {
        Some(Linear {
            coeff: self.coeff.times(by)?,
            constant: self.constant.times(by)?,
        })
    }
}

/// Reduces one parsed expression to an exact linear form in `x`, or None
/// when it is not linear in `x` over the rationals. Only arithmetic on
/// numbers and `x` is reduced; anything else stays grey on this basis.
fn linear_form(expr: &Expr) -> Option<Linear> {
    match expr {
        Expr::Number(value) => Some(Linear::constant(*value)),
        Expr::X => Some(Linear {
            coeff: Rational::ONE,
            constant: Rational::ZERO,
        }),
        Expr::Neg(inner) => {
            let form = linear_form(inner)?;
            Some(Linear {
                coeff: form.coeff.negated()?,
                constant: form.constant.negated()?,
            })
        }
        Expr::Add(a, b) => {
            let (left, right) = (linear_form(a)?, linear_form(b)?);
            Some(Linear {
                coeff: left.coeff.plus(right.coeff)?,
                constant: left.constant.plus(right.constant)?,
            })
        }
        Expr::Sub(a, b) => {
            let (left, right) = (linear_form(a)?, linear_form(b)?);
            Some(Linear {
                coeff: left.coeff.minus(right.coeff)?,
                constant: left.constant.minus(right.constant)?,
            })
        }
        Expr::Mul(a, b) => {
            let (left, right) = (linear_form(a)?, linear_form(b)?);
            if left.coeff.is_zero() {
                right.scaled(left.constant)
            } else if right.coeff.is_zero() {
                left.scaled(right.constant)
            } else {
                None
            }
        }
        Expr::Div(a, b) => {
            let (left, right) = (linear_form(a)?, linear_form(b)?);
            if !right.coeff.is_zero() || right.constant.is_zero() {
                return None;
            }
            left.scaled(Rational::ONE.over(right.constant)?)
        }
        Expr::Pow(base, by) => {
            let form = linear_form(base)?;
            if *by == 1 {
                Some(form)
            } else if form.coeff.is_zero() {
                Some(Linear::constant(form.constant.pow(*by)?))
            } else {
                None
            }
        }
        _ => None,
    }
}
