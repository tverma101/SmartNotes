use super::*;

/// How many values one explicit data list may hold. The bound keeps every
/// exact sum and sort inside small, predictable work.
const MAX_DATA: usize = 512;

/// Every statistic name, longest first so `lower fence` wins over a shorter
/// prefix when a head is matched. Matching is case-insensitive.
const HEADS: [(&str, StatKind); 9] = [
    ("lower fence", StatKind::LowerFence),
    ("upper fence", StatKind::UpperFence),
    ("median", StatKind::Median),
    ("range", StatKind::Range),
    ("mean", StatKind::Mean),
    ("mode", StatKind::Mode),
    ("iqr", StatKind::Iqr),
    ("q1", StatKind::Q1),
    ("q3", StatKind::Q3),
];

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
        let mut valid: Vec<(usize, Vec<Rational>)> = Vec::new();
        let mut malformed = false;
        for (at, line) in lines.iter().enumerate() {
            if !is_stats_declaration(line) {
                continue;
            }
            scope.declaration_lines[at] = true;
            match parse_declaration(line) {
                Ok(list) => valid.push((at, list)),
                Err(error) => {
                    scope.declaration_errors[at] = Some(error);
                    malformed = true;
                }
            }
        }
        let conflict = valid
            .windows(2)
            .any(|pair| pair[0].1 != pair[1].1);
        if conflict {
            for (at, _) in &valid {
                scope.declaration_errors[*at] = Some(StepError::StatsContext);
            }
        }
        if !conflict && !malformed {
            if let Some((_, list)) = valid.into_iter().next() {
                scope.data = Some(list);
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

    /// Checks one claim against this scope. An inline claim carries its own
    /// list and ignores the scope data; a scoped claim needs the scope's
    /// one readable list.
    pub fn check(&self, line: &str) -> Result<StatsCheck, StepError> {
        let claim = parse_claim(line)?;
        match claim.data() {
            Some(data) => judge(claim.statistic, data, &claim.links),
            None => {
                let data = self.data.as_deref().ok_or(StepError::StatsContext)?;
                judge(claim.statistic, data, &claim.links)
            }
        }
    }
}

/// Whether a line is a `data` declaration. A malformed declaration is
/// still claimed by this lane so it cannot fall through and be guessed at.
pub fn is_stats_declaration(line: &str) -> bool {
    let text = line.trim_start();
    let mut chars = text.chars();
    for expected in "data".chars() {
        match chars.next() {
            Some(c) if c.eq_ignore_ascii_case(&expected) => {}
            _ => return false,
        }
    }
    matches!(chars.next(), None | Some('='))
        || text[4..].chars().next().is_some_and(|c| c.is_whitespace())
}

/// Whether a line names a descriptive statistic with a value chain. That
/// shape belongs to this lane even when its list or chain is malformed, so
/// a broken claim stays grey instead of becoming an algebra verdict.
pub fn is_stats_claim(line: &str) -> bool {
    if is_stats_declaration(line) {
        return false;
    }
    let Some((_, rest)) = claim_head(line) else {
        return false;
    };
    let rest = rest.trim_start();
    if rest.starts_with('=') {
        return true;
    }
    // The inline form: `<statistic> of [<data>] = <chain>`.
    let mut chars = rest.chars();
    chars.next().is_some_and(|c| c.eq_ignore_ascii_case(&'o'))
        && chars.next().is_some_and(|c| c.eq_ignore_ascii_case(&'f'))
        && chars.next().is_none_or(|c| c.is_whitespace() || c == '[')
}

/// Checks one self-contained inline claim. A scoped claim has no box here,
/// so it stays grey with `StatsContext` rather than guessing its data.
pub fn stats_claim(line: &str) -> Result<StatsCheck, StepError> {
    let claim = parse_claim(line)?;
    match claim.data() {
        Some(data) => judge(claim.statistic, data, &claim.links),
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
            || rest.starts_with(|c: char| c.is_whitespace() || c == '=');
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

fn parse_declaration(line: &str) -> Result<Vec<Rational>, StepError> {
    let text = line.trim();
    let rest = text
        .get(4..)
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
        Expr::Neg(a) | Expr::Sqrt(a) | Expr::Angle(a, _) => has_zero_pow_zero(a),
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
        | Expr::Cot(a) => has_zero_pow_zero(a),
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
    })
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
    links: &[String],
) -> Result<StatsCheck, StepError> {
    let summary = summarize(data)?;
    let Some(expected) = summary.value(statistic) else {
        return Err(StepError::UnsupportedStats);
    };
    if matches!(statistic, StatKind::LowerFence | StatKind::UpperFence) {
        if let Some(claimed) = fence_multiplier(links) {
            let wanted = if statistic == StatKind::LowerFence {
                three_halves().negated().ok_or(StepError::Overflow)?
            } else {
                three_halves()
            };
            if claimed != wanted {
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

/// The signed multiple of `IQR` a fence chain uses, read from the first
/// link that mentions `IQR`. A bare `IQR` term has multiple one; the sign
/// is the sign of its term. None when no link mentions `IQR`, or the one
/// that does cannot be read as a single coefficient.
fn fence_multiplier(links: &[String]) -> Option<Rational> {
    for link in links {
        let chars: Vec<char> = link.chars().collect();
        let Some(start) = (0..chars.len()).find(|&at| word_at(&chars, at, "iqr")) else {
            continue;
        };
        let mut end = start;
        while end > 0 && (chars[end - 1].is_whitespace() || matches!(chars[end - 1], '*' | '(')) {
            end -= 1;
        }
        if end > 0 && (chars[end - 1].is_ascii_digit() || chars[end - 1] == '.') {
            let mut begin = end;
            while begin > 0
                && (chars[begin - 1].is_ascii_digit() || matches!(chars[begin - 1], '.' | '/'))
            {
                begin -= 1;
            }
            // A coefficient buried in a product is not one written
            // multiple; leave the claim grey on this basis.
            let mut before = begin;
            while before > 0 && chars[before - 1].is_whitespace() {
                before -= 1;
            }
            if before > 0 && chars[before - 1] == '*' {
                return None;
            }
            let text: String = chars[begin..end].iter().collect();
            if !text.chars().any(|c| c.is_ascii_digit()) {
                return None;
            }
            let magnitude = parse(&text).ok()?.constant()?;
            let negative = before > 0 && chars[before - 1] == '-';
            return Some(if negative {
                magnitude.negated()?
            } else {
                magnitude
            });
        }
        let negative = end > 0 && chars[end - 1] == '-';
        return Some(if negative {
            Rational::from_int(-1)
        } else {
            Rational::ONE
        });
    }
    None
}
