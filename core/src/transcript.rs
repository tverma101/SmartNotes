//! How a reader line is turned into the one grammar the checker accepts.
//!
//! A transport declares one `TextFormat` for the whole batch in
//! `reader.rs`; this module is the only place a declared format changes
//! meaning. `Exact` passes a sure read through untouched (trimmed).
//! `Latex` first joins digits a reader spaced apart, then walks the
//! declared KaTeX-style vocabulary and rewrites each command to the typed
//! spelling the matching checker lane accepts: `\frac{d}{dx}` to the
//! derivative operator, `\lim_{x\to a}` to `lim_{x->a}` (a trailing `^+`
//! or `^-` stays inside the braces, as the limit lane writes it),
//! `\int_{a}^{b}` to `int_a^b`, `\sum_{n=a}^{b}` to `sum_{n=a}^{b}`,
//! `\log_{b}` to `log_(b)`, a powered function such as `\sin^{2}x` to
//! `sin(x)^(2)`, and degrees, spacing, absolute-value bars, and word-only
//! wrappers (`\text`, `\mathrm`, `\operatorname` holding letters, digits,
//! spaces, and plain punctuation) to the characters and bare words the
//! checker already reads. Wrappers never carry checker syntax: a wrapper
//! holding a relation, a script, a bracket, or a nested command refuses,
//! so an annotation cannot be judged as a math assertion. A command
//! with no checker spelling yet (`\prod`, `\binom`, `\alpha`) becomes
//! that honest spelling, which the checker refuses, so the line stays grey
//! rather than landing on a guessed meaning. An indexed root
//! (`\sqrt[3]{8}`) spells `sqrt[3](8)`, which the checker reads as the
//! exact root when the radicand is a perfect power, and `\pm` spells `±`,
//! which the checker judges on both signed readings. Readers have no space
//! token, so their spellings are read as they mean: a raised prime
//! (`f^{\prime}`, `f^{\prime\prime}`) is the derivative mark `f'`, never a
//! power, and a wrapper holding only `or` or `and` is that joining word
//! with spaces around it.
//!
//! Translation is syntactic only and never computes a verdict. A script
//! after a `\frac` groups the whole fraction (`\frac{x}{2}^2` reads
//! `((x)/(2))^(2)`, never `x/2^2`), an unpowered fraction keeps its plain
//! `(num)/(den)` spelling, and `\frac{\sin(x)}{x}` spells `sin(x)/x` for
//! the limit lane's one special case. Anything whose scope is not written
//! down refuses the whole line: a function with a bare argument the next
//! token would extend (`\sin x^2`, `\sin 2x`), digits run together where
//! LaTeX binds one token, an integer written against a braced `\frac`
//! (that form cannot be told from multiplication; the plain `2 1/2`
//! spelling is kept and read as a mixed number), a command needing an
//! explicit braced argument
//! given none, a stray or unbalanced brace, an unbalanced `array`
//! environment, a third script after `\int`/`\sum`/`\prod` bounds, a
//! wrapper holding anything but words, a line over 4096 bytes, nesting
//! over 64 groups deep, or an unknown command. Any
//! refusal returns `None`, and `reader.rs` then treats the line unreadable
//! and its successors `NoContext`. [`VERSION`] is part of every proof
//! key, so changing what a transcript means bumps it and old proofs are
//! never reused under new text.

/// The notation a reader declares for every transcript it returns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TextFormat {
    /// Already in checker notation; core leaves it exactly as written.
    Exact,
    /// Recognized math notation: the bounded set documented in
    /// `docs/backend.md`. Translation never changes what the symbols mean.
    Latex,
}

/// Bumped when translation changes what a line means. Cached proofs include
/// it, together with the reader and checker versions and the exact text.
pub(crate) const VERSION: u64 = 7;

/// The longest declared-`Latex` line core will translate, in bytes.
/// Longer lines refuse at once instead of being walked.
const MAX_INPUT_BYTES: usize = 4096;

/// The deepest group nesting translation will walk, matching the checker
/// parser's own depth bound. Deeper lines refuse instead of recursing.
const MAX_DEPTH: usize = 64;

/// Turns one sure reader line into checker text under its declared format,
/// or `None` when it is blank, spans lines, or cannot be translated
/// exactly. `Exact` is the existing hand-typed grammar, trimmed and
/// otherwise untouched. `Latex` is the translation described above,
/// trimmed at the edges only (spaces inside `\text{...}` are meaning).
pub(crate) fn canonical(format: TextFormat, text: &str) -> Option<String> {
    if text.trim().is_empty() || text.contains('\n') || text.contains('\r') {
        return None;
    }
    match format {
        // The exact grammar is left exactly as written; digit-gap
        // joining is part of what the `latex` declaration promises.
        TextFormat::Exact => Some(text.trim().to_string()),
        TextFormat::Latex => {
            if text.len() > MAX_INPUT_BYTES {
                return None;
            }
            let joined = join_digit_gaps(text)?;
            let chars: Vec<char> = joined.chars().collect();
            let out = translate(&chars, 0)?.trim().to_string();
            (!out.is_empty()).then_some(out)
        }
    }
}

fn scan(chars: &[char], mut at: usize, depth: usize) -> Option<(String, usize)> {
    let mut out = String::new();
    let mut array_depth = 0usize;
    while let Some(&c) = chars.get(at) {
        match c {
            '\\' => {
                // A spacing command between two digits joins them, like
                // plain spacing does (`1\,000` reads as `1 000`).
                if spacing_joins_digits(chars, at, &out) {
                    // A spaced digit run ending at a fraction slash is a
                    // mixed number only when it is a clean proper fraction
                    // (`2\,1/2`); thousands-grouped or ambiguous runs like
                    // `1\,000/2` or `1\,200/3` refuse rather than flipping
                    // between a mixed number and a divided integer.
                    let after = spaces(chars, at + 2);
                    match classify_fraction_after_gap(chars, after) {
                        FractionGap::None => {
                            at = after;
                            continue;
                        }
                        FractionGap::Mixed => {
                            out.push(' ');
                            at = after;
                            continue;
                        }
                        FractionGap::Ambiguous => return None,
                    }
                }
                // An integer written straight against a fraction is a
                // mixed number or a product; the glyphs do not say which,
                // so the whole line refuses instead of guessing. Digits
                // bound by a script just before it (an exponent, a
                // subscript, an integral bound) are no whole part: the
                // fraction after them is the next factor, as in a
                // definite integrand right after `int_0^1`.
                let fraction = command_token(chars, at)
                    .is_some_and(|(name, _)| matches!(name.as_str(), "frac" | "dfrac"));
                if fraction && integer_whole_before_frac(&out) {
                    return None;
                }
                let boundary = array_boundary(chars, at);
                let (piece, next) = command(chars, at, depth)?;
                if fraction && is_rate(&piece) && out.ends_with(char::is_alphabetic) {
                    // `2y\frac{dy}{dx}` is a product, never the call `y(dy)`.
                    out.push(' ');
                }
                match boundary {
                    Some(true) => array_depth += 1,
                    Some(false) => {
                        if array_depth == 0 {
                            return None;
                        }
                        array_depth -= 1;
                    }
                    None => {}
                }
                if fraction && fraction_needs_parens(&out) {
                    // A stacked fraction used as a divisor (including after a
                    // unary sign such as `x / -\frac{2}{3}`) is one operand.
                    out.push('(');
                    out.push_str(piece.trim_end());
                    out.push(')');
                } else {
                    if joins_word(&out, chars, at, &piece) {
                        out.push(' ');
                    }
                    out.push_str(&piece);
                }
                at = next;
            }
            '^' => {
                if chars.get(at + 1) == Some(&'{') {
                    let (raw, after) = argument(chars, at + 1)?;
                    let raw_text: String = raw.iter().collect();
                    let exponent = translate(&raw, depth + 1)?;
                    if exponent.trim().is_empty() {
                        return None;
                    }
                    out.push_str(&raised(&raw_text, &exponent));
                    at = after;
                } else if chars.get(at + 1) == Some(&'\\') {
                    // A command after `^` binds as the whole exponent only
                    // when it names a value. `\circ` and `\degree` are the
                    // degree sign and `\prime` a derivative mark, not a
                    // power.
                    let (name, after) = command_token(chars, at + 1)?;
                    if matches!(name.as_str(), "circ" | "degree") {
                        out.push('°');
                    } else if name == "prime" {
                        out.push('\'');
                    } else {
                        let value = value_command(&name)?;
                        out.push('^');
                        out.push_str(&value);
                    }
                    at = after;
                } else {
                    let exponent = *chars.get(at + 1)?;
                    if !(exponent.is_ascii_alphanumeric() || exponent == 'π') {
                        return None;
                    }
                    // `x^12` binds only the `1` in LaTeX; a second digit
                    // is a baseline glyph the reader may have spaced.
                    // Refusing is the only exact reading (see module docs).
                    if exponent.is_ascii_digit()
                        && chars
                            .get(at + 2)
                            .is_some_and(|next| next.is_ascii_digit())
                    {
                        return None;
                    }
                    out.push('^');
                    out.push(exponent);
                    at += 2;
                }
            }
            '_' => {
                at = lowered(chars, at, depth, &mut out)?;
            }
            '&' => {
                // The cell separator of an array environment. Alignment
                // around a relation reads the same without it.
                out.push(' ');
                at += 1;
            }
            '{' => return None,
            '}' => {
                if array_depth != 0 {
                    return None;
                }
                return Some((out, at));
            }
            // Not equal is `\ne`, so a `!` tight against a value is a
            // factorial, and `4!=24` says what it equals.
            '!' if chars.get(at + 1) == Some(&'=') && out.ends_with(|c: char| c.is_alphanumeric() || matches!(c, ')' | '}')) => {
                out.push_str("! ");
                at += 1;
            }
            _ => {
                out.push(c);
                at += 1;
            }
        }
    }
    (array_depth == 0).then_some((out, at))
}

/// Whether the word a command spells as `piece` would run into the letter
/// before it and read as another name: `a\cos(x)` is a times a cosine, never
/// `acos(x)`, and `z\eta` is no `zeta`. Three pairs stay tight because they
/// already read right: a lone `x` and a function (`xln(2)`), a `d` and a
/// Greek letter (the differential `dtheta`), and a letter and a wrapped
/// single letter (`\mathrm{c}\mathrm{m}`, `\mathrm{d}x`).
fn joins_word(out: &str, chars: &[char], at: usize, piece: &str) -> bool {
    let before = out.trim_end_matches(|c: char| c.is_ascii_alphabetic());
    let word = &out[before.len()..];
    let letters = piece.chars().take_while(char::is_ascii_alphabetic).count();
    if word.is_empty() || letters == 0 {
        return false;
    }
    match command_token(chars, at) {
        Some((name, _)) if value_command(&name).is_some() => !word.ends_with('d'),
        Some((name, _)) if matches!(name.as_str(), "text" | "mathrm" | "operatorname") => letters > 1,
        _ => word != "x",
    }
}

/// Whether `out` ends with a bare integer (optionally signed, decimal
/// digits allowed in the run) that a following `\frac` would sit
/// against as a mixed number. A `_` or `^` before the run (after its
/// optional sign) means the digits are a script bound, not a whole
/// part, so the fraction is simply the next factor.
fn integer_whole_before_frac(out: &str) -> bool {
    let chars: Vec<char> = out.chars().collect();
    let mut at = chars.len();
    while at > 0 && matches!(chars[at - 1], ' ' | '\t') {
        at -= 1;
    }
    if at == 0 || !chars[at - 1].is_ascii_digit() {
        return false;
    }
    while at > 0 && (chars[at - 1].is_ascii_digit() || chars[at - 1] == '.') {
        at -= 1;
    }
    if at > 0 && matches!(chars[at - 1], '+' | '-') {
        at -= 1;
    }
    !(at > 0 && matches!(chars[at - 1], '_' | '^'))
}

/// Whether a spelled fraction is a rate such as `(dy)/(dx)`.
fn is_rate(piece: &str) -> bool {
    piece.trim_start_matches('(').starts_with('d') && piece.contains(")/(d")
}

/// Whether a stacked `\frac` needs outer parentheses because it is the
/// divisor of `/` or `÷`, even across unary `+`/`-` signs (`x / -\frac{2}{3}`).
fn fraction_needs_parens(out: &str) -> bool {
    let mut trimmed = out.trim_end();
    loop {
        if let Some(rest) = trimmed
            .strip_suffix('-')
            .or_else(|| trimmed.strip_suffix('+'))
            .or_else(|| trimmed.strip_suffix('−'))
        {
            trimmed = rest.trim_end();
            continue;
        }
        break;
    }
    trimmed.ends_with(['/', '÷'])
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FractionGap {
    /// Not followed by a fraction slash: safe to join digits.
    None,
    /// Clean proper integer fraction (`1/2`, `3/4`, `11/12`): keep space as a mixed number.
    Mixed,
    /// Thousands-grouped or ambiguous spaced fraction (`1\,000/2`, `1\,200/3`, `1 5/2`): refuse.
    Ambiguous,
}

/// Classifies a digit run after a gap (space or spacing command) to tell apart
/// a plain number (`1 000 = 1000`), an unambiguous proper mixed fraction
/// (`2 1/2`), and a thousands-spaced / improper / multi-gap fraction
/// (`1\,000/2`, `1\,200/3`, `1 000 000/2`) which must refuse rather than guess.
fn classify_fraction_after_gap(chars: &[char], start: usize) -> FractionGap {
    let mut at = start;
    let mut has_dot = false;
    let mut inner_gap = false;
    let mut num_start = start;
    let mut num_end = start;
    loop {
        match chars.get(at) {
            Some(c) if c.is_ascii_digit() => {
                at += 1;
                if !inner_gap && !has_dot {
                    num_end = at;
                }
            }
            Some('.') if chars.get(at + 1).is_some_and(|c| c.is_ascii_digit()) => {
                has_dot = true;
                at += 1;
            }
            _ => {
                let probe = spaces(chars, at);
                if probe > at && chars.get(probe).is_some_and(|c| c.is_ascii_digit()) {
                    inner_gap = true;
                    at = probe;
                    continue;
                }
                if chars.get(at) == Some(&'\\')
                    && matches!(chars.get(at + 1), Some(',' | ';' | ':' | '!' | ' '))
                {
                    let probe = spaces(chars, at + 2);
                    if chars.get(probe).is_some_and(|c| c.is_ascii_digit()) {
                        inner_gap = true;
                        at = probe;
                        continue;
                    }
                }
                break;
            }
        }
    }
    let slash_at = spaces(chars, at);
    let after_slash = if matches!(chars.get(slash_at), Some('/' | '÷')) {
        slash_at + 1
    } else if let Some((name, after)) = command_token(chars, slash_at) {
        if name == "div" {
            after
        } else {
            return FractionGap::None;
        }
    } else {
        return FractionGap::None;
    };
    // A slash follows the digit run. Only accept a clean proper integer
    // fraction whose numerator has 1-2 digits, no leading zero, and is
    // strictly smaller than its integer denominator; anything else (such as
    // `1\,000/2` or `1\,200/3`) is ambiguous with a thousands-grouped integer.
    if has_dot || inner_gap || num_end == num_start {
        return FractionGap::Ambiguous;
    }
    if chars[num_start] == '0' || num_end - num_start >= 3 {
        return FractionGap::Ambiguous;
    }
    let den_start = spaces(chars, after_slash);
    let mut den_end = den_start;
    while chars.get(den_end).is_some_and(|c| c.is_ascii_digit()) {
        den_end += 1;
    }
    if den_end == den_start || chars[den_start] == '0' || chars.get(den_end) == Some(&'.') {
        return FractionGap::Ambiguous;
    }
    let parse_u64 = |slice: &[char]| -> Option<u64> {
        let mut v = 0u64;
        for &c in slice {
            v = v.checked_mul(10)?.checked_add((c as u8 - b'0') as u64)?;
        }
        Some(v)
    };
    let (Some(num), Some(den)) = (
        parse_u64(&chars[num_start..num_end]),
        parse_u64(&chars[den_start..den_end]),
    ) else {
        return FractionGap::Ambiguous;
    };
    let _ = &mut num_start;
    if num > 0 && num < den {
        FractionGap::Mixed
    } else {
        FractionGap::Ambiguous
    }
}

/// Whether the single-character spacing command at `at` sits between two
/// digits: a digit already written and the next glyph after the command
/// and any spaces. Such spacing joins the digits, as plain spacing does.
fn spacing_joins_digits(chars: &[char], at: usize, out: &str) -> bool {
    if !matches!(chars.get(at + 1), Some(',' | ';' | ':' | '!' | ' ')) {
        return false;
    }
    let before = out
        .chars()
        .rev()
        .find(|prev| !matches!(prev, ' ' | '\t'))
        .is_some_and(|prev| prev.is_ascii_digit());
    let after = chars
        .get(spaces(chars, at + 2))
        .is_some_and(|next| next.is_ascii_digit());
    before && after
}

/// Whether the command at `at` opens (`Some(true)`) or closes
/// (`Some(false)`) an `array` environment, or is neither. The caller
/// tracks the balance; a stray close or an unclosed open refuses.
fn array_boundary(chars: &[char], at: usize) -> Option<bool> {
    let (name, after) = command_token(chars, at)?;
    if !matches!(name.as_str(), "begin" | "end") {
        return None;
    }
    let open = spaces(chars, after);
    let (raw, _) = argument(chars, open)?;
    let environment: String = raw.iter().collect();
    (environment.trim() == "array").then_some(name == "begin")
}

fn translate(chars: &[char], depth: usize) -> Option<String> {
    if depth > MAX_DEPTH {
        return None;
    }
    let (out, at) = scan(chars, 0, depth)?;
    (at == chars.len()).then_some(out)
}

/// The `{...}` argument starting at `open`, returned raw with the index
/// just past its closing brace. Braces nest; an unclosed group refuses.
fn argument(chars: &[char], open: usize) -> Option<(Vec<char>, usize)> {
    if chars.get(open) != Some(&'{') {
        return None;
    }
    let mut depth = 0usize;
    let mut at = open;
    while let Some(&c) = chars.get(at) {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return Some((chars[open + 1..at].to_vec(), at + 1));
                }
            }
            _ => {}
        }
        at += 1;
    }
    None
}

fn spaces(chars: &[char], mut at: usize) -> usize {
    while matches!(chars.get(at), Some(' ' | '\t')) {
        at += 1;
    }
    at
}

/// A backslash command with an alphabetic name, as `(name, after)`.
fn command_token(chars: &[char], at: usize) -> Option<(String, usize)> {
    if chars.get(at) != Some(&'\\') {
        return None;
    }
    let mut end = at + 1;
    while chars.get(end).is_some_and(|c| c.is_ascii_alphabetic()) {
        end += 1;
    }
    (end > at + 1).then(|| (chars[at + 1..end].iter().collect(), end))
}

/// Greek letter commands spell their name. The checker names no variable
/// but `x` (and `pi`/`inf`/`e`), so these stay plainly unsupported there.
const GREEK: &[&str] = &[
    "alpha", "beta", "gamma", "delta", "epsilon", "varepsilon", "zeta", "eta", "theta",
    "vartheta", "iota", "kappa", "lambda", "mu", "nu", "xi", "omicron", "rho", "varrho",
    "sigma", "varsigma", "tau", "upsilon", "phi", "varphi", "chi", "psi", "omega", "Gamma",
    "Delta", "Theta", "Lambda", "Xi", "Pi", "Sigma", "Upsilon", "Phi", "Psi", "Omega",
];

/// The typed spelling of a command that names a value on its own. Used
/// where one token must be read whole: after `^`, in a script, and as a
/// bare function argument.
fn value_command(name: &str) -> Option<String> {
    match name {
        "pi" => Some("pi".to_string()),
        "infty" => Some("inf".to_string()),
        "partial" => Some("∂".to_string()),
        _ if GREEK.contains(&name) => Some(name.to_string()),
        _ => None,
    }
}

/// The spelling of a braced superscript, from its `raw` contents and their
/// translated `exponent`. A raised circle is the degree sign and raised
/// primes (`f^{\prime\prime}`) are derivative marks, never a power; any
/// other exponent is the power `^(...)`. Its own function so the
/// recursive [`scan`] keeps a small stack frame.
fn raised(raw: &str, exponent: &str) -> String {
    if matches!(raw.trim(), "\\circ" | "\\degree") || exponent.trim() == "°" {
        return "°".to_string();
    }
    let marks: String = exponent.chars().filter(|c| !c.is_whitespace()).collect();
    if !marks.is_empty() && marks.chars().all(|c| c == '\'') {
        return marks;
    }
    format!("^({exponent})")
}

/// Spells the subscript at `chars[at]` onto `out` and returns the index past
/// it. A braced one longer than a name or a number keeps its braces, so
/// `a_{n-1}` never reads as `a_n - 1` and a slash never escapes onto the
/// baseline as a division. So does one with a digit straight after it
/// (`x_{1}2` is not `x_12`). Its own function for the same reason as
/// [`raised`].
fn lowered(chars: &[char], at: usize, depth: usize, out: &mut String) -> Option<usize> {
    let (content, next) = script_at(chars, at, depth)?;
    let braced = chars.get(spaces(chars, at + 1)) == Some(&'{');
    let one_name = content.trim().chars().all(char::is_alphanumeric);
    let digit_follows = chars.get(next).is_some_and(char::is_ascii_digit);
    if braced && (!one_name || digit_follows) {
        out.push_str(&format!("_{{{content}}}"));
    } else {
        out.push('_');
        out.push_str(&content);
    }
    Some(next)
}

/// One script at the `_` or `^` in `chars[marker]`: a braced group
/// translated whole, or one signed token (a letter, a digit, `π`, or a
/// value command). A second digit after a digit refuses, as after `^`
/// in [`scan`], because LaTeX binds only the first digit.
fn script_at(chars: &[char], marker: usize, depth: usize) -> Option<(String, usize)> {
    let start = spaces(chars, marker + 1);
    if chars.get(start) == Some(&'{') {
        let (raw, after) = argument(chars, start)?;
        let inner = translate(&raw, depth + 1)?;
        if inner.trim().is_empty() {
            return None;
        }
        return Some((inner, after));
    }
    let (sign, mut at) = match chars.get(start) {
        Some(&sign @ ('+' | '-')) => (sign.to_string(), start + 1),
        _ => (String::new(), start),
    };
    match chars.get(at) {
        Some(&c) if c.is_ascii_alphanumeric() || c == 'π' => {
            if c.is_ascii_digit() && chars.get(at + 1).is_some_and(|n| n.is_ascii_digit()) {
                return None;
            }
            at += 1;
            Some((format!("{sign}{c}"), at))
        }
        Some('\\') => {
            let (name, after) = command_token(chars, at)?;
            let value = value_command(&name)?;
            Some((format!("{sign}{value}"), after))
        }
        _ => None,
    }
}

/// The bracket token after `\left` or `\right` at `at`: one of
/// `( ) [ ] | { }`, with `\lvert`/`\rvert` read as `|`. An invisible
/// delimiter (`.`) refuses: its partner would be guessed.
fn bracket_at(chars: &[char], at: usize) -> Option<(String, usize)> {
    let at = spaces(chars, at);
    match chars.get(at) {
        Some(&c) if matches!(c, '(' | ')' | '[' | ']' | '|') => {
            Some((c.to_string(), at + 1))
        }
        Some('\\') => match chars.get(at + 1) {
            Some(&c) if matches!(c, '{' | '}') => Some((c.to_string(), at + 2)),
            _ => {
                let (name, after) = command_token(chars, at)?;
                matches!(name.as_str(), "lvert" | "rvert")
                    .then(|| ("|".to_string(), after))
            }
        },
        _ => None,
    }
}

/// The `(...)` group starting at `open`, returned raw with the index just
/// past its closing parenthesis. Parentheses nest.
fn paren_group(chars: &[char], open: usize) -> Option<(Vec<char>, usize)> {
    if chars.get(open) != Some(&'(') {
        return None;
    }
    let mut depth = 0i32;
    let mut at = open;
    while let Some(&c) = chars.get(at) {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some((chars[open + 1..at].to_vec(), at + 1));
                }
            }
            _ => {}
        }
        at += 1;
    }
    None
}

/// The `|...|` function argument starting at `open`, translated, with the
/// index just past its closing bar: the next one that no brace or
/// parenthesis holds. `|2|x|-3|` closes there too early, which what follows
/// that bar gives away, so anything but a clear boundary refuses.
fn bar_group(chars: &[char], open: usize, depth: usize) -> Option<(String, usize)> {
    let mut nested = 0i32;
    let close = chars[open + 1..].iter().position(|c| {
        match c {
            '{' | '(' => nested += 1,
            '}' | ')' => nested -= 1,
            _ => {}
        }
        *c == '|' && nested == 0
    })?;
    let close = open + 1 + close;
    let inner = translate(&chars[open + 1..close], depth + 1)?;
    (!inner.trim().is_empty() && at_boundary(chars, close + 1)).then(|| (format!("|{inner}|"), close + 1))
}

/// Whether a bare function argument that ends just before `at` is
/// finished there. A following `^`, `_`, letter, digit, `(`, or value
/// command would extend the argument in a way the glyphs do not bound,
/// so those refuse; a relation, a binary operator, a closing bracket,
/// or another function name ends it exactly.
fn at_boundary(chars: &[char], mut at: usize) -> bool {
    // Spacing commands (`\,`, `\;`, `\:`, `\!`, `\ `) are transparent, not
    // argument boundaries: `\sin x\,^2` and `\sin 2\,x` stay refused just
    // like `\sin x^2` and `\sin 2x`.
    loop {
        at = spaces(chars, at);
        if chars.get(at) == Some(&'\\')
            && matches!(chars.get(at + 1), Some(',' | ';' | ':' | '!' | ' '))
        {
            at += 2;
            continue;
        }
        break;
    }
    match chars.get(at) {
        None => true,
        // `/` is intentionally excluded: `\sin \pi/6` is ambiguous between
        // `sin(pi/6)` and `sin(pi)/6` and must refuse instead of guessing.
        Some(&('=' | '<' | '>' | ')' | ']' | ',' | ';' | ':' | '+' | '-' | '*' | '%' | '!' | '}')) => {
            true
        }
        Some('\\') => match command_token(chars, at) {
            // `\left` and `\div` are intentionally excluded: `\sin 2\left(x\right)`
            // and `\sin \pi \div 6` carry the same ambiguity as `\sin 2(x)` / `\sin \pi/6`.
            Some((name, _)) => matches!(
                name.as_str(),
                "cdot" | "times" | "pm" | "le" | "leq" | "ge" | "geq" | "ne"
                    | "neq" | "approx" | "to" | "rightarrow" | "right" | "sin" | "cos"
                    | "tan" | "sec" | "csc" | "cot" | "ln" | "log" | "exp" | "arcsin"
                    | "arccos" | "arctan"
            ),
            // Only explicit punctuation/delimiter/row-break commands end an argument.
            None => matches!(chars.get(at + 1), Some('%' | '}' | '\\')),
        },
        _ => false,
    }
}

/// One bare function argument token at `at`: a single letter or digit,
/// a value command, or a whole `\frac`/`\sqrt` whose own braces bound
/// it. Multi-token arguments must be parenthesized as written.
fn atom_at(chars: &[char], at: usize, depth: usize) -> Option<(String, usize)> {
    match chars.get(at) {
        Some(&c) if c.is_ascii_alphanumeric() || c == 'π' => {
            Some((c.to_string(), at + 1))
        }
        Some('\\') => {
            let (name, after) = command_token(chars, at)?;
            if matches!(name.as_str(), "frac" | "dfrac" | "sqrt") {
                command(chars, at, depth)
            } else {
                value_command(&name).map(|value| (value, after))
            }
        }
        _ => None,
    }
}

/// A `\left...\right` group used as a function argument, returned as
/// `(open, inner, close, after)` with the inside already translated.
fn left_group(chars: &[char], at: usize, depth: usize) -> Option<(String, String, String, usize)> {
    let (name, after) = command_token(chars, at)?;
    if name != "left" {
        return None;
    }
    let (open, content_start) = bracket_at(chars, after)?;
    let mut nested = 0usize;
    let mut at = content_start;
    while at < chars.len() {
        if chars[at] == '\\' {
            if let Some((token, after_token)) = command_token(chars, at) {
                match token.as_str() {
                    "left" => {
                        nested += 1;
                        at = after_token;
                        continue;
                    }
                    "right" if nested == 0 => {
                        let (close, after_close) = bracket_at(chars, after_token)?;
                        let inner = translate(&chars[content_start..at], depth + 1)?;
                        if inner.trim().is_empty() {
                            return None;
                        }
                        return Some((open, inner, close, after_close));
                    }
                    "right" => nested -= 1,
                    _ => {}
                }
            }
        }
        at += 1;
    }
    None
}

/// A function command (`\sin`, `\ln`, `\log_{b}`, ...) with the argument
/// as written. The typed grammar parenthesizes every argument, so a
/// parenthesized group, a braced group, a `\left..\right` group, or one
/// bare token or `|..|` group at a clear boundary becomes that argument;
/// anything else refuses. A `^` power between the name and the argument belongs to
/// the function (`\sin^{2}x` reads `sin(x)^(2)`), except `-1` on
/// `\sin`/`\cos`/`\tan`, which is the inverse name every reader means.
fn function_command(chars: &[char], end: usize, name: &str, depth: usize) -> Option<(String, usize)> {
    let mut typed = match name {
        "arcsin" => "asin",
        "arccos" => "acos",
        "arctan" => "atan",
        other => other,
    };
    let mut at = end;
    let mut base = None;
    let probe = spaces(chars, at);
    if chars.get(probe) == Some(&'_') {
        // Only `\log` takes a base; a subscript elsewhere is not this name.
        if name != "log" {
            return None;
        }
        let (value, next) = script_at(chars, probe, depth)?;
        base = Some(value);
        at = next;
    }
    let mut power = None;
    let probe = spaces(chars, at);
    if chars.get(probe) == Some(&'^') {
        if !matches!(
            name,
            "sin" | "cos" | "tan" | "sec" | "csc" | "cot" | "arcsin" | "arccos" | "arctan"
        ) {
            return None;
        }
        let (value, next) = script_at(chars, probe, depth)?;
        at = next;
        if value.trim() == "-1" {
            typed = match name {
                "sin" => "asin",
                "cos" => "acos",
                "tan" => "atan",
                _ => return None,
            };
        } else {
            power = Some(value);
        }
    }
    let probe = spaces(chars, at);
    let (argument_text, after) = match chars.get(probe) {
        Some(&'(') => {
            let (raw, after) = paren_group(chars, probe)?;
            let inner = translate(&raw, depth + 1)?;
            if inner.trim().is_empty() {
                return None;
            }
            (inner, after)
        }
        Some(&'{') => {
            let (raw, after) = argument(chars, probe)?;
            let inner = translate(&raw, depth + 1)?;
            if inner.trim().is_empty() {
                return None;
            }
            (inner, after)
        }
        Some('\\') if command_token(chars, probe).is_some_and(|(n, _)| n == "left") => {
            let (open, inner, close, after) = left_group(chars, probe, depth)?;
            // A parenthesized group is the argument itself; other
            // delimiters stay spelled inside the argument parentheses.
            let text = if open == "(" {
                inner
            } else {
                format!("{open}{inner}{close}")
            };
            (text, after)
        }
        Some('|') => bar_group(chars, probe, depth)?,
        _ => {
            let (atom, after) = atom_at(chars, probe, depth)?;
            if !at_boundary(chars, after) {
                return None;
            }
            (atom, after)
        }
    };
    let mut out = typed.to_string();
    if let Some(base) = base {
        out.push_str(&format!("_({base})"));
    }
    out.push('(');
    out.push_str(&argument_text);
    out.push(')');
    if let Some(power) = power {
        out.push_str(&format!("^({power})"));
    }
    Some((out, after))
}

/// The lower and upper scripts of `\int`, `\sum`, or `\prod` in either
/// written order; a repeated script refuses.
fn script_pair(
    chars: &[char],
    mut at: usize,
    depth: usize,
) -> Option<(Option<String>, Option<String>, usize)> {
    let (mut lower, mut upper) = (None, None);
    for _ in 0..2 {
        let probe = spaces(chars, at);
        match chars.get(probe) {
            Some('_') if lower.is_none() => {
                let (value, next) = script_at(chars, probe, depth)?;
                lower = Some(value);
                at = next;
            }
            Some('^') if upper.is_none() => {
                let (value, next) = script_at(chars, probe, depth)?;
                upper = Some(value);
                at = next;
            }
            Some('_') | Some('^') => return None,
            _ => break,
        }
    }
    // A third script after both bounds refuses too, instead of leaking
    // past this command into the output.
    if matches!(chars.get(spaces(chars, at)), Some('_' | '^')) {
        return None;
    }
    Some((lower, upper, at))
}

/// `\int` with its bounds spelled `int_lo^hi`, the form the integral
/// lanes read. A space follows when the integrand would otherwise glue
/// onto the bounds or onto the bare `int` name: the integral lanes
/// recognize the operator only at a word boundary, so a fraction
/// integrand written straight against `\int` (`\int\frac{1}{x}`)
/// separates by that space instead of falling out of the lane. A bound
/// holding a slash keeps its grouping in parentheses, so the bound
/// split on whitespace and `^` still reads the whole bound.
fn integral_command(chars: &[char], end: usize, depth: usize) -> Option<(String, usize)> {
    let (lower, upper, at) = script_pair(chars, end, depth)?;
    let mut out = "int".to_string();
    if let Some(lower) = &lower {
        let lower = lower.trim();
        // Integral lanes split `int_lo^hi body` on the first `^` and first
        // whitespace: refuse any lower bound containing `^` or internal
        // whitespace rather than letting them leak into the upper bound or
        // integrand.
        if lower.is_empty() || lower.contains('^') || lower.chars().any(char::is_whitespace) {
            return None;
        }
        out.push('_');
        if lower.contains('/') {
            out.push_str(&format!("({lower})"));
        } else {
            out.push_str(lower);
        }
    }
    if let Some(upper) = &upper {
        let upper = upper.trim();
        if upper.is_empty() || upper.chars().any(char::is_whitespace) {
            return None;
        }
        out.push('^');
        if upper.contains('/') {
            out.push_str(&format!("({upper})"));
        } else {
            out.push_str(upper);
        }
    }
    if chars
        .get(at)
        .is_some_and(|c| !matches!(c, ' ' | '\t' | '}'))
    {
        out.push(' ');
    }
    Some((out, at))
}

/// `\sum`/`\prod` with scripts spelled braced, as the series lane reads
/// a sum. No lane reads a product yet, so that spelling stays grey.
fn sum_like_command(chars: &[char], end: usize, name: &str, depth: usize) -> Option<(String, usize)> {
    let (lower, upper, at) = script_pair(chars, end, depth)?;
    let mut out = name.to_string();
    if let Some(lower) = &lower {
        out.push_str(&format!("_{{{lower}}}"));
    }
    if let Some(upper) = &upper {
        out.push_str(&format!("^{{{upper}}}"));
    }
    Some((out, at))
}

/// A one-sided-limit suffix (`^+`, `^-`, `^{+}`, `^{-}`) at the end of
/// a raw subscript, as `(start of the suffix, sign)`.
fn trailing_side(raw: &[char]) -> Option<(usize, char)> {
    let mut end = raw.len();
    while end > 0 && matches!(raw[end - 1], ' ' | '\t') {
        end -= 1;
    }
    if end >= 4
        && raw[end - 4] == '^'
        && raw[end - 3] == '{'
        && matches!(raw[end - 2], '+' | '-')
        && raw[end - 1] == '}'
    {
        return Some((end - 4, raw[end - 2]));
    }
    if end >= 2 && raw[end - 2] == '^' && matches!(raw[end - 1], '+' | '-') {
        return Some((end - 2, raw[end - 1]));
    }
    None
}

/// The same one-sided suffix written just after a `\lim` subscript, as
/// `(sign, width)`.
fn following_side(chars: &[char], at: usize) -> Option<(char, usize)> {
    if chars.get(at) != Some(&'^') {
        return None;
    }
    match chars.get(at + 1) {
        Some(&sign @ ('+' | '-')) => Some((sign, 2)),
        Some('{') if matches!(chars.get(at + 2), Some('+' | '-')) && chars.get(at + 3) == Some(&'}') => {
            Some((chars[at + 2], 4))
        }
        _ => None,
    }
}

/// `\lim` with a braced subscript spelled `lim_{...}`. The one-sided
/// suffix stays inside the braces, where the limit lane reads it.
fn limit_command(chars: &[char], end: usize, depth: usize) -> Option<(String, usize)> {
    let probe = spaces(chars, end);
    if chars.get(probe) != Some(&'_') {
        return Some(("lim".to_string(), end));
    }
    let open = spaces(chars, probe + 1);
    if chars.get(open) != Some(&'{') {
        // An unbraced target token flows through the plain subscript
        // spelling, which the limit lane also reads.
        return Some(("lim".to_string(), end));
    }
    let (raw, after_braced) = argument(chars, open)?;
    let (body, mut side) = match trailing_side(&raw) {
        Some((start, sign)) => (&raw[..start], Some(sign)),
        None => (&raw[..], None),
    };
    let mut translated = translate(body, depth + 1)?;
    if translated.trim().is_empty() {
        return None;
    }
    let mut at = after_braced;
    let probe = spaces(chars, at);
    if let Some((sign, width)) = following_side(chars, probe) {
        if side.is_some() {
            return None;
        }
        side = Some(sign);
        at = probe + width;
    }
    if let Some(sign) = side {
        translated.push('^');
        translated.push(sign);
    }
    Some((format!("lim_{{{translated}}}"), at))
}

fn frac_command(chars: &[char], end: usize, depth: usize) -> Option<(String, usize)> {
    let open = spaces(chars, end);
    if chars.get(open) != Some(&'{') {
        return None;
    }
    let (numerator, after) = argument(chars, open)?;
    let open = spaces(chars, after);
    if chars.get(open) != Some(&'{') {
        return None;
    }
    let (denominator, after) = argument(chars, open)?;
    let numerator = translate(&numerator, depth + 1)?;
    let denominator = translate(&denominator, depth + 1)?;
    if numerator.trim().is_empty() || denominator.trim().is_empty() {
        return None;
    }
    // The derivative operator is one typed spelling, not a quotient of
    // two letters; spaces inside `dx` change nothing.
    let compact = |text: &str| {
        text.chars()
            .filter(|c| !matches!(c, ' ' | '\t'))
            .collect::<String>()
    };
    if compact(&numerator) == "d" && compact(&denominator) == "dx" {
        return Some(("((d)/(dx)) ".to_string(), after));
    }
    // A script or tight postfix after `\frac` binds to the whole
    // fraction in LaTeX (`\frac{x}{2}^2` is `(x/2)^2`), while the plain
    // `(num)/(den)` spelling would hand the script to the denominator
    // factor alone. Group only then, so an unpowered fraction keeps
    // its plain spelling.
    let postfixed = fraction_postfixed(chars, after);
    // The one special limit spells `sin(x)/x`, the exact body the limit
    // lane's special case reads; `(sin(x))/(x)` is the same quotient but
    // reaches no lane. A postfix still groups the whole quotient.
    if compact(&numerator) == "sin(x)" && compact(&denominator) == "x" {
        return Some((
            if postfixed {
                "(sin(x)/x)".to_string()
            } else {
                "sin(x)/x".to_string()
            },
            after,
        ));
    }
    if postfixed {
        Some((format!("(({numerator})/({denominator}))"), after))
    } else {
        Some((format!("({numerator})/({denominator})"), after))
    }
}

/// Whether a script or tight postfix at `at` would bind to the last
/// factor of a fraction spelled `(num)/(den)` instead of to the whole
/// fraction: a `^` or `_` script, a prime, a factorial or percent mark,
/// a Unicode script digit, or `\prime`.
fn fraction_postfixed(chars: &[char], at: usize) -> bool {
    let at = spaces(chars, at);
    match chars.get(at) {
        Some('^' | '_' | '\'' | '%' | '!') => true,
        Some(c) if "⁰¹²³⁴⁵⁶⁷⁸⁹₀₁₂₃₄₅₆₇₈₉′".contains(*c) => true,
        Some('\\') => command_token(chars, at).is_some_and(|(name, _)| name == "prime"),
        _ => false,
    }
}

fn sqrt_command(chars: &[char], end: usize, depth: usize) -> Option<(String, usize)> {
    let mut at = spaces(chars, end);
    let mut index = None;
    if chars.get(at) == Some(&'[') {
        let mut close = at + 1;
        while chars.get(close).is_some_and(|c| *c != ']') {
            close += 1;
        }
        if chars.get(close) != Some(&']') {
            return None;
        }
        let value = translate(&chars[at + 1..close], depth + 1)?;
        if value.trim().is_empty() {
            return None;
        }
        index = Some(value);
        at = close + 1;
    }
    let open = spaces(chars, at);
    if chars.get(open) != Some(&'{') {
        return None;
    }
    let (radicand, after) = argument(chars, open)?;
    let radicand = translate(&radicand, depth + 1)?;
    if radicand.trim().is_empty() {
        return None;
    }
    match index {
        None => Some((format!("sqrt({radicand})"), after)),
        Some(ref value) if value.trim() == "2" => {
            Some((format!("sqrt({radicand})"), after))
        }
        Some(value) => Some((format!("sqrt[{value}]({radicand})"), after)),
    }
}

fn binom_command(chars: &[char], end: usize, depth: usize) -> Option<(String, usize)> {
    let open = spaces(chars, end);
    if chars.get(open) != Some(&'{') {
        return None;
    }
    let (top, after) = argument(chars, open)?;
    let open = spaces(chars, after);
    if chars.get(open) != Some(&'{') {
        return None;
    }
    let (bottom, after) = argument(chars, open)?;
    let top = translate(&top, depth + 1)?;
    let bottom = translate(&bottom, depth + 1)?;
    if top.trim().is_empty() || bottom.trim().is_empty() {
        return None;
    }
    Some((format!("binom({top},{bottom})"), after))
}

/// One backslash command at `at`, as `(spelling, after)`. A name with no
/// entry and no value spelling refuses the whole line.
///
/// Single-character commands are spacing (`\,`, `\;`, `\!`, `\ `, `\:`
/// spelled as one space, escaped characters spelled plainly, and `\\`
/// (an array row break) spelled `;`, which no lane reads as anything
/// but a refusal.
fn command(chars: &[char], at: usize, depth: usize) -> Option<(String, usize)> {
    let mut end = at + 1;
    while chars.get(end).is_some_and(|c| c.is_ascii_alphabetic()) {
        end += 1;
    }
    if end == at + 1 {
        let escaped = *chars.get(end)?;
        return match escaped {
            ',' | ';' | '!' | ' ' | ':' => Some((" ".to_string(), spaces(chars, end + 1))),
            '{' => Some(("{".to_string(), end + 1)),
            '}' => Some(("}".to_string(), end + 1)),
            '%' => Some(("%".to_string(), end + 1)),
            '&' => Some(("&".to_string(), end + 1)),
            '_' => Some(("_".to_string(), end + 1)),
            '\\' => Some((";".to_string(), end + 1)),
            _ => None,
        };
    }
    let name: String = chars[at + 1..end].iter().collect();
    match name.as_str() {
        "frac" | "dfrac" => frac_command(chars, end, depth),
        "sqrt" => sqrt_command(chars, end, depth),
        "binom" => binom_command(chars, end, depth),
        "int" => integral_command(chars, end, depth),
        "iint" => Some(("iint".to_string(), end)),
        "lim" => limit_command(chars, end, depth),
        "sum" => sum_like_command(chars, end, "sum", depth),
        "prod" => sum_like_command(chars, end, "prod", depth),
        "sin" | "cos" | "tan" | "sec" | "csc" | "cot" | "arcsin" | "arccos" | "arctan"
        | "ln" | "log" | "exp" => function_command(chars, end, &name, depth),
        "left" | "right" => bracket_at(chars, end),
        "lvert" | "rvert" => Some(("|".to_string(), end)),
        "mathrm" | "operatorname" | "text" => {
            let mut open = spaces(chars, end);
            if name == "operatorname" && chars.get(open) == Some(&'*') {
                open = spaces(chars, open + 1);
            }
            if chars.get(open) != Some(&'{') {
                return None;
            }
            let (raw, after) = argument(chars, open)?;
            let inner = wrapper_words(&name, &raw)?;
            Some((inner, after))
        }
        "begin" | "end" => {
            let open = spaces(chars, end);
            if chars.get(open) != Some(&'{') {
                return None;
            }
            let (raw, after) = argument(chars, open)?;
            let environment: String = raw.iter().collect();
            if environment.trim() != "array" {
                return None;
            }
            if name == "end" {
                return Some((String::new(), after));
            }
            // The column specification is alignment, not meaning.
            let open = spaces(chars, after);
            if chars.get(open) != Some(&'{') {
                return None;
            }
            let (specification, after) = argument(chars, open)?;
            if specification.iter().all(|c| matches!(c, ' ' | '\t')) {
                return None;
            }
            Some((String::new(), after))
        }
        "cdot" | "times" => Some(("*".to_string(), spaces(chars, end))),
        "div" => Some(("/".to_string(), spaces(chars, end))),
        "le" | "leq" => Some(("<=".to_string(), spaces(chars, end))),
        "ge" | "geq" => Some((">=".to_string(), spaces(chars, end))),
        "ne" | "neq" => Some(("≠".to_string(), spaces(chars, end))),
        "approx" => Some(("≈".to_string(), spaces(chars, end))),
        "pm" => Some(("±".to_string(), spaces(chars, end))),
        "to" | "rightarrow" => Some(("->".to_string(), spaces(chars, end))),
        "quad" => Some((" ".to_string(), spaces(chars, end))),
        "degree" => Some(("°".to_string(), end)),
        "circ" => Some(("∘".to_string(), end)),
        "prime" => Some(("'".to_string(), end)),
        _ => value_command(&name).map(|value| (value, end)),
    }
}

/// The bare spelling of a wrapper group (`\text`, `\mathrm`,
/// `\operatorname`) holding `raw`, or `None` unless the contents are
/// words only: letters, digits, spaces, and plain punctuation no checker
/// lane reads as syntax (`.` `,` `?` `"`). `/` is allowed only in
/// `\mathrm`, where it joins compound units such as `m/s`; either way a
/// backslash, brace, script, relation, or bracket refuses, so wrapper
/// contents can never inject checker syntax.
fn wrapper_words(name: &str, raw: &[char]) -> Option<String> {
    if raw.iter().all(|c| matches!(c, ' ' | '\t')) {
        return None;
    }
    for &c in raw {
        let ok = c.is_alphabetic()
            || c.is_ascii_digit()
            || matches!(c, ' ' | '\t' | '.' | ',' | '?' | '"')
            || (name == "mathrm" && c == '/');
        if !ok {
            return None;
        }
    }
    let text: String = raw.iter().collect();
    // A reader has no token for a space, so `x=2\text{or}x=3` is the
    // joining word, not letters glued to both equations.
    Some(match text.trim() {
        word @ ("or" | "and") => format!(" {word} "),
        _ => text,
    })
}

/// The index of the `{` opening a wrapper group whose command starts at
/// `at`, mirroring how [`command`] reads `\text`/`\mathrm`/`\operatorname`
/// (with the starred form for `\operatorname`).
fn wrapper_brace_at(chars: &[char], at: usize) -> Option<usize> {
    let (name, after) = command_token(chars, at)?;
    if !matches!(name.as_str(), "text" | "mathrm" | "operatorname") {
        return None;
    }
    let mut open = spaces(chars, after);
    if name == "operatorname" && chars.get(open) == Some(&'*') {
        open = spaces(chars, open + 1);
    }
    (chars.get(open) == Some(&'{')).then_some(open)
}

/// Joins digits separated only by spaces, as a reader may report one
/// number in several glyphs, in a single pass. A space run is dropped
/// only between two digits; a gap inside a word or between tokens is
/// left alone. Spaces inside a wrapper group are meaning and are never
/// joined. This runs before the `latex` walk so a spaced exponent still
/// reads as written numbers. A spaced digit run ending at a fraction
/// slash is a mixed number, so its spacing is kept instead of joining
/// (`2 1/2` reads as a mixed number, never `21/2`).
fn join_digit_gaps(text: &str) -> Option<String> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    let mut last: Option<char> = None;
    let mut pending = String::new();
    let mut wrapper_brace: Option<usize> = None;
    let mut wrapper_depth = 0usize;
    let mut at = 0usize;
    while at < chars.len() {
        let c = chars[at];
        let idx = at;
        if wrapper_depth > 0 {
            out.push(c);
            match c {
                '{' => wrapper_depth += 1,
                '}' => wrapper_depth -= 1,
                _ => {}
            }
            if !matches!(c, ' ' | '\t') {
                last = Some(c);
            }
            at += 1;
            continue;
        }
        if matches!(c, ' ' | '\t') {
            pending.push(c);
            at += 1;
            continue;
        }
        let digit_gap =
            !pending.is_empty() && last.is_some_and(|prev| prev.is_ascii_digit()) && c.is_ascii_digit();
        if digit_gap {
            match classify_fraction_after_gap(&chars, at) {
                FractionGap::None => {}
                FractionGap::Mixed => {
                    // A spaced digit run ending at a proper fraction slash is a
                    // mixed number, so keep the spacing (`2 1/2`, never `21/2`).
                    out.push_str(&pending);
                    pending.clear();
                    out.push(c);
                    last = Some(c);
                    at += 1;
                    continue;
                }
                FractionGap::Ambiguous => return None,
            }
        }
        if !digit_gap {
            out.push_str(&pending);
        }
        pending.clear();
        out.push(c);
        last = Some(c);
        at += 1;
        if wrapper_brace == Some(idx) {
            wrapper_depth = 1;
            wrapper_brace = None;
        } else if c == '\\' {
            wrapper_brace = wrapper_brace_at(&chars, idx);
        }
    }
    out.push_str(&pending);
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::math::{check_step, GivenScope, Step, StepError};

    fn line(text: &str) -> Option<String> {
        canonical(crate::reader::TextFormat::Latex, text)
    }

    fn canon(text: &str) -> String {
        line(text).unwrap_or_else(|| panic!("{text:?} must translate"))
    }

    /// The full path for one lane claim: both reader lines translate to
    /// the expected canonical text, and the checker answers `expected`
    /// for that pair (`Step::Right` or a `Wrong` counterexample).
    fn verdict(
        previous_latex: &str,
        previous_canon: &str,
        current_latex: &str,
        current_canon: &str,
        expected: &str,
    ) -> Step {
        let previous = canon(previous_latex);
        assert_eq!(previous, previous_canon, "canonical previous: {previous_latex}");
        let current = canon(current_latex);
        assert_eq!(current, current_canon, "canonical current: {current_latex}");
        let step = check_step(&previous, &current);
        match expected {
            "right" => assert_eq!(step, Step::Right, "{previous} -> {current}"),
            "wrong" => assert!(
                matches!(step, Step::Wrong { .. }),
                "{previous} -> {current}: {step:?}"
            ),
            "incomplete" => assert_eq!(
                step,
                Step::Unsupported(StepError::IncompleteSolutions),
                "{previous} -> {current}"
            ),
            _ => panic!("unknown verdict kind {expected}"),
        }
        step
    }

    #[test]
    fn an_exact_line_is_only_trimmed_never_rewritten() {
        let exact = crate::reader::TextFormat::Exact;
        assert_eq!(canonical(exact, " 2x + 6 = 14 "), Some("2x + 6 = 14".into()));
        // Digit-gap joining belongs to the `latex` declaration alone.
        assert_eq!(canonical(exact, "2 5"), Some("2 5".into()));
        assert_eq!(canonical(exact, "x = 3"), Some("x = 3".into()));
        assert_eq!(canonical(exact, "   "), None);
        assert_eq!(canonical(exact, "x=1\nx=2"), None);
        assert_eq!(canon("2 5=25"), "25=25");
    }

    #[test]
    fn latex_literals_pass_through_beside_commands() {
        assert_eq!(canon("x+2"), "x+2");
        assert_eq!(canon("2\\times x"), "2*x");
        assert_eq!(canon("2\\cdot x\\div 2"), "2*x/2");
        assert_eq!(canon("x\\le 4"), "x<=4");
        assert_eq!(canon("x\\geq 4"), "x>=4");
        assert_eq!(canon("x\\ne 4"), "x≠4");
        assert_eq!(canon("x\\approx 0.333"), "x≈0.333");
        assert_eq!(canon("\\pi x"), "pi x");
        assert_eq!(canon("12.5%"), "12.5%");
        assert_eq!(canon("x^{2}"), "x^(2)");
        assert_eq!(canon("x^2"), "x^2");
        assert_eq!(canon("90^\\circ"), "90°");
        assert_eq!(canon("90^{\\circ}"), "90°");
        assert_eq!(canon("90\\degree"), "90°");
        assert_eq!(canon("f'(x)"), "f'(x)");
        assert_eq!(canon("f\\prime(x)"), "f'(x)");
        assert_eq!(canon("f^{\\prime}(x)"), "f'(x)");
        assert_eq!(canon("f^\\prime(x)"), "f'(x)");
        assert_eq!(canon("f^{\\prime\\prime}(x)"), "f''(x)");
        assert_eq!(canon("f^{\\prime \\prime \\prime}(x)"), "f'''(x)");
        assert_eq!(canon("f^{\\prime2}"), "f^('2)");
        assert_eq!(canon("\\left|x-1\\right|"), "|x-1|");
        assert_eq!(canon("\\lvert x\\rvert"), "| x|");
        assert_eq!(canon("\\left[0,3\\right]"), "[0,3]");
        assert_eq!(canon("a\\,b\\;c\\quad d"), "a b c d");
        assert_eq!(canon("\\mathrm{cm}"), "cm");
        assert_eq!(canon("\\operatorname{sin}(x)"), "sin(x)");
        assert_eq!(canon("x_{1}"), "x_1");
        assert_eq!(canon("x=3\\text{and}y=2"), "x=3 and y=2");
    }

    #[test]
    fn fractions_and_roots_need_explicit_brace_arguments() {
        assert_eq!(canon("\\frac{1}{2}"), "(1)/(2)");
        assert_eq!(canon("\\dfrac{1}{2}"), "(1)/(2)");
        assert_eq!(canon("\\frac{x+1}{2}"), "(x+1)/(2)");
        assert_eq!(canon("\\sqrt{x+1}"), "sqrt(x+1)");
        assert_eq!(canon("\\sqrt[2]{x}"), "sqrt(x)");
        assert_eq!(canon("\\sqrt[3]{x}"), "sqrt[3](x)");
        assert_eq!(canon("\\frac{d}{dx}(x^2)"), "((d)/(dx)) (x^2)");
        for refused in [
            "\\frac12",
            "\\dfrac12",
            "\\frac{1}",
            "\\frac{}{2}",
            "\\frac{1}{}",
            "\\sqrt x",
            "\\sqrt{}",
            "\\sqrt[3]x",
        ] {
            assert_eq!(line(refused), None, "{refused}");
        }
    }

    #[test]
    fn unknown_or_dropped_parts_refuse_the_whole_line() {
        for refused in [
            "x=3}",
            "{x=3",
            "\\frac{1}{2",
            "\\frac{1}{2}x=3\\",
            "\\sqrt x",
            "\\cdots",
            "\\foo=1",
            "\\bar{x}=1",
            "x^{}",
            "\\frac{\\alpha}{}",
        ] {
            assert_eq!(line(refused), None, "{refused}");
        }
        // A trailing spacing command is dropped by the edge trim; the
        // line itself still translates.
        assert_eq!(canon("x=1\\,"), "x=1");
    }

    #[test]
    fn ambiguous_bare_arguments_and_digit_runs_refuse() {
        for refused in [
            "\\sin x^2",
            "\\sin 2x",
            "\\sin 12",
            "\\sin x\\pi",
            "\\sin x y",
            "\\sin^{2}x^2",
            "\\sin^2 x^3",
            "\\ln 2x",
            "\\sec^{-1}(x)",
            "\\ln_{2}(x)",
            "x_12=3",
            "2^12=4096",
            "1\\frac{1}{2}=\\frac{3}{2}",
            "1 \\frac{1}{2}",
            "\\left. x \\right)",
        ] {
            assert_eq!(line(refused), None, "{refused}");
        }
    }

    #[test]
    fn functions_parenthesize_their_argument_as_written() {
        assert_eq!(canon("\\sin(x)"), "sin(x)");
        assert_eq!(canon("\\sin x"), "sin(x)");
        assert_eq!(canon("\\sin x + 1"), "sin(x) + 1");
        assert_eq!(canon("\\sin\\frac{\\pi}{6}"), "sin((pi)/(6))");
        assert_eq!(canon("\\sin\\left(\\frac{\\pi}{6}\\right)"), "sin((pi)/(6))");
        assert_eq!(canon("\\sin{x}"), "sin(x)");
        assert_eq!(canon("\\sin^{2}x"), "sin(x)^(2)");
        assert_eq!(canon("\\sin^{2}(x)"), "sin(x)^(2)");
        assert_eq!(canon("\\sin^{-1}(x)"), "asin(x)");
        assert_eq!(canon("\\arcsin(x)"), "asin(x)");
        assert_eq!(canon("\\arctan x"), "atan(x)");
        assert_eq!(canon("\\ln(x)"), "ln(x)");
        assert_eq!(canon("\\ln x"), "ln(x)");
        assert_eq!(canon("\\log_{2}(8)"), "log_(2)(8)");
        assert_eq!(canon("\\log_2(8)"), "log_(2)(8)");
        assert_eq!(canon("\\log_2 x"), "log_(2)(x)");
        assert_eq!(canon("\\log(x)"), "log(x)");
        assert_eq!(canon("\\exp(x)"), "exp(x)");
        assert_eq!(canon("\\tan\\theta"), "tan(theta)");
    }

    #[test]
    fn a_letter_before_a_command_stays_its_own_factor() {
        // Never `asin`, `acos` or `atan`, the inverse names.
        assert_eq!(canon("\\frac{d}{dx}(a\\sin(x))=a\\cos(x)"), "((d)/(dx)) (a sin(x))=a cos(x)");
        assert_eq!(canon("ka\\tan x"), "ka tan(x)");
        assert_eq!(canon("a\\operatorname{sin}(x)"), "a sin(x)");
        assert_eq!(canon("\\pi\\sqrt{4}=2\\pi"), "pi sqrt(4)=2pi");
        assert_eq!(canon("z\\eta"), "z eta");
        // What already reads right stays tight.
        assert_eq!(canon("\\arcsin(x)+x\\sin(x)"), "asin(x)+xsin(x)");
        assert_eq!(canon("\\int\\sin(\\theta)\\,d\\theta"), "int sin(theta) dtheta");
        assert_eq!(canon("5\\mathrm{c}\\mathrm{m}"), "5cm");
    }

    #[test]
    fn bars_after_a_function_name_are_its_argument() {
        assert_eq!(canon("\\int\\frac{1}{x}dx=\\ln|x|+C"), "int (1)/(x)dx=ln(|x|)+C");
        assert_eq!(canon("2\\ln|\\cos x|"), "2ln(|cos(x)|)");
        assert_eq!(canon("\\frac{\\ln|x-1|}{2}"), "(ln(|x-1|))/(2)");
        // Which bar closes, or what a script raises, is not written down.
        for refused in ["\\ln|2|x|-3|", "\\ln||x|-3|", "\\ln|x|^2", "\\ln|x|y", "\\ln|x", "\\ln||"] {
            assert_eq!(line(refused), None, "{refused}");
        }
    }

    #[test]
    fn a_longer_subscript_keeps_its_braces() {
        assert_eq!(canon("a_{n}=a_{n-1}+3"), "a_n=a_{n-1}+3");
        assert_eq!(canon("a_{n-1}^{2}"), "a_{n-1}^(2)");
        assert_eq!(canon("x_{1}2"), "x_{1}2");
        assert_eq!(canon("x_{12}+x_{1}y"), "x_12+x_1y");
    }

    #[test]
    fn calculus_scripts_spell_the_typed_lane_forms() {
        assert_eq!(canon("\\lim_{x\\to2}(3x+1)=7"), "lim_{x->2}(3x+1)=7");
        assert_eq!(canon("\\lim_{x\\to2^+}f(x)"), "lim_{x->2^+}f(x)");
        assert_eq!(canon("\\lim_{x\\to2^{-}}f(x)"), "lim_{x->2^-}f(x)");
        assert_eq!(canon("\\lim_{x\\to2}^{+}f(x)"), "lim_{x->2^+}f(x)");
        assert_eq!(canon("\\lim_{x\\to\\infty}\\frac{1}{x}=0"), "lim_{x->inf}(1)/(x)=0");
        assert_eq!(canon("\\int_{0}^{1}x^{2}\\,dx"), "int_0^1 x^(2) dx");
        assert_eq!(canon("\\int_0^1 x^2\\,dx"), "int_0^1 x^2 dx");
        assert_eq!(canon("\\int x\\,dx"), "int x dx");
        assert_eq!(canon("\\int_{1}^{\\infty}\\frac{1}{x^{2}}\\,dx=1"), "int_1^inf (1)/(x^(2)) dx=1");
        assert_eq!(canon("\\sum_{n=1}^{5}n=15"), "sum_{n=1}^{5}n=15");
        assert_eq!(canon("\\sum_{n=1}^5 n"), "sum_{n=1}^{5} n");
        assert_eq!(canon("\\sum_{n=1}^{\\infty}\\frac{1}{2^{n}}=1"), "sum_{n=1}^{inf}(1)/(2^(n))=1");
        assert_eq!(canon("\\prod_{n=1}^{5}n"), "prod_{n=1}^{5}n");
        assert_eq!(canon("\\iint_{0}^{1}x\\,dx\\,dy=1"), "iint_0^(1)x dx dy=1");
    }

    #[test]
    fn words_wrappers_and_arrays_keep_their_written_shape() {
        assert_eq!(
            canon("\\sin x=\\frac{1}{2}\\text{ for }0\\le x\\le2\\pi"),
            "sin(x)=(1)/(2) for 0<=x<=2pi"
        );
        assert_eq!(canon("\\binom{n}{k}"), "binom(n,k)");
        assert_eq!(canon("\\begin{array}{c}x=1\\\\y=2\\end{array}"), "x=1;y=2");
        assert_eq!(canon("\\begin{array}{c}x=1\\end{array}"), "x=1");
        assert_eq!(canon("\\theta=1"), "theta=1");
        assert_eq!(canon("x=1\\pm2"), "x=1±2");
        assert_eq!(canon("\\frac{\\partial}{\\partial x}"), "(∂)/(∂ x)");
        for refused in ["\\begin{matrix}x\\end{matrix}", "\\mathrm{}", "\\text{}"] {
            assert_eq!(line(refused), None, "{refused}");
        }
    }

    #[test]
    fn a_factorial_before_an_equals_sign_is_not_a_not_equal() {
        assert_eq!(canon("4!=24"), "4! =24");
        assert_eq!(canon("(n-1)!=n!"), "(n-1)! =n!");
        assert_eq!(canon("\\frac{4}{2}!=2"), "((4)/(2))! =2");
        verdict("0!=1", "0! =1", "4!=24", "4! =24", "right");
        verdict("0!=1", "0! =1", "4!=16", "4! =16", "wrong");
        // Not equal keeps its own sign.
        assert_eq!(canon("x\\ne2"), "x≠2");
        assert_eq!(canon("3!\\neq9"), "3!≠9");
        assert_eq!(canon("x != 2"), "x != 2");
    }

    #[test]
    fn a_rate_after_a_letter_is_a_factor() {
        assert_eq!(canon("2x+2y\\frac{dy}{dx}=0"), "2x+2y (dy)/(dx)=0");
        assert_eq!(canon("2\\pi r\\frac{dr}{dt}"), "2pi r (dr)/(dt)");
        // Any other fraction reads as it did.
        assert_eq!(canon("y^{2}\\frac{dy}{dx}+x\\frac{1}{2}"), "y^(2)(dy)/(dx)+x(1)/(2)");
    }

    /// F1 witness: a power after `\frac` belongs to the whole fraction in
    /// LaTeX, so the transcript groups it before the script. An unpowered
    /// fraction keeps its plain `(num)/(den)` spelling, and the derivative
    /// operator keeps its special spelling above.
    #[test]
    fn powered_fractions_group_the_whole_fraction() {
        assert_eq!(canon("\\frac{x}{2}"), "(x)/(2)");
        assert_eq!(canon("\\frac{x}{2}^2"), "((x)/(2))^2");
        assert_eq!(canon("\\frac{x}{2}^{2}"), "((x)/(2))^(2)");
        assert_eq!(canon("\\frac{x+1}{2}^{2}"), "((x+1)/(2))^(2)");
        assert_eq!(canon("\\frac{x}{2}_1"), "((x)/(2))_1");
        assert_eq!(canon("\\frac{x}{2}!"), "((x)/(2))!");
        assert_eq!(canon("\\frac{d}{dx}(x^2)"), "((d)/(dx)) (x^2)");
        // The false verdict this prevents: `(x)/(2)^2` read as `x/4`.
        verdict("\\frac{x}{2}^2", "((x)/(2))^2", "\\frac{x}{4}", "(x)/(4)", "wrong");
        verdict(
            "\\frac{x}{2}^2",
            "((x)/(2))^2",
            "\\frac{x^{2}}{4}",
            "(x^(2))/(4)",
            "right",
        );
        verdict(
            "\\frac{x}{2}^{2}",
            "((x)/(2))^(2)",
            "\\frac{x^{2}}{4}",
            "(x^(2))/(4)",
            "right",
        );
        // A fraction in a subscript keeps its grouping in the spelling:
        // the slash must not escape the script onto the baseline.
        assert_eq!(canon("x_{\\frac{1}{2}}"), "x_{(1)/(2)}");
        assert_eq!(canon("x_{1}"), "x_1");
    }

    #[test]
    fn a_stacked_fraction_used_as_a_divisor_stays_one_operand() {
        for divisor in ["/", "\\div", "÷"] {
            let written = format!("x {divisor} \\frac{{2}}{{3}}");
            let current = canon(&written);
            assert_eq!(check_step(&current, "3x/2"), Step::Right, "{written}: {current}");
            assert!(matches!(check_step(&current, "x/6"), Step::Wrong { .. }), "{written}: {current}");
        }
    }

    /// F2 witness: a spaced digit run followed by a fraction slash is a
    /// mixed number (`2 1/2` is two and a half), never the joined product
    /// `21/2`. The spacing is kept, so the checker reads the whole value.
    /// A letter before a fraction is not a mixed number, and a braced
    /// `\frac` stays ambiguous.
    #[test]
    fn mixed_numbers_keep_the_whole_and_the_fraction_apart() {
        assert_eq!(canon("x=2 1/2"), "x=2 1/2");
        assert_eq!(canon("x=2\\,1/2"), "x=2 1/2");
        assert_eq!(canon("x=2 1\\div 2"), "x=2 1/2");
        assert_eq!(canon("x=-2 1/2"), "x=-2 1/2");
        // Spaced digits with no following fraction still join.
        assert_eq!(canon("x=2 1"), "x=21");
        assert_eq!(canon("1 000=1000"), "1000=1000");
        // The checker reads the mixed number as one value, never `21/2`.
        verdict("x=2 1/2", "x=2 1/2", "x=5/2", "x=5/2", "right");
        assert!(matches!(
            check_step("x=2 1/2", "x=21/2"),
            Step::Wrong { .. }
        ));
        // A letter before the fraction is not a whole part.
        assert_eq!(crate::math::parse("x 1/2"), Err(crate::math::ParseError::Unexpected('1')));
        // An integer against a braced fraction is still ambiguous.
        assert_eq!(line("x=2\\frac{1}{2}"), None);
        // Two separate answers on one line are never one mixed number.
        assert!(matches!(
            check_step("x=2 1/2", "x=2, 1/2"),
            Step::Unsupported(_)
        ));
    }

    #[test]
    fn latex_root_index_and_plus_minus_reach_the_checker() {
        assert_eq!(canon("\\sqrt[3]{8}"), "sqrt[3](8)");
        assert_eq!(
            canon("x=\\frac{5\\pm\\sqrt{1}}{2}"),
            "x=(5±sqrt(1))/(2)"
        );
        assert_eq!(
            check_step(&canon("\\sqrt[3]{8}=2"), "sqrt[3](8)=2"),
            Step::Right
        );
        verdict(
            "x^2-5x+6=0",
            "x^2-5x+6=0",
            "x=\\frac{5\\pm\\sqrt{1}}{2}",
            "x=(5±sqrt(1))/(2)",
            "right",
        );
    }

    /// F3 witness: a fraction integrand written straight against `\int`
    /// still routes to the integral lane (the transcript separates the
    /// operator name from the integrand it would otherwise glue onto).
    #[test]
    fn fraction_integrands_route_to_the_integral_lane() {
        assert_eq!(canon("\\int\\frac{1}{x}\\,dx"), "int (1)/(x) dx");
        assert_eq!(
            canon("\\int\\frac{x}{2}\\,dx=\\frac{x^{2}}{4}"),
            "int (x)/(2) dx=(x^(2))/(4)"
        );
        verdict(
            "\\int\\frac{x}{2}\\,dx=\\frac{x^{2}}{4}",
            "int (x)/(2) dx=(x^(2))/(4)",
            "\\int\\frac{x}{2}\\,dx=\\frac{x^{2}}{4}",
            "int (x)/(2) dx=(x^(2))/(4)",
            "right",
        );
        verdict(
            "\\int\\frac{x}{2}\\,dx=\\frac{x^{2}}{4}",
            "int (x)/(2) dx=(x^(2))/(4)",
            "\\int\\frac{x}{2}\\,dx=\\frac{x^{2}}{2}",
            "int (x)/(2) dx=(x^(2))/(2)",
            "wrong",
        );
        verdict(
            "\\int_{0}^{1}\\frac{x}{2}\\,dx=\\frac{1}{4}",
            "int_0^1 (x)/(2) dx=(1)/(4)",
            "\\int_{0}^{1}\\frac{x}{2}\\,dx=\\frac{1}{4}",
            "int_0^1 (x)/(2) dx=(1)/(4)",
            "right",
        );
        verdict(
            "\\int_{0}^{1}\\frac{x}{2}\\,dx=\\frac{1}{4}",
            "int_0^1 (x)/(2) dx=(1)/(4)",
            "\\int_{0}^{1}\\frac{x}{2}\\,dx=\\frac{1}{2}",
            "int_0^1 (x)/(2) dx=(1)/(2)",
            "wrong",
        );
        // A fraction bound keeps its grouping on both scripts.
        assert_eq!(
            canon("\\int_{\\frac{1}{2}}^{1}x\\,dx"),
            "int_((1)/(2))^1 x dx"
        );
        verdict(
            "\\int_{\\frac{1}{2}}^{1}x\\,dx=\\frac{3}{8}",
            "int_((1)/(2))^1 x dx=(3)/(8)",
            "\\int_{\\frac{1}{2}}^{1}x\\,dx=\\frac{3}{8}",
            "int_((1)/(2))^1 x dx=(3)/(8)",
            "right",
        );
        verdict(
            "\\int_{\\frac{1}{2}}^{1}x\\,dx=\\frac{3}{8}",
            "int_((1)/(2))^1 x dx=(3)/(8)",
            "\\int_{\\frac{1}{2}}^{1}x\\,dx=\\frac{1}{2}",
            "int_((1)/(2))^1 x dx=(1)/(2)",
            "wrong",
        );
    }

    /// F6 witness: the one special limit, written with `\frac` in LaTeX,
    /// spells `sin(x)/x` so the limit lane's exact special case routes
    /// it. A powered `sin(x)/x` keeps the whole fraction grouped and
    /// stays grey in that lane.
    #[test]
    fn latex_sin_over_x_routes_to_the_special_limit() {
        assert_eq!(canon("\\frac{\\sin(x)}{x}"), "sin(x)/x");
        assert_eq!(canon("\\frac{\\sin x}{x}"), "sin(x)/x");
        assert_eq!(canon("\\frac{\\sin(x)}{x}^2"), "(sin(x)/x)^2");
        assert_eq!(
            canon("\\lim_{x\\to0}\\frac{\\sin(x)}{x}=1"),
            "lim_{x->0}sin(x)/x=1"
        );
        verdict(
            "\\lim_{x\\to0}\\frac{\\sin(x)}{x}=1",
            "lim_{x->0}sin(x)/x=1",
            "\\lim_{x\\to0}\\frac{\\sin(x)}{x}=1",
            "lim_{x->0}sin(x)/x=1",
            "right",
        );
        verdict(
            "\\lim_{x\\to0}\\frac{\\sin(x)}{x}=1",
            "lim_{x->0}sin(x)/x=1",
            "\\lim_{x\\to0}\\frac{\\sin(x)}{x}=2",
            "lim_{x->0}sin(x)/x=2",
            "wrong",
        );
        verdict(
            "\\lim_{x\\to0}\\frac{\\sin x}{x}=1",
            "lim_{x->0}sin(x)/x=1",
            "\\lim_{x\\to0}\\frac{\\sin x}{x}=1",
            "lim_{x->0}sin(x)/x=1",
            "right",
        );
    }

    #[test]
    fn algebra_and_inequality_lanes_judge_translated_lines() {
        verdict("2x+6=14", "2x+6=14", "\\frac{2x}{2}=4", "(2x)/(2)=4", "right");
        verdict("2x+6=14", "2x+6=14", "x=5", "x=5", "wrong");
        verdict("2x+1\\le9", "2x+1<=9", "x\\le4", "x<=4", "right");
        verdict("2x+1\\le9", "2x+1<=9", "x<4", "x<4", "wrong");
        verdict(
            "\\sqrt{x}=2",
            "sqrt(x)=2",
            "x=4",
            "x=4",
            "right",
        );
    }

    #[test]
    fn rational_abs_lane_judges_translated_lines() {
        verdict(
            "\\left|x-1\\right|<2",
            "|x-1|<2",
            "-1<x<3",
            "-1<x<3",
            "right",
        );
        verdict(
            "\\left|x-1\\right|<2",
            "|x-1|<2",
            "-1\\le x\\le3",
            "-1<=x<=3",
            "wrong",
        );
        verdict("\\lvert x\\rvert=2", "| x|=2", "x=2\\text{ or }x=-2", "x=2 or x=-2", "right");
        // The reader's own spelling: it cannot write the spaces.
        verdict("\\lvert x\\rvert=2", "| x|=2", "x=2\\text{or}x=-2", "x=2 or x=-2", "right");
        verdict("\\lvert x\\rvert=2", "| x|=2", "x=2\\text{or}x=-3", "x=2 or x=-3", "wrong");
        verdict("\\lvert x\\rvert=2", "| x|=2", "x=2", "x=2", "incomplete");
    }

    #[test]
    fn trig_lane_judges_translated_values_and_identities() {
        verdict(
            "\\sin\\left(\\frac{\\pi}{6}\\right)=\\frac{1}{2}",
            "sin((pi)/(6))=(1)/(2)",
            "\\sin\\left(\\frac{\\pi}{6}\\right)=\\frac{1}{2}",
            "sin((pi)/(6))=(1)/(2)",
            "right",
        );
        verdict(
            "\\sin\\left(\\frac{\\pi}{6}\\right)=\\frac{1}{2}",
            "sin((pi)/(6))=(1)/(2)",
            "\\sin\\left(\\frac{\\pi}{6}\\right)=\\frac{3}{4}",
            "sin((pi)/(6))=(3)/(4)",
            "wrong",
        );
        verdict(
            "\\sin^{2}x+\\cos^{2}x=1",
            "sin(x)^(2)+cos(x)^(2)=1",
            "\\sin^{2}x+\\cos^{2}x=1",
            "sin(x)^(2)+cos(x)^(2)=1",
            "right",
        );
        verdict(
            "\\sin^{2}x+\\cos^{2}x=1",
            "sin(x)^(2)+cos(x)^(2)=1",
            "\\sin^{2}x+\\cos^{2}x=2",
            "sin(x)^(2)+cos(x)^(2)=2",
            "wrong",
        );
        verdict(
            "\\sin(30^\\circ)=\\frac{1}{2}",
            "sin(30°)=(1)/(2)",
            "\\sin(30^\\circ)=\\frac{1}{2}",
            "sin(30°)=(1)/(2)",
            "right",
        );
    }

    #[test]
    fn trig_solutions_lane_judges_translated_solution_sets() {
        verdict(
            "\\sin x=\\frac{1}{2}\\text{ for }0\\le x\\le2\\pi",
            "sin(x)=(1)/(2) for 0<=x<=2pi",
            "x=\\frac{\\pi}{6}\\text{ or }x=\\frac{5\\pi}{6}",
            "x=(pi)/(6) or x=(5pi)/(6)",
            "right",
        );
        verdict(
            "\\sin x=\\frac{1}{2}\\text{ for }0\\le x\\le2\\pi",
            "sin(x)=(1)/(2) for 0<=x<=2pi",
            "x=\\frac{\\pi}{6}",
            "x=(pi)/(6)",
            "incomplete",
        );
    }

    #[test]
    fn limit_lane_judges_translated_claims() {
        verdict(
            "\\lim_{x\\to2}(3x+1)=7",
            "lim_{x->2}(3x+1)=7",
            "\\lim_{x\\to2}(3x+1)=7",
            "lim_{x->2}(3x+1)=7",
            "right",
        );
        verdict(
            "\\lim_{x\\to2}(3x+1)=7",
            "lim_{x->2}(3x+1)=7",
            "\\lim_{x\\to2}(3x+1)=8",
            "lim_{x->2}(3x+1)=8",
            "wrong",
        );
        verdict(
            "\\lim_{x\\to\\infty}\\frac{1}{x}=0",
            "lim_{x->inf}(1)/(x)=0",
            "\\lim_{x\\to\\infty}\\frac{1}{x}=0",
            "lim_{x->inf}(1)/(x)=0",
            "right",
        );
        verdict(
            "\\lim_{x\\to\\infty}\\frac{1}{x}=0",
            "lim_{x->inf}(1)/(x)=0",
            "\\lim_{x\\to\\infty}\\frac{1}{x}=1",
            "lim_{x->inf}(1)/(x)=1",
            "wrong",
        );
        // One-sided forms keep the side inside the braces.
        verdict(
            "\\lim_{x\\to2^{+}}(3x+1)=7",
            "lim_{x->2^+}(3x+1)=7",
            "\\lim_{x\\to2^{+}}(3x+1)=7",
            "lim_{x->2^+}(3x+1)=7",
            "right",
        );
        // Radical and bounded L'Hopital bodies reach their lanes through
        // the same translation.
        verdict(
            "\\lim_{x\\to1}\\frac{\\sqrt{x}-1}{x-1}=\\frac{1}{2}",
            "lim_{x->1}(sqrt(x)-1)/(x-1)=(1)/(2)",
            "\\lim_{x\\to1}\\frac{\\sqrt{x}-1}{x-1}=\\frac{1}{2}",
            "lim_{x->1}(sqrt(x)-1)/(x-1)=(1)/(2)",
            "right",
        );
        verdict(
            "\\lim_{x\\to1}\\frac{\\sqrt{x}-1}{x-1}=\\frac{1}{2}",
            "lim_{x->1}(sqrt(x)-1)/(x-1)=(1)/(2)",
            "\\lim_{x\\to1}\\frac{\\sqrt{x}-1}{x-1}=\\frac{1}{3}",
            "lim_{x->1}(sqrt(x)-1)/(x-1)=(1)/(3)",
            "wrong",
        );
        verdict(
            "\\lim_{x\\to0}\\frac{e^{x}-1-x}{x^{2}}=\\frac{1}{2}",
            "lim_{x->0}(e^(x)-1-x)/(x^(2))=(1)/(2)",
            "\\lim_{x\\to0}\\frac{e^{x}-1-x}{x^{2}}=\\frac{1}{2}",
            "lim_{x->0}(e^(x)-1-x)/(x^(2))=(1)/(2)",
            "right",
        );
    }

    #[test]
    fn derivative_and_exp_log_lanes_judge_translated_claims() {
        verdict(
            "\\frac{d}{dx}(x^{2})=2x",
            "((d)/(dx)) (x^(2))=2x",
            "\\frac{d}{dx}(x^{2})=2x",
            "((d)/(dx)) (x^(2))=2x",
            "right",
        );
        verdict(
            "\\frac{d}{dx}(x^{2})=2x",
            "((d)/(dx)) (x^(2))=2x",
            "\\frac{d}{dx}(x^{2})=3x",
            "((d)/(dx)) (x^(2))=3x",
            "wrong",
        );
        verdict(
            "\\frac{d}{dx}(\\sin(x))=\\cos(x)",
            "((d)/(dx)) (sin(x))=cos(x)",
            "\\frac{d}{dx}(\\sin(x))=\\cos(x)",
            "((d)/(dx)) (sin(x))=cos(x)",
            "right",
        );
        verdict(
            "\\frac{d}{dx}(\\ln(x))=\\frac{1}{x}",
            "((d)/(dx)) (ln(x))=(1)/(x)",
            "\\frac{d}{dx}(\\ln(x))=\\frac{1}{x}",
            "((d)/(dx)) (ln(x))=(1)/(x)",
            "right",
        );
        verdict(
            "\\frac{d}{dx}(\\ln(x))=\\frac{1}{x}",
            "((d)/(dx)) (ln(x))=(1)/(x)",
            "\\frac{d}{dx}(\\ln(x))=\\frac{2}{x}",
            "((d)/(dx)) (ln(x))=(2)/(x)",
            "wrong",
        );
        verdict(
            "\\frac{d}{dx}(\\log_{2}(x))=\\frac{1}{x\\ln(2)}",
            "((d)/(dx)) (log_(2)(x))=(1)/(xln(2))",
            "\\frac{d}{dx}(\\log_{2}(x))=\\frac{1}{x\\ln(2)}",
            "((d)/(dx)) (log_(2)(x))=(1)/(xln(2))",
            "right",
        );
    }

    #[test]
    fn application_lane_judges_translated_word_claims() {
        verdict(
            "tangent of x^{2} at x = 3 is y = 6x-9",
            "tangent of x^(2) at x = 3 is y = 6x-9",
            "tangent of x^{2} at x = 3 is y = 6x-9",
            "tangent of x^(2) at x = 3 is y = 6x-9",
            "right",
        );
        verdict(
            "tangent of x^{2} at x = 3 is y = 6x-9",
            "tangent of x^(2) at x = 3 is y = 6x-9",
            "tangent of x^{2} at x = 3 is y = 6x-8",
            "tangent of x^(2) at x = 3 is y = 6x-8",
            "wrong",
        );
        verdict(
            "x^{2} - 4x + 3 increases on x > 2",
            "x^(2) - 4x + 3 increases on x > 2",
            "x^{2} - 4x + 3 increases on x > 2",
            "x^(2) - 4x + 3 increases on x > 2",
            "right",
        );
        verdict(
            "x^{2} on \\left[0, 3\\right] has minimum 0 at x = 0",
            "x^(2) on [0, 3] has minimum 0 at x = 0",
            "x^{2} on \\left[0, 3\\right] has minimum 0 at x = 0",
            "x^(2) on [0, 3] has minimum 0 at x = 0",
            "right",
        );
        verdict(
            "x^{2} on \\left[0, 3\\right] has minimum 0 at x = 0",
            "x^(2) on [0, 3] has minimum 0 at x = 0",
            "x^{2} on \\left[0, 3\\right] has minimum -1 at x = 2",
            "x^(2) on [0, 3] has minimum -1 at x = 2",
            "wrong",
        );
    }

    #[test]
    fn integral_and_improper_lanes_judge_translated_claims() {
        verdict(
            "\\int_{0}^{1}x^{2}\\,dx=\\frac{1}{3}",
            "int_0^1 x^(2) dx=(1)/(3)",
            "\\int_{0}^{1}x^{2}\\,dx=\\frac{1}{3}",
            "int_0^1 x^(2) dx=(1)/(3)",
            "right",
        );
        verdict(
            "\\int_{0}^{1}x^{2}\\,dx=\\frac{1}{3}",
            "int_0^1 x^(2) dx=(1)/(3)",
            "\\int_{0}^{1}x^{2}\\,dx=\\frac{1}{2}",
            "int_0^1 x^(2) dx=(1)/(2)",
            "wrong",
        );
        verdict(
            "\\int x^{2}\\,dx=\\frac{x^{3}}{3}",
            "int x^(2) dx=(x^(3))/(3)",
            "\\int x^{2}\\,dx=\\frac{x^{3}}{3}",
            "int x^(2) dx=(x^(3))/(3)",
            "right",
        );
        verdict(
            "\\int x^{2}\\,dx=\\frac{x^{3}}{3}",
            "int x^(2) dx=(x^(3))/(3)",
            "\\int x^{2}\\,dx=\\frac{x^{3}}{2}",
            "int x^(2) dx=(x^(3))/(2)",
            "wrong",
        );
        verdict(
            "\\int_{1}^{\\infty}\\frac{1}{x^{2}}\\,dx=1",
            "int_1^inf (1)/(x^(2)) dx=1",
            "\\int_{1}^{\\infty}\\frac{1}{x^{2}}\\,dx=1",
            "int_1^inf (1)/(x^(2)) dx=1",
            "right",
        );
        verdict(
            "\\int_{1}^{\\infty}\\frac{1}{x^{2}}\\,dx=1",
            "int_1^inf (1)/(x^(2)) dx=1",
            "\\int_{1}^{\\infty}\\frac{1}{x^{2}}\\,dx=2",
            "int_1^inf (1)/(x^(2)) dx=2",
            "wrong",
        );
        verdict(
            "area under x^{2} from 0 to 1 = \\frac{1}{3}",
            "area under x^(2) from 0 to 1 = (1)/(3)",
            "area under x^{2} from 0 to 1 = \\frac{1}{3}",
            "area under x^(2) from 0 to 1 = (1)/(3)",
            "right",
        );
    }

    #[test]
    fn series_and_taylor_lanes_judge_translated_claims() {
        verdict(
            "\\sum_{n=1}^{5}n=15",
            "sum_{n=1}^{5}n=15",
            "\\sum_{n=1}^{5}n=15",
            "sum_{n=1}^{5}n=15",
            "right",
        );
        verdict(
            "\\sum_{n=1}^{5}n=15",
            "sum_{n=1}^{5}n=15",
            "\\sum_{n=1}^{5}n=14",
            "sum_{n=1}^{5}n=14",
            "wrong",
        );
        verdict(
            "\\sum_{n=1}^{\\infty}\\frac{1}{2^{n}}=1",
            "sum_{n=1}^{inf}(1)/(2^(n))=1",
            "\\sum_{n=1}^{\\infty}\\frac{1}{2^{n}}=1",
            "sum_{n=1}^{inf}(1)/(2^(n))=1",
            "right",
        );
        verdict(
            "\\sum_{n=1}^{\\infty}\\frac{1}{2^{n}}=1",
            "sum_{n=1}^{inf}(1)/(2^(n))=1",
            "\\sum_{n=1}^{\\infty}\\frac{1}{2^{n}}=2",
            "sum_{n=1}^{inf}(1)/(2^(n))=2",
            "wrong",
        );
        verdict(
            "sequence \\frac{1}{n} converges to 0",
            "sequence (1)/(n) converges to 0",
            "sequence \\frac{1}{n} converges to 0",
            "sequence (1)/(n) converges to 0",
            "right",
        );
        verdict(
            "sequence \\frac{1}{n} converges to 0",
            "sequence (1)/(n) converges to 0",
            "sequence \\frac{1}{n} converges to 1",
            "sequence (1)/(n) converges to 1",
            "wrong",
        );
        verdict(
            "maclaurin e^x degree 3 = 1+x+\\frac{x^2}{2}+\\frac{x^3}{6}",
            "maclaurin e^x degree 3 = 1+x+(x^2)/(2)+(x^3)/(6)",
            "maclaurin e^x degree 3 = 1+x+\\frac{x^2}{2}+\\frac{x^3}{6}",
            "maclaurin e^x degree 3 = 1+x+(x^2)/(2)+(x^3)/(6)",
            "right",
        );
        verdict(
            "maclaurin e^x degree 3 = 1+x+\\frac{x^2}{2}+\\frac{x^3}{6}",
            "maclaurin e^x degree 3 = 1+x+(x^2)/(2)+(x^3)/(6)",
            "maclaurin e^x degree 3 = 1+x+\\frac{x^2}{2}+\\frac{x^3}{3}",
            "maclaurin e^x degree 3 = 1+x+(x^2)/(2)+(x^3)/(3)",
            "wrong",
        );
        verdict(
            "power series for e^x has radius \\infty",
            "power series for e^x has radius inf",
            "power series for e^x has radius \\infty",
            "power series for e^x has radius inf",
            "right",
        );
        verdict(
            "power series for e^x has radius \\infty",
            "power series for e^x has radius inf",
            "power series for e^x has radius 1",
            "power series for e^x has radius 1",
            "wrong",
        );
    }

    #[test]
    fn unit_and_given_lanes_judge_translated_claims() {
        verdict(
            "100\\,\\mathrm{cm}=1\\,\\mathrm{m}",
            "100 cm=1 m",
            "100\\,\\mathrm{cm}=1\\,\\mathrm{m}",
            "100 cm=1 m",
            "right",
        );
        verdict(
            "100\\,\\mathrm{cm}=1\\,\\mathrm{m}",
            "100 cm=1 m",
            "100\\,\\mathrm{cm}=2\\,\\mathrm{m}",
            "100 cm=2 m",
            "wrong",
        );
        verdict(
            "36\\,\\mathrm{km}/\\mathrm{h}=10\\,\\mathrm{m}/\\mathrm{s}",
            "36 km/h=10 m/s",
            "36\\,\\mathrm{km}/\\mathrm{h}=10\\,\\mathrm{m}/\\mathrm{s}",
            "36 km/h=10 m/s",
            "right",
        );
        verdict(
            "1\\,\\mathrm{m}^{2}=10000\\,\\mathrm{cm}^{2}",
            "1 m^(2)=10000 cm^(2)",
            "1\\,\\mathrm{m}^{2}=10000\\,\\mathrm{cm}^{2}",
            "1 m^(2)=10000 cm^(2)",
            "right",
        );
        verdict(
            "1\\,\\mathrm{m}^{2}=10000\\,\\mathrm{cm}^{2}",
            "1 m^(2)=10000 cm^(2)",
            "1\\,\\mathrm{m}^{2}=1000\\,\\mathrm{cm}^{2}",
            "1 m^(2)=1000 cm^(2)",
            "wrong",
        );

        let definitions = [
            canon("given f(x)=x^{2}+1"),
            canon("given g(x)=x+1"),
        ];
        assert_eq!(definitions[0], "given f(x)=x^(2)+1");
        let scope = GivenScope::new(&[definitions[0].as_str(), definitions[1].as_str()]);
        let right_claim = canon("f(g(x))=x^{2}+2x+2");
        assert_eq!(right_claim, "f(g(x))=x^(2)+2x+2");
        assert_eq!(scope.check(&right_claim), Ok(Step::Right));
        let wrong_claim = canon("f(g(x))=x^{2}+1");
        assert!(matches!(scope.check(&wrong_claim), Ok(Step::Wrong { .. })));
    }

    #[test]
    fn overlong_and_deeply_nested_lines_refuse_instead_of_aborting() {
        // Past the length cap, every shape refuses at once.
        assert_eq!(line(&"\\frac{".repeat(20000)), None);
        assert_eq!(line(&"\\text{".repeat(5000)), None);
        assert_eq!(line(&"\\sin(".repeat(3000)), None);
        // Nesting exactly at the depth limit still translates; one
        // level past it refuses.
        let at_limit = format!("x={}1{}", "^{".repeat(64), "}".repeat(64));
        assert_eq!(
            canon(&at_limit),
            format!("x={}1{}", "^(".repeat(64), ")".repeat(64))
        );
        let past_limit = format!("x={}1{}", "^{".repeat(65), "}".repeat(65));
        assert_eq!(line(&past_limit), None);
        // Deep nesting under the length cap refuses on depth alone,
        // even on a thread with a small stack.
        let deep_pow = format!("x={}1{}", "^{".repeat(1000), "}".repeat(1000));
        let deep_frac = format!("{}1{}", "\\frac{".repeat(200), "}{2}".repeat(200));
        let deep_sin = format!("{}x{}", "\\sin(".repeat(400), ")".repeat(400));
        let inputs = [deep_pow, deep_frac, deep_sin];
        let handle = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(move || inputs.iter().map(|text| line(text)).collect::<Vec<_>>())
            .expect("small-stack thread");
        assert_eq!(handle.join().expect("small-stack thread"), vec![None, None, None]);
    }

    #[test]
    fn digit_gaps_join_in_one_pass_and_stay_out_of_wrappers() {
        // A long-but-allowed gap still joins in one pass.
        let spaced = format!("1{}0=10", " ".repeat(4000));
        assert_eq!(canon(&spaced), "10=10");
        // Past the length cap the line refuses before any pass runs.
        assert_eq!(line(&format!("1{}0", " ".repeat(60000))), None);
        // Spaces inside a wrapper are meaning and never join.
        assert_eq!(canon("\\text{1 0}"), "1 0");
        assert_eq!(canon("\\frac{\\text{1 0}}{2}"), "(1 0)/(2)");
        assert_eq!(canon("1 0=\\text{ten}"), "10=ten");
        // A spacing command between digits joins like plain spacing.
        assert_eq!(canon("1\\,000"), "1000");
        assert_eq!(canon("1 000"), "1000");
        assert_eq!(canon("100\\,\\mathrm{cm}"), "100 cm");
    }

    #[test]
    fn unbalanced_arrays_and_third_scripts_refuse() {
        for refused in [
            "\\begin{array}{c}x=1",
            "x=1\\end{array}",
            "\\begin{array}{c}x=1\\end{array}\\end{array}",
            "\\begin{array}{c}\\begin{array}{c}x=1\\end{array}",
            "\\frac{\\begin{array}{c}1}{2}\\end{array}",
            "\\int_{0}^{1}^{2}x\\,dx",
            "\\int_{0}^{1}_{2}x\\,dx",
            "\\sum_{n=1}^{5}^{99}n=15",
            "\\sum_{n=1}^{5}_{99}n=15",
        ] {
            assert_eq!(line(refused), None, "{refused}");
        }
        assert_eq!(canon("\\begin{array}{c}x=1\\end{array}"), "x=1");
    }

    #[test]
    fn wrappers_spell_words_only_and_refuse_checker_syntax() {
        // Unit and word wrappers keep working.
        assert_eq!(canon("\\mathrm{m}"), "m");
        assert_eq!(canon("\\mathrm{kg}"), "kg");
        assert_eq!(canon("\\mathrm{m/s}"), "m/s");
        assert_eq!(canon("5\\,\\mathrm{m}"), "5 m");
        assert_eq!(canon("\\operatorname{sin}(x)"), "sin(x)");
        assert_eq!(canon("\\text{ or }x=2"), "or x=2");
        for refused in [
            "\\text{lim_{x->2} (3x+1)=7}",
            "\\text{\\frac{1}{2}}",
            "x\\text{=1}",
            "\\text{a_b}",
            "\\text{a^b}",
            "\\text{(x)}",
            "\\text{a+b}",
            "\\text{a-b}",
            "\\text{m/s}",
            "\\mathrm{a=b}",
            "\\operatorname{\\sin}",
        ] {
            assert_eq!(line(refused), None, "{refused}");
        }
    }

    #[test]
    fn documented_coverage_gaps_stay_grey() {
        // Implicit multiplication before `sqrt` is not read yet.
        assert_eq!(canon("3\\sqrt{2}"), "3sqrt(2)");
        assert!(matches!(
            check_step("3sqrt(2)", "3sqrt(2)"),
            Step::Unsupported(_)
        ));
        // A sum over an index other than `n` is translated and judged
        // exactly as the typed spelling is.
        assert_eq!(canon("\\sum_{k=1}^{5}k=15"), "sum_{k=1}^{5}k=15");
        assert!(matches!(
            check_step("sum_{k=1}^{5}k=15", "sum_{k=1}^{5}k=15"),
            Step::Right
        ));
        // A limit approaching through another variable stays grey.
        assert_eq!(canon("\\lim_{y\\to2}(3x+1)=7"), "lim_{y->2}(3x+1)=7");
        assert!(matches!(
            check_step("lim_{y->2}(3x+1)=7", "lim_{y->2}(3x+1)=7"),
            Step::Unsupported(_)
        ));
    }

    #[test]
    fn audit_latex_soundness_regressions() {
        // 1. Integral bounds with internal whitespace or `^` in the lower bound
        // refuse instead of splitting wrong inside the integral lanes.
        for bad_int in [
            "\\int_{0}^{1 + 2} x\\,dx = 1",
            "\\int_{0}^{1 + 2} x\\,dx = \\frac{9}{2}",
            "\\int_{2^{1}}^{4} x\\,dx = -\\frac{3}{2}",
            "\\int_{2^{1}}^{4} x\\,dx = 6",
            "\\int_{0 + 1}^{4} x\\,dx = 7",
        ] {
            assert_eq!(line(bad_int), None, "must refuse ambiguous integral bound: {bad_int}");
        }

        // 2. Unary-signed stacked fraction as divisor keeps the whole fraction
        // grouped as one denominator operand.
        let neg_div = canon("y = x / -\\frac{2}{3}");
        assert_eq!(check_step(&neg_div, "y = -3*x/2"), Step::Right, "{neg_div}");
        assert!(matches!(check_step(&neg_div, "y = -x/6"), Step::Wrong { .. }), "{neg_div}");
        let plus_div = canon("y = x \\div +\\frac{2}{3}");
        assert_eq!(check_step(&plus_div, "y = 3*x/2"), Step::Right, "{plus_div}");
        assert!(matches!(check_step(&plus_div, "y = x/6"), Step::Wrong { .. }), "{plus_div}");

        // 3. Function argument boundaries refuse `/`, `\div`, `\left`, and
        // spacing commands followed by extending tokens.
        for bad_fn in [
            "\\sin \\pi/6 = \\frac{1}{2}",
            "\\sin \\pi/6 = 0",
            "\\cos \\pi/3 = \\frac{1}{2}",
            "\\sin \\pi \\div 6 = \\frac{1}{2}",
            "\\sin x\\,^2 = 1",
            "\\sin 2\\,x = 1",
            "\\sin 2\\left(x\\right) = 1",
        ] {
            assert_eq!(line(bad_fn), None, "must refuse ambiguous function arg: {bad_fn}");
        }

        // 4. Thousands-spaced numbers before `/` refuse rather than parsing as
        // mixed numbers (`1 + 0/2 = 1` or `1 + 200/3`).
        for bad_thousands in [
            "1\\,000/2 = 500",
            "1\\,000/2 = 1",
            "1\\,200/3 = 400",
            "1\\,200/3 = \\frac{203}{3}",
            "1 000/2 = 500",
            "1 000 000/2 = 500000",
            "1 5/2 = 7/2",
        ] {
            assert_eq!(line(bad_thousands), None, "must refuse ambiguous spaced fraction: {bad_thousands}");
        }
        // Unspaced integers and unambiguous proper mixed numbers still work.
        assert_eq!(canon("1000/2=500"), "1000/2=500");
        assert_eq!(canon("x=2 1/2"), "x=2 1/2");
        assert_eq!(canon("x=2\\,1/2"), "x=2 1/2");
    }
}
