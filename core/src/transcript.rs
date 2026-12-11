//! The notation a reader declares for its transcripts, and the one grammar
//! the exact checker reads.
//!
//! A reader says what notation it emits; core alone turns that into checker
//! input. Translation is total over a small declared set: an unknown command,
//! a stray brace, a missing explicit argument or a token boundary the format
//! does not guarantee refuses the whole line, which then stays grey. Nothing
//! is dropped and no part of a line is guessed.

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
pub(crate) const VERSION: u64 = 1;

/// Brace nesting past this refuses the line, so translation recursion stays
/// shallow on hostile input. Real transcripts nest a handful of braces.
const MAX_DEPTH: usize = 64;

/// The checker input a reader's line means, or None when the declared format
/// cannot translate it without guessing.
pub fn canonical(format: TextFormat, text: &str) -> Option<String> {
    let text = text.trim();
    if text.is_empty() || text.contains('\n') || text.contains('\r') {
        return None;
    }
    match format {
        TextFormat::Exact => Some(text.to_string()),
        TextFormat::Latex => latex(text),
    }
}

fn latex(text: &str) -> Option<String> {
    let chars: Vec<char> = join_digit_gaps(text).chars().collect();
    let (out, at) = scan(&chars, 0, 0)?;
    (at == chars.len()).then_some(out)
}

/// Translates up to the end of the slice, returning early only at a brace
/// that closes an argument. Every other refusal fails the whole line.
fn scan(chars: &[char], mut at: usize, depth: usize) -> Option<(String, usize)> {
    let mut out = String::with_capacity(chars.len());
    while let Some(&c) = chars.get(at) {
        match c {
            '\\' => {
                let (piece, next) = command(chars, at, depth)?;
                out.push_str(&piece);
                at = next;
            }
            '^' => {
                if chars.get(at + 1) == Some(&'{') {
                    let (inner, next) = argument(chars, at + 1)?;
                    let exponent = translate(&inner, depth + 1)?;
                    if exponent.trim().is_empty() {
                        return None;
                    }
                    out.push_str("^(");
                    out.push_str(&exponent);
                    out.push(')');
                    at = next;
                } else {
                    let &exponent = chars.get(at + 1)?;
                    if !(exponent.is_ascii_alphanumeric() || exponent == 'π') {
                        // A command after `^` would bind differently; refuse it.
                        return None;
                    }
                    // `^` binds one written token. `2^12` is two tokens under
                    // the declared notation and a twelve exponent under the
                    // checker grammar; digit-gap joining can create the same
                    // shape from `2^1 2`. Refuse rather than choose either.
                    if exponent.is_ascii_digit() && chars.get(at + 2).is_some_and(char::is_ascii_digit) {
                        return None;
                    }
                    out.push('^');
                    out.push(exponent);
                    at += 2;
                }
            }
            '{' => return None,
            '}' => return Some((out, at)),
            c => {
                out.push(c);
                at += 1;
            }
        }
    }
    Some((out, at))
}

/// Translates a complete slice, requiring that it contains no stray brace.
fn translate(chars: &[char], depth: usize) -> Option<String> {
    if depth > MAX_DEPTH {
        return None;
    }
    let (out, at) = scan(chars, 0, depth)?;
    (at == chars.len()).then_some(out)
}

/// The contents of one braced argument, with nested braces kept for the
/// recursive pass that must either translate or refuse them as a group.
fn argument(chars: &[char], open: usize) -> Option<(Vec<char>, usize)> {
    let mut depth = 0usize;
    let mut inner = Vec::new();
    let mut at = open;
    while let Some(&c) = chars.get(at) {
        match c {
            '{' => {
                depth += 1;
                if depth > 1 {
                    inner.push(c);
                }
            }
            '}' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some((inner, at + 1));
                }
                inner.push(c);
            }
            _ => inner.push(c),
        }
        at += 1;
    }
    None
}

fn spaces(chars: &[char], mut at: usize) -> usize {
    while chars.get(at).is_some_and(|c| matches!(c, ' ' | '\t')) {
        at += 1;
    }
    at
}

fn command(chars: &[char], at: usize, depth: usize) -> Option<(String, usize)> {
    let mut end = at + 1;
    while chars.get(end).is_some_and(|c| c.is_ascii_alphabetic()) {
        end += 1;
    }
    let name: String = chars[at + 1..end].iter().collect();
    match name.as_str() {
        "frac" => {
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
            Some((format!("({numerator})/({denominator})"), after))
        }
        "sqrt" => {
            let open = spaces(chars, end);
            if chars.get(open) != Some(&'{') {
                return None;
            }
            let (radicand, after) = argument(chars, open)?;
            let radicand = translate(&radicand, depth + 1)?;
            if radicand.trim().is_empty() {
                return None;
            }
            Some((format!("sqrt({radicand})"), after))
        }
        "left" | "right" => {
            let next = spaces(chars, end);
            let bracket = *chars.get(next)?;
            if !matches!(bracket, '(' | ')' | '|') {
                return None;
            }
            Some((bracket.to_string(), next + 1))
        }
        // An operator's following spacing is never a token boundary, so it is
        // dropped. `\pi` keeps its spacing: `\pi x` is a product, not `pix`.
        "cdot" | "times" => Some(("*".to_string(), spaces(chars, end))),
        "div" => Some(("/".to_string(), spaces(chars, end))),
        "le" | "leq" => Some(("<=".to_string(), spaces(chars, end))),
        "ge" | "geq" => Some((">=".to_string(), spaces(chars, end))),
        "ne" | "neq" => Some(("≠".to_string(), spaces(chars, end))),
        "pi" => Some(("pi".to_string(), end)),
        _ => None,
    }
}

/// A declared LaTeX transcript's spacing between digits is only formatting:
/// a reader that splits a number emits the same number. Spacing anywhere else
/// is kept, so separate tokens are never joined.
fn join_digit_gaps(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text.chars().peekable();
    while let Some(ch) = rest.next() {
        if matches!(ch, ' ' | '\t') && out.as_bytes().last().is_some_and(u8::is_ascii_digit) {
            let mut gap = String::from(ch);
            while rest.peek().is_some_and(|c| matches!(c, ' ' | '\t')) {
                gap.push(rest.next().expect("peeked spacing"));
            }
            if !rest.peek().is_some_and(char::is_ascii_digit) {
                out.push_str(&gap);
            }
        } else {
            out.push(ch);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn line(text: &str) -> Option<String> {
        canonical(TextFormat::Latex, text)
    }

    #[test]
    fn exact_format_is_left_exactly_as_written() {
        for text in ["2x+6=14", "2\\times x+6=14", "1 4", "x^{2}=4"] {
            assert_eq!(canonical(TextFormat::Exact, text).as_deref(), Some(text));
        }
    }

    #[test]
    fn braced_exponents_keep_their_boundary() {
        assert_eq!(line("2^{x+1}=8").as_deref(), Some("2^(x+1)=8"));
        assert_eq!(line("2^x+1=8").as_deref(), Some("2^x+1=8"));
        assert_eq!(line("x^{-2}=4").as_deref(), Some("x^(-2)=4"));
        assert_ne!(line("2^{x+1}"), line("2^x+1"), "the two boundaries must not collapse");
        assert_eq!(line("2^{x+1}"), Some("2^(x+1)".to_string()));
    }

    #[test]
    fn an_unbraced_exponent_never_absorbs_following_digits() {
        // LaTeX binds one written token to `^`. Reading `2^12` as exponent
        // twelve would change what the reader wrote, so the line abstains
        // instead of guessing. The digit-gap join can produce the same shape.
        for text in ["2^12=4", "2^12=4096", "2^1 2=4", "12^34=1", "2^123"] {
            assert_eq!(line(text), None, "{text}");
        }
        // One written token is still exact and stays translated.
        for text in ["2^3=8", "x^2+1", "2^x=8", "x^{-2}=4"] {
            assert_ne!(line(text), None, "{text}");
        }
    }

    #[test]
    fn fractions_need_explicit_numerator_and_denominator() {
        assert_eq!(line("\\frac{2x+6}{2}=7").as_deref(), Some("(2x+6)/(2)=7"));
        assert_eq!(line("\\frac{x^{2}}{3}").as_deref(), Some("(x^(2))/(3)"));
        assert_eq!(line("\\frac {1}{2}").as_deref(), Some("(1)/(2)"));
        for bad in ["\\frac12", "\\frac{1}", "\\frac{1}{2", "\\frac{}{2}", "\\frac{1}{}"] {
            assert_eq!(line(bad), None, "{bad}");
        }
    }

    #[test]
    fn declared_symbols_translate_exactly() {
        assert_eq!(line("2\\times x+6=14").as_deref(), Some("2*x+6=14"));
        assert_eq!(line("2\\cdot x").as_deref(), Some("2*x"));
        assert_eq!(line("2x+1\\leq 9").as_deref(), Some("2x+1<=9"));
        assert_eq!(line("x\\geq 4").as_deref(), Some("x>=4"));
        assert_eq!(line("x\\ne 4").as_deref(), Some("x≠4"));
        assert_eq!(line("\\pi"), Some("pi".to_string()));
        assert_eq!(line("\\sqrt{9}=3").as_deref(), Some("sqrt(9)=3"));
        assert_eq!(line("\\left(x+1\\right)^2").as_deref(), Some("(x+1)^2"));
        assert_eq!(line("\\left|x\\right|=2").as_deref(), Some("|x|=2"));
    }

    #[test]
    fn unknown_or_dropped_parts_refuse_the_whole_line() {
        for bad in [
            "\\alpha=1",
            "x=3}",
            "{x=3",
            "x_{1}=3",
            "\\frac{1}{2}x=3\\",
            "\\left[ x \\right]",
            "\\sqrt x",
            "\\sqrt[3]{x}",
            "\\dfrac{1}{2}",
            "\\cdots",
            "x=1\\,",
        ] {
            assert_eq!(line(bad), None, "{bad}");
        }
        // A refused line is never silently truncated.
        assert_eq!(line("\\sin x = 0"), None);
    }

    #[test]
    fn spacing_is_joined_only_where_the_format_guarantees_it() {
        assert_eq!(line("2 x + 6 = 1 4").as_deref(), Some("2 x + 6 = 14"));
        assert_eq!(line("1 4").as_deref(), Some("14"));
        assert_eq!(line("x=1 or x=2").as_deref(), Some("x=1 or x=2"));
        assert_eq!(canonical(TextFormat::Exact, "1 4").as_deref(), Some("1 4"));
    }

    #[test]
    fn deep_brace_nesting_is_refused() {
        let deep = format!("{}1{}", "\\frac{".repeat(5_000), "}{2}".repeat(5_000));
        assert_eq!(line(&deep), None);
        let shallow = format!("{}1{}", "\\frac{".repeat(10), "}{2}".repeat(10));
        assert_ne!(line(&shallow), None);
    }

    #[test]
    fn malformed_text_has_no_translation() {
        for bad in ["", "   ", "x=1\nx=2", "x=1\rx=2"] {
            assert_eq!(canonical(TextFormat::Latex, bad), None, "{bad:?}");
            assert_eq!(canonical(TextFormat::Exact, bad), None, "{bad:?}");
        }
    }
}
