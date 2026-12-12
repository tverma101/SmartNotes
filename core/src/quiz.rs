//! Quizzes built from a note's own typed text. Only explicit shapes are
//! recognised — `Term: definition`, `Term - definition`,
//! `Term = definition` when it is clearly words — and nothing is
//! invented: every word on a card comes from the note. Handwritten
//! words are never read here; only typed text is passed in.

/// One quiz card. `prompt` never contains `answer`.
#[derive(Clone, Debug, PartialEq)]
pub struct Card {
    pub term: String,
    pub definition: String,
    pub prompt: String,
    pub answer: String,
}

const MAX_LINE_CHARS: usize = 180;
const MAX_TERM_CHARS: usize = 48;
const MAX_CARDS_FROM_TEXT: usize = 200;

/// The cards a piece of typed text yields, in text order, de-duplicated.
pub fn questions(text: &str) -> Vec<Card> {
    let mut out: Vec<Card> = Vec::new();
    for line in text.lines() {
        let Some((term, definition)) = parse_line(line) else { continue };
        let card = make_card(term, definition);
        if out.contains(&card) {
            continue;
        }
        out.push(card);
        if out.len() >= MAX_CARDS_FROM_TEXT {
            break;
        }
    }
    out
}

/// A stable hash of the pair's text, for keying schedules without
/// storing copies of the text.
pub fn pair_hash(term: &str, definition: &str) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for part in [term.trim(), definition.trim()] {
        for b in part.as_bytes() {
            h ^= *b as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        h ^= 0xff;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn make_card(term: String, definition: String) -> Card {
    match blank_out(&definition, &term) {
        Some(prompt) => Card { term: term.clone(), definition, prompt, answer: term },
        None => Card {
            prompt: definition.clone(),
            term: term.clone(),
            definition,
            answer: term,
        },
    }
}

/// Replaces every whole-word occurrence of `term` in `definition` with
/// a blank, or `None` when the term does not occur there as a whole
/// word (case-insensitive; a multi-word term must occur as a phrase).
fn blank_out(definition: &str, term: &str) -> Option<String> {
    let def_lower: Vec<char> = definition.chars().flat_map(|c| c.to_lowercase()).collect();
    let term_lower: Vec<char> = term.chars().flat_map(|c| c.to_lowercase()).collect();
    if term_lower.is_empty() || term_lower.len() > def_lower.len() {
        return None;
    }
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut hit_at: Vec<usize> = Vec::new();
    let mut i = 0;
    while i + term_lower.len() <= def_lower.len() {
        if def_lower[i..i + term_lower.len()] == term_lower[..]
            && (i == 0 || !word(def_lower[i - 1]))
            && (i + term_lower.len() == def_lower.len() || !word(def_lower[i + term_lower.len()]))
        {
            hit_at.push(i);
            i += term_lower.len();
        } else {
            i += 1;
        }
    }
    if hit_at.is_empty() {
        return None;
    }
    // Rebuild from the original text by char index (lower-casing can
    // change char counts rarely; fall back to the plain prompt then).
    let orig: Vec<char> = definition.chars().collect();
    if orig.len() != def_lower.len() {
        return None;
    }
    let mut out = String::new();
    let mut at = 0usize;
    let mut hits = hit_at.into_iter().peekable();
    while at < orig.len() {
        if hits.peek() == Some(&at) {
            hits.next();
            out.push_str("_____");
            at += term_lower.len();
        } else {
            out.push(orig[at]);
            at += 1;
        }
    }
    Some(out)
}

fn is_mathish(s: &str) -> bool {
    s.contains(['^', '∫', '√', '\\', '≤', '≥', '≠', '≈', '±', '×', '÷', '|', '{', '}'])
        || s.contains("->")
}

fn looks_like_time(s: &str) -> bool {
    let b = s.as_bytes();
    b.iter().enumerate().any(|(i, &c)| {
        c == b':'
            && i >= 1
            && i + 2 < b.len()
            && b[i - 1].is_ascii_digit()
            && b[i + 1].is_ascii_digit()
            && b[i + 2].is_ascii_digit()
    })
}

fn is_checklist(line: &str) -> bool {
    let t = line.trim();
    t.starts_with("- [") || t.starts_with("[ ]") || t.starts_with("☐") || t.starts_with("☑")
}

fn plausible_term(term: &str) -> bool {
    let t = term.trim();
    let n = t.chars().count();
    if !(2..=MAX_TERM_CHARS).contains(&n) {
        return false;
    }
    if !t.chars().next().is_some_and(|c| c.is_alphabetic()) {
        return false;
    }
    if t.chars().filter(|c| c.is_ascii_digit()).count() > 2 {
        return false;
    }
    if is_mathish(t) || t.contains(['<', '>', '=', '+', '*', '/', '(', ')', '[', ']', ':']) {
        return false;
    }
    // A term of plain words: letters, spaces, and a few inside marks.
    t.chars()
        .all(|c| c.is_alphabetic() || c.is_whitespace() || matches!(c, '-' | '\'' | '’' | '.' | ','))
}

fn plausible_definition(definition: &str, via_equals: bool) -> bool {
    let d = definition.trim();
    if d.chars().count() < 3 || !d.chars().any(|c| c.is_alphabetic()) {
        return false;
    }
    if is_mathish(d) || looks_like_url(d) {
        return false;
    }
    if via_equals {
        // `Term = definition` only counts when it is clearly words:
        // a multi-word definition with no math operators in it.
        if d.split_whitespace().count() < 2 {
            return false;
        }
        if d.contains(['^', '*', '<', '>', '|', '\\', '{', '}', '~']) {
            return false;
        }
        if d.chars().filter(|c| c.is_ascii_digit()).count() > 2 {
            return false;
        }
    }
    true
}

fn looks_like_url(s: &str) -> bool {
    let t = s.trim().to_lowercase();
    t.starts_with("http://")
        || t.starts_with("https://")
        || t.starts_with("www.")
        || t.contains("://")
}

fn parse_line(line: &str) -> Option<(String, String)> {
    let trimmed = line.trim();
    if trimmed.is_empty() || trimmed.chars().count() > MAX_LINE_CHARS {
        return None;
    }
    if is_checklist(trimmed) || looks_like_url(trimmed) || looks_like_time(trimmed) {
        return None;
    }
    if is_mathish(trimmed) {
        return None;
    }
    // `Term = definition` (words only on both sides; checked below).
    if let Some(eq) = trimmed.find(" = ") {
        let (term, def) = (trimmed[..eq].trim(), trimmed[eq + 3..].trim());
        if plausible_term(term) && plausible_definition(def, true) {
            return Some((term.to_string(), def.to_string()));
        }
        return None;
    }
    // `Term: definition`, ignoring a colon inside a time (checked above).
    if let Some(c) = trimmed.find(": ") {
        let (term, def) = (trimmed[..c].trim(), trimmed[c + 2..].trim());
        if plausible_term(term) && plausible_definition(def, false) {
            return Some((term.to_string(), def.to_string()));
        }
        return None;
    }
    // `Term - definition`, dash with spaces around it.
    for dash in [" - ", " – ", " — "] {
        if let Some(c) = trimmed.find(dash) {
            let (term, def) = (trimmed[..c].trim(), trimmed[c + dash.len()..].trim());
            if plausible_term(term) && plausible_definition(def, false) {
                return Some((term.to_string(), def.to_string()));
            }
            return None;
        }
    }
    None
}

/// Normalises an answer for comparison: trimmed, spaces collapsed,
/// case folded, quote and dash variants unified, and sentence-final
/// punctuation dropped. No fuzzy matching and no stemming: `x²` is
/// not `x2`, and extra words still differ.
pub fn normalize(s: &str) -> String {
    let mut out = String::new();
    let mut last_was_space = true; // trims the front, collapses runs
    for c in s.chars() {
        let c = match c {
            '‘' | '’' | '`' | '´' => '\'',
            '“' | '”' | '«' | '»' => '"',
            '–' | '—' | '―' | '−' => '-',
            c if c.is_whitespace() => {
                if last_was_space {
                    continue;
                }
                last_was_space = true;
                out.push(' ');
                continue;
            }
            c => c,
        };
        last_was_space = false;
        for lc in c.to_lowercase() {
            out.push(lc);
        }
    }
    let mut out = out.trim().to_string();
    while out.ends_with(['.', '!', '?']) {
        out.pop();
        out = out.trim_end().to_string();
    }
    out.trim().to_string()
}

/// Whether two answers say the same thing under `normalize`.
pub fn matches(a: &str, b: &str) -> bool {
    !normalize(a).is_empty() && normalize(a) == normalize(b)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recognised_shapes_make_cards() {
        let text = "\
Photosynthesis: the process by which green plants make food from sunlight\n\
Gravity - the force that pulls objects toward Earth\n\
Velocity = the speed of an object in a given direction\n\
Cell: a cell is the smallest unit of life";
        let cards = questions(text);
        assert_eq!(cards.len(), 4);
        // Fill-in: the term occurs in its definition as a whole word.
        assert_eq!(cards[3].answer, "Cell");
        assert!(!cards[3].prompt.to_lowercase().contains("cell"));
        assert!(cards[3].prompt.contains("_____"));
        // Otherwise: "What is this?" with the term as the answer.
        assert_eq!(cards[0].answer, "Photosynthesis");
        assert_eq!(cards[0].prompt, "the process by which green plants make food from sunlight");
        for c in &cards {
            assert!(
                !normalize(&c.prompt).contains(&normalize(&c.answer)),
                "prompt {:?} contains its answer {:?}",
                c.prompt,
                c.answer
            );
        }
    }

    #[test]
    fn noise_and_math_are_skipped() {
        let text = "\
x^2 = 4\n\
E = mc^2\n\
x = 5\n\
12:30 meeting moved to room two\n\
See https://example.com/notes for more\n\
- [ ] water the plants\n\
a: one letter term\n\
This is an ordinary sentence with no separator at all\n\
Term: fine\n\
Short: yes";
        let cards = questions(text);
        let terms: Vec<&str> = cards.iter().map(|c| c.term.as_str()).collect();
        assert_eq!(terms, ["Term", "Short"]);
    }

    #[test]
    fn equations_of_words_only_count_with_equals() {
        // Clearly words: accepted. Math in disguise: not.
        let cards = questions("Speed = distance over time\nx = 5\nForce = mass * acceleration");
        assert_eq!(cards.len(), 1);
        assert_eq!(cards[0].term, "Speed");
    }

    #[test]
    fn long_lines_are_skipped() {
        let long = format!("Term: {}", "word ".repeat(60));
        let cards = questions(&long);
        assert!(cards.is_empty());
    }

    #[test]
    fn comparison_unifies_only_the_listed_variants() {
        assert!(matches("  Green   Plants ", "green plants"));
        assert!(matches("an apple.", "an apple"));
        assert!(matches("“quoted”", "\"quoted\""));
        assert!(matches("well-known", "well–known"));
        assert!(matches("it's", "it’s"));
        assert!(!matches("x²", "x2"));
        assert!(!matches("plants", "plant"));
        assert!(!matches("green plants", "green plant"));
        assert!(!matches("green plants grow", "green plants"));
        assert!(!matches("", "green plants"));
        assert!(!matches("green plants", ""));
    }

    #[test]
    fn duplicate_pairs_yield_one_card() {
        let cards = questions("Mars: the red planet\nMars: the red planet");
        assert_eq!(cards.len(), 1);
    }
}
