use super::*;

/// Whether a typed paragraph is a complete relation that belongs in a
/// derivation chain. A sum such as `12 × 4 =` has an empty side and is not.
pub fn is_relation(input: &str) -> bool {
    // A mean equation with one missing list value is an ordinary
    // one-variable equation for that value.
    if super::stats::mean_equation(input).is_some() {
        return true;
    }
    if chains::is_chain_continuation(input)
        || chains::is_chain_claim(input)
        || chains::is_bare_chain_question(input)
    {
        return true;
    }
    if is_limit(input)
        || is_derivative(input)
        || is_application_claim(input)
        || is_integral_claim(input)
        || is_worded_integral_claim(input)
        || is_multivar_claim(input)
        || is_series_claim(input)
        || is_sequence_claim(input)
        || is_taylor_claim(input)
        || is_stats_claim(input)
        || functions::is_claim_shape(input)
    {
        return true;
    }
    if is_trig_claim(input)
        || is_unit_claim(input)
        || is_percent_claim(input)
        || is_proportion_claim(input)
        || is_discrete_claim(input)
        || is_coord_claim(input)
        || is_complex_claim(input)
        || is_mat172_claim(input)
        || conics::is_claim(input)
        || polar::is_relation_line(input)
    {
        return true;
    }
    if implicit::is_claim_line(input) || implicit::is_assignment_line(input) {
        return true;
    }
    if crate::system::shaped(input) {
        return crate::system::parses(input);
    }
    if crate::numeric::is_relation(input) {
        return true;
    }
    let Ok(pieces) = split_disjunction(input) else {
        return false;
    };
    pieces.iter().all(|piece| {
        let ops = relation_ops(piece);
        !ops.is_empty() && operands(piece, &ops).is_ok()
    })
}

/// Whether a line is a complete claim, judged on its own rather than as one
/// step of a derivation. Its question part is fixed: a repair may only change
/// the answer.
pub fn is_self_contained(input: &str) -> bool {
    is_limit(input)
        || is_derivative(input)
        || is_application_claim(input)
        || is_integral_claim(input)
        || is_improper_claim(input)
        || is_multivar_claim(input)
        || is_series_claim(input)
        || is_sequence_claim(input)
        || is_taylor_claim(input)
        || is_stats_claim(input)
        || is_trig_claim(input)
        || is_unit_claim(input)
        || is_percent_claim(input)
        || is_proportion_claim(input)
        || is_discrete_claim(input)
        || is_coord_claim(input)
        || is_complex_claim(input)
        || is_mat172_claim(input)
        || is_method_claim(input)
        || is_division_claim(input)
        || is_matrix_claim(input)
        || is_vector_claim(input)
        || is_bounded_trig_equation(input)
        || is_constant_claim(input)
        || is_radical_claim(input)
}

/// Whether a typed paragraph is one expression, with no relation, that can be
/// compared as an identity rewrite. It must name `x`, so prose and bare
/// numbers do not become math steps.
pub fn is_identity(input: &str) -> bool {
    let s = input.trim();
    if s.is_empty()
        || has_trig_word(s)
        || s.chars()
            .any(|c| matches!(c, '=' | '≈' | '<' | '>' | '≤' | '≥' | '≠'))
    {
        return false;
    }
    parse(s).is_ok_and(|expr| expr.names_x())
}

/// Whether a paragraph is one or more complete equations, with no inequality.
/// This keeps equation-only hints away from inequality lines.
pub fn is_equation(input: &str) -> bool {
    // A mean equation with one missing list value is a complete equation,
    // so a wrong answer line can still find it as context for a hint.
    if super::stats::mean_equation(input).is_some() {
        return true;
    }
    if !is_derivative(input) && !is_limit(input) && implicit::is_differentiated_line(input) {
        return true;
    }
    if is_limit(input)
        || is_derivative(input)
        || is_application_claim(input)
        || is_integral_claim(input)
        || is_worded_integral_claim(input)
        || is_multivar_claim(input)
        || is_series_claim(input)
        || is_sequence_claim(input)
        || is_taylor_claim(input)
        || is_trig_claim(input)
        || is_unit_claim(input)
        || is_percent_claim(input)
        || is_proportion_claim(input)
        || is_discrete_claim(input)
        || is_stats_claim(input)
        || is_coord_claim(input)
        || is_complex_claim(input)
        || is_mat172_claim(input)
        || conics::is_claim(input)
        || polar::is_relation_line(input)
        || crate::system::shaped(input)
    {
        return false;
    }
    let Ok(pieces) = split_disjunction(input) else {
        return false;
    };
    pieces.iter().all(|piece| {
        let ops = relation_ops(piece);
        !ops.is_empty()
            && ops.iter().all(|(_, _, op)| *op == Op::Eq)
            && operands(piece, &ops).is_ok()
    })
}

/// Whether a line is a bounded trig equation with its own finite interval.
/// Like a limit or derivative claim it is a self-contained exercise, and it
/// must not be judged as an algebra step.
pub fn is_bounded_trig_equation(input: &str) -> bool {
    trig_solutions::looks_like_equation(input)
}

/// Whether a line can be the solution set of the bounded equation above it.
pub fn is_bounded_trig_solution(input: &str) -> bool {
    trig_solutions::looks_like_solution(input)
}

/// Whether a line belongs to the self-contained trig lane. Malformed trig
/// lines still count when they have an equality; they must be refused by this
/// lane rather than fall through to algebra.
pub fn is_trig_claim(input: &str) -> bool {
    !is_limit(input)
        && !is_derivative(input)
        && has_trig_word(input)
        && split_exact_equality(input).is_some()
}

/// Hard input budget for one line, in bytes, not counting leading and
/// trailing spaces. Past it a line is grey
/// (`Overflow`) rather than proven, so no single line can force unbounded
/// checker work. This is only a cheap pre-filter before lane proofs; the
/// parser and algebra keep their own structural caps. The budget sits above
/// the reader's 4096-byte cap, so no realistic line hits it: a line past it
/// loses any verdict and its successor loses context, exactly as after any
/// other unsupported line.
pub const MAX_LINE_BYTES: usize = 8192;

/// The one letter two lines of algebra are written in, when it is not `x`:
/// `2t = 6`, `t = 3`. `e` is a number and `i` is not real.
pub(crate) fn sole_letter(lines: &[&str]) -> Option<char> {
    let mut found = None;
    for word in lines.iter().flat_map(|line| line.split(|c: char| !c.is_alphabetic())) {
        if matches!(word, "" | "or" | "pi" | "π" | "sqrt" | "e" | "ln" | "log") {
            continue;
        }
        let letter = word.chars().next().filter(|c| c.is_ascii_alphabetic() && !matches!(c, 'x' | 'i'))?;
        if word.len() > 1 || found.is_some_and(|f| f != letter) {
            return None;
        }
        found = Some(letter);
    }
    found
}

/// Whether a line writes a whole number, a space and a fraction, as in
/// `2 1/2`.
fn has_mixed_number(line: &str) -> bool {
    let chars: Vec<char> = line.chars().collect();
    (1..chars.len()).any(|at| {
        if chars[at] != ' ' || !chars[at - 1].is_ascii_digit() {
            return false;
        }
        let rest: String = chars[at..].iter().collect();
        let rest = rest.trim_start();
        let digits = rest.chars().take_while(char::is_ascii_digit).count();
        digits > 0 && rest[digits..].starts_with('/') && rest[digits + 1..].starts_with(|c: char| c.is_ascii_digit())
    })
}

/// `x = ±4`, `x = 4, -4`, `x = 4, x = -4` and `x = 4 x = -4` written with `or`.
fn answers_listed(line: &str) -> Option<String> {
    let (name, answers) = line.split_once('=')?;
    let name = name.trim();
    if name.len() != 1 || !name.starts_with(|c: char| c.is_ascii_alphabetic()) || answers.contains(" or ") {
        return None;
    }
    // Side by side: a new answer starts where the letter meets another `=`.
    let mut spaced = String::new();
    for (at, c) in answers.char_indices() {
        let before = spaced.trim_end();
        if name.starts_with(c) && answers[at + 1..].trim_start().starts_with('=') && before.ends_with(|c: char| !c.is_alphabetic() && c != ',') {
            spaced.push(',');
        }
        spaced.push(c);
    }
    let answers = spaced;
    let mut depth = 0i32;
    if answers.chars().any(|c| {
        depth += i32::from(matches!(c, '(' | '[' | '{')) - i32::from(matches!(c, ')' | ']' | '}'));
        depth < 0 || (c == ',' && depth > 0)
    }) {
        return None;
    }
    let mut out = Vec::new();
    for part in answers.split(',') {
        let part = part.trim();
        let value = part.strip_prefix(name).map(str::trim_start).and_then(|rest| rest.strip_prefix('=')).map_or(part, str::trim);
        if value.is_empty() || value.contains('=') {
            return None;
        }
        match value.matches('±').count() {
            0 => out.push(value.to_string()),
            1 => {
                let (first, rest) = value.split_once('±')?;
                out.push(format!("{first}{}{rest}", if first.trim().is_empty() { "" } else { "+" }));
                out.push(format!("{first}-{rest}"));
            }
            _ => return None,
        }
    }
    (out.len() > 1).then(|| out.iter().map(|value| format!("{name} = {value}")).collect::<Vec<_>>().join(" or "))
}

/// Checks whether `current` has the same exact solution set as `previous`.
/// `previous` is context, not proof that it is correct; a Right result says
/// nothing about the first line of a derivation on its own.
///
/// A line with `±` is split into its `+` and `-` readings, never rewritten:
/// both must hold for green, both must fail for red, and one alone stays
/// grey (see [`check_plus_minus`]).
pub fn check_step(previous: &str, current: &str) -> Step {
    if previous.contains('±') || current.contains('±') {
        return check_plus_minus(previous, current);
    }
    check_step_plain(previous, current)
}

/// The checker proper, on text with no `±` left. `check_step` is the only
/// caller allowed to expand a written `±`; a lane never invents a sign.
fn check_step_plain(previous: &str, current: &str) -> Step {
    match solve_step(previous, current) {
        Step::Wrong { .. } if only_adds(previous, current) => Step::Unsupported(StepError::ExtraSolutions),
        step => step,
    }
}

/// Whether `current` follows from `previous` by squaring, clearing a fraction,
/// joining logarithms or opening bars into two cases, and only adds roots
/// `previous` cannot take. A written answer is never excused: `x = 1` claims
/// that 1 works.
fn only_adds(previous: &str, current: &str) -> bool {
    let letter = sole_letter(&[previous, current]);
    let plain = |line: &str| letter.map_or(line.to_string(), |letter| chains::substitute_var(line, letter, "x"));
    let (previous, current) = (&*plain(previous), &*plain(current));
    let answer = |line: &str| {
        line.split(" or ").any(|piece| {
            split_exact_equality(piece).is_none_or(|(l, r)| {
                let alone = |side: &str| side.trim().chars().count() == 1;
                let closed = |side: &str| parse(side).is_ok_and(|e| !e.names_x());
                alone(l) && closed(r) || alone(r) && closed(l)
            })
        })
    };
    let guarded = |line: &str| {
        split_exact_equality(line).is_some_and(|(l, r)| {
            [l, r].iter().any(|side| parse(side).is_ok_and(|e| e.contains_sqrt() || e.contains_log() || e.contains_abs() || e.has_hidden_domain()))
        })
    };
    let narrows = |line: &str| parse_relation_line(line).is_ok() && line.split(" or ").all(|piece| split_exact_equality(piece).is_some_and(|(l, r)| {
        matches!((parse(l), parse(r)), (Ok(l), Ok(r)) if (l.names_x() || r.names_x()) && l != r)
    }));
    // `|x-1| = 2x` opens into both signs, `(x-1)^2 = (2x)^2`, and into nothing else.
    if let Some((l, r)) = split_exact_equality(previous).filter(|(l, r)| [l, r].iter().any(|side| side.starts_with('|') && side.ends_with('|'))) {
        let squared = |side: &str| format!("({})^2", side.trim_matches('|'));
        let both = format!("{} = {}", squared(l), squared(r));
        if !matches!(solve_step(&both, current), Step::Right | Step::Unsupported(StepError::IncompleteSolutions)) {
            return false;
        }
    }
    guarded(previous)
        && narrows(current)
        && !answer(current)
        && match exp_solve::check(current, previous).unwrap_or_else(|| solve_step(current, previous)) {
            Step::Unsupported(StepError::IncompleteSolutions) => !guarded(current) || exp_solve::all_come_in(previous, current),
            // With no root to keep, only the added ones can say how they came in.
            _ => solve_step(previous, "x = x + 1") == Step::Right && exp_solve::all_come_in(previous, current),
        }
}

fn solve_step(previous: &str, current: &str) -> Step {
    let step = check_step_as_written(previous, current);
    if !matches!(step, Step::Unsupported(_)) || previous.len().max(current.len()) > MAX_LINE_BYTES {
        return step;
    }
    // A one-sided unit line stays out of algebra, as the line above says.
    if is_one_sided_unit_line(previous) || is_one_sided_unit_line(current) {
        return step;
    }
    if let Some(step) = exp_solve::check(previous, current) {
        return step;
    }
    // The same algebra in another letter, or with its answers listed the
    // short way.
    // Another letter, except `C` and `P`, which name a constant and a
    // point, and `y` in a proportion, which main leaves grey.
    let ratio = previous.contains(':') || current.contains(':');
    let letter = sole_letter(&[previous, current])
        .filter(|c| !matches!(c, 'C' | 'P') && !(ratio && matches!(c, 'y' | 'Y')));
    // A mixed number such as `2 1/2` makes `2, 1/2` read two ways, so no
    // list is read beside one.
    let mixed = has_mixed_number(previous) || has_mixed_number(current);
    let (before, after) = if mixed { (None, None) } else { (answers_listed(previous), answers_listed(current)) };
    if letter.is_none() && before.is_none() && after.is_none() {
        return step;
    }
    let plain = |line: &str, listed: Option<String>| {
        let line = listed.unwrap_or_else(|| line.to_string());
        letter.map_or(line.clone(), |letter| chains::substitute_var(&line, letter, "x"))
    };
    let (previous, current) = (plain(previous, before), plain(current, after));
    let plain = match check_step_as_written(&previous, &current) {
        Step::Unsupported(_) => exp_solve::check(&previous, &current).unwrap_or(Step::Unsupported(StepError::NoContext)),
        step => step,
    };
    match plain {
        Step::Wrong { counterexample } => Step::Wrong {
            counterexample: match letter {
                Some(letter) => counterexample.named(letter),
                None => counterexample,
            },
        },
        Step::Unsupported(StepError::IncompleteSolutions | StepError::ExtraSolutions) => plain,
        Step::Unsupported(_) => step,
        Step::Right => Step::Right,
    }
}

pub(super) fn check_step_as_written(previous: &str, current: &str) -> Step {
    if previous.trim().len() > MAX_LINE_BYTES || current.trim().len() > MAX_LINE_BYTES {
        return Step::Unsupported(StepError::Overflow);
    }
    // A unit shape with a quantity on only one side is not an algebra step.
    // The typed path keeps these lines out before it reaches here; the reader
    // path does not, so refuse them here as well instead of turning `2 m=10`
    // into a false red scalar equation.
    if is_one_sided_unit_line(previous) || is_one_sided_unit_line(current) {
        return Step::Unsupported(StepError::UnsupportedQuantity);
    }
    if let Some((previous, current, name)) = normalize_pair(previous, current) {
        return restore(check_step(&previous, &current), name);
    }
    // A triangle `given` line is box context, judged by its scope, and
    // never an algebra step against the line after it.
    if triangles::is_given_shape(previous) || triangles::is_given_shape(current) {
        return Step::Unsupported(StepError::UnsupportedTriangle);
    }
    // One value carried by equals signs: a continuation of the previous
    // value, or a chain line judged on its own links. Bare questions
    // keep the lanes' own reading here (no verdict as a step).
    if chains::is_chain_continuation(current) || chains::is_chain_claim(current) {
        return chains::step(previous, current);
    }
    // A bracket-matrix claim states its whole result, so it is judged on
    // its own and is never compared with another lane's line. It is routed
    // before the vector lane, whose detector also matches a nested
    // bracket, so no matrix line is ever read as a vector.
    let prev_matrix = is_matrix_claim(previous);
    let cur_matrix = is_matrix_claim(current);
    if prev_matrix || cur_matrix {
        if !cur_matrix {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match matrix_claim(current) {
            Ok(MethodCheck::Right) => Step::Right,
            Ok(MethodCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A bracket-vector claim states its whole result, so it is judged on its
    // own and is never compared with another lane's line.
    let prev_vector = is_vector_claim(previous);
    let cur_vector = is_vector_claim(current);
    if prev_vector || cur_vector {
        if !cur_vector {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match vector_claim(current) {
            Ok(MethodCheck::Right) => Step::Right,
            Ok(MethodCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A two-variable claim states its whole result, so it is judged on its
    // own and is never compared with another lane's line.
    let prev_two = is_multivar_claim(previous);
    let cur_two = is_multivar_claim(current);
    if prev_two || cur_two {
        if !cur_two {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match multivar_claim(current) {
            Ok(MethodCheck::Right) => Step::Right,
            Ok(MethodCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A polar or parametric pair is judged here before the coordinate
    // lane, whose lines it would otherwise be refused by.
    if polar::claims_pair(previous, current) {
        return match polar::step_pair(previous, current) {
            Ok(MethodCheck::Right) => Step::Right,
            Ok(MethodCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A conic line is judged here before the coordinate lane, which
    // claims every non-circle conic only to refuse it. A derivative under
    // a parabola states its whole result and keeps its own lane.
    if (conics::is_claim(previous) && !is_derivative(current)) || conics::is_claim(current) {
        return match conics::step_pair(previous, current) {
            Ok(MethodCheck::Right) => Step::Right,
            Ok(MethodCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A coordinate-geometry line is judged in its own lane: a value claim
    // on its own, a circle equation against the circle above it, and a
    // bare formula against the formula above it.
    let prev_coord = is_coord_claim(previous) || is_coord_formula(previous);
    let cur_coord = is_coord_claim(current) || is_coord_formula(current);
    if prev_coord || cur_coord {
        return match coord_step_pair(previous, current) {
            Ok(MethodCheck::Right) => Step::Right,
            Ok(MethodCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // An integration-method step is self-contained too: it states the whole
    // method result, so it is never compared with another lane's line.
    let prev_method = is_method_claim(previous);
    let cur_method = is_method_claim(current);
    if prev_method || cur_method {
        if !cur_method {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match method_claim(current) {
            Ok(MethodCheck::Right) => Step::Right,
            Ok(MethodCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A quotient-and-remainder claim is self-contained: it asserts an identity
    // and a degree rule, not a step from the previous line.
    let prev_division = is_division_claim(previous);
    let cur_division = is_division_claim(current);
    if prev_division || cur_division {
        if !cur_division {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match division_claim(current) {
            Ok(division::DivisionCheck::Right) => Step::Right,
            Ok(division::DivisionCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::division(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // An improper integral is self-contained and is routed before the proper
    // integral lane, whose syntax it shares. A line that mixes it with another
    // lane is refused, so no line is judged twice.
    let prev_improper = is_improper_claim(previous);
    let cur_improper = is_improper_claim(current);
    if prev_improper || cur_improper {
        if !cur_improper || (is_integral_claim(previous) && !prev_improper) {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match improper_claim(current) {
            Ok(ImproperCheck::Right(_)) => Step::Right,
            Ok(ImproperCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(IntegralEvidence::Improper(evidence)),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A worded integral line (`area = int ... = value`) is
    // self-contained too: it spells out the integral it claims, so it
    // is judged before the plain integral lane would refuse its shape.
    let prev_worded_integral = is_worded_integral_claim(previous);
    let cur_worded_integral = is_worded_integral_claim(current);
    if prev_worded_integral || cur_worded_integral {
        if !cur_worded_integral {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match worded_integral_claim(current) {
            Ok(IntegralCheck::Antiderivative { .. })
            | Ok(IntegralCheck::Definite)
            | Ok(IntegralCheck::Area) => Step::Right,
            Ok(IntegralCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // An integration claim is self-contained. A line that mixes it with
    // another lane is refused, so no line is judged twice.
    let prev_integral = is_integral_claim(previous);
    let cur_integral = is_integral_claim(current);
    if prev_integral || cur_integral {
        if !cur_integral {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match integral_claim(current) {
            Ok(IntegralCheck::Antiderivative { .. })
            | Ok(IntegralCheck::Definite)
            | Ok(IntegralCheck::Area) => Step::Right,
            Ok(IntegralCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A Taylor polynomial or power-series claim is self-contained too. It
    // asserts a coefficient, radius or endpoint verdict, not a step from the
    // previous line.
    let prev_taylor = is_taylor_claim(previous);
    let cur_taylor = is_taylor_claim(current);
    if prev_taylor || cur_taylor {
        if !cur_taylor {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match taylor_claim(current) {
            Ok(SeriesCheck::Right(_)) => Step::Right,
            Ok(SeriesCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::series(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A sequence, finite-sum or series claim is self-contained too. It
    // asserts a verdict or value, not a step from the previous line.
    let prev_series = is_series_claim(previous);
    let cur_series = is_series_claim(current);
    if prev_series || cur_series {
        if !cur_series {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match series_claim(current) {
            Ok(SeriesCheck::Right(_)) => Step::Right,
            Ok(SeriesCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::series(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // An nth-term claim is judged against the sequence context of its two
    // lines alone here: a listed start, a stated term with its parameter, or
    // a given definition beside the claim. Box-scoped judging with more
    // context lines lives in the derivation and typed-box paths.
    let prev_sequence = is_sequence_claim(previous);
    let cur_sequence = is_sequence_claim(current);
    if prev_sequence || cur_sequence {
        let scope = SequenceScope::new(&[previous, current]);
        if scope.claims_line(0) || scope.claims_line(1) {
            if !scope.claims_line(1) {
                return Step::Unsupported(StepError::MixedForms);
            }
            return match scope.check_at(1, current) {
                Ok(SequenceVerdict::Right { .. }) => Step::Right,
                Ok(SequenceVerdict::Wrong { evidence, .. }) => Step::Wrong {
                    counterexample: Counterexample::series(evidence),
                },
                Ok(SequenceVerdict::Context) => Step::Unsupported(StepError::UnsupportedSeries),
                Err(error) => Step::Unsupported(error),
            };
        }
    }
    // A percent claim is self-contained and exact. It names no variable, so
    // it neither supplies nor breaks algebra context.
    if is_percent_claim(previous) || is_percent_claim(current) {
        if !is_percent_claim(current) {
            return Step::Unsupported(StepError::MixedForms);
        }
        return percent_claim(current).unwrap_or_else(Step::Unsupported);
    }
    // A named-function claim against the definition beside it is judged
    // by expansion into the existing lanes. Lines with no definition in
    // the pair fall through to their own lanes unchanged.
    {
        let scope = functions::FunctionScope::new(&[previous, current]);
        if scope.claims_at(1, current) {
            return match scope.check_at(1, current, None) {
                Ok(
                    FunctionVerdict::Right { .. }
                    | FunctionVerdict::Recovered { .. }
                    | FunctionVerdict::Derivative { .. }
                    | FunctionVerdict::DomainOnly { .. }
                    | FunctionVerdict::Limit { .. }
                    | FunctionVerdict::Context,
                ) => Step::Right,
                Ok(FunctionVerdict::Wrong { counterexample, .. }) => {
                    Step::Wrong { counterexample }
                }
                Ok(FunctionVerdict::Carried {
                    counterexample, ..
                }) => Step::Wrong { counterexample },
                Err(error) => Step::Unsupported(error),
            };
        }
    }
    // A unit claim is self-contained too. The previous line only refuses a
    // line that mixes units with another lane, so no line is judged twice.
    let prev_unit = is_unit_claim(previous);
    let cur_unit = is_unit_claim(current);
    if prev_unit || cur_unit {
        if !cur_unit {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match unit_claim(current) {
            Ok(UnitCheck::Right) => Step::Right,
            Ok(UnitCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::unit(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A limit claim is self-contained: it asserts an exact value, not a step
    // from the previous line. The previous line is only used to refuse a line
    // that mixes a limit with algebra, so two lanes never judge one line.
    let prev_limit = is_limit(previous);
    let cur_limit = is_limit(current);
    if prev_limit || cur_limit {
        if !cur_limit || is_derivative(previous) {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match limit_claim(current) {
            Ok(claim) if claim.holds() => Step::Right,
            Ok(claim) => Step::Wrong {
                counterexample: Counterexample::limit(
                    claim.actual,
                    claim.claimed,
                    claim.continuity,
                ),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // An implicit differentiation or related-rates step is judged against
    // the relation above it, before the self-contained derivative lane
    // would claim a `d/dx (…)` operator line.
    if let Some(step) = implicit::step_pair(previous, current) {
        return step.unwrap_or_else(Step::Unsupported);
    }
    let prev_derivative = is_derivative(previous);
    let cur_derivative = is_derivative(current);
    if prev_derivative || cur_derivative {
        if !cur_derivative {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match derivative_claim(current) {
            Ok(DerivativeCheck::Right { .. } | DerivativeCheck::DomainOnly(_)) => Step::Right,
            Ok(DerivativeCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::derivative(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A tangent, monotonic or extremum claim is self-contained: it asserts a
    // verdict about one function, not a step from the previous line.
    let prev_application = is_application_claim(previous);
    let cur_application = is_application_claim(current);
    if prev_application || cur_application {
        if !cur_application {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match application_claim(current) {
            Ok(ApplicationCheck::Right) => Step::Right,
            Ok(ApplicationCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::application(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A logic, finite-set, congruence, counting or Big-O claim is
    // self-contained too. It asserts a truth-table, membership, residue,
    // value or degree verdict, not a step from the previous line. The
    // previous line only refuses a mixed transition, so no line is judged
    // twice.
    if is_discrete_claim(previous) || is_discrete_claim(current) {
        if !is_discrete_claim(current) {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match discrete_claim(current) {
            Ok(DiscreteCheck::Right) => Step::Right,
            Ok(DiscreteCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::discrete(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A descriptive-statistics claim is self-contained: an inline claim
    // carries its own data list, while a scoped claim needs its box,
    // which this pair checker cannot see, so it stays grey here. The
    // derivation checker supplies the box scope for scoped claims.
    if is_stats_claim(previous) || is_stats_claim(current) {
        if !is_stats_claim(current) {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match stats_claim(current) {
            Ok(StatsCheck::Right) => Step::Right,
            Ok(StatsCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::stats(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A mean equation with one missing list value is solved for that value
    // and compared as an ordinary one-variable equation. The written letter
    // is kept in the evidence.
    if let Some(step) = super::stats::mean_equation_step(previous, current) {
        return step;
    }
    // A bounded trig equation and its claimed finite solution set are one
    // lane. They are recognized before the trig value/identity lane so the
    // same line is never judged twice.
    if trig_solutions::looks_like_equation(previous)
        || trig_solutions::looks_like_equation(current)
    {
        return match trig_solutions::check(previous, current) {
            Ok(step) => step,
            Err(error) => Step::Unsupported(error),
        };
    }
    let prev_trig = is_trig_claim(previous);
    let cur_trig = is_trig_claim(current);
    if prev_trig || cur_trig {
        if !cur_trig {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match trig_claim(current) {
            // A step has no yellow of its own: a domain-only identity is
            // proven equal wherever both sides are defined, which is the
            // step answer. The derivation checker judges trig lines on
            // their own and keeps the yellow verdict and its witness.
            Ok(TrigCheck::Right(_) | TrigCheck::DomainOnly(_)) => Step::Right,
            Ok(TrigCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::trig(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // An exact complex-arithmetic claim states both exact sides, so it is
    // judged on its own and never compared with another lane's line.
    let prev_complex = is_complex_claim(previous);
    let cur_complex = is_complex_claim(current);
    if prev_complex || cur_complex {
        if !cur_complex {
            return Step::Unsupported(StepError::MixedForms);
        }
        return complex_claim(current);
    }
    // A Wake Tech MAT-172 self-contained claim is judged on its own and never
    // compared with another lane's line.
    let prev_mat172 = is_mat172_claim(previous);
    let cur_mat172 = is_mat172_claim(current);
    if prev_mat172 || cur_mat172 {
        if !cur_mat172 {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match mat172_claim(current) {
            Ok(MethodCheck::Right) => Step::Right,
            Ok(MethodCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    match check_relations(previous, current) {
        Ok(step) => step,
        Err(e) => Step::Unsupported(e),
    }
}

/// Judges one written claim or step with `±` on both signed readings. The
/// two readings are checked separately, so a stored line is never rewritten
/// and no sign is ever invented. Both readings right is green; neither right
/// but both proven wrong is red; anything else (one reading alone, or a
/// reading the checker cannot decide) is grey. When the line names one letter,
/// the union of the two readings is also judged as one solution set, so
/// `x = (5 ± sqrt(1))/2` can prove the complete roots `2` and `3` that a
/// single reading leaves incomplete.
fn check_plus_minus(previous: &str, current: &str) -> Step {
    // More than one ± on a line can mean independent signs. Two matching
    // readings do not prove every combination, so such a line stays grey.
    if previous.matches('±').count() > 1 || current.matches('±').count() > 1 {
        return Step::Unsupported(StepError::MixedBranches);
    }
    let plus = check_step_plain(
        &previous.replace('±', "+"),
        &current.replace('±', "+"),
    );
    let minus = check_step_plain(
        &previous.replace('±', "-"),
        &current.replace('±', "-"),
    );
    match (&plus, &minus) {
        (Step::Right, Step::Right) => return Step::Right,
        (Step::Right, _) | (_, Step::Right) => {
            return Step::Unsupported(StepError::MixedBranches)
        }
        _ => {}
    }
    // `x = 7 and x = -5` names both answers of a `±`, though it says that
    // one `x` is both. It is wrong only when it is with `or` as well.
    let both = [previous, current].iter().any(|line| line.contains(" and ") && !line.contains(['<', '>', '≤', '≥', '≠']));
    if both || previous.contains('x') || current.contains('x') || sole_letter(&[previous, current]).is_some() {
        let branches = |line: &str| {
            if line.contains('±') {
                format!("{} or {}", line.replace('±', "+"), line.replace('±', "-"))
            } else {
                line.to_string()
            }
        };
        let read = |line: &str| if both { branches(line).replace(" and ", " or ") } else { branches(line) };
        match check_step_plain(&read(previous), &read(current)) {
            Step::Wrong { counterexample } => return Step::Wrong { counterexample },
            _ if both => return Step::Unsupported(StepError::MixedBranches),
            Step::Right => return Step::Right,
            Step::Unsupported(StepError::ExtraSolutions) => return Step::Unsupported(StepError::ExtraSolutions),
            Step::Unsupported(_) => {}
        }
    }
    match (plus, minus) {
        (Step::Wrong { counterexample }, Step::Wrong { .. }) => Step::Wrong { counterexample },
        _ => Step::Unsupported(StepError::MixedBranches),
    }
}

fn check_relations(previous: &str, current: &str) -> Result<Step, StepError> {
    // An expression in `x` and `y`, with no relation, is compared as a
    // two-variable identity. This comes first because the linear-system lane
    // claims every bare `y` and can only refuse an expression; a line with a
    // relation is never matched here, so every system keeps its verdict.
    let (left_two, right_two) = (
        is_two_var_identity(previous),
        is_two_var_identity(current),
    );
    if left_two || right_two {
        if !(left_two && right_two) {
            return Err(StepError::MixedForms);
        }
        return two_var_identity(previous, current);
    }
    if crate::system::shaped(previous) || crate::system::shaped(current) {
        return crate::system::check(previous, current);
    }
    // Bars around numbers alone, as in `|3-7| = 4`, are a constant claim. The
    // check below would compare the line's solution set with itself.
    if current.contains('|') {
        if let Some(step) = constants::check(previous, current) {
            return Ok(step);
        }
    }
    // Absolute values and rational inequalities are one relation lane. It
    // reconciles its own lines with ordinary solution-set and interval lines
    // through the same exact representations, so no line is judged twice.
    if rational_abs::is_claim(previous) || rational_abs::is_claim(current) {
        return rational_abs::check(previous, current);
    }
    let (left_identity, right_identity) = (is_identity(previous), is_identity(current));
    if left_identity || right_identity {
        if !(left_identity && right_identity) {
            return Err(StepError::MixedForms);
        }
        return check_identity(previous, current);
    }
    let (left_numeric, right_numeric) = (
        crate::numeric::is_relation(previous),
        crate::numeric::is_relation(current),
    );
    if left_numeric || right_numeric {
        if left_numeric && right_numeric {
            return crate::numeric::check(previous, current);
        }
        // `-5 = 3` is no arithmetic. It says that nothing solves the equation,
        // as `5 = 3` does.
        let contradiction = crate::numeric::is_contradiction;
        if !contradiction(current) || left_numeric && !contradiction(previous) {
            return Err(StepError::NumericForm);
        }
    }
    // A quadratic root or boundary written with a square root is judged on
    // its exact value. A rounded decimal never stands in for an exact root.
    if let Some(step) = quadratic::check(previous, current) {
        return Ok(step);
    }
    // An exact constant claim (a folded fractional power, constant
    // logarithms, a polynomial in `pi`) is judged on its own exact values.
    // Comparing its solution set with itself would call a wrong twin such
    // as `log_10(100) = 3` right, so it never falls through to that lane.
    if let Some(step) = constants::check(previous, current) {
        return Ok(step);
    }
    // A constant log or radical equation can reduce to all real solutions.
    // Comparing it to a variable equation would report a spurious lost root.
    if (previous.contains('x') && constant_special_equality(current))
        || (current.contains('x') && constant_special_equality(previous))
    {
        return Err(StepError::NumericForm);
    }
    match (
        parse_relation_line(previous)?,
        parse_relation_line(current)?,
    ) {
        (LineSet::Equation(a), LineSet::Equation(b)) => compare_equation_lists(&a, &b),
        (LineSet::Inequality(a), LineSet::Inequality(b)) => {
            if a == b {
                return Ok(Step::Right);
            }
            match inequality_witness(&a, &b)? {
                Some(counterexample) => Ok(Step::Wrong {
                    counterexample: Counterexample::x(counterexample),
                }),
                None => Err(StepError::NoCounterexample),
            }
        }
        _ => Err(StepError::MixedRelations),
    }
}

fn constant_special_equality(input: &str) -> bool {
    let Some((left, right)) = split_exact_equality(input) else {
        return false;
    };
    let (Ok(left), Ok(right)) = (parse(left), parse(right)) else {
        return false;
    };
    (left.has_special() || right.has_special())
        && left.constant().is_some()
        && right.constant().is_some()
}
