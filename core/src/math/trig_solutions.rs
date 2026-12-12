use super::*;

/// A finite interval written with exact angle endpoints. Both endpoints must
/// use the same unit as the equation's argument; mixed-unit claims abstain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Interval {
    lo: TrigAngle,
    lo_closed: bool,
    hi: TrigAngle,
    hi_closed: bool,
}

impl Interval {
    fn contains(&self, angle: TrigAngle) -> Result<bool, StepError> {
        if angle.unit != self.lo.unit || angle.unit != self.hi.unit {
            return Err(StepError::UnsupportedTrig);
        }
        match compare(angle.turns, self.lo.turns)? {
            Ordering::Less => return Ok(false),
            Ordering::Equal if !self.lo_closed => return Ok(false),
            _ => {}
        }
        match compare(angle.turns, self.hi.turns)? {
            Ordering::Greater => Ok(false),
            Ordering::Equal => Ok(self.hi_closed),
            Ordering::Less => Ok(true),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TrigFunction {
    Sin,
    Cos,
    Tan,
}

impl TrigFunction {
    fn period(self) -> Rational {
        match self {
            TrigFunction::Sin | TrigFunction::Cos => Rational::from_int(2),
            TrigFunction::Tan => Rational::ONE,
        }
    }

    fn value_at(self, turns: Rational) -> Result<Algebraic, StepError> {
        match self {
            TrigFunction::Sin => sin_value(turns),
            TrigFunction::Cos => cos_value(turns),
            TrigFunction::Tan => tan_value(turns),
        }
    }
}

struct BoundedEquation {
    unit: AngleUnit,
    solutions: Vec<TrigAngle>,
}

/// The exact solution count cap. A bounded interval with more solutions than
/// this is refused rather than expanded into an unbounded amount of evidence.
const MAX_SOLUTIONS: usize = 128;

/// A bounded trig equation is self-contained context, not a trig value or
/// identity. It is recognized before the ordinary trig lane so the two cannot
/// judge the same line.
pub(super) fn looks_like_equation(input: &str) -> bool {
    let text = input.trim();
    let Some((equation, interval)) = text.split_once(" for ") else {
        return false;
    };
    has_trig_word(equation)
        && split_exact_equality(equation).is_some()
        && interval
            .chars()
            .any(|c| matches!(c, '<' | '>' | '≤' | '≥'))
}

/// A claimed solution set is an `x = angle` line or an `or` list of them.
/// Only such a line may follow a bounded equation; any other line belongs to
/// its own lane and ends the bounded exercise.
pub(super) fn looks_like_solution(input: &str) -> bool {
    let text = input.trim();
    !text.is_empty() && !has_trig_word(text) && text.contains('=')
}

fn strip_suffix_word<'a>(text: &'a str, word: &str) -> Option<&'a str> {
    let text = text.trim_end();
    let head = text.get(..text.len().checked_sub(word.len())?)?;
    let tail = text.get(text.len().checked_sub(word.len())?..)?;
    if !tail.eq_ignore_ascii_case(word) {
        return None;
    }
    if !head.is_empty() && !head.chars().next_back().is_some_and(char::is_whitespace) {
        return None;
    }
    Some(head.trim_end())
}

/// Parses one exact angle written as a rational multiple of pi, a degree
/// measure with a degree suffix, or a bare zero/integer turn form. A bare
/// rational radian such as `2` is not a rational number of turns, so it stays
/// grey rather than being approximated against pi.
fn constant_angle(text: &str) -> Result<TrigAngle, StepError> {
    let text = text.trim();
    let (body, unit) = if let Some(body) = text.strip_suffix('°') {
        (body.trim(), Some(AngleUnit::Degrees))
    } else {
        let mut found = None;
        for (word, unit) in [
            ("degrees", AngleUnit::Degrees),
            ("degree", AngleUnit::Degrees),
            ("deg", AngleUnit::Degrees),
            ("radians", AngleUnit::Radians),
            ("radian", AngleUnit::Radians),
            ("rad", AngleUnit::Radians),
        ] {
            if let Some(body) = strip_suffix_word(text, word) {
                found = Some((body, Some(unit)));
                break;
            }
        }
        found.unwrap_or((text, None))
    };
    let expr = parse(body).map_err(trig_parse_error)?;
    if expr.names_x() {
        return Err(StepError::UnsupportedTrig);
    }
    match unit {
        Some(AngleUnit::Degrees) => {
            let degrees = expr.constant().ok_or(StepError::UnsupportedTrig)?;
            let turns = degrees
                .over(Rational::from_int(180))
                .ok_or(StepError::Overflow)?;
            Ok(TrigAngle {
                turns,
                unit: AngleUnit::Degrees,
            })
        }
        Some(AngleUnit::Radians) | None => const_angle(&expr),
    }
}

fn argument_unit(arg: &Expr) -> Result<AngleUnit, StepError> {
    match arg {
        Expr::X => Ok(AngleUnit::Radians),
        Expr::Angle(inner, unit) if matches!(**inner, Expr::X) => Ok(*unit),
        _ => Err(StepError::UnsupportedTrig),
    }
}

fn parse_interval(text: &str, unit: AngleUnit) -> Result<Interval, StepError> {
    let ops = relation_ops(text);
    if ops.len() != 2 {
        return Err(StepError::TrigForm);
    }
    let parts = operands(text, &ops)?;
    if parts[1].trim() != "x" {
        return Err(StepError::TrigForm);
    }
    let (lo_closed, hi_closed) = match (ops[0].2, ops[1].2) {
        (Op::Lt, Op::Lt) => (false, false),
        (Op::Lt, Op::Le) => (false, true),
        (Op::Le, Op::Lt) => (true, false),
        (Op::Le, Op::Le) => (true, true),
        _ => return Err(StepError::TrigForm),
    };
    let lo = constant_angle(parts[0])?;
    let hi = constant_angle(parts[2])?;
    if lo.unit != unit || hi.unit != unit {
        return Err(StepError::UnsupportedTrig);
    }
    if compare(lo.turns, hi.turns)? != Ordering::Less {
        return Err(StepError::TrigForm);
    }
    Ok(Interval {
        lo,
        lo_closed,
        hi,
        hi_closed,
    })
}

fn parse_equation(input: &str) -> Result<BoundedEquation, StepError> {
    let text = input.trim();
    let (equation_text, interval_text) = text.split_once(" for ").ok_or(StepError::TrigForm)?;
    let (left_text, right_text) =
        split_exact_equality(equation_text).ok_or(StepError::TrigForm)?;
    let left = parse(left_text).map_err(trig_parse_error)?;
    let right = parse(right_text).map_err(trig_parse_error)?;
    if right.names_x() {
        return Err(StepError::UnsupportedTrig);
    }
    let value = eval_constant(&right)?;
    let (function, unit) = match left {
        Expr::Sin(arg) => (TrigFunction::Sin, argument_unit(&arg)?),
        Expr::Cos(arg) => (TrigFunction::Cos, argument_unit(&arg)?),
        Expr::Tan(arg) => (TrigFunction::Tan, argument_unit(&arg)?),
        _ => return Err(StepError::UnsupportedTrig),
    };
    let interval = parse_interval(interval_text, unit)?;
    let solutions = solve(function, value, interval, unit)?;
    Ok(BoundedEquation { unit, solutions })
}

fn base_angles(function: TrigFunction, value: Algebraic) -> Result<Vec<Rational>, StepError> {
    let period = function.period();
    let mut base = Vec::new();
    for angle in trig_witness_angles() {
        if compare(angle.turns, period)? != Ordering::Less {
            continue;
        }
        match function.value_at(angle.turns) {
            Ok(actual) if actual == value => base.push(angle.turns),
            Ok(_) => {}
            Err(StepError::Undefined) => {}
            Err(error) => return Err(error),
        }
    }
    if base.is_empty() {
        return Err(StepError::UnsupportedTrig);
    }
    Ok(base)
}

fn floor_div(value: Rational, divisor: Rational) -> Result<i128, StepError> {
    let quotient = value.over(divisor).ok_or(StepError::Overflow)?;
    Ok(quotient.numer().div_euclid(quotient.denom()))
}

fn sort_angles(values: &mut [TrigAngle]) -> Result<(), StepError> {
    for i in 1..values.len() {
        let mut j = i;
        while j > 0 {
            if compare(values[j - 1].turns, values[j].turns)? != Ordering::Greater {
                break;
            }
            values.swap(j - 1, j);
            j -= 1;
        }
    }
    Ok(())
}

fn solve(
    function: TrigFunction,
    value: Algebraic,
    interval: Interval,
    unit: AngleUnit,
) -> Result<Vec<TrigAngle>, StepError> {
    let base = base_angles(function, value)?;
    let period = function.period();
    let mut out = Vec::new();
    for base_turn in base {
        let lower = interval
            .lo
            .turns
            .minus(base_turn)
            .ok_or(StepError::Overflow)?;
        let upper = interval
            .hi
            .turns
            .minus(base_turn)
            .ok_or(StepError::Overflow)?;
        let first = floor_div(lower, period)?;
        let last = floor_div(upper, period)?;
        let count = last
            .checked_sub(first)
            .and_then(|value| value.checked_add(1))
            .ok_or(StepError::Overflow)?;
        if usize::try_from(count).map_err(|_| StepError::Overflow)? > MAX_SOLUTIONS {
            return Err(StepError::UnsupportedTrig);
        }
        let mut k = first;
        while k <= last {
            let turn = Rational::from_int(k)
                .times(period)
                .ok_or(StepError::Overflow)?
                .plus(base_turn)
                .ok_or(StepError::Overflow)?;
            let angle = TrigAngle { turns: turn, unit };
            if interval.contains(angle)? {
                out.push(angle);
            }
            k = k.checked_add(1).ok_or(StepError::Overflow)?;
        }
    }
    sort_angles(&mut out)?;
    let mut dedup = Vec::with_capacity(out.len());
    for angle in out {
        if dedup.last().is_none_or(|last: &TrigAngle| last.turns != angle.turns) {
            dedup.push(angle);
        }
    }
    if dedup.len() > MAX_SOLUTIONS {
        return Err(StepError::UnsupportedTrig);
    }
    Ok(dedup)
}

fn parse_solution_list(input: &str) -> Result<Vec<TrigAngle>, StepError> {
    let pieces = split_disjunction(input)?;
    let mut out = Vec::new();
    for piece in pieces {
        let ops = relation_ops(piece);
        if ops.len() != 1 || ops[0].2 != Op::Eq {
            return Err(StepError::TrigForm);
        }
        let parts = operands(piece, &ops)?;
        if parts[0].trim() != "x" {
            return Err(StepError::TrigForm);
        }
        out.push(constant_angle(parts[1])?);
    }
    sort_angles(&mut out)?;
    let mut dedup = Vec::with_capacity(out.len());
    for angle in out {
        if dedup.last().is_none_or(|last: &TrigAngle| last.turns != angle.turns) {
            dedup.push(angle);
        }
    }
    Ok(dedup)
}

fn compare_solutions(
    equation: &BoundedEquation,
    claimed: &[TrigAngle],
) -> Result<Step, StepError> {
    if claimed.iter().any(|angle| angle.unit != equation.unit) {
        return Err(StepError::UnsupportedTrig);
    }
    // A false angle as written is red with that exact angle, even when
    // the claim also omits true ones.
    if let Some(at) = claimed
        .iter()
        .find(|angle| !equation.solutions.contains(angle))
    {
        return Ok(Step::Wrong {
            counterexample: Counterexample::trig(TrigEvidence::Solutions {
                missing: None,
                extra: Some(*at),
            }),
        });
    }
    // No false angle, but the complete set is not claimed: grey as
    // incomplete, never red. The claimed list is nonempty by construction.
    if equation
        .solutions
        .iter()
        .any(|angle| !claimed.contains(angle))
    {
        return Ok(Step::Unsupported(StepError::IncompleteSolutions));
    }
    Ok(Step::Right)
}

/// Compares a bounded equation's exact finite solution set with a solution
/// list. The previous line must be the equation with its interval; the
/// current line is `x = angle` or an `or` list. General periodic families are
/// not accepted because their parameter restrictions are not represented.
pub(super) fn check(previous: &str, current: &str) -> Result<Step, StepError> {
    if looks_like_equation(previous) {
        let equation = parse_equation(previous)?;
        if previous.trim() == current.trim() {
            return Ok(Step::Right);
        }
        return match parse_solution_list(current) {
            Ok(claimed) => compare_solutions(&equation, &claimed),
            Err(error) if looks_like_solution(current) => Err(error),
            Err(_) => Err(StepError::MixedForms),
        };
    }
    if looks_like_equation(current) {
        let _ = parse_equation(current)?;
        return Err(StepError::MixedForms);
    }
    Err(StepError::NoContext)
}
