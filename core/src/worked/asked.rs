//! Where a function has a value: `f(x) = 0`, `f(x) = g(x)`, `f'(x) = 4`, and
//! the point of the mean value theorem. The equation is written out, then
//! solved like any other.

use super::Step;
use crate::math::FunctionScope;

/// The steps from a last line that asks where a function has a value.
pub(super) fn plan(page: &[&str], _wrong: Option<&str>) -> Option<Vec<Step>> {
    let last = page.last()?.trim();
    let read = crate::asked::read(page);
    let lines = crate::asked::over(page, &read);
    let scope = FunctionScope::new(&lines);
    let ratio = lines.last()?;
    if scope.is_mean_value(ratio) {
        return mean_value(&scope, ratio);
    }
    let (equation, why) = match read.last()? {
        Some(line) if !line.contains('\'') => (line.clone(), crate::asked::why(last)?),
        _ => crate::asked::slope(last, &scope)?,
    };
    solved(equation, why)
}

/// The equation, then the steps that solve it.
fn solved(equation: String, why: String) -> Option<Vec<Step>> {
    let more = super::algebra::plan(&[&equation], None).unwrap_or_default();
    Some(std::iter::once(Step::new(equation, why)).chain(more).collect())
}

/// From `f'(c) = (f(b) - f(a))/(b - a)` to the `c` inside the interval.
pub(super) fn mean_value(scope: &FunctionScope, ratio: &str) -> Option<Vec<Step>> {
    let (equation, low, high) = scope.mean_value_equation(ratio)?;
    let mut steps = solved(equation, "Set the derivative equal to the average slope.".into())?;
    let answers: Vec<String> = steps.last()?.line.split(" or ").map(str::to_string).collect();
    let kept: Vec<&str> = answers.iter().map(String::as_str).filter(|one| scope.mean_value_keeps(ratio, one)).collect();
    if steps.len() > 1 && !kept.is_empty() && kept.len() < answers.len() {
        steps.push(Step::new(kept.join(" or "), format!("Keep what is between {low} and {high}.")));
    }
    Some(steps)
}
