//! A long list under one name stays quick. Kept in its own test binary so
//! the wall-clock guard runs without competing with the rest of the calc
//! tests for CPU.
use smartnotes::check::{check, LineState};
use smartnotes::words::checks;

fn is_proved(state: &LineState) -> bool {
    matches!(
        state,
        LineState::Proven
            | LineState::Recovered
            | LineState::Derivative { .. }
            | LineState::Limit { .. }
            | LineState::Given
    )
}

/// `+` proven, `x` wrong or carried, `?` anything that claims nothing, the
/// same in a box and in a typed one.
fn marks(page: &[&str]) -> String {
    let mark = |state: &LineState| match state {
        LineState::Wrong { .. } | LineState::Carried { .. } => 'x',
        state if is_proved(state) => '+',
        _ => '?',
    };
    let boxed: String = check(page).lines.iter().map(mark).collect();
    let typed: String = checks(&page.join("\n")).iter().map(|state| state.as_ref().map_or('?', mark)).collect();
    assert_eq!(boxed, typed, "{page:?}");
    boxed
}

#[test]
fn a_long_list_under_one_name_stays_quick() {
    let page: Vec<String> = (1..=80)
        .flat_map(|k| [format!("f(x) = {k}x^3 + x"), format!("f'(x) = {}x^2 + 1", 3 * k), format!("f(1) = {}", k + 1), format!("f'(1) = {}", 3 * k + 1)])
        .collect();
    let page: Vec<&str> = page.iter().map(String::as_str).collect();
    let start = std::time::Instant::now();
    assert_eq!(marks(&page), "?+++".repeat(80));
    assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());
}
