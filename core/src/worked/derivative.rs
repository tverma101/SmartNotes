//! Derivatives, from `d/dx (...)` or a function and its `dy/dx`.

use super::Step;

/// The steps from the last line of `page` to the answer.
pub(super) fn plan(_page: &[&str], _wrong: Option<&str>) -> Option<Vec<Step>> {
    None
}
