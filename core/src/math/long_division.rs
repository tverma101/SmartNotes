//! Structured whole-number long division (CHK-10), checked exactly.
//!
//! The record fed here is not a reader transcript. Its roles come from a
//! verified source the app owns: the division scaffold the user placed
//! inside a boxed question ([`crate::scaffold`]). Each scaffold cell is
//! read separately through the existing reader seam, and this module
//! only decides, in integer arithmetic, whether the parsed cell values
//! are the division they claim to be. Nothing here guesses a role from
//! how ink looks, and nothing here touches the ink.
//!
//! A record is judged only when it is complete. An incomplete record
//! (skipped or stopped work, unreadable cells) is grey at every cell,
//! never red and never green, with two exceptions that are wrong no
//! matter how the rest of the record stands: a divisor of zero, and a
//! claimed final remainder that is not below the divisor in the
//! partial-quotients layout. Missing digits are never guessed: an empty
//! or unreadable cell makes the record incomplete, while a confidently
//! read cell whose value disagrees with the exact division is red at
//! that cell's row.
//!
//! Numbers are bounded whole numbers: every cell holds at most
//! [`MAX_DIGITS`] digits, so all arithmetic stays exact in `i64`.
//! Decimals and polynomial long division are out of scope.
use serde::{Deserialize, Serialize};

use super::LongDivisionEvidence;

/// Which long-division layout a scaffold (or record) uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum DivKind {
    /// The standard bracket layout: divisor beside the dividend, a
    /// quotient digit over each consumed place, then a product row and
    /// a remainder row with the next digit brought down.
    Bracket,
    /// Partial quotients: each chunk subtracted in turn is a positive
    /// multiple of the divisor, the running remainders fall to a final
    /// remainder below the divisor, and the chunks sum to the claimed
    /// quotient.
    Partial,
}

/// The most digits one scaffold cell may hold and still be judged.
/// Fifteen digits keep every step (a partial dividend below ten times
/// the divisor, chunk sums of at most eight cells) exact in `i64`.
pub const MAX_DIGITS: usize = 15;

/// One cell's verdict in a scaffold record.
#[derive(Clone, Debug, PartialEq)]
pub enum CellVerdict {
    /// The cell holds exactly the value the division requires.
    Right,
    /// The cell certainly holds a different value, with the witness.
    Wrong(LongDivisionEvidence),
    /// The record or cell is incomplete or unreadable: grey.
    Grey,
}

impl CellVerdict {
    fn wrong(evidence: LongDivisionEvidence) -> Self {
        CellVerdict::Wrong(evidence)
    }
}

fn grey_vec(n: usize) -> Vec<CellVerdict> {
    vec![CellVerdict::Grey; n]
}

/// Parses one scaffold cell's transcript as a nonnegative whole number.
///
/// Only digit characters (reader spacing aside) are accepted, at most
/// [`MAX_DIGITS`] of them. Returns the value and the digit string with
/// spacing removed, leading zeros kept, because the bracket simulation
/// consumes digits place by place. Anything else — a sign, letters, an
/// empty reading, too many digits — is `None`, which the checkers treat
/// as an unreadable cell (grey), never as a guessed number.
pub fn parse_cell(text: &str) -> Option<(i64, String)> {
    let digits: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    if digits.is_empty() || digits.len() > MAX_DIGITS || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let mut value: i64 = 0;
    for b in digits.bytes() {
        value = value.checked_mul(10)?.checked_add(i64::from(b - b'0'))?;
    }
    Some((value, digits))
}

/// One step of the canonical bracket division.
struct ExpectedStep {
    product: i64,
    /// What the remainder row must show: the remainder with the next
    /// digit brought down beside it, or the final remainder itself on
    /// the last step.
    remainder_row: i64,
}

/// The canonical bracket division of `dividend` (by its digit string)
/// by `divisor > 0`: the true quotient and one expected step per
/// consumed place, from the first place whose partial dividend reaches
/// the divisor. A dividend below the divisor has quotient zero and no
/// steps. Every partial dividend stays below ten times the divisor, so
/// each quotient digit is a single digit and the arithmetic is exact.
fn simulate(dividend_digits: &str, divisor: i64) -> (i64, Vec<ExpectedStep>) {
    debug_assert!(divisor > 0);
    let digits: Vec<i64> = dividend_digits.bytes().map(|b| i64::from(b - b'0')).collect();
    let mut quotient: i64 = 0;
    let mut steps: Vec<ExpectedStep> = Vec::new();
    let mut acc: i64 = 0;
    let mut started = false;
    for &digit in digits.iter() {
        acc = acc * 10 + digit;
        if !started && acc < divisor {
            continue;
        }
        started = true;
        let q = acc / divisor;
        let product = q * divisor;
        let remainder = acc - product;
        quotient = quotient * 10 + q;
        steps.push(ExpectedStep { product, remainder_row: remainder });
        acc = remainder;
    }
    // Fold the brought-down digit into each remainder row but the last.
    for i in 0..steps.len().saturating_sub(1) {
        // The digit brought down after step `i` is the dividend digit
        // after every digit consumed so far. Steps consume places from
        // the first started place onward, one per step.
        let first = digits.len() - steps.len();
        steps[i].remainder_row = steps[i].remainder_row * 10 + digits[first + i + 1];
    }
    (quotient, steps)
}

/// Checks a standard bracket record. Cell order matches the scaffold:
/// divisor, dividend, quotient, then one `(product, remainder)` pair
/// per work row. `dividend` carries its digit string for the place-by-
/// place simulation.
///
/// The record is complete only when the quotient cell and every
/// expected step's cells are confidently read. An incomplete record is
/// grey at every cell (a skipped or stopped division is never red),
/// except that a divisor of zero is red at the divisor cell on its
/// own. A complete record judges each cell against the canonical
/// division: the quotient by its exact value, each product and each
/// remainder row (remainder with the next digit brought down, final
/// remainder on the last row) exactly, and any work row written after
/// the division finished as wrong at that row.
pub fn check_bracket(
    divisor: Option<i64>,
    dividend: Option<(i64, &str)>,
    quotient: Option<i64>,
    steps: &[(Option<i64>, Option<i64>)],
) -> Vec<CellVerdict> {
    let n = 3 + 2 * steps.len();
    if divisor == Some(0) {
        let mut out = grey_vec(n);
        out[0] = CellVerdict::wrong(LongDivisionEvidence::DivisorZero {
            dividend: dividend.map_or(0, |(v, _)| v),
        });
        return out;
    }
    let (Some(divisor), Some((_, digits))) = (divisor, dividend) else {
        return grey_vec(n);
    };
    let (expected_q, expected) = simulate(digits, divisor);
    if expected.len() > steps.len() {
        // The scaffold has no row for a step this division needs.
        return grey_vec(n);
    }
    let complete = quotient.is_some()
        && steps[..expected.len()].iter().all(|(p, r)| p.is_some() && r.is_some());
    if !complete {
        return grey_vec(n);
    }
    let mut out = grey_vec(n);
    out[0] = CellVerdict::Right;
    out[1] = CellVerdict::Right;
    out[2] = match quotient {
        Some(q) if q == expected_q => CellVerdict::Right,
        Some(q) => CellVerdict::wrong(LongDivisionEvidence::Quotient { expected: expected_q, claimed: q }),
        None => CellVerdict::Grey,
    };
    for (i, (product, remainder)) in steps.iter().enumerate() {
        let slot = 3 + 2 * i;
        if i < expected.len() {
            let e = &expected[i];
            out[slot] = match product {
                Some(v) if *v == e.product => CellVerdict::Right,
                Some(v) => CellVerdict::wrong(LongDivisionEvidence::Product {
                    step: i,
                    expected: e.product,
                    claimed: *v,
                }),
                None => CellVerdict::Grey,
            };
            out[slot + 1] = match remainder {
                Some(v) if *v == e.remainder_row => CellVerdict::Right,
                Some(v) => CellVerdict::wrong(LongDivisionEvidence::Remainder {
                    step: i,
                    expected: e.remainder_row,
                    claimed: *v,
                }),
                None => CellVerdict::Grey,
            };
        } else {
            // Work written after the division finished.
            out[slot] = match product {
                Some(v) => CellVerdict::wrong(LongDivisionEvidence::ExtraStep { step: i, claimed: *v }),
                None => CellVerdict::Grey,
            };
            out[slot + 1] = match remainder {
                Some(v) => CellVerdict::wrong(LongDivisionEvidence::ExtraStep { step: i, claimed: *v }),
                None => CellVerdict::Grey,
            };
        }
    }
    out
}

/// Checks a partial-quotients record. Cell order matches the scaffold:
/// divisor, dividend, claimed quotient, claimed final remainder, then
/// one `(subtracted chunk, running remainder)` pair per chunk row.
///
/// The record is complete only when the quotient and final-remainder
/// cells are read, the chunk rows form a gapless run of at least one
/// fully read row, and every later row is empty. An incomplete record
/// is grey at every cell, except that a divisor of zero is red at the
/// divisor cell and a claimed final remainder at or above the divisor
/// is red at the final-remainder cell, each on its own. A complete
/// record requires every chunk to be a positive multiple of the
/// divisor no larger than what remains, every running remainder to be
/// exactly the dividend less the chunks so far (so the remainders stay
/// nonnegative and keep falling), the chunks to sum to the claimed
/// quotient, and the final remainder to be exactly what is left and
/// below the divisor; the first cell that breaks its rule is red at
/// its own row with the exact witness.
pub fn check_partial(
    divisor: Option<i64>,
    dividend: Option<i64>,
    quotient: Option<i64>,
    final_remainder: Option<i64>,
    chunks: &[(Option<i64>, Option<i64>)],
) -> Vec<CellVerdict> {
    let n = 4 + 2 * chunks.len();
    if divisor == Some(0) {
        let mut out = grey_vec(n);
        out[0] = CellVerdict::wrong(LongDivisionEvidence::DivisorZero { dividend: dividend.unwrap_or(0) });
        return out;
    }
    let Some(divisor) = divisor else { return grey_vec(n) };
    let Some(final_remainder) = final_remainder else { return grey_vec(n) };
    // A claimed final remainder that is not below the divisor is wrong
    // on its own, even when the rest of the record stopped short.
    if final_remainder >= divisor {
        let mut out = grey_vec(n);
        out[3] = CellVerdict::wrong(LongDivisionEvidence::RemainderTooLarge {
            claimed: final_remainder,
            divisor,
        });
        return out;
    }
    let Some(dividend) = dividend else { return grey_vec(n) };
    // The used chunk rows: a gapless run of full rows, then empties.
    let used = chunks.iter().take_while(|(s, a)| s.is_some() && a.is_some()).count();
    let complete = used >= 1
        && quotient.is_some()
        && chunks[used..].iter().all(|(s, a)| s.is_none() && a.is_none());
    if !complete {
        return grey_vec(n);
    }
    let quotient = quotient.unwrap();
    let subs: Vec<i64> = chunks[..used].iter().map(|(s, _)| s.unwrap()).collect();
    let mut out = grey_vec(n);
    out[0] = CellVerdict::Right;
    out[1] = CellVerdict::Right;
    // Running remainders from the claimed chunks, exactly.
    let mut remaining = dividend;
    let mut sum: i64 = 0;
    for (i, &(sub, after)) in chunks[..used].iter().enumerate() {
        let sub = sub.unwrap();
        let after = after.unwrap();
        let slot = 4 + 2 * i;
        out[slot] = if sub % divisor != 0 {
            CellVerdict::wrong(LongDivisionEvidence::ChunkNotMultiple {
                step: i,
                chunk: sub,
                divisor,
                remainder: sub % divisor,
            })
        } else if sub == 0 {
            CellVerdict::wrong(LongDivisionEvidence::ChunkZero { step: i })
        } else if sub > remaining {
            CellVerdict::wrong(LongDivisionEvidence::ChunkTooLarge {
                step: i,
                chunk: sub,
                remaining,
            })
        } else {
            CellVerdict::Right
        };
        remaining -= sub;
        sum += sub;
        out[slot + 1] = if after == remaining {
            CellVerdict::Right
        } else {
            CellVerdict::wrong(LongDivisionEvidence::RunningRemainder {
                step: i,
                expected: remaining,
                claimed: after,
            })
        };
    }
    out[2] = if subs.iter().all(|s| s % divisor == 0) {
        let expected = sum / divisor;
        if quotient == expected {
            CellVerdict::Right
        } else {
            CellVerdict::wrong(LongDivisionEvidence::ChunkSum { expected, claimed: quotient })
        }
    } else {
        CellVerdict::Grey
    };
    out[3] = if final_remainder == remaining {
        CellVerdict::Right
    } else {
        CellVerdict::wrong(LongDivisionEvidence::FinalRemainder {
            expected: remaining,
            claimed: final_remainder,
        })
    };
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bracket(quotient: i64, steps: &[(i64, i64)]) -> Vec<CellVerdict> {
        // 735 ÷ 7 = 105: products 7, 0, 35; remainder rows 3, 35, 0.
        let owned: Vec<(Option<i64>, Option<i64>)> =
            steps.iter().map(|&(p, r)| (Some(p), Some(r))).collect();
        check_bracket(Some(7), Some((735, "735")), Some(quotient), &owned)
    }

    #[test]
    fn bracket_correct_work_is_right() {
        let v = bracket(105, &[(7, 3), (0, 35), (35, 0)]);
        assert_eq!(v.len(), 3 + 2 * 3);
        assert!(v.iter().all(|c| *c == CellVerdict::Right), "{v:?}");
    }

    #[test]
    fn bracket_wrong_product_is_red_at_its_row_only() {
        let v = bracket(105, &[(7, 3), (0, 35), (34, 0)]);
        assert_eq!(
            v[7],
            CellVerdict::Wrong(LongDivisionEvidence::Product { step: 2, expected: 35, claimed: 34 })
        );
        assert!(v.iter().enumerate().all(|(i, c)| i == 7 || *c == CellVerdict::Right), "{v:?}");
    }

    #[test]
    fn bracket_wrong_quotient_digit_is_red() {
        let v = bracket(115, &[(7, 3), (0, 35), (35, 0)]);
        assert_eq!(
            v[2],
            CellVerdict::Wrong(LongDivisionEvidence::Quotient { expected: 105, claimed: 115 })
        );
    }

    #[test]
    fn bracket_wrong_remainder_row_is_red() {
        // Remainder row 0 must show the brought-down 3 beside remainder 0.
        let v = bracket(105, &[(7, 30), (0, 35), (35, 0)]);
        assert_eq!(
            v[4],
            CellVerdict::Wrong(LongDivisionEvidence::Remainder { step: 0, expected: 3, claimed: 30 })
        );
    }

    #[test]
    fn bracket_skipped_step_is_grey_never_red() {
        let steps = [(Some(7), Some(3)), (None, None), (Some(35), Some(0))];
        let v = check_bracket(Some(7), Some((735, "735")), Some(105), &steps);
        assert!(v.iter().all(|c| *c == CellVerdict::Grey), "{v:?}");
    }

    #[test]
    fn bracket_stopped_record_is_grey() {
        let steps = [(Some(7), Some(3)), (None, None)];
        let v = check_bracket(Some(7), Some((735, "735")), Some(105), &steps);
        assert!(v.iter().all(|c| c == &CellVerdict::Grey));
    }

    #[test]
    fn bracket_division_by_zero_is_red_at_the_divisor() {
        let v = check_bracket(Some(0), Some((735, "735")), None, &[]);
        assert_eq!(v[0], CellVerdict::wrong(LongDivisionEvidence::DivisorZero { dividend: 735 }));
        assert!(v[1..].iter().all(|c| *c == CellVerdict::Grey));
    }

    #[test]
    fn bracket_extra_work_after_completion_is_red() {
        let v = bracket(105, &[(7, 3), (0, 35), (35, 0), (5, 5)]);
        assert_eq!(v[9], CellVerdict::wrong(LongDivisionEvidence::ExtraStep { step: 3, claimed: 5 }));
        assert_eq!(v[10], CellVerdict::wrong(LongDivisionEvidence::ExtraStep { step: 3, claimed: 5 }));
    }

    #[test]
    fn bracket_dividend_below_divisor() {
        // 3 ÷ 7: quotient 0, no steps.
        let v = check_bracket(Some(7), Some((3, "3")), Some(0), &[(None, None)]);
        assert_eq!(v[0], CellVerdict::Right);
        assert_eq!(v[2], CellVerdict::Right);
        let wrong = check_bracket(Some(7), Some((3, "3")), Some(1), &[(None, None)]);
        assert_eq!(
            wrong[2],
            CellVerdict::Wrong(LongDivisionEvidence::Quotient { expected: 0, claimed: 1 })
        );
    }

    #[test]
    fn bracket_place_value_with_leading_skip() {
        // 1728 ÷ 16 = 108: partials 17, 12, 128; products 16, 0, 128.
        let steps = [(16, 12), (0, 128), (128, 0)];
        let owned: Vec<_> = steps.iter().map(|&(p, r)| (Some(p), Some(r))).collect();
        let v = check_bracket(Some(16), Some((1728, "1728")), Some(108), &owned);
        assert!(v.iter().all(|c| *c == CellVerdict::Right), "{v:?}");
    }

    #[test]
    fn bracket_remainder_below_divisor_at_the_end() {
        // 17 ÷ 3 = 5 remainder 2.
        let v = check_bracket(Some(3), Some((17, "17")), Some(5), &[(Some(15), Some(2))]);
        assert!(v.iter().all(|c| *c == CellVerdict::Right), "{v:?}");
        // Claiming remainder 5 (not below the divisor) disagrees exactly.
        let v = check_bracket(Some(3), Some((17, "17")), Some(5), &[(Some(15), Some(5))]);
        assert_eq!(
            v[4],
            CellVerdict::Wrong(LongDivisionEvidence::Remainder { step: 0, expected: 2, claimed: 5 })
        );
    }

    fn partial(quotient: i64, fin: i64, chunks: &[(i64, i64)]) -> Vec<CellVerdict> {
        let owned: Vec<(Option<i64>, Option<i64>)> =
            chunks.iter().map(|&(s, a)| (Some(s), Some(a))).collect();
        check_partial(Some(7), Some(735), Some(quotient), Some(fin), &owned)
    }

    #[test]
    fn partial_correct_chunks_are_right() {
        let v = partial(105, 0, &[(700, 35), (35, 0)]);
        assert!(v.iter().all(|c| *c == CellVerdict::Right), "{v:?}");
    }

    #[test]
    fn partial_wrong_chunk_is_red_at_its_row() {
        // 705 is not a multiple of 7 (705 = 7*100 + 5).
        let v = partial(105, 0, &[(705, 30), (35, 0)]);
        assert_eq!(
            v[4],
            CellVerdict::Wrong(LongDivisionEvidence::ChunkNotMultiple {
                step: 0,
                chunk: 705,
                divisor: 7,
                remainder: 5,
            })
        );
    }

    #[test]
    fn partial_wrong_running_remainder_is_red() {
        let v = partial(105, 0, &[(700, 36), (35, 0)]);
        assert_eq!(
            v[5],
            CellVerdict::Wrong(LongDivisionEvidence::RunningRemainder { step: 0, expected: 35, claimed: 36 })
        );
    }

    #[test]
    fn partial_wrong_chunk_sum_is_red_at_the_quotient() {
        let v = partial(106, 0, &[(700, 35), (35, 0)]);
        assert_eq!(
            v[2],
            CellVerdict::Wrong(LongDivisionEvidence::ChunkSum { expected: 105, claimed: 106 })
        );
    }

    #[test]
    fn partial_final_remainder_too_large_is_red() {
        // Stopped after subtracting 700 and claiming 35 is final: 35 >= 7.
        let chunks = [(Some(700), Some(35)), (None, None)];
        let v = check_partial(Some(7), Some(735), Some(100), Some(35), &chunks);
        assert_eq!(
            v[3],
            CellVerdict::Wrong(LongDivisionEvidence::RemainderTooLarge { claimed: 35, divisor: 7 })
        );
        assert!(v.iter().enumerate().all(|(i, c)| i == 3 || *c == CellVerdict::Grey), "{v:?}");
    }

    #[test]
    fn partial_stopped_record_is_grey() {
        let chunks = [(Some(700), Some(35)), (None, None)];
        let v = check_partial(Some(7), Some(735), Some(100), None, &chunks);
        assert!(v.iter().all(|c| *c == CellVerdict::Grey), "{v:?}");
    }

    #[test]
    fn partial_zero_chunk_and_overshoot_are_red() {
        let v = partial(105, 0, &[(0, 735), (700, 35), (35, 0)]);
        assert_eq!(v[4], CellVerdict::Wrong(LongDivisionEvidence::ChunkZero { step: 0 }));
        let v = partial(200, 0, &[(1400, 0)]);
        assert_eq!(
            v[4],
            CellVerdict::Wrong(LongDivisionEvidence::ChunkTooLarge { step: 0, chunk: 1400, remaining: 735 })
        );
    }

    #[test]
    fn partial_division_by_zero_is_red() {
        let v = check_partial(Some(0), Some(735), None, None, &[]);
        assert_eq!(v[0], CellVerdict::wrong(LongDivisionEvidence::DivisorZero { dividend: 735 }));
    }

    #[test]
    fn parse_cell_bounds() {
        assert_eq!(parse_cell("735"), Some((735, "735".into())));
        assert_eq!(parse_cell("7 35"), Some((735, "735".into())));
        assert_eq!(parse_cell("007"), Some((7, "007".into())));
        assert_eq!(parse_cell(""), None);
        assert_eq!(parse_cell("-7"), None);
        assert_eq!(parse_cell("7x"), None);
        assert_eq!(parse_cell("1234567890123456"), None, "sixteen digits is outside the slice");
        assert_eq!(parse_cell("123456789012345").map(|(v, _)| v), Some(123_456_789_012_345));
    }
}
