//! Exact `mean(...)` and `median(...)` claims over a written list.
//!
//! The parenthesised list is the inline form of the statistics lane. A mean
//! list with one missing value is solved for the written letter and checked
//! as an ordinary one-variable equation, so `x = 9` is green and `x = 8` is
//! red without the letter being fixed to `x`.

use smartnotes::check::{check, LineState};
use smartnotes::math::{
    check_step, is_stats_claim, stats_claim, Counterexample, Rational, StatKind, StatsCheck,
    StatsEvidence, Step,
};
use smartnotes::words::checks;

#[test]
fn mean_and_median_of_a_parenthesised_list_are_exact_claims() {
    for line in [
        "mean(3,5,7)=5",
        "mean(3, 5, 7) = 15/3",
        "mean (3, 5, 7) = 5",
        "mean(7)=7",
        "median(3,5,7)=5",
        "median(7)=7",
        "median(4,6,7,9)=13/2",
        "median(4,6,7,9)=6.5",
    ] {
        assert_eq!(stats_claim(line), Ok(StatsCheck::Right), "{line}");
    }
    assert_eq!(
        stats_claim("mean(3,5,7)=6"),
        Ok(StatsCheck::Wrong {
            evidence: StatsEvidence::Value {
                statistic: StatKind::Mean,
                actual: Rational::from_int(5),
                claimed: Rational::from_int(6),
            },
        })
    );
    assert_eq!(
        stats_claim("median(3,5,7)=6"),
        Ok(StatsCheck::Wrong {
            evidence: StatsEvidence::Value {
                statistic: StatKind::Median,
                actual: Rational::from_int(5),
                claimed: Rational::from_int(6),
            },
        })
    );
}

#[test]
fn an_uneven_mean_stays_an_exact_fraction() {
    assert_eq!(stats_claim("mean(1,2,2)=5/3"), Ok(StatsCheck::Right));
    assert_eq!(
        stats_claim("mean(1,2,2)=1.6667"),
        Ok(StatsCheck::Wrong {
            evidence: StatsEvidence::Value {
                statistic: StatKind::Mean,
                actual: Rational::new(5, 3).unwrap(),
                claimed: Rational::new(16667, 10000).unwrap(),
            },
        })
    );
    assert_eq!(
        stats_claim("mean(1,2,2)=1.6666666666666667"),
        Ok(StatsCheck::Wrong {
            evidence: StatsEvidence::Value {
                statistic: StatKind::Mean,
                actual: Rational::new(5, 3).unwrap(),
                claimed: Rational::new(16666666666666667, 10000000000000000).unwrap(),
            },
        })
    );
    assert_eq!(stats_claim("mean(1,4)=2.5"), Ok(StatsCheck::Right));
    assert_eq!(stats_claim("mean(1,2,3)=2.0"), Ok(StatsCheck::Right));
}

#[test]
fn one_missing_mean_value_is_solved_for_the_written_letter() {
    for box_text in [
        "mean(3,5,7,x)=6\nx=9",
        "mean(3,5,7,a)=6\na=9",
        "mean(3,5,7,n)=6\nn=9",
        "mean(3,5,7,theta)=6\ntheta=9",
        "mean(3,5,7,θ)=6\nθ=9",
        "mean(3,5,7,A)=6\nA=9",
    ] {
        let states = checks(box_text);
        assert_eq!(
            states[0],
            Some(LineState::Premise),
            "the equation is context: {box_text}"
        );
        assert_eq!(states[1], Some(LineState::Proven), "{box_text}");
    }
    let red = checks("mean(3,5,7,x)=6\nx=8");
    let Some(LineState::Wrong { counterexample }) = &red[1] else {
        panic!("a false answer must be red: {red:?}");
    };
    assert_eq!(counterexample.values(), [('x', Rational::from_int(8))]);
    let red = checks("mean(3,5,7,a)=6\na=8");
    let Some(LineState::Wrong { counterexample }) = &red[1] else {
        panic!("a false answer must be red: {red:?}");
    };
    assert_eq!(counterexample.values(), [('a', Rational::from_int(8))]);
    let red = checks("mean(3,5,7,theta)=6\ntheta=8");
    let Some(LineState::Wrong { counterexample }) = &red[1] else {
        panic!("a false answer must be red: {red:?}");
    };
    assert_eq!(counterexample.values(), [('θ', Rational::from_int(8))]);
}

#[test]
fn a_missing_mean_equation_compares_as_an_ordinary_equation() {
    assert_eq!(check_step("mean(3,5,7,x)=6", "x=9"), Step::Right);
    // A different letter is a different variable, not the internal `x`.
    for pair in [
        ("mean(3,5,7,a)=6", "x=9"),
        ("mean(3,5,7,x)=6", "y=9"),
        ("mean(3,5,7,theta)=6", "x=9"),
        ("mean(3,5,7,a)=6", "a+x=18"),
        ("a+x=18", "mean(3,5,7,a)=6"),
    ] {
        assert!(
            matches!(check_step(pair.0, pair.1), Step::Unsupported(_)),
            "{} then {} must stay grey: {:?}",
            pair.0,
            pair.1,
            check_step(pair.0, pair.1)
        );
    }
    assert_eq!(check_step("mean(3,5,7,n)=6", "2n=18"), Step::Right);
    assert_eq!(
        check_step("mean(3,5,7,n)=6", "n=8"),
        Step::Wrong {
            counterexample: Counterexample::point(vec![('n', Rational::from_int(8))]),
        }
    );
    assert_eq!(
        check_step("mean(3,5,7,n)=6", "n=9 or n=10"),
        Step::Wrong {
            counterexample: Counterexample::point(vec![('n', Rational::from_int(10))]),
        }
    );
}

#[test]
fn statistics_outside_mean_and_median_lists_stay_grey() {
    for line in [
        "variance(1,2,3)=2/3",
        "population variance(1,2,3)=2/3",
        "standard deviation(1,2,3)=1",
        "mean(3,5,7,)=5",
        "mean(3 5 7)=5",
        "mean()=0",
    ] {
        assert!(!is_stats_claim(line), "{line} is not a readable claim");
        assert!(stats_claim(line).is_err(), "{line} must stay grey");
    }
    assert!(!is_stats_claim("mean(3,5,7,x)=6"));
    assert!(!is_stats_claim("median(3,5,7,x)=6"));
    // An unreadable value chain is still this lane's claim, so it stays grey
    // instead of becoming an algebra verdict.
    assert!(is_stats_claim("mean(3,5,7)=x"));
    assert_eq!(stats_claim("mean(3,5,7)=x"), Err(smartnotes::math::StepError::StatsForm));
    for text in ["median(3,5,7,x)=6\nx=5", "variance(1,2,3)=2/3"] {
        let states = checks(text);
        assert!(
            states.iter().all(|state| !matches!(
                state,
                Some(LineState::Proven | LineState::Wrong { .. } | LineState::Stats)
            )),
            "{text} must stay grey: {states:?}"
        );
    }
}

#[test]
fn existing_bracket_and_scoped_claims_keep_their_verdicts() {
    for line in [
        "mean of [1, 2, 3] = 2",
        "mean of [1, 2, 3] = 3",
        "median of [2, 3, 3, 7, 10] = 3",
    ] {
        assert!(is_stats_claim(line), "{line}");
    }
    assert_eq!(
        check(&["data = [2, 3, 3, 7, 10]", "mean = 5", "median = 4"]).lines,
        vec![
            LineState::Premise,
            LineState::Stats,
            LineState::Wrong {
                counterexample: Counterexample::stats(StatsEvidence::Value {
                    statistic: StatKind::Median,
                    actual: Rational::from_int(3),
                    claimed: Rational::from_int(4),
                }),
            },
        ]
    );
}

#[test]
fn imaginary_and_euler_letters_are_not_mean_unknowns() {
    for letter in ["i", "e"] {
        let step = check_step(
            &format!("mean(3,5,7,{letter})=6"),
            &format!("{letter}=9"),
        );
        assert!(
            !matches!(step, Step::Right),
            "{letter} is not a real unknown: {step:?}"
        );
    }
}

#[test]
fn uppercase_physics_names_are_real_mean_unknowns() {
    for letter in ["E", "I"] {
        assert_eq!(
            check_step(
                &format!("mean(3,5,7,{letter})=6"),
                &format!("{letter}=9"),
            ),
            Step::Right,
            "{letter} is an ordinary physics name"
        );
    }
}
