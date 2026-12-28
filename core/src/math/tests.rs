use super::*;

/// The exact point a wrong step names, with whether the proven line has it
/// while the written one does not.
fn algebraic_witness(step: &Step) -> Option<(String, bool)> {
    match step {
        Step::Wrong { counterexample } => match counterexample.algebraic()? {
            AlgebraicEvidence::Point { at, missing } => Some((at.text(), *missing)),
            AlgebraicEvidence::Values { .. } | AlgebraicEvidence::ConstantValues { .. } | AlgebraicEvidence::Root { .. } => None,
        },
        _ => None,
    }
}

fn n(n: i128, d: i128) -> Expr {
    Expr::Number(Rational::new(n, d).unwrap())
}
fn x() -> Expr {
    Expr::X
}
fn add(a: Expr, b: Expr) -> Expr {
    Expr::Add(Box::new(a), Box::new(b))
}
fn sub(a: Expr, b: Expr) -> Expr {
    Expr::Sub(Box::new(a), Box::new(b))
}
fn mul(a: Expr, b: Expr) -> Expr {
    Expr::Mul(Box::new(a), Box::new(b))
}
fn pow(a: Expr, by: i32) -> Expr {
    Expr::Pow(Box::new(a), by)
}
fn value(s: &str) -> Rational {
    parse(s).unwrap().constant().unwrap()
}

#[test]
fn exact_fractions_and_decimals() {
    assert_eq!(value("1/2 + 1/3"), Rational::new(5, 6).unwrap());
    assert_eq!(value("1.5"), Rational::new(3, 2).unwrap());
    assert_eq!(value(".25"), Rational::new(1, 4).unwrap());
    assert_eq!(value("0.125 + 0.875"), Rational::ONE);
    assert_eq!(value("2.5 × 4"), Rational::from_int(10));
    assert_eq!(value("1 ÷ 8"), Rational::new(1, 8).unwrap());
    assert_eq!(
        parse("3/4").unwrap().constant(),
        parse("0.75").unwrap().constant()
    );
}

#[test]
fn precedence_parentheses_and_left_associativity() {
    assert_eq!(value("2 + 3 * 4"), Rational::from_int(14));
    assert_eq!(value("(2 + 3) * 4"), Rational::from_int(20));
    assert_eq!(value("8 / 4 / 2"), Rational::ONE);
    assert_eq!(value("2 - 3 - 4"), Rational::from_int(-5));
    assert_eq!(value("2 + 3 × (4 − 1)"), Rational::from_int(11));
}

#[test]
fn unary_minus_binds_outside_powers() {
    assert_eq!(value("-2^2"), Rational::from_int(-4));
    assert_eq!(value("(-2)^2"), Rational::from_int(4));
    assert_eq!(value("2^-2"), Rational::new(1, 4).unwrap());
    assert_eq!(value("--3"), Rational::from_int(3));
}

#[test]
fn implicit_multiplication() {
    assert_eq!(parse("2x"), Ok(mul(n(2, 1), x())));
    assert_eq!(parse("2(x+1)"), Ok(mul(n(2, 1), add(x(), n(1, 1)))));
    assert_eq!(parse("x(x+1)"), Ok(mul(x(), add(x(), n(1, 1)))));
    assert_eq!(
        parse("(x+1)(x-2)"),
        Ok(mul(add(x(), n(1, 1)), sub(x(), n(2, 1))))
    );
}

#[test]
fn superscript_and_caret_powers() {
    assert_eq!(parse("x^2"), Ok(pow(x(), 2)));
    assert_eq!(parse("x²"), Ok(pow(x(), 2)));
    assert_eq!(parse("x³"), Ok(pow(x(), 3)));
    assert_eq!(parse("x¹²"), Ok(pow(x(), 12)));
    assert_eq!(value("2^3"), Rational::from_int(8));
    assert_eq!(value("2²"), Rational::from_int(4));
    assert!(matches!(parse("(x+1)^2"), Ok(Expr::Pow(..))));
}

#[test]
fn non_integer_powers_fail_closed() {
    assert_eq!(parse("x^0.5"), Err(ParseError::NonIntegerPower));
    // A parenthesized fractional power of a variable base is a written
    // exponent now: the fractional-power derivative lane reads it. A
    // variable exponent in integer dress still refuses.
    assert!(matches!(parse("x^(1/3)"), Ok(Expr::Exp(..))));
    assert_eq!(parse("x^y"), Err(ParseError::NonIntegerPower));
    assert_eq!(parse("x^2x"), Err(ParseError::NonIntegerPower));
}

#[test]
fn parenthesized_half_powers_desugar_to_square_roots() {
    assert_eq!(parse("x^(1/2)"), Ok(Expr::Sqrt(Box::new(x()))));
    assert_eq!(parse("x^(0.5)"), Ok(Expr::Sqrt(Box::new(x()))));
    assert_eq!(parse("x^(2/2)"), Ok(pow(x(), 1)));
    assert_eq!(value("4^(1/2)"), Rational::from_int(2));
    assert_eq!(value("4^(3/2)"), Rational::from_int(8));
    assert_eq!(value("4^(-1/2)"), Rational::new(1, 2).unwrap());
    assert_eq!(value("9^(2/4)"), Rational::from_int(3));
}

#[test]
fn mixed_numbers_read_as_one_value() {
    use crate::check::{check, LineState};
    assert_eq!(value("2 1/2"), Rational::new(5, 2).unwrap());
    assert_eq!(value("2 1/2 + 1 3/4"), Rational::new(17, 4).unwrap());
    assert_eq!(value("-2 1/2"), Rational::new(-5, 2).unwrap());
    assert_eq!(value("2 12/5"), Rational::new(22, 5).unwrap());
    assert_eq!(
        check(&["x = 2 1/2 + 1 3/4", "x = 4 1/4"]).lines,
        vec![LineState::Premise, LineState::Proven]
    );
    assert_eq!(
        check_step("x=5/2", "x=2 1/2"),
        Step::Right
    );
    assert_eq!(
        check_step("2 1/2 + 1 3/4 = 4 1/4", "2 1/2 + 1 3/4 = 4 1/4"),
        Step::Right
    );
    assert!(matches!(
        check_step("2 1/2 + 1 3/4 = 4 1/4", "2 1/2 + 1 3/4 = 4 3/4"),
        Step::Wrong { .. }
    ));
    // A letter before a fraction is not a whole part, and two answers on
    // one line are never joined into a mixed number.
    assert_eq!(parse("x 1/2"), Err(ParseError::Unexpected('1')));
    assert!(parse("1 1/2, 3 1/2").is_err());
}

#[test]
fn plus_minus_claims_need_both_branches() {
    use crate::check::{check, LineState};
    assert_eq!(
        check(&["x^2 - 5x + 6 = 0", "x = (5 ± sqrt(1))/2"]).lines,
        vec![LineState::Premise, LineState::Proven]
    );
    assert!(matches!(
        check(&["x^2 - 5x + 6 = 0", "x = (5 ± sqrt(2))/2"]).lines[1],
        LineState::Wrong { .. }
    ));
    // Only the + reading holds, so the claim is not green.
    assert_eq!(
        check(&["x = 3", "x = (5 ± sqrt(1))/2"]).lines[1],
        LineState::Unsupported(StepError::MixedBranches)
    );
    assert_eq!(
        check_step("2 + 3 = 5", "2 ± 3 = 5"),
        Step::Unsupported(StepError::MixedBranches)
    );
    // Two independent ± signs can differ from the all-plus and all-minus
    // readings, so a line with more than one stays grey.
    assert_eq!(
        check_step(
            "(1 ± 1) + (1 ± 1) = 2 ± 2",
            "(1 ± 1) + (1 ± 1) = 2 ± 2"
        ),
        Step::Unsupported(StepError::MixedBranches)
    );
    assert_eq!(
        check_step("x^2 - 5x + 6 = 0", "x = (5 ± sqrt(1))/2"),
        Step::Right
    );
    // The written Unicode radical is the same square root.
    assert_eq!(value("√1"), Rational::ONE);
    assert_eq!(value("√4"), Rational::from_int(2));
    assert_eq!(
        check_step("x^2 - 5x + 6 = 0", "x = (5 ± √1)/2"),
        Step::Right
    );
}

#[test]
fn indexed_roots_read_like_fractional_powers() {
    use crate::check::{check, LineState};
    assert_eq!(parse("sqrt[3](8)"), parse("8^(1/3)"));
    assert_eq!(value("sqrt[3](8)"), Rational::from_int(2));
    assert_eq!(value("sqrt[3](8) + 1"), Rational::from_int(3));
    assert_eq!(value("sqrt[3](-8)"), Rational::from_int(-2));
    assert_eq!(value("√[3](8)"), Rational::from_int(2));
    assert_eq!(parse("sqrt[2](9)"), Ok(Expr::Sqrt(Box::new(n(9, 1)))));
    assert_eq!(check(&["sqrt[3](8) = 2"]).lines, vec![LineState::Proven]);
    assert_eq!(
        check(&["8^(1/3) = 2", "sqrt[3](8) = 2"]).lines,
        vec![LineState::Proven, LineState::Proven]
    );
    assert!(matches!(
        check(&["sqrt[3](8) = 3"]).lines[0],
        LineState::Wrong { .. }
    ));
    // A non-perfect root has no exact value here and stays grey.
    assert_eq!(parse("sqrt[3](2)"), Err(ParseError::UnsupportedRoot));
    assert_eq!(parse("sqrt[3]"), Err(ParseError::UnexpectedEnd));
}

#[test]
fn division_by_zero_fails_closed() {
    assert_eq!(parse("1/0"), Err(ParseError::DivisionByZero));
    assert_eq!(parse("x/(2-2)"), Err(ParseError::DivisionByZero));
}

#[test]
fn unsupported_input_is_named() {
    assert_eq!(parse(""), Err(ParseError::Empty));
    assert_eq!(parse("2+"), Err(ParseError::UnexpectedEnd));
    assert_eq!(parse("2 3"), Err(ParseError::Unexpected('3')));
    assert_eq!(parse("2."), Err(ParseError::Unexpected('.')));
    assert_eq!(parse("x+y"), Err(ParseError::MultipleVariables));
    assert_eq!(parse("x*y"), Err(ParseError::MultipleVariables));
    assert_eq!(parse("y"), Err(ParseError::UnsupportedVariable('y')));
    assert_eq!(parse("2%3"), Err(ParseError::Unexpected('%')));
    assert_eq!(parse("x=3"), Err(ParseError::Unexpected('=')));
}

#[test]
fn overflow_and_depth_fail_closed() {
    assert_eq!(
        parse("170141183460469231731687303715884105728"),
        Err(ParseError::Overflow)
    );
    assert_eq!(
        parse(&format!("{}x", "9".repeat(60))),
        Err(ParseError::Overflow)
    );
    let deep = "(".repeat(100) + "x" + &")".repeat(100);
    assert_eq!(parse(&deep), Err(ParseError::TooDeep));
    assert_eq!(
        parse("x^999999999999999999999"),
        Err(ParseError::PowerTooLarge)
    );
    assert_eq!(Rational::from_int(i128::MAX).plus(Rational::ONE), None);
    assert_eq!(Rational::from_int(1).over(Rational::ZERO), None);
}

#[test]
fn flat_chains_fail_closed() {
    // A flat chain builds a left-deep tree as deep as its term count, so the
    // node cap refuses it as TooDeep long before any walker could overflow.
    for chain in [
        format!("1{}", "+1".repeat(30_000)),
        format!("x{}", "+1".repeat(30_000)),
        format!("1{}", "*1".repeat(30_000)),
        format!("1{}", "+1*2".repeat(15_000)),
        format!("1{}", "/1".repeat(30_000)),
    ] {
        assert_eq!(parse(&chain), Err(ParseError::TooDeep));
    }
    // A long line at the depth budget still parses and evaluates, and one
    // step past it is refused as TooDeep. Minus runs spend from the same
    // budget as flat terms, and power towers are bounded with nesting.
    let under = format!("1{}", "+1".repeat(MAX_TREE_DEPTH - 1));
    assert_eq!(
        parse(&under).unwrap().constant(),
        Some(Rational::from_int(MAX_TREE_DEPTH as i128))
    );
    let over = format!("1{}", "+1".repeat(MAX_TREE_DEPTH));
    assert_eq!(parse(&over), Err(ParseError::TooDeep));
    let wrapped = |adds: usize| format!("{}x{}", "-".repeat(60), "+1".repeat(adds));
    assert!(parse(&wrapped(MAX_TREE_DEPTH - 61)).is_ok());
    assert_eq!(
        parse(&wrapped(MAX_TREE_DEPTH - 60)),
        Err(ParseError::TooDeep)
    );
    let mut tower = "x".to_string();
    for _ in 0..70 {
        tower = format!("x^({tower})");
    }
    assert_eq!(parse(&tower), Err(ParseError::TooDeep));

    // The numeric and algebra lanes stay grey on an oversized flat line.
    let numeric = format!("{} = 30001", "1".to_string() + &"+1".repeat(30_000));
    assert!(matches!(check_step("1 + 1 = 2", &numeric), Step::Unsupported(_)));
    let algebra = format!("x{} = 30001", "+1".repeat(30_000));
    assert!(matches!(check_step("x = 1", &algebra), Step::Unsupported(_)));

    // The series lane refuses a term built from 100,001 flat additions.
    let term = format!("1/2^n{}", "+1/2^n".repeat(100_000));
    let series = format!("sum_{{n=1}}^inf {term} diverges");
    assert!(series_claim(&series).is_err());
}

#[test]
fn realistic_long_lines_still_prove() {
    // A degree-16 polynomial written out in full, against its factored form.
    let coefficients = [
        1i128, 16, 120, 560, 1820, 4368, 8008, 11440, 12870, 11440, 8008, 4368, 1820, 560, 120, 16,
        1,
    ];
    let mut terms = Vec::new();
    for (at, coeff) in coefficients.iter().enumerate() {
        let power = 16 - at;
        terms.push(match (power, *coeff) {
            (0, 1) => "1".to_string(),
            (0, c) => format!("{c}"),
            (1, 1) => "x".to_string(),
            (1, c) => format!("{c}x"),
            (_, 1) => format!("x^{power}"),
            (_, c) => format!("{c}x^{power}"),
        });
    }
    assert_eq!(check_step("(x+1)^16", &terms.join("+")), Step::Right);

    // A finite series summed to 10,000.
    assert!(matches!(
        series_claim("sum_{n=1}^{10000} n = 50005000"),
        Ok(SeriesCheck::Right(_))
    ));

    // A 48-term trigonometric line, collected.
    let terms48 = format!("sin(x){}", "+sin(x)".repeat(47));
    assert!(matches!(
        trig_claim(&format!("{terms48} = 48sin(x)")),
        Ok(TrigCheck::Right(_))
    ));

    // A worked arithmetic line of a hundred terms.
    let hundred = format!("1{}", "+1".repeat(99));
    let worked = format!("{hundred} = 100");
    assert_eq!(check_step(&worked, &worked), Step::Right);
    assert_eq!(
        crate::words::answer(&format!("{hundred}=")).as_deref(),
        Some("100")
    );
}

#[test]
fn deepest_accepted_line_survives_every_lane_on_a_small_stack() {
    // The deepest tree the parser accepts, and the same depth reached with
    // a run of unary minuses in front of it.
    let flat = format!("x{}", "+1".repeat(MAX_TREE_DEPTH - 1));
    let wrapped = format!("{}x{}", "-".repeat(60), "+1".repeat(MAX_TREE_DEPTH - 61));
    let flat_n = format!("n{}", "+1".repeat(MAX_TREE_DEPTH - 1));
    let equation = format!("{flat}={MAX_TREE_DEPTH}");
    let inequality = format!("{flat}<{}", MAX_TREE_DEPTH + 1);
    let numeric = format!("1{}={MAX_TREE_DEPTH}", "+1".repeat(MAX_TREE_DEPTH - 1));
    let trig_sum = format!("sin(x){}", "+sin(x)".repeat(100));
    let trig_derivative = format!("sin(x){}", "+sin(x)".repeat(60));
    let trig_derivative_right = format!("cos(x){}", "+cos(x)".repeat(60));
    let trig_short = format!("sin(x){}", "+sin(x)".repeat(10));
    let trig_short_right = format!("cos(x){}", "+cos(x)".repeat(10));
    let units = format!("1 m{} = {} m", "+1 m".repeat(5_000), 5_001);
    let givens = format!("given f(x) = {flat}");
    let deep_minuses = format!("{}1=", "-".repeat(30_000));
    let deep_tower = format!("1{}=", "^1".repeat(30_000));

    let run = move || {
        assert!(parse(&flat).is_ok());
        assert!(parse(&wrapped).is_ok());
        assert_eq!(
            crate::check::check(&[&equation, &equation]).lines[1],
            crate::check::LineState::Proven
        );
        assert_eq!(check_step(&equation, &equation), Step::Right);
        assert_eq!(check_step(&flat, &flat), Step::Right);
        assert_eq!(check_step(&inequality, &inequality), Step::Right);
        assert_eq!(check_step(&numeric, &numeric), Step::Right);
        assert!(derivative_claim(&format!("d/dx ({flat}) = 0")).is_ok());
        assert!(integral_claim(&format!("int {flat} dx = 0")).is_ok());
        assert!(limit_claim(&format!("lim_{{x->1}} ({flat}) = 0")).is_ok());
        assert!(taylor_claim(&format!("maclaurin {flat} degree 2 = 0")).is_ok());
        assert!(series_claim(&format!("sum_{{n=1}}^3 {flat_n} = 0")).is_ok());
        assert_eq!(unit_claim(&units), Ok(UnitCheck::Right));
        // The trig walkers refuse past their own depth bounds, grey rather
        // than overflowed; inside the bound the claim is judged.
        assert_eq!(
            trig_claim(&format!("{trig_sum} = {trig_sum}")),
            Err(StepError::UnsupportedTrig)
        );
        assert!(derivative_claim(&format!(
            "d/dx ({trig_derivative}) = {trig_derivative_right}"
        ))
        .is_ok());
        assert!(derivative_claim(&format!("d/dx ({trig_short}) = {trig_short_right}")).is_ok());
        let states = crate::words::checks(&format!("{flat}\n{flat}"));
        assert_eq!(states.len(), 2);
        assert!(states.iter().all(Option::is_some));
        let scope = GivenScope::new(&[&givens]);
        assert!(scope.check("f(2) = 3").is_ok());
        assert_eq!(crate::words::answer(&deep_minuses), None);
        assert_eq!(crate::words::answer(&deep_tower), None);
    };
    let thread = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(run)
        .expect("spawn the small-stack lane run");
    if let Err(error) = thread.join() {
        std::panic::resume_unwind(error);
    }
}

#[test]
fn runs_of_minus_signs_walk_trig_operands_once() {
    // Each minus sign used to walk its operand twice, doubling the work at
    // every level, so 30 signs never finished. Now the run is linear.
    let even = format!("{}sin(x) = sin(x)", "-".repeat(30));
    let odd = format!("{}sin(x) = sin(x)", "-".repeat(31));
    assert!(matches!(trig_claim(&even), Ok(TrigCheck::Right(_))));
    assert!(!matches!(trig_claim(&odd), Ok(TrigCheck::Right(_))));
}

#[test]
fn whitespace_and_operator_spellings() {
    assert_eq!(value(" 2 × ( 3 − 1 ) ÷ 2 "), Rational::from_int(2));
    assert_eq!(parse("x² − 9"), Ok(sub(pow(x(), 2), n(9, 1))));
}

fn poly(s: &str) -> Polynomial {
    Polynomial::from_expr(&parse(s).unwrap()).unwrap()
}
fn same(a: &str, b: &str) -> bool {
    equivalent(&parse(a).unwrap(), &parse(b).unwrap()).unwrap()
}
fn canonical(s: &str) -> Result<Polynomial, CanonError> {
    Polynomial::from_expr(&parse(s).unwrap())
}

#[test]
fn expands_and_collects_like_terms() {
    let p = poly("2(x+3)");
    assert_eq!(p.coeff(0), Rational::from_int(6));
    assert_eq!(p.coeff(1), Rational::from_int(2));
    assert_eq!(p.degree(), Some(1));
    assert_eq!(p, poly("2x + 6"));
    assert_eq!(p, poly("6 + 2x"));
    assert_eq!(p, poly(" 2 · ( x + 3 ) "));
    assert!(same("(x+2)(x-2)", "x^2 - 4"));
    assert!(same("x² − 9", "(x-3)(x+3)"));
    assert!(same("3x + 2x", "5x"));
    assert!(same("x/2 + 1/2", "(x+1)/2"));
    assert!(same("x/(2+3)", "x/5"));
    assert!(same("(2+3)x", "5x"));
    assert!(same("2^3 x", "8x"));
    assert!(same("x^0", "1"));
}

#[test]
fn different_polynomials_are_not_equal() {
    assert!(!same("2x+3", "2x+4"));
    assert!(!same("x^2", "x"));
    assert!(!same("(x+1)^2", "x^2+1"));
    assert!(!same("x/2", "x"));
}

#[test]
fn linear_steps_compare_exact_solution_sets() {
    assert_eq!(check_step("2x+6=14", "2x=8"), Step::Right);
    assert_eq!(check_step("2x=8", "x=4"), Step::Right);
    assert_eq!(check_step("2x+6=14", "x=4"), Step::Right);
    assert_eq!(check_step("4=x", "x=4"), Step::Right);
    assert_eq!(check_step("x=4", "2x=8"), Step::Right);
}

#[test]
fn polynomial_rewrites_are_exact_identities() {
    assert_eq!(check_step("(x+1)(x-1)", "x^2-1"), Step::Right);
    assert_eq!(check_step("x^2-1", "(x-1)(x+1)"), Step::Right);
    assert_eq!(check_step("(x+1)^2", "x^2+2x+1"), Step::Right);
    assert_eq!(check_step("3x+2x", "5x"), Step::Right);
    assert_eq!(
        check_step("x^2-1", "x^2+1"),
        Step::Wrong {
            counterexample: Counterexample::identity(Rational::from_int(0))
        }
    );
    assert_eq!(
        check_step("(x+1)^2", "x^2+1"),
        Step::Wrong {
            counterexample: Counterexample::identity(Rational::from_int(1))
        }
    );
}

#[test]
fn rational_rewrites_preserve_written_exclusions() {
    assert_eq!(check_step("1/x", "x/x^2"), Step::Right);
    assert_eq!(check_step("1/x + 1/(x+1)", "(2x+1)/(x(x+1))"), Step::Right);
    assert_eq!(
        check_step("(x^2-1)/(x-1)", "x+1"),
        Step::Wrong {
            counterexample: Counterexample::hole(Rational::from_int(1))
        }
    );
    assert_eq!(
        check_step("x^2/x", "x"),
        Step::Wrong {
            counterexample: Counterexample::hole(Rational::from_int(0))
        }
    );
    // A difference whose only points are irrational cannot be named exactly.
    assert_eq!(
        check_step("(x^2-2)/(x^2-2)", "1 + 0x"),
        Step::Unsupported(StepError::NoRationalRoots)
    );
    // A bare constant is not an identity line; the step stays grey.
    assert_eq!(
        check_step("x/x", "1"),
        Step::Unsupported(StepError::MixedForms)
    );
}

#[test]
fn identity_lines_stay_out_of_the_relation_lanes() {
    assert!(matches!(
        check_step("x^2-1", "x^2=1"),
        Step::Unsupported(StepError::MixedForms)
    ));
    assert!(matches!(
        check_step("x^2=1", "x^2-1"),
        Step::Unsupported(StepError::MixedForms)
    ));
    assert_eq!(check_step("x^2-1", "x^2-1"), Step::Right);
    assert!(matches!(check_step("sqrt(x^2)", "x"), Step::Unsupported(_)));
    assert!(matches!(check_step("2^x", "x^2"), Step::Unsupported(_)));
}

#[test]
fn wrong_steps_come_with_exact_counterexamples() {
    assert_eq!(
        check_step("2(x+3)=14", "2x+3=14"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::new(11, 2).unwrap())
        }
    );
    assert_eq!(
        check_step("2x+6=14", "2x=14"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(7))
        }
    );
    assert_eq!(
        check_step("x=4", "x=5"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(5))
        }
    );
    assert_eq!(
        check_step("3x=2", "x=0.6"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::new(3, 5).unwrap())
        }
    );
}

#[test]
fn quadratic_solution_sets_are_compared_exactly() {
    assert_eq!(check_step("x^2-5x+6=0", "(x-2)(x-3)=0"), Step::Right);
    assert_eq!(check_step("(x-2)(x-3)=0", "x^2-5x+6=0"), Step::Right);
    assert_eq!(check_step("x^2-5x+6=0", "6-5x+x^2=0"), Step::Right);
    assert_eq!(check_step("x^2-5x+6=0", "-x^2+5x-6=0"), Step::Right);
    assert_eq!(check_step("(x-2)^2=0", "x=2"), Step::Right);
    assert_eq!(check_step("x^2=0", "x=0"), Step::Right);
    assert_eq!(check_step("4x^2-4x+1=0", "(2x-1)^2=0"), Step::Right);
    assert_eq!(check_step("2x^2-3x+1=0", "(2x-1)(x-1)=0"), Step::Right);
    assert_eq!(check_step("0.5x^2-1.5x+1=0", "(x-1)(x-2)=0"), Step::Right);
}

#[test]
fn partial_quadratic_roots_are_grey_and_added_roots_are_wrong() {
    // One true root alone writes nothing false: grey as incomplete.
    assert_eq!(
        check_step("x^2=9", "x=3"),
        Step::Unsupported(StepError::IncompleteSolutions)
    );
    assert_eq!(
        check_step("x^2=9", "x=-3"),
        Step::Unsupported(StepError::IncompleteSolutions)
    );
    assert_eq!(
        check_step("x^2-5x+6=0", "x=2"),
        Step::Unsupported(StepError::IncompleteSolutions)
    );
    // The positive Pythagoras root alone is grey the same way.
    assert_eq!(
        check_step("x^2+3^2=5^2", "x=4"),
        Step::Unsupported(StepError::IncompleteSolutions)
    );
    // A set containing a false solution stays red at that exact value,
    // even when it also omits a true one.
    assert_eq!(
        check_step("x^2=9", "x=3 or x=4"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(4))
        }
    );
    assert_eq!(
        check_step("x=3", "x^2=9"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(-3))
        }
    );
    // An empty claimed set against a nonempty proven set stays red.
    assert_eq!(
        check_step("x^2-5x+6=0", "x^2+1=0"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(2))
        }
    );
}

#[test]
fn exact_quadratic_roots_compare_and_order_written_forms() {
    for line in [
        "sqrt(2) = sqrt(8)/2",
        "sqrt(2) = 2^(1/2)",
        "2*sqrt(2) = sqrt(8)",
        "sqrt(1/2) = sqrt(2)/2",
        "sqrt(2) = sqrt(2)",
        "sqrt(2) < 3/2",
        "sqrt(2) < 1.42",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
    for (line, left, right) in [
        ("sqrt(2) = 1.414", "√2", "707/500"),
        ("sqrt(2) > 3/2", "√2", "3/2"),
        ("sqrt(2) = -sqrt(2)", "√2", "-√2"),
        ("(1+sqrt(5))/2 = 1+sqrt(5)/2", "1/2 + √5/2", "1 + √5/2"),
    ] {
        let Step::Wrong { counterexample } = check_step(line, line) else {
            panic!("{line} must be red");
        };
        let values = match counterexample.algebraic() {
            Some(AlgebraicEvidence::Values { left, right }) => Some((left.text(), right.text())),
            _ => None,
        };
        assert_eq!(values, Some((left.to_string(), right.to_string())), "{line}");
    }
    // Two different radicands cannot be ordered by this slice, but
    // the exact-value lane decides the equality by bounds:
    // `sqrt(2)+sqrt(3) > 3 > sqrt(5)`, so the claim is wrong.
    assert!(matches!(
        check_step("sqrt(2)+sqrt(3) = sqrt(5)", "sqrt(2)+sqrt(3) = sqrt(5)"),
        Step::Wrong { .. }
    ));
}

#[test]
fn constant_radical_claims_are_self_contained() {
    assert!(is_radical_claim("sqrt(2) = 1.414"));
    assert!(is_radical_claim("sqrt(2) < 3/2"));
    assert!(is_radical_claim("2^(1/2) = sqrt(2)"));
    // A variable makes it an equation to solve, not a constant claim.
    assert!(!is_radical_claim("sqrt(x) = 2"));
    assert!(!is_radical_claim("x^2 = 2"));
    assert!(!is_radical_claim("2 + 2 = 4"));
    // A written union is outside the slice and keeps its grey.
    assert!(!is_radical_claim("sqrt(2) = 1.414 or sqrt(2) = 1.42"));
}

/// The two exact sides a false exact-constant claim names, in canonical
/// text (`9pi`, `ln(6)`), never as decimals.
fn constant_values(step: &Step) -> Option<(String, String)> {
    match step {
        Step::Wrong { counterexample } => match counterexample.algebraic()? {
            AlgebraicEvidence::ConstantValues { left, right } => {
                Some((left.clone(), right.clone()))
            }
            _ => None,
        },
        _ => None,
    }
}

#[test]
fn exact_constant_claims_are_self_contained() {
    assert!(is_constant_claim("8^(1/3) = 2"));
    assert!(is_constant_claim("ln(2) + ln(3) = ln(6)"));
    assert!(is_constant_claim("log_10(100) = 2"));
    assert!(is_constant_claim("pi*3^2 = 9pi"));
    assert!(is_constant_claim("sqrt(2) = 1.414"));
    // A variable keeps the line with the equation lane.
    assert!(!is_constant_claim("sqrt(x^2) = x"));
    assert!(!is_constant_claim("log_10(x) = 2"));
    assert!(!is_constant_claim("x = 2"));
    // A trig value stays with the trig lane.
    assert!(!is_constant_claim("sin(pi/6) = 1/2"));
    // Plain arithmetic stays with the numeric lane.
    assert!(!is_constant_claim("2 + 2 = 4"));
    // A chain is outside the one-relation slice.
    assert!(!is_constant_claim("ln(2) = ln(2) = ln(2)"));
}

#[test]
fn fractional_powers_land_on_exact_rationals() {
    for line in [
        "8^(1/3) = 2",
        "16^(1/4) = 2",
        "27^(2/3) = 9",
        "8^(-1/3) = 1/2",
        "32^(1/5) = 2",
        "(8)^(1/3) = 2",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
    // A wrong twin is red with both exact values, never a decimal.
    let Step::Wrong { counterexample } = check_step("8^(1/3) = 3", "8^(1/3) = 3") else {
        panic!("8^(1/3) = 3 must be red");
    };
    assert_eq!(
        counterexample.number_pair(),
        Some((Rational::from_int(2), Rational::from_int(3)))
    );
    // An irrational power of a positive number stays a power, like a variable
    // base; a negative base keeps its refusal.
    assert!(matches!(parse("2^(1/3)"), Ok(Expr::Exp(..))));
    assert_eq!(parse("(-2)^(1/3)"), Err(ParseError::NonIntegerPower));
    assert!(matches!(parse("x^(1/3)"), Ok(Expr::Exp(..))));
}

#[test]
fn radical_equality_across_radicands_is_exact() {
    // Each side is one exact value and the square-free radicands differ,
    // so the values are provably different: red with both exact values.
    for step in [
        check_step("sqrt(50) = 2sqrt(5)", "sqrt(50) = 2sqrt(5)"),
        check_step("sqrt(50) = 5sqrt(2)", "sqrt(50) = 2sqrt(5)"),
    ] {
        let values = match &step {
            Step::Wrong { counterexample } => match counterexample.algebraic() {
                Some(AlgebraicEvidence::Values { left, right }) => {
                    Some((left.text(), right.text()))
                }
                _ => None,
            },
            _ => None,
        };
        assert_eq!(values, Some(("5√2".to_string(), "2√5".to_string())));
    }
    // Not-equal across radicands is the same exact decision, negated.
    assert_eq!(check_step("sqrt(2) != sqrt(3)", "sqrt(2) != sqrt(3)"), Step::Right);
    assert!(matches!(
        check_step("sqrt(2) != sqrt(2)", "sqrt(2) != sqrt(2)"),
        Step::Wrong { .. }
    ));
    // An ordering between different radicands is still outside the slice.
    assert!(matches!(
        check_step("sqrt(2) < sqrt(3)", "sqrt(2) < sqrt(3)"),
        Step::Unsupported(_)
    ));
}

#[test]
fn constant_logarithms_fold_exactly() {
    for line in [
        "ln(2) + ln(3) = ln(6)",
        "2ln(2) + ln(3) = ln(12)",
        "ln(2) - ln(3) = ln(2/3)",
        "ln(4) = 2ln(2)",
        "ln(8) = 3ln(2)",
        "ln(1) = 0",
        "log_10(100) = 2",
        "log_2(8) = 3",
        "ln(6) != ln(5)",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
    // Wrong twins are red with both exact sides in folded form.
    assert_eq!(
        constant_values(&check_step("ln(2) + ln(3) = ln(5)", "ln(2) + ln(3) = ln(5)")),
        Some(("ln(6)".to_string(), "ln(5)".to_string()))
    );
    assert_eq!(
        constant_values(&check_step("ln(2) = 1", "ln(2) = 1")),
        Some(("ln(2)".to_string(), "1".to_string()))
    );
    let Step::Wrong { counterexample } = check_step("log_10(100) = 3", "log_10(100) = 3")
    else {
        panic!("log_10(100) = 3 must be red");
    };
    assert_eq!(
        counterexample.number_pair(),
        Some((Rational::from_int(2), Rational::from_int(3)))
    );
    // A decimal stand-in for a logarithm is refuted exactly, never met.
    assert_eq!(
        constant_values(&check_step("ln(2) = 0.693", "ln(2) = 0.693")),
        Some(("ln(2)".to_string(), "693/1000".to_string()))
    );
    // A product of logarithms and an ordering of logarithms stay grey.
    for line in ["ln(2)*ln(3) = ln(6)", "ln(2) < ln(3)"] {
        match check_step(line, line) {
            Step::Unsupported(StepError::UnsupportedConstant) => {}
            other => panic!("{line} must stay grey by name, got {other:?}"),
        }
    }
}

#[test]
fn pi_polynomial_claims_compare_coefficients_exactly() {
    for line in [
        "pi*3^2 = 9pi",
        "pi*2^2*5 = 20pi",
        "2pi + pi = 3pi",
        "pi^2 = pi*pi",
        "(pi+1)^2 = pi^2 + 2pi + 1",
        "pi != 9pi",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
    // A differing coefficient is red with both exact forms; `pi` itself is
    // never replaced by a decimal.
    assert_eq!(
        constant_values(&check_step("pi*3^2 = 8pi", "pi*3^2 = 8pi")),
        Some(("9pi".to_string(), "8pi".to_string()))
    );
    assert_eq!(
        constant_values(&check_step("pi*2^2*5 = 21pi", "pi*2^2*5 = 21pi")),
        Some(("20pi".to_string(), "21pi".to_string()))
    );
    assert_eq!(
        constant_values(&check_step("pi != pi", "pi != pi")),
        Some(("pi".to_string(), "pi".to_string()))
    );
    // Ordering against a decimal-free bound still needs a bound on `pi`;
    // this slice proves none, so the claim stays grey by name.
    assert_eq!(
        check_step("pi > 3", "pi > 3"),
        Step::Unsupported(StepError::UnsupportedConstant)
    );
    // `e` has no exact decimal stand-in: the exact-value lane proves
    // `e` lies strictly above the written decimal, so the claim that
    // it equals the decimal is wrong, not merely unproved.
    assert_eq!(
        constant_values(&check_step("e = 2.718", "e = 2.718")),
        Some(("e".to_string(), "1359/500".to_string()))
    );
}

#[test]
fn complex_arithmetic_claims_are_proved_exactly() {
    for line in [
        "(1+2i) + (3+4i) = 4+6i",
        "(3+4i) - (1+2i) = 2+2i",
        "(1+2i)(1-2i) = 5",
        "(1+i)(1-i) = 2",
        "i^2 = -1",
        "i² = -1",
        "i^3 = -i",
        "i^4 = 1",
        "(1+i)^2 = 2i",
        "(1+i)/(1-i) = i",
        "1/i = -i",
        "2i * 3i = -6",
        "(1/2 + i/2) + (1/2 - i/2) = 1",
        "0.5i + 0.5i = i",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
    // A wrong twin is red with both exact sides, never a decimal.
    assert_eq!(
        constant_values(&check_step(
            "(1+2i) + (3+4i) = 4+5i",
            "(1+2i) + (3+4i) = 4+5i"
        )),
        Some(("4 + 6i".to_string(), "4 + 5i".to_string()))
    );
    assert_eq!(
        constant_values(&check_step("i^2 = 1", "i^2 = 1")),
        Some(("-1".to_string(), "1".to_string()))
    );
    assert_eq!(
        constant_values(&check_step("i^3 = i", "i^3 = i")),
        Some(("-i".to_string(), "i".to_string()))
    );
    assert_eq!(
        constant_values(&check_step("(1+i)/(1-i) = -i", "(1+i)/(1-i) = -i")),
        Some(("i".to_string(), "-i".to_string()))
    );
}

#[test]
fn complex_modulus_argument_and_conjugate_are_exact() {
    for line in [
        "|3+4i| = 5",
        "|3+4i|^2 = 25",
        "|3+4i|² = 25",
        "|1+i| = sqrt(2)",
        "|1+i|^2 = 2",
        "|1-i| = sqrt(2)",
        "|2i| = 2",
        "|0i|^2 = 0",
        "|1/2 + i/2| = sqrt(1/2)",
        "arg(1+i) = pi/4",
        "arg(1+i) = 45 deg",
        "arg(1+i) = 45°",
        "arg(1+i) = pi/4 + 2pi",
        "arg(1+i) = pi/4 + 200pi",
        "arg(1+i) = pi/4 - 200pi",
        "arg(1+i) = 3645 deg",
        "arg(1-i) = 3555 deg",
        "arg(1-i) = -3645 deg",
        "arg(1-i) = -pi/4",
        "arg(1-i) = 7pi/4",
        "arg(-1+i) = 3pi/4",
        "arg(-1-i) = 5pi/4",
        "arg(i) = pi/2",
        "arg(-i) = 3pi/2",
        "conj(3+4i) = 3-4i",
        "conj(3-4i) = 3+4i",
        "conj(1+i) = 1-i",
        "conj(i) = -i",
        "conj(2i) = -2i",
    ] {
        assert!(is_complex_claim(line), "{line}");
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
    // Wrong twins are red with both exact values, never a decimal.
    assert_eq!(
        constant_values(&check_step("|3+4i| = 6", "|3+4i| = 6")),
        Some(("5".to_string(), "6".to_string()))
    );
    assert_eq!(
        constant_values(&check_step("|1+i| = 2", "|1+i| = 2")),
        Some(("√2".to_string(), "2".to_string()))
    );
    assert_eq!(
        constant_values(&check_step("arg(1+i) = pi/3", "arg(1+i) = pi/3")),
        Some(("π/4".to_string(), "pi/3".to_string()))
    );
    assert_eq!(
        constant_values(&check_step("arg(1+i) = 30 deg", "arg(1+i) = 30 deg")),
        Some(("π/4".to_string(), "30°".to_string()))
    );
    assert_eq!(
        constant_values(&check_step("arg(1+i) = 3646 deg", "arg(1+i) = 3646 deg")),
        Some(("π/4".to_string(), "3646°".to_string()))
    );
    // A non-pi constant cannot be checked for every coterminal turn, so it
    // stays grey rather than risking a false red.
    let far = "arg(1+i) = pi/4 + 200pi + 1";
    assert_eq!(check_step(far, far), Step::Unsupported(StepError::UnsupportedComplex));
    assert_eq!(
        constant_values(&check_step("conj(3+4i) = 3+4i", "conj(3+4i) = 3+4i")),
        Some(("3 - 4i".to_string(), "3 + 4i".to_string()))
    );
    // A non-special rational argument and malformed shapes stay grey by name.
    for line in [
        "arg(1+2i) = pi/4",
        "arg(2+3i) = 30 deg",
        "|1+i = 2",
        "arg 1+i = pi/4",
        "conj 1+i = 1-i",
    ] {
        assert!(is_complex_claim(line), "{line}");
        assert_eq!(
            check_step(line, line),
            Step::Unsupported(StepError::UnsupportedComplex),
            "{line}"
        );
    }
    // Division by zero complex, `0^0` and an oversized power stay grey.
    for line in ["1/(1-1)i = 1", "0^0i = 0", "i^65 = i", "arg(0i) = 0"] {
        assert!(
            matches!(check_step(line, line), Step::Unsupported(_)),
            "{line}"
        );
    }
    // Only a single equality is claimed: a chain, a not-equal sign and an
    // ordering stay grey.
    for line in ["i^2 = -1 = -1", "i^2 != 1", "i^2 < 0"] {
        assert!(!is_complex_claim(line), "{line}");
        assert!(
            matches!(check_step(line, line), Step::Unsupported(_)),
            "{line}"
        );
    }
}

#[test]
fn i_keeps_every_other_meaning() {
    // A bare `i` with no coefficient, power, product or division is not the
    // imaginary unit of this lane: it stays grey, as before.
    assert!(!is_complex_claim("i + 1 = 3"));
    assert!(matches!(
        check_step("i + 1 = 3", "i + 1 = 3"),
        Step::Unsupported(_)
    ));
    // Another variable beside `i`, an index and a function name keep their
    // own lanes' verdicts.
    assert!(!is_complex_claim("x + i = 2"));
    assert!(!is_complex_claim("sum_{i=1}^n i = n(n+1)/2"));
    // An `i` index is read as written by the series lane: the bound
    // letter is the dummy variable, never the imaginary unit.
    assert_eq!(
        check_step("sum_{i=1}^3 i = 6", "sum_{i=1}^3 i = 6"),
        Step::Right
    );
    assert!(!is_complex_claim("sin(pi/6) = 1/2"));
    assert!(!is_complex_claim("2 + 2 = 4"));
    // A complex claim next to another lane's line is a mixed transition.
    assert_eq!(
        check_step("(1+2i) + (3+4i) = 4+6i", "x = 2"),
        Step::Unsupported(StepError::MixedForms)
    );
}

#[test]
fn complex_argument_uses_exact_coterminal_angles() {
    for line in [
        "arg(1+i) = 1845°",
        "arg(1+i) = -1755 degrees",
        "arg(1+i) = 41*pi/4",
        "arg(1+i) = -39*pi/4",
        "arg(1+i) = 36000000000045 deg",
        "arg(1-i) = -36000000000045°",
        "arg(1+0i) = 0",
        "arg(1+0i) = 40*pi",
    ] {
        assert!(is_complex_claim(line), "{line}");
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
    for line in [
        "arg(1+i) = 1846°",
        "arg(1+i) = -1756 degrees",
        "arg(1+i) = 42*pi/4",
        "arg(1+i) = 36000000000046 deg",
        "arg(1+i) = 18451/10 deg",
        "arg(1+i) = 45",
    ] {
        assert!(matches!(check_step(line, line), Step::Wrong { .. }), "{line}");
    }
    // An exact constant that is not a rational or pure pi multiple is not
    // compared against a bounded sample of possible turns.
    for line in [
        "arg(1+i) = 41*pi/4 + sqrt(2)",
        "arg(1+i) = 41*pi/4 + 1",
    ] {
        assert_eq!(
            check_step(line, line),
            Step::Unsupported(StepError::UnsupportedComplex),
            "{line}"
        );
    }
}

#[test]
fn complex_malformed_unicode_prefix_stays_grey() {
    let valid = "−−2i = 2i";
    assert!(is_complex_claim(valid));
    assert_eq!(check_step(valid, valid), Step::Right);
    // The left side has no valid complex call, but the right-side arg or
    // conjugate name dispatches this line to the complex lane.
    for line in ["π²i = arg(1+i)", "2π²i = conj(1+i)"] {
        assert!(is_complex_claim(line), "{line}");
        assert_eq!(
            check_step(line, line),
            Step::Unsupported(StepError::UnsupportedComplex),
            "{line}"
        );
    }
}

#[test]
fn complex_claims_are_self_contained_in_a_derivation() {
    // Judged on its own line, green even first, and it neither supplies
    // nor breaks the algebra context around it.
    assert_eq!(
        crate::check::check(&["(1+2i) + (3+4i) = 4+6i"]).lines,
        vec![crate::check::LineState::Proven]
    );
    assert_eq!(
        crate::check::check(&["x=1", "(1+i)(1-i) = 2", "2x=2"]).lines,
        vec![
            crate::check::LineState::Premise,
            crate::check::LineState::Proven,
            crate::check::LineState::Proven
        ]
    );
    assert!(matches!(
        crate::check::check(&["(1+2i) + (3+4i) = 4+5i"]).lines[0],
        crate::check::LineState::Wrong { .. }
    ));
}

#[test]
fn complex_claims_are_judged_in_a_typed_box() {
    let states = crate::words::checks("(1+2i) + (3+4i) = 4+6i");
    assert!(matches!(
        states[0],
        Some(crate::check::LineState::Proven)
    ));
    let states = crate::words::checks("(1+2i) + (3+4i) = 4+6i\n(1+2i) + (3+4i) = 4+5i");
    assert!(matches!(
        states[1],
        Some(crate::check::LineState::Wrong { .. })
    ));
    let states = crate::words::checks("|1+i| = sqrt(2)");
    assert!(matches!(states[0], Some(crate::check::LineState::Proven)));
    let states = crate::words::checks("|1+i| = 2");
    assert!(matches!(states[0], Some(crate::check::LineState::Wrong { .. })));
    let states = crate::words::checks("arg(1+2i) = pi/4");
    assert!(matches!(
        states[0],
        Some(crate::check::LineState::Unsupported(
            StepError::UnsupportedComplex
        ))
    ));
}

#[test]
fn sqrt_of_a_square_stays_grey_without_its_domain() {
    // `sqrt(x^2) = x` holds only for `x >= 0`. No lane here can state that
    // side condition, so the claim is neither proven right nor wrong as
    // written: it stays grey, never green unconditionally.
    assert!(matches!(
        check_step("sqrt(x^2) = x", "sqrt(x^2) = x"),
        Step::Unsupported(_)
    ));
}

#[test]
fn quadratic_solution_sets_keep_every_irrational_root() {
    assert_eq!(check_step("x^2=2", "x=sqrt(2) or x=-sqrt(2)"), Step::Right);
    assert_eq!(check_step("x^2=2", "x=-sqrt(2) or x=sqrt(2)"), Step::Right);
    assert_eq!(check_step("x^2=2", "sqrt(2)=x or -sqrt(2)=x"), Step::Right);
    assert_eq!(
        check_step("2x^2-4x-2=0", "x=1+sqrt(2) or x=1-sqrt(2)"),
        Step::Right
    );
    assert_eq!(
        check_step("x^2-4x+1=0", "x=2+sqrt(3) or x=2-sqrt(3)"),
        Step::Right
    );
    // A repeated root is one exact point.
    assert_eq!(check_step("x^2=0", "x=0"), Step::Right);
    assert_eq!(check_step("x^2-4x+4=0", "x=2"), Step::Right);
    // A lost root alone is grey as incomplete; an added root and a
    // rounded value are red with the exact false value as witness.
    assert_eq!(
        check_step("x^2=2", "x=sqrt(2)"),
        Step::Unsupported(StepError::IncompleteSolutions)
    );
    assert_eq!(
        algebraic_witness(&check_step("x^2=2", "x=sqrt(2) or x=-sqrt(2) or x=0")),
        Some(("0".to_string(), false))
    );
    assert_eq!(
        check_step("x^2-2x-1=0", "x=1+sqrt(2)"),
        Step::Unsupported(StepError::IncompleteSolutions)
    );
    assert_eq!(
        algebraic_witness(&check_step("x^2=2", "x=1.414")),
        Some(("707/500".to_string(), false))
    );
    // An equation's interval solution set is still an equation step: a chain
    // of inequalities is a different written claim, so the pair stays grey.
    assert!(matches!(
        check_step(
            "(x^2-2)/(x^2-2) = 1",
            "x<-sqrt(2) or -sqrt(2)<x<sqrt(2) or x>sqrt(2)"
        ),
        Step::Unsupported(_)
    ));
    // A written root is tried by its least polynomial at any degree, and
    // counted against the real roots.
    for (line, answer) in [("x^3=2", "x=sqrt(2)"), ("x^2=2", "x=sqrt(3) or x=-sqrt(3)"), ("x^4-5x^2+6=0", "x=sqrt(2) or x=-sqrt(5)"), ("x^2-2x-1=0", "x=1+sqrt(3)")] {
        assert!(matches!(check_step(line, answer), Step::Wrong { .. }), "{line} does not give {answer}");
    }
    for (line, answer) in [
        ("x^3-3x^2+x+1=0", "x=1 or x=1+sqrt(2) or x=1-sqrt(2)"),
        ("x^4-5x^2+6=0", "x=sqrt(2) or x=-sqrt(2) or x=sqrt(3) or x=-sqrt(3)"),
    ] {
        assert_eq!(check_step(line, answer), Step::Right, "{line} gives {answer}");
    }
    assert!(matches!(check_step("x^4-5x^2+6=0", "x=sqrt(2) or x=-sqrt(2)"), Step::Unsupported(_)));
    // Unsupported radicals stay grey.
    assert!(matches!(
        check_step("x^2+1=0", "x=sqrt(-1)"),
        Step::Unsupported(_)
    ));
}

#[test]
fn quadratic_sign_intervals_keep_their_endpoints() {
    assert_eq!(check_step("x^2<2", "-sqrt(2)<x<sqrt(2)"), Step::Right);
    assert_eq!(check_step("x^2<=2", "-sqrt(2)<=x<=sqrt(2)"), Step::Right);
    assert_eq!(
        check_step("x^2-2>0", "x<-sqrt(2) or x>sqrt(2)"),
        Step::Right
    );
    assert_eq!(
        check_step("x^2-2>=0", "x<=-sqrt(2) or x>=sqrt(2)"),
        Step::Right
    );
    // Strictness is preserved in both directions.
    assert_eq!(
        algebraic_witness(&check_step("x^2<2", "-sqrt(2)<=x<=sqrt(2)")),
        Some(("-√2".to_string(), false))
    );
    assert_eq!(
        algebraic_witness(&check_step("x^2<=2", "-sqrt(2)<x<sqrt(2)")),
        Some(("-√2".to_string(), true))
    );
    assert_eq!(
        algebraic_witness(&check_step("x^2-2>0", "x<=-sqrt(2) or x>=sqrt(2)")),
        Some(("-√2".to_string(), false))
    );
    // A changed endpoint is red with the exact point it adds or drops.
    assert_eq!(
        algebraic_witness(&check_step("x^2<2", "x<1")),
        Some(("-√2".to_string(), false))
    );
    // A repeated root keeps its single point, and the strict ray form is the
    // exact set where the expression is positive.
    assert_eq!(check_step("x^2-4x+4>0", "x<2 or x>2"), Step::Right);
    // An equation and an inequality are never one step, even with one point.
    assert_eq!(
        check_step("x^2-4x+4<=0", "x=2"),
        Step::Unsupported(StepError::MixedRelations)
    );
}

#[test]
fn quadratic_lane_refuses_mixed_kinds_and_unformable_points() {
    // An equation and an inequality are never one step, whatever the bounds.
    for (previous, current) in [
        ("x^2<=2", "x=sqrt(2)"),
        ("x^2=2", "-sqrt(2)<=x<=sqrt(2)"),
        ("x^2-2<0", "x=sqrt(2) or x=-sqrt(2)"),
        ("x^2=2 and x>0", "x=sqrt(2)"),
        ("x^2=2", "x>sqrt(2)"),
    ] {
        assert!(
            matches!(check_step(previous, current), Step::Unsupported(_)),
            "{previous} -> {current} must stay grey"
        );
    }
    // A gap whose midpoint cannot be formed exactly refuses the comparison
    // instead of skipping it, so a huge bound never turns a different set green.
    let huge = "100000000000000000000000000000000000000*sqrt(2)";
    assert!(matches!(
        check_step(
            &format!("x = {huge} or x = {huge} + 1"),
            &format!("x = {huge}")
        ),
        Step::Unsupported(_)
    ));
    // A written radical that reduces to a rational is still judged exactly.
    for line in [
        "sqrt(2)/sqrt(2) = 1",
        "sqrt(2)^2 = 2",
        "sqrt(2)-sqrt(2) = 0",
        "1/sqrt(2) = sqrt(2)/2",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
    // The same reduced form is red when it names the wrong value.
    assert!(matches!(
        check_step("sqrt(2)/sqrt(2) = 2", "sqrt(2)/sqrt(2) = 2"),
        Step::Wrong { .. }
    ));
    // A written radical this slice cannot read must not fall through to a
    // lane that compares empty solution sets and calls the step right.
    for line in [
        "sqrt(2) = 1.414 or sqrt(2) = 1.42",
        "sqrt(2) = 1.414 = 1.414",
    ] {
        assert!(
            matches!(check_step(line, line), Step::Unsupported(_)),
            "{line} must stay grey"
        );
    }
    // Oversized for this slice, but the exact-value lane proves the
    // root exceeds 1000, so claiming 1 is wrong there.
    assert!(matches!(
        check_step("sqrt(1000003) = 1", "sqrt(1000003) = 1"),
        Step::Wrong { .. }
    ));
    assert!(matches!(
        check_step("sqrt(2) + sqrt(3) = sqrt(5)", "sqrt(2) + sqrt(3) = sqrt(5)"),
        Step::Wrong { .. }
    ));
}

#[test]
fn division_claims_prove_the_identity_and_the_degree_rule() {
    for line in [
        "quotient of x^3 - 1 by x - 1 is x^2 + x + 1 remainder 0 for x != 1",
        "quotient of x^2 + 1 by x + 1 is x - 1 remainder 2 for x != -1",
        "quotient of x^2 + x by x^2 + 1 is 1 remainder x - 1",
        "quotient of 2x^2 + 3x + 1 by 2x + 1 is x + 1 remainder 0 for x != -1/2",
        "quotient of x^2 by x^2 - 2x + 1 is 1 remainder 2x - 1 for x != 1",
        "quotient of x^2 - 2 by x - 1 is x + 1 remainder -1 for x != 1",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
}

#[test]
fn a_wrong_division_result_is_red_with_exact_evidence() {
    let wrong = |line: &str| match check_step(line, line) {
        Step::Wrong { counterexample } => counterexample.division_evidence().cloned(),
        other => panic!("{line} must be red: {other:?}"),
    };
    // A planted quotient coefficient differs from the dividend at an exact
    // point.
    assert_eq!(
        wrong("quotient of x^3 - 1 by x - 1 is x^2 + 2x + 1 remainder 0 for x != 1"),
        Some(DivisionEvidence::Point(Rational::from_int(-1)))
    );
    // A remainder at or above the divisor's degree is red even though the
    // identity happens to hold.
    assert_eq!(
        wrong("quotient of x^2 + 1 by x + 1 is x - 1 remainder x + 2 for x != -1"),
        Some(DivisionEvidence::Degree {
            remainder: 1,
            divisor: 1
        })
    );
    // A claim that drops the divisor's zero point is red at that point.
    assert_eq!(
        wrong("quotient of x^2 - 1 by x - 1 is x + 1 remainder 0"),
        Some(DivisionEvidence::Excluded(Rational::from_int(1)))
    );
    // An exclusion the divisor does not have is red at that point.
    assert_eq!(
        wrong("quotient of x^2 - 1 by x - 1 is x + 1 remainder 0 for x != 1 and x != 2"),
        Some(DivisionEvidence::NotExcluded(Rational::from_int(2)))
    );
    // A constant divisor allows only a zero remainder.
    assert_eq!(
        wrong("quotient of 3x^2 + 1 by 3 is x^2 remainder 1/3"),
        Some(DivisionEvidence::Degree {
            remainder: 0,
            divisor: 0
        })
    );
}

#[test]
fn malformed_or_unsupported_division_claims_stay_grey() {
    for line in [
        "quotient of x^2 - 1 by x - 1 is x + 1",
        "quotient of x by 0 is 0 remainder 1",
        "quotient of x^2 - 1 by x - 1 is x + 1 remainder 0 for y != 1",
        "quotient of x^2 + 1 by x + 1 is x - 1 remainder 1 extra for x != -1",
        "quotient of x^2 by x - 1",
        "quotient of x^2 by x - sqrt(2) is x remainder 0",
        "quotient of x^25 by x - 1 is x^24 remainder 1 for x != 1",
        "quotient of x^32 by x^16 is x^16 remainder 0",
    ] {
        assert!(
            matches!(check_step(line, line), Step::Unsupported(_)),
            "{line} must stay grey"
        );
    }
    // A division claim and another lane are never one step.
    assert_eq!(
        check_step(
            "quotient of x^2 - 1 by x - 1 is x + 1 remainder 0 for x != 1",
            "x^2 - 1 = (x-1)(x+1)"
        ),
        Step::Unsupported(StepError::MixedForms)
    );
}

#[test]
fn integration_method_steps_are_proven_exactly() {
    for line in [
        "by parts int x*e^x dx = x*e^x - int e^x dx",
        "by parts int x*cos(x) dx = x*sin(x) - int sin(x) dx",
        "by parts int x^2 dx = x^3/3 - int 0 dx",
        "partial fractions 1/(x^2-1) = 1/(2x-2) - 1/(2x+2)",
        "partial fractions x/(x^2-1) = 1/(2x-2) + 1/(2x+2)",
        "substitution u = 2x+1 in int 2*(2x+1)^3 dx = int u^3 du",
        "substitution u = 2x+1 in int_0^1 2*(2x+1)^3 dx = int_1^3 u^3 du",
        "substitution u = 2x in int 2x dx = int u/2 du",
        "substitution u = 1-x in int_0^1 -1 dx = int_1^0 1 du",
        "substitution u = -2x+1 in int_1^-1 -2 dx = int_-1^3 1 du",
        "partial fractions 2/(x^2-2x+1) = 2/(x-1)^2",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
}

#[test]
fn a_wrong_method_step_is_red_with_exact_evidence() {
    let wrong = |line: &str| match check_step(line, line) {
        Step::Wrong { counterexample } => counterexample.integral_evidence().cloned(),
        other => panic!("{line} must be red: {other:?}"),
    };
    let at = Rational::from_int(0);
    // A sign swap in a by-parts step breaks the exact identity.
    assert_eq!(
        wrong("by parts int x*e^x dx = x*e^x + int e^x dx"),
        Some(IntegralEvidence::Method {
            at,
            actual: Rational::from_int(1),
            claimed: Rational::from_int(-1)
        })
    );
    // A swapped second integrand in a trig step is red at an exact angle.
    assert!(matches!(
        wrong("by parts int x*cos(x) dx = x*sin(x) - int x*sin(x) dx"),
        Some(IntegralEvidence::MethodTrig { .. })
    ));
    // A wrong sign in a decomposition: the written side is 0, the fraction
    // is -1.
    assert_eq!(
        wrong("partial fractions 1/(x^2-1) = 1/(2x-2) + 1/(2x+2)"),
        Some(IntegralEvidence::Method {
            at,
            actual: Rational::from_int(0),
            claimed: Rational::from_int(-1)
        })
    );
    // A dropped excluded point is red at that point.
    assert_eq!(
        wrong("partial fractions (x+1)/(x^2-1) = 1/(x-1)"),
        Some(IntegralEvidence::MethodDomain(Rational::from_int(-1)))
    );
    // A constant denominator on each integrand is part of the claim: the
    // scaled substitution must account for it, not just the numerators.
    assert_eq!(
        wrong("substitution u = x in int x/2 dx = int u du"),
        Some(IntegralEvidence::Method {
            at: Rational::from_int(1),
            actual: Rational::from_int(1),
            claimed: Rational::new(1, 2).unwrap()
        })
    );
    // A missing differential factor, and a wrong transformed bound.
    assert_eq!(
        wrong("substitution u = 2x+1 in int (2x+1)^3 dx = int u^3 du"),
        Some(IntegralEvidence::Method {
            at,
            actual: Rational::from_int(2),
            claimed: Rational::from_int(1)
        })
    );
    assert_eq!(
        wrong("substitution u = 2x+1 in int_0^1 2*(2x+1)^3 dx = int_0^3 u^3 du"),
        Some(IntegralEvidence::MethodBounds {
            expected_lo: Rational::from_int(1),
            expected_hi: Rational::from_int(3),
            written_lo: Rational::from_int(0),
            written_hi: Rational::from_int(3)
        })
    );
    // A step the exact lane can name only symbolically is still red.
    assert!(matches!(
        wrong("by parts int x*e^x dx = e^x - int e^x dx"),
        Some(IntegralEvidence::MethodSymbolic { .. })
    ));
}

#[test]
fn unsupported_method_steps_stay_grey() {
    for line in [
        "partial fractions 1/(x^2-2) = 1/(2x-2)",
        "substitution u = x^2 in int 2x dx = int u du",
        "substitution u = 2x+1 in int 0 dx",
        "substitution v = 2x+1 in int 2 dx = int 1 dv",
        "by parts x^2 = x^3/3 - int 0 dx",
        "by parts int_0^1 x*e^x dx = x*e^x - int e^x dx",
        "substitution u = 2x+1 in int_0^1 2*(2x+1)^3 dx = int u^3 du",
        "substitution u = 2x+1 in int 2*(2x+1)^3 dx = int_1^3 u^3 du",
        "substitution u = 2x+1 in int 2*(2x+1)^3 dx = int x^3 du",
        "partial fractions 1 = 1",
    ] {
        assert!(
            matches!(check_step(line, line), Step::Unsupported(_)),
            "{line} must stay grey"
        );
    }
    // A method step is never compared with another lane's line.
    assert_eq!(
        check_step(
            "by parts int x*e^x dx = x*e^x - int e^x dx",
            "x^2 = 4"
        ),
        Step::Unsupported(StepError::MixedForms)
    );
}

#[test]
fn two_variable_claims_are_proven_exactly() {
    for line in [
        "partial dx of x^2*y = 2x*y",
        "partial dy of x^2*y = x^2",
        "partial dx of x*y + 3x = y + 3",
        "partial dy of 5 = 0",
        "partial dx of (x+y)^2 = 2x + 2y",
        "gradient of x^2*y at (2, 3) = (12, 4)",
        "gradient of x + y at (-1, 7) = (1, 1)",
        "directional derivative of x^2*y at (2, 3) along (1, 0) = 12",
        "directional derivative of x^2*y at (2, 3) along (3/5, 4/5) = 52/5",
        "double integral of x*y over x from 0 to 2 and y from 0 to 3 = 9",
        "double integral of 1 over x from 0 to 2 and y from 0 to 3 = 6",
        "double integral of x^2*y over x from -1 to 1 and y from 0 to 2 = 4/3",
        // Reversed bounds give the exact negative value.
        "double integral of x*y over x from 2 to 0 and y from 0 to 3 = -9",
        "double integral of y over x from 0 to 2 and y from 0 to 3 = 9",
        // A zeroth power is one.
        "partial dx of x^0*y = 0",
        // The two bound pairs may be written in either order.
        "double integral of x*y over y from 0 to 3 and x from 0 to 2 = 9",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
}

#[test]
fn a_wrong_two_variable_claim_is_red_with_exact_evidence() {
    let wrong = |line: &str| match check_step(line, line) {
        Step::Wrong { counterexample } => counterexample.integral_evidence().cloned(),
        _ => None,
    };
    assert_eq!(
        wrong("partial dx of x^2*y = 2x"),
        Some(IntegralEvidence::TwoVariable {
            expected: "2x*y".to_string(),
            claimed: "2x".to_string()
        })
    );
    assert_eq!(
        wrong("gradient of x^2*y at (2, 3) = (12, 3)"),
        Some(IntegralEvidence::TwoVariable {
            expected: "(12, 4) at (2, 3)".to_string(),
            claimed: "(12, 3)".to_string()
        })
    );
    // The exact directional derivative is 4, not the written 8.
    assert_eq!(
        wrong("directional derivative of x^2 at (2, 3) along (1, 0) = 8"),
        Some(IntegralEvidence::TwoVariable {
            expected: "4 at (2, 3)".to_string(),
            claimed: "8".to_string()
        })
    );
    assert_eq!(
        wrong("double integral of x*y over x from 0 to 2 and y from 0 to 3 = 6"),
        Some(IntegralEvidence::TwoVariable {
            expected: "9".to_string(),
            claimed: "6".to_string()
        })
    );
}

#[test]
fn unsupported_two_variable_claims_stay_grey() {
    for line in [
        // Not a polynomial in x and y.
        "partial dx of sin(x) = cos(x)",
        "partial dx of 1/y = -1/y^2",
        "partial dx of x^-1 = -x^-2",
        // A direction that is not a unit vector is never read as normalised.
        "directional derivative of x^2 at (2, 3) along (3, 4) = 12",
        "directional derivative of x^2 at (2, 3) along (2, 0) = 8",
        // An incomplete point, rectangle or value.
        "gradient of x^2*y at (2) = (4)",
        "gradient of x^2*y = (12, 4)",
        "double integral of x*y over x from 0 to 2 = 3",
        "double integral of x*y over x from 0 to 2 and y from 0 to 3",
        "partial dx of x^2*y = 2x*y z",
        "partial dx of x^2*y = 2x*y = 1",
        // A digit directly after a variable is ambiguous, so it is refused.
        "partial dx of x2 = 2",
        // Past the degree cap of 8.
        "partial dx of y^9 = 9y^8",
        // A coefficient sum that overflows is refused, never zero.
        "partial dx of (10000000000000000000*10000000000000000000x \
         + 10000000000000000000*10000000000000000000x)*x = 0",
        "double integral of (10000000000000000000*10000000000000000000x \
         + 10000000000000000000*10000000000000000000x) \
         over x from 0 to 1 and y from 0 to 1 = 0",
    ] {
        assert!(
            matches!(check_step(line, line), Step::Unsupported(_)),
            "{line} must stay grey"
        );
    }
    // A two-variable claim is never compared with another lane's line.
    assert_eq!(
        check_step("partial dx of x^2*y = 2x*y", "x^2 = 4"),
        Step::Unsupported(StepError::MixedForms)
    );
}

#[test]
fn two_variable_identities_are_proven_exactly() {
    for (left, right) in [
        ("(x+y)^2", "x^2 + 2xy + y^2"),
        ("(x+y)(x-y)", "x^2 - y^2"),
        ("2*(x+y)", "2x + 2y"),
        ("(x+1)/(y+1)", "(x+1)/(y+1)"),
        ("x/y + x", "(x + x*y)/y"),
        ("x^2*y - x*y^2", "x*y*(x - y)"),
    ] {
        assert_eq!(check_step(left, right), Step::Right, "{left} = {right}");
        // A rewrite reads the same both ways.
        assert_eq!(check_step(right, left), Step::Right, "{right} = {left}");
    }
}

#[test]
fn a_wrong_two_variable_identity_is_red_with_an_exact_point() {
    let wrong = |left: &str, right: &str| match check_step(left, right) {
        Step::Wrong { counterexample } => counterexample.integral_evidence().cloned(),
        _ => None,
    };
    // A missing cross term differs at the first grid point, (-3, -3).
    assert_eq!(
        wrong("(x+y)^2", "x^2 + y^2"),
        Some(IntegralEvidence::TwoVariableDifference {
            at_x: Rational::from_int(-3),
            at_y: Rational::from_int(-3),
            actual: Rational::from_int(36),
            claimed: Rational::from_int(18)
        })
    );
    // A swapped coefficient differs at the same point.
    assert_eq!(
        wrong("(x+y)^2", "x^2 + 2x + y^2"),
        Some(IntegralEvidence::TwoVariableDifference {
            at_x: Rational::from_int(-3),
            at_y: Rational::from_int(-3),
            actual: Rational::from_int(36),
            claimed: Rational::from_int(12)
        })
    );
    // Cancelling `x + y` drops the excluded line, so it is red there.
    assert_eq!(
        wrong("(x+y)^2/(x+y)", "x+y"),
        Some(IntegralEvidence::TwoVariableDomain {
            at_x: Rational::from_int(-3),
            at_y: Rational::from_int(3)
        })
    );
}

#[test]
fn unsupported_two_variable_identities_stay_grey() {
    for (left, right) in [
        // Not a rational function, or a third variable.
        ("sin(x)+y", "y"),
        ("sqrt(x)+y", "y"),
        ("x+y+z", "x+y"),
        ("x+y^9+z", "x+y^9+z"),
    ] {
        assert!(
            !matches!(
                check_step(left, right),
                Step::Right | Step::Wrong { .. }
            ),
            "{left} = {right} must stay grey"
        );
    }
    // A false identity whose difference vanishes at every point of the grid
    // is never red on appearance: one exact witness is proof, its absence is
    // not.
    assert_eq!(
        check_step(
            "x*y",
            "x*y + (x^2)(x^2-1)(x^2-4)(x^2-9)*(y^2)(y^2-1)(y^2-4)(y^2-9)"
        ),
        Step::Unsupported(StepError::NoCounterexample)
    );
    // One side in `x` and `y` and one side in `x` alone is not a rewrite of
    // the same kind, so no mark is shown.
    assert_eq!(
        check_step("(x+y)^2", "x^2 = 4"),
        Step::Unsupported(StepError::MixedForms)
    );
}

#[test]
fn vector_claims_are_proven_exactly() {
    for line in [
        "[1, 2] = [1, 2]",
        "[1, 2] + [3, 4] = [4, 6]",
        "3*[1, 2] = [3, 6]",
        "-3*[1, -2] = [-3, 6]",
        "[1, 2] . [3, 4] = 11",
        "[1, 2, 3] . [4, 5, 6] = 32",
        "[1, 2, 3] x [4, 5, 6] = [-3, 6, -3]",
        "[1, 0, 0] x [0, 1, 0] = [0, 0, 1]",
        "|[3, 4]| = 5",
        "|[1, 1]|^2 = 2",
        "|[1/2, 1/2]|^2 = 1/2",
        "|[0, 0]| = 0",
        // Spacing around an operator is free.
        "[1,2]+[3,4] = [4,6]",
        "[1, 2].[3, 4] = 11",
        "[1, 2, 3]x[4, 5, 6] = [-3, 6, -3]",
        "[1, 2, 3] \u{00d7} [4, 5, 6] = [-3, 6, -3]",
        // A written sign and loose spacing are exact.
        "[+1, -2] = [1, -2]",
        "[ 1 , 2 ] = [1, 2]",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
}

#[test]
fn a_wrong_vector_claim_is_red_with_exact_evidence() {
    let wrong = |line: &str| match check_step(line, line) {
        Step::Wrong { counterexample } => counterexample.integral_evidence().cloned(),
        _ => None,
    };
    assert_eq!(
        wrong("[1, 2] = [1, 3]"),
        Some(IntegralEvidence::Vector(VectorEvidence::Component {
            index: 2,
            actual: Rational::from_int(2),
            claimed: Rational::from_int(3)
        }))
    );
    assert_eq!(
        wrong("[1, 2] + [3, 4] = [4, 5]"),
        Some(IntegralEvidence::Vector(VectorEvidence::Component {
            index: 2,
            actual: Rational::from_int(6),
            claimed: Rational::from_int(5)
        }))
    );
    // A dot product computed as a componentwise product.
    assert_eq!(
        wrong("[1, 2] . [3, 4] = [3, 8]"),
        Some(IntegralEvidence::Vector(VectorEvidence::Vector {
            actual: "11".to_string(),
            claimed: "[3, 8]".to_string()
        }))
    );
    // A crossed-product sign swap is named by its component.
    assert_eq!(
        wrong("[1, 2, 3] x [4, 5, 6] = [3, 6, -3]"),
        Some(IntegralEvidence::Vector(VectorEvidence::Component {
            index: 1,
            actual: Rational::from_int(-3),
            claimed: Rational::from_int(3)
        }))
    );
    // Two dimensions are stated.
    assert_eq!(
        wrong("[1, 2] = [1, 2, 3]"),
        Some(IntegralEvidence::Vector(VectorEvidence::Dimension {
            actual: 2,
            claimed: 3
        }))
    );
    assert_eq!(
        wrong("|[3, 4]| = 6"),
        Some(IntegralEvidence::Vector(VectorEvidence::Value {
            actual: Rational::from_int(5),
            claimed: Rational::from_int(6)
        }))
    );
}

#[test]
fn unsupported_vector_claims_stay_grey() {
    for line in [
        // A variable component is not an exact rational.
        "[x, 2] = [1, 2]",
        // A dot or crossed product across mismatched dimensions.
        "[1, 2] . [1, 2, 3] = 5",
        "[1, 2] x [3, 4] = [4, -2]",
        "[1, 2] + [3, 4, 5] = [4, 6]",
        // A magnitude whose exact square is not a rational square, and a
        // rounded decimal in its place.
        "|[1, 2]| = 2",
        "|[1, 1]| = 1.4",
        // Past the component cap, a vector compared with a value, and a
        // malformed list.
        "[1, 2, 3, 4, 5, 6] = [1, 2, 3, 4, 5, 6]",
        "[1, 2] = 1",
        "[1, 2 + [3] = [4, 2]",
        // Subtraction is outside the slice.
        "[1, 2] - [3, 4] = [-2, -2]",
        // An overflow of the squared norm is refused, never measured.
        "|[99999999999999999999, 99999999999999999999]|^2 = 0",
    ] {
        assert!(
            matches!(check_step(line, line), Step::Unsupported(_)),
            "{line} must stay grey"
        );
    }
    // A vector claim is never compared with another lane's line.
    assert_eq!(
        check_step("[1, 2] = [1, 2]", "x^2 = 4"),
        Step::Unsupported(StepError::MixedForms)
    );
}

#[test]
fn matrix_claims_are_proven_exactly() {
    for line in [
        "[[1, 2], [3, 4]] = [[1, 2], [3, 4]]",
        "[[1,2],[3,4]] + [[1,1],[1,1]] = [[2,3],[4,5]]",
        "[[1, 2], [3, 4]] - [[1, 1], [1, 1]] = [[0, 1], [2, 3]]",
        "[[1, 2], [3, 4]] \u{2212} [[1, 1], [1, 1]] = [[0, 1], [2, 3]]",
        "2*[[1, 2], [3, 4]] = [[2, 4], [6, 8]]",
        "[[1, 2], [3, 4]]*2 = [[2, 4], [6, 8]]",
        "-2*[[1, -2], [3, 4]] = [[-2, 4], [-6, -8]]",
        "-[[1, 2], [3, 4]] = [[-1, -2], [-3, -4]]",
        "1/2*[[1, 2], [3, 4]] = [[1/2, 1], [3/2, 2]]",
        "[[1/2, 1/3], [1, 1]] + [[1/2, 1/3], [1, 1]] = [[1, 2/3], [2, 2]]",
        "[[1, 2], [3, 4]] * [[1, 0], [0, 1]] = [[1, 2], [3, 4]]",
        "[[1, 2], [3, 4]] * [[5, 6], [7, 8]] = [[19, 22], [43, 50]]",
        "[[1, 2, 3], [4, 5, 6]] * [[7, 8], [9, 10], [11, 12]] = [[58, 64], [139, 154]]",
        "[[1, 2], [3, 4]] \u{d7} [[1, 0], [0, 1]] = [[1, 2], [3, 4]]",
        "[[1, 2]] + [[3, 4]] = [[4, 6]]",
        "[[1, 2]] * [[3], [4]] = [[11]]",
        "[[1, 0, 0], [0, 1, 0], [0, 0, 1]] * [[5, 6, 7], [8, 9, 10], [11, 12, 13]] = [[5, 6, 7], [8, 9, 10], [11, 12, 13]]",
        "det([[1, 2], [3, 4]]) = -2",
        "|[[1, 2], [3, 4]]| = -2",
        "det([[5]]) = 5",
        "det([[1, 2], [3, 4]] * [[2, 0], [0, 2]]) = -8",
        "det([[6, 1, 1], [4, -2, 5], [2, 8, 7]]) = -306",
        "det([[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, 0], [0, 0, 0, 4]]) = 24",
        "[[1, 2], [3, 4]]^-1 = [[-2, 1], [3/2, -1/2]]",
        "[[1, 2], [3, 4]]^{-1} = [[-2, 1], [3/2, -1/2]]",
        "inverse([[1, 2], [3, 4]]) = [[-2, 1], [3/2, -1/2]]",
        "inv([[2, 1], [1, 1]]) = [[1, -1], [-1, 2]]",
        "[[2]]^-1 = [[1/2]]",
        "[[1, 0, 0], [0, 1, 0], [0, 0, 2]]^-1 = [[1, 0, 0], [0, 1, 0], [0, 0, 1/2]]",
        "[[1, 2], [3, 4]]^T = [[1, 3], [2, 4]]",
        "[[1, 2], [3, 4]]^{T} = [[1, 3], [2, 4]]",
        "transpose([[1, 2], [3, 4]]) = [[1, 3], [2, 4]]",
        "[[1, 2, 3], [4, 5, 6]]^T = [[1, 4], [2, 5], [3, 6]]",
        "transpose([[1, 2, 3]]) = [[1], [2], [3]]",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
}

#[test]
fn unicode_matrix_claims_are_safe() {
    for line in [
        "12×[[1]] = [[12]]",
        "[[−1]]^T = [[−1]]",
        "[[−1]] = [[−1]]",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
    for line in [
        "[[−x]]^T = [[1]]",
        "[[−]] = [[1]]",
    ] {
        assert!(
            matches!(check_step(line, line), Step::Unsupported(_)),
            "{line} must stay grey"
        );
    }
}

#[test]
fn a_wrong_matrix_claim_is_red_with_exact_evidence() {
    let wrong = |line: &str| match check_step(line, line) {
        Step::Wrong { counterexample } => counterexample.integral_evidence().cloned(),
        _ => None,
    };
    assert_eq!(
        wrong("[[1, 2], [3, 4]] + [[1, 1], [1, 1]] = [[3, 3], [4, 5]]"),
        Some(IntegralEvidence::Matrix(MatrixEvidence::Entry {
            row: 1,
            col: 1,
            actual: Rational::from_int(2),
            claimed: Rational::from_int(3),
            expected: "[[2, 3], [4, 5]]".to_string(),
        }))
    );
    // The first differing entry in row order is the witness.
    assert_eq!(
        wrong("[[1, 2], [3, 4]] = [[1, 9], [9, 4]]"),
        Some(IntegralEvidence::Matrix(MatrixEvidence::Entry {
            row: 1,
            col: 2,
            actual: Rational::from_int(2),
            claimed: Rational::from_int(9),
            expected: "[[1, 2], [3, 4]]".to_string(),
        }))
    );
    assert_eq!(
        wrong("[[1, 2], [3, 4]] - [[1, 1], [1, 1]] = [[0, 1], [2, 4]]"),
        Some(IntegralEvidence::Matrix(MatrixEvidence::Entry {
            row: 2,
            col: 2,
            actual: Rational::from_int(3),
            claimed: Rational::from_int(4),
            expected: "[[0, 1], [2, 3]]".to_string(),
        }))
    );
    assert_eq!(
        wrong("2*[[1, 2], [3, 4]] = [[2, 4], [6, 9]]"),
        Some(IntegralEvidence::Matrix(MatrixEvidence::Entry {
            row: 2,
            col: 2,
            actual: Rational::from_int(8),
            claimed: Rational::from_int(9),
            expected: "[[2, 4], [6, 8]]".to_string(),
        }))
    );
    // A product in the wrong order is red at its first wrong entry.
    assert_eq!(
        wrong("[[1, 2], [3, 4]] * [[5, 6], [7, 8]] = [[23, 34], [31, 46]]"),
        Some(IntegralEvidence::Matrix(MatrixEvidence::Entry {
            row: 1,
            col: 1,
            actual: Rational::from_int(19),
            claimed: Rational::from_int(23),
            expected: "[[19, 22], [43, 50]]".to_string(),
        }))
    );
    // A written side of a different shape, or of another kind, carries
    // both exact sides.
    assert_eq!(
        wrong("[[1, 2], [3, 4]] = [[1, 2], [3, 4], [5, 6]]"),
        Some(IntegralEvidence::Matrix(MatrixEvidence::Shape {
            actual: "[[1, 2], [3, 4]]".to_string(),
            claimed: "[[1, 2], [3, 4], [5, 6]]".to_string(),
        }))
    );
    assert_eq!(
        wrong("[[1, 2], [3, 4]] + [[1, 1], [1, 1]] = [2, 3]"),
        Some(IntegralEvidence::Matrix(MatrixEvidence::Shape {
            actual: "[[2, 3], [4, 5]]".to_string(),
            claimed: "[2, 3]".to_string(),
        }))
    );
    assert_eq!(
        wrong("[[1, 2], [3, 4]] * [[1, 0], [0, 1]] = 1"),
        Some(IntegralEvidence::Matrix(MatrixEvidence::Shape {
            actual: "[[1, 2], [3, 4]]".to_string(),
            claimed: "1".to_string(),
        }))
    );
    // Determinants, inverses and transposes carry their exact evidence.
    assert_eq!(
        wrong("det([[1, 2], [3, 4]]) = 2"),
        Some(IntegralEvidence::Matrix(MatrixEvidence::Value {
            actual: Rational::from_int(-2),
            claimed: Rational::from_int(2),
        }))
    );
    assert_eq!(
        wrong("|[[1, 2], [3, 4]]| = 1/2"),
        Some(IntegralEvidence::Matrix(MatrixEvidence::Value {
            actual: Rational::from_int(-2),
            claimed: Rational::new(1, 2).unwrap(),
        }))
    );
    assert_eq!(
        wrong("det([[1, 2], [3, 4]]) = [[-2]]"),
        Some(IntegralEvidence::Matrix(MatrixEvidence::Shape {
            actual: "-2".to_string(),
            claimed: "[[-2]]".to_string(),
        }))
    );
    assert_eq!(
        wrong("[[1, 2], [3, 4]]^T = [[1, 3], [2, 5]]"),
        Some(IntegralEvidence::Matrix(MatrixEvidence::Entry {
            row: 2,
            col: 2,
            actual: Rational::from_int(4),
            claimed: Rational::from_int(5),
            expected: "[[1, 3], [2, 4]]".to_string(),
        }))
    );
    assert_eq!(
        wrong("[[1, 2], [3, 4]]^-1 = [[-2, 1], [3/2, 1/2]]"),
        Some(IntegralEvidence::Matrix(MatrixEvidence::Entry {
            row: 2,
            col: 2,
            actual: Rational::new(-1, 2).unwrap(),
            claimed: Rational::new(1, 2).unwrap(),
            expected: "[[-2, 1], [3/2, -1/2]]".to_string(),
        }))
    );
    assert_eq!(
        wrong("inverse([[1, 2], [3, 4]]) = 1"),
        Some(IntegralEvidence::Matrix(MatrixEvidence::Shape {
            actual: "[[-2, 1], [3/2, -1/2]]".to_string(),
            claimed: "1".to_string(),
        }))
    );
}

#[test]
fn unsupported_matrix_claims_stay_grey() {
    for line in [
        // An operation whose sizes do not fit has no result to compare.
        "[[1, 2], [3, 4]] + [[1, 1]] = [[2, 3], [4, 5]]",
        "[[1, 2]] - [[1], [1]] = [[0, 1]]",
        "[[1, 2], [3, 4]] * [[1, 2], [3, 4], [5, 6]] = [[1, 2], [3, 4]]",
        // A ragged matrix, a variable or decimal entry, and sizes past
        // the cap are not exact rationals in this slice.
        "[[1, 2], [3]] = [[1, 2], [3]]",
        "[[x, 2], [3, 4]] = [[1, 2], [3, 4]]",
        "[[1.5, 2], [3, 4]] = [[1, 2], [3, 4]]",
        "[[1], [1], [1], [1], [1], [1]] = [[1], [1], [1], [1], [1], [1]]",
        "[[1, 2, 3, 4, 5, 6]] = [[1, 2, 3, 4, 5, 6]]",
        "[[1, 2], [3, 4] = [[1, 2], [3, 4]]",
        "[[1, 2], [3, 4]] = [[1, 2], [3]]",
        // A non-square determinant or inverse, a singular inverse, a
        // higher power, division, chains and a matrix added to a scalar
        // stay grey by name.
        "det([[1, 2, 3], [4, 5, 6]]) = 0",
        "[[1, 2, 3], [4, 5, 6]]^-1 = [[1, 0], [0, 1], [0, 0]]",
        "[[1, 2], [2, 4]]^-1 = [[0, 0], [0, 0]]",
        "inverse([[1, 2], [2, 4]]) = [[0, 0], [0, 0]]",
        "det([[1, 2], [3, 4]])^2 = 4",
        "det([[1, 2], [3, 4]] = -2",
        "det([[x, 2], [3, 4]]) = 0",
        "[[1, 2], [3, 4]]^2 = [[7, 10], [15, 22]]",
        "[[1, 2], [3, 4]] / 2 = [[1/2, 1], [3/2, 2]]",
        "[[1, 0], [0, 1]] + [[1, 0], [0, 1]] + [[1, 0], [0, 1]] = [[3, 0], [0, 3]]",
        "[[1, 2], [3, 4]] + 2 = [[3, 4], [5, 6]]",
        "[[1, 2], [3, 4]] . [[1, 0], [0, 1]] = [[1, 2], [3, 4]]",
        // An overflowed product is refused, never measured.
        "[[99999999999999999999, 0], [0, 0]] * [[99999999999999999999, 0], [0, 0]] = [[1, 2], [3, 4]]",
    ] {
        assert!(
            matches!(check_step(line, line), Step::Unsupported(_)),
            "{line} must stay grey"
        );
    }
    // A matrix claim is never compared with another lane's line.
    assert_eq!(
        check_step("[[1, 2], [3, 4]] = [[1, 2], [3, 4]]", "x^2 = 4"),
        Step::Unsupported(StepError::MixedForms)
    );
}

#[test]
fn coordinate_distance_claims_are_proved_exactly() {
    for line in [
        "sqrt((x2-x1)^2 + (y2-y1)^2) = sqrt((x1-x2)^2 + (y1-y2)^2)",
        "sqrt((x_1-x_2)^2 + (y_1-y_2)^2) = sqrt((x2-x1)^2 + (y2-y1)^2)",
        "distance((1, 2), (4, 6)) = 5",
        "dist((1, 2), (4, 6)) = 5",
        "distance between (1, 2) and (4, 6) = 5",
        "distance((0, 0), (2, 2)) = 2sqrt(2)",
        "distance((x1, y1), (x2, y2)) = sqrt((x2-x1)^2 + (y2-y1)^2)",
        "distance((1, 2, 3), (4, 6, 3)) = 5",
        "dist((1, 2, 3), (4, 6, 3)) = 5",
        "distance between (1, 2, 3) and (4, 6, 3) = 5",
        "distance((0, 0, 0), (1, 2, 2)) = 3",
        "distance((0, 0, 0), (1, 1, 1)) = sqrt(3)",
        "distance((0, 0, 0), (2, 2, 2)) = 2sqrt(3)",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
    // The bare distance formula carries over as a derivation step.
    let formula = "sqrt((x2-x1)^2 + (y2-y1)^2)";
    assert_eq!(check_step(formula, formula), Step::Right);
    assert_eq!(
        check_step(formula, "sqrt((x1-x2)^2 + (y1-y2)^2)"),
        Step::Right
    );
}

#[test]
fn a_wrong_coordinate_distance_is_red_with_exact_evidence() {
    let Step::Wrong { counterexample } =
        check_step("distance((1, 2), (4, 6))", "distance((1, 2), (4, 6)) = 6")
    else {
        panic!("a wrong distance must be red");
    };
    assert_eq!(
        counterexample.integral_evidence(),
        Some(&IntegralEvidence::Coord(CoordEvidence::Value {
            actual: "5".to_string(),
            claimed: "6".to_string(),
        }))
    );
    // A wrong three-dimensional distance is red with the exact value.
    let Step::Wrong { counterexample } =
        check_step("distance((1, 2, 3), (4, 6, 3))", "distance((1, 2, 3), (4, 6, 3)) = 6")
    else {
        panic!("a wrong three-dimensional distance must be red");
    };
    assert_eq!(
        counterexample.integral_evidence(),
        Some(&IntegralEvidence::Coord(CoordEvidence::Value {
            actual: "5".to_string(),
            claimed: "6".to_string(),
        }))
    );
    // A missing square in the named formula is red at one exact assignment
    // to x1, x2, y1 and y2, with both exact values there.
    let Step::Wrong { counterexample } = check_step(
        "sqrt((x2-x1)^2 + (y2-y1)^2) = sqrt((x2-x1)^2 + (y2-y1))",
        "sqrt((x2-x1)^2 + (y2-y1)^2) = sqrt((x2-x1)^2 + (y2-y1))",
    ) else {
        panic!("a wrong distance formula must be red");
    };
    assert!(matches!(
        counterexample.integral_evidence(),
        Some(IntegralEvidence::Coord(CoordEvidence::Formula { .. }))
    ));
    // The same wrong formula as a bare step is red too.
    assert!(matches!(
        check_step("sqrt((x2-x1)^2 + (y2-y1)^2)", "sqrt((x2-x1)^2 + (y2-y1))"),
        Step::Wrong { .. }
    ));
}

#[test]
fn coordinate_midpoint_claims_are_proved_and_refuted_exactly() {
    for line in [
        "((1+5)/2, (2+6)/2) = (3, 4)",
        "midpoint((1, 2), (5, 6)) = (3, 4)",
        "midpoint of (1, 2) and (5, 6) = (3, 4)",
        "((x1+x2)/2, (y1+y2)/2) = ((x2+x1)/2, (y2+y1)/2)",
        "midpoint((x1, y1), (x2, y2)) = ((x1+x2)/2, (y1+y2)/2)",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
    let wrong = "((1+5)/2, (2+6)/2) = (3, 5)";
    let Step::Wrong { counterexample } = check_step(wrong, wrong) else {
        panic!("a wrong midpoint must be red");
    };
    assert_eq!(
        counterexample.integral_evidence(),
        Some(&IntegralEvidence::Coord(CoordEvidence::Point {
            actual: "(3, 4)".to_string(),
            claimed: "(3, 5)".to_string(),
        }))
    );
    let wrong_named = "((x1+x2)/2, (y1+y2)/2) = ((x1+x2)/3, (y1+y2)/2)";
    assert!(matches!(
        check_step(wrong_named, wrong_named),
        Step::Wrong { .. }
    ));
}

#[test]
fn coordinate_slope_claims_are_proved_and_refuted_exactly() {
    for line in [
        "(y2-y1)/(x2-x1) = (y1-y2)/(x1-x2)",
        "slope((1, 2), (4, 6)) = 4/3",
        "slope of (1, 2) and (4, 6) = 4/3",
        "slope((x1, y1), (x2, y2)) = (y2-y1)/(x2-x1)",
        "slope((1, 2), (1, 6)) = undefined",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
    let wrong = "slope((1, 2), (4, 6)) = 3/4";
    let Step::Wrong { counterexample } = check_step(wrong, wrong) else {
        panic!("a wrong slope must be red");
    };
    assert_eq!(
        counterexample.integral_evidence(),
        Some(&IntegralEvidence::Coord(CoordEvidence::Value {
            actual: "4/3".to_string(),
            claimed: "3/4".to_string(),
        }))
    );
    // An inverted bare slope formula is red against the slope formula.
    assert!(matches!(
        check_step("(y2-y1)/(x2-x1)", "(x2-x1)/(y2-y1)"),
        Step::Wrong { .. }
    ));
    // A vertical pair has no finite slope, and a non-vertical pair is not
    // `undefined`: both are red with the exact slope on one side.
    let vertical = "slope((1, 2), (1, 6)) = 2";
    let Step::Wrong { counterexample } = check_step(vertical, vertical) else {
        panic!("a finite slope on a vertical pair must be red");
    };
    assert_eq!(
        counterexample.integral_evidence(),
        Some(&IntegralEvidence::Coord(CoordEvidence::UndefinedSlope {
            actual: "undefined".to_string(),
            claimed: "2".to_string(),
        }))
    );
    let not_vertical = "slope((1, 2), (4, 6)) = undefined";
    let Step::Wrong { counterexample } = check_step(not_vertical, not_vertical) else {
        panic!("`undefined` on a non-vertical pair must be red");
    };
    assert_eq!(
        counterexample.integral_evidence(),
        Some(&IntegralEvidence::Coord(CoordEvidence::UndefinedSlope {
            actual: "4/3".to_string(),
            claimed: "undefined".to_string(),
        }))
    );
}

#[test]
fn circle_equations_are_compared_as_conics_exactly() {
    let standard = "(x-1)^2 + (y-2)^2 = 9";
    // The expanded form, and a multiple of the whole equation, are the
    // same conic.
    assert_eq!(
        check_step(standard, "x^2 + y^2 - 2x - 4y - 4 = 0"),
        Step::Right
    );
    assert_eq!(check_step(standard, "2*((x-1)^2 + (y-2)^2) = 18"), Step::Right);
    assert_eq!(check_step(standard, standard), Step::Right);
    // A wrong radius and a wrong centre are each red at an exact point on
    // one circle but not the other.
    for claimed in ["(x-1)^2 + (y-2)^2 = 16", "(x-2)^2 + (y-2)^2 = 9"] {
        let Step::Wrong { counterexample } = check_step(standard, claimed) else {
            panic!("{claimed} must be red against {standard}");
        };
        let Some(IntegralEvidence::Coord(CoordEvidence::Circle {
            at,
            premise,
            claimed: value,
        })) = counterexample.integral_evidence()
        else {
            panic!("{claimed} must carry a circle witness");
        };
        assert!(!at.is_empty(), "{claimed}");
        assert!(
            (premise == "0") != (value == "0"),
            "{claimed}: one side must hold at {at}"
        );
    }
}

#[test]
fn unsupported_coordinate_forms_stay_grey() {
    for line in [
        // Three-dimensional points with variables, an irrational
        // coordinate, a mixed pair or another quantity stay grey.
        "distance((x, 0, 0), (1, 0, 0)) = 1",
        "distance((sqrt(2), 0, 0), (0, 0, 0)) = sqrt(2)",
        "distance((1, 2, 3), (4, 6)) = 5",
        "midpoint((1, 2, 3), (5, 6, 7)) = (3, 4, 5)",
        "slope((1, 2, 3), (4, 6, 3)) = 4/3",
        // A polar point names pi, which this lane never reads as a coord.
        "distance((0, 0), (5, pi/6)) = 5",
    ] {
        assert!(
            matches!(check_step(line, line), Step::Unsupported(_)),
            "{line} must stay grey"
        );
    }
    // A conic that is not a circle is judged by the conics lane now: the
    // same equation against itself is right, not grey.
    for line in ["x^2 - y^2 = 1", "4x^2 + 9y^2 = 36"] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
    // A circle step to a non-circle conic stays grey, and a coordinate
    // claim is never compared with another lane's line.
    assert!(matches!(
        check_step("(x-1)^2 + (y-2)^2 = 9", "x^2 - y^2 = 1"),
        Step::Unsupported(_)
    ));
    assert_eq!(
        check_step("distance((1, 2), (4, 6)) = 5", "x^2 = 4"),
        Step::Unsupported(StepError::MixedForms)
    );
}

#[test]
fn given_two_variable_definitions_are_evaluated_exactly() {
    let scope = GivenScope::new(&["given f(x, y) = x^2 + y", "given g(x, y) = x*y"]);
    assert_eq!(scope.check("f(2, 3) = 7"), Ok(Step::Right));
    assert_eq!(scope.check("g(2, 3) = 6"), Ok(Step::Right));
    assert_eq!(scope.check("g(-2, 1/2) = -1"), Ok(Step::Right));
    assert_eq!(
        scope.check("f(2, 3) = 8"),
        Ok(Step::Wrong {
            counterexample: Counterexample::numbers(Rational::from_int(7), Rational::from_int(8))
        })
    );
    // A point outside the written domain has no value, so it stays grey.
    let pole = GivenScope::new(&["given h(x, y) = 1/(x-y)"]);
    assert_eq!(pole.check("h(1, 1) = 1"), Err(StepError::UnsupportedGiven));
    assert_eq!(pole.check("h(2, 1) = 1"), Ok(Step::Right));
    // A missing definition, a conflict and a name defined both ways.
    assert_eq!(scope.check("k(2, 3) = 1"), Err(StepError::UnknownGiven));
    let conflict = GivenScope::new(&["given f(x, y) = x + y", "given f(x, y) = x - y"]);
    assert!(conflict.definition_error(0).is_some());
    assert_eq!(
        conflict.check("f(1, 2) = 3"),
        Err(StepError::ConflictingGiven)
    );
    let mixed = GivenScope::new(&["given f(x) = x^2", "given f(x, y) = x*y"]);
    assert_eq!(
        mixed.check("f(2, 3) = 6"),
        Err(StepError::ConflictingGiven)
    );
    // A claim this lane cannot read exactly stays grey.
    assert_eq!(
        scope.check("f(2, 3) = x"),
        Err(StepError::UnsupportedMultivar)
    );
    // A body outside the exact slice is refused where it is written.
    let bad = GivenScope::new(&["given f(x, y) = sin(x) + y", "given g(x, y) = x, y >= 0"]);
    assert!(bad.definition_error(0).is_some());
    assert!(bad.definition_error(1).is_some());
}

#[test]
fn exact_numeric_rewrites_compare_values() {
    assert_eq!(check_step("1/2 + 1/4 = 3/4", "3/4 = 0.75"), Step::Right);
    assert_eq!(
        check_step("1/2 + 1/4 = 2/4 + 1/4", "2/4 + 1/4 = 3/4"),
        Step::Right
    );
    assert_eq!(check_step("50% = 1/2", "1/2 = 0.5"), Step::Right);
    assert_eq!(check_step("12.5% = 1/8", "1/8 = 0.125"), Step::Right);
    assert_eq!(check_step("2:3 = 4:6", "4:6 = 6:9"), Step::Right);
    assert_eq!(check_step("4/6 = 2/3", "2/3 = 4/6"), Step::Right);
    assert_eq!(
        check_step("1/2 = 0.5", "1/2 = 0.6"),
        Step::Wrong {
            counterexample: Counterexample::numbers(
                Rational::new(1, 2).unwrap(),
                Rational::new(3, 5).unwrap()
            )
        }
    );
    assert_eq!(
        check_step("3/4 = 0.75", "3/4 = 0.7"),
        Step::Wrong {
            counterexample: Counterexample::numbers(
                Rational::new(3, 4).unwrap(),
                Rational::new(7, 10).unwrap()
            )
        }
    );
    assert_eq!(
        check_step("2:3 = 4:6", "2:3 = 5:7"),
        Step::Wrong {
            counterexample: Counterexample::numbers(
                Rational::new(2, 3).unwrap(),
                Rational::new(5, 7).unwrap()
            )
        }
    );
    assert!(matches!(
        check_step("1/2 = 0.6", "2/2 = 3"),
        Step::Wrong { .. }
    ));
}

#[test]
fn algebra_does_not_compare_roots_against_a_constant_log_or_radical_fact() {
    for (equation, fact) in [
        ("2x = 8", "log_2(8) = 3"),
        ("log_2(x) = 3", "log_2(8) = 3"),
        ("x = 4", "sqrt(4) = 2"),
        ("sqrt(x) = 3", "sqrt(9) = 3"),
    ] {
        for (previous, current) in [(equation, fact), (fact, equation)] {
            assert_eq!(
                check_step(previous, current),
                Step::Unsupported(StepError::NumericForm)
            );
        }
    }
}

#[test]
fn rounded_numeric_claims_need_explicit_precision() {
    assert_eq!(check_step("1/3 ≈ 0.333", "1/3 ≈ 0.333"), Step::Right);
    assert_eq!(check_step("1/8 ≈ 0.13", "1/8 ≈ 0.13"), Step::Right);
    assert_eq!(
        check_step("1/3 ≈ 0.334", "1/3 ≈ 0.334"),
        Step::Wrong {
            counterexample: Counterexample::numbers(
                Rational::new(1, 3).unwrap(),
                Rational::new(167, 500).unwrap()
            )
        }
    );
    assert_eq!(
        check_step("1/3 ≈ 1/3", "1/3 ≈ 1/3"),
        Step::Unsupported(StepError::UnclearPrecision)
    );
    assert_eq!(
        check_step("1/3 ≈ 0.333", "333/1000 = 0.333"),
        Step::Unsupported(StepError::ApproximateContext)
    );
    assert_eq!(
        check_step("0^0 = 1", "0^0 = 1"),
        Step::Unsupported(StepError::Undefined)
    );
    assert!(matches!(
        check_step("1/0 = 2", "1/0 = 2"),
        Step::Unsupported(_)
    ));
}

#[test]
fn unsupported_steps_stay_unsupported_and_rounded_roots_are_red() {
    assert_eq!(check_step("x^3=8", "x=2"), Step::Right);
    // A rounded decimal is not the exact root, so the witness is that
    // exact false value itself, never a decimal approximation.
    assert_eq!(
        algebraic_witness(&check_step("x^2=2", "x=1.414")),
        Some(("707/500".to_string(), false))
    );
    assert_eq!(
        check_step("x^2+1=0", "x=1"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(1))
        }
    );
    assert_eq!(check_step("1/x=2", "x=1/2"), Step::Right);
    assert_eq!(check_step("0=0", "0=0"), Step::Right);
    // An expression and an equation are different written claims.
    assert_eq!(
        check_step("2x+3", "2x=4"),
        Step::Unsupported(StepError::MixedForms)
    );
    assert_eq!(check_step("2x+3", "2x+3"), Step::Right);
    assert_eq!(
        check_step("x==3", "x=3"),
        Step::Unsupported(StepError::ManyEquals)
    );
    assert_eq!(
        check_step("x=", "x=3"),
        Step::Unsupported(StepError::EmptySide)
    );
    assert_eq!(
        check_step("x+y=3", "x=3"),
        Step::Unsupported(StepError::VariableMismatch)
    );
    assert_eq!(
        check_step("x^0.5=2", "x=2"),
        Step::Unsupported(StepError::Parse(ParseError::NonIntegerPower))
    );
    assert_eq!(
        check_step("x^25=0", "x=0"),
        Step::Unsupported(StepError::Canon(CanonError::DegreeTooLarge))
    );
}

#[test]
fn linear_inequalities_compare_exact_intervals() {
    assert_eq!(check_step("2x+3<7", "2x<4"), Step::Right);
    assert_eq!(check_step("2x<4", "x<2"), Step::Right);
    assert_eq!(
        check_step("x<2", "x<3"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(2))
        }
    );
    assert_eq!(
        check_step("x<2", "x<=2"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(2))
        }
    );
    assert_eq!(
        check_step("x<=2", "x<2"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(2))
        }
    );
    assert_eq!(
        check_step("x>2", "x>=2"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(2))
        }
    );
    assert_eq!(
        check_step("x>=2", "x>2"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(2))
        }
    );
}

#[test]
fn chained_and_disjunctive_inequalities_compare_exact_intervals() {
    assert_eq!(check_step("1<x<3", "1<x<3"), Step::Right);
    assert_eq!(
        check_step("1<x<3", "1<x<=3"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(3))
        }
    );
    assert_eq!(
        check_step("1<x<3", "x<3"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(1))
        }
    );
    assert_eq!(check_step("x<1 or x>3", "(x-1)(x-3)>0"), Step::Right);
    assert_eq!(
        check_step("x<1 or x>3", "x<1 or x>=3"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(3))
        }
    );
    assert_eq!(check_step("x<1 or x>3", "x>3 or x<1"), Step::Right);
}

#[test]
fn not_equal_relations_compare_exact_complements() {
    assert_eq!(check_step("x!=2", "x<2 or x>2"), Step::Right);
    assert_eq!(check_step("x!=2", "x≠2"), Step::Right);
    assert_eq!(check_step("2!=x", "x!=2"), Step::Right);
    assert_eq!(check_step("x^2!=4", "x<-2 or -2<x<2 or x>2"), Step::Right);
    assert_eq!(check_step("2!=3", "3!=4"), Step::Right);
    assert_eq!(
        check_step("x!=2", "x!=3"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(2))
        }
    );
    assert_eq!(
        check_step("x!=2", "x<=2"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(2))
        }
    );
    assert_eq!(
        check_step("2!=3", "2!=2"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::ZERO)
        }
    );
    assert_eq!(
        check_step("x^2!=2", "x<2"),
        Step::Unsupported(StepError::NoRationalBoundary)
    );
    assert!(matches!(
        check_step("0<x!=2", "0<x<3"),
        Step::Unsupported(StepError::MixedRelations)
    ));
    assert!(matches!(
        check_step("x^0!=1", "x<0 or x>0"),
        Step::Unsupported(_)
    ));
}

#[test]
fn equality_chains_and_conjunctions_intersect_exactly() {
    assert_eq!(check_step("x=2=2", "x=2"), Step::Right);
    assert_eq!(check_step("2=2=x", "x=2"), Step::Right);
    assert_eq!(check_step("x=x=2", "x=2"), Step::Right);
    assert_eq!(check_step("x=2=3", "0=1"), Step::Right);
    assert_eq!(
        check_step("x=2=2", "x=3"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(3))
        }
    );
    assert_eq!(check_step("x<1 and x>0", "0<x<1"), Step::Right);
    assert_eq!(check_step("0<x<3 and x<2", "0<x<2"), Step::Right);
    assert_eq!(
        check_step("x<1 or x>2 and x<3", "x<1 or 2<x<3"),
        Step::Right
    );
    assert_eq!(check_step("x>0 and x!=1", "0<x<1 or x>1"), Step::Right);
    assert_eq!(
        check_step("x<1 and x>0", "x<3"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::ZERO)
        }
    );
    assert_eq!(
        check_step("x<3 and x=2", "x=2"),
        Step::Unsupported(StepError::MixedRelations)
    );
}

#[test]
fn polynomial_inequalities_compare_exact_intervals() {
    assert_eq!(check_step("x^2<4", "(x-2)(x+2)<0"), Step::Right);
    assert_eq!(check_step("x^2<=4", "-2<=x<=2"), Step::Right);
    assert_eq!(check_step("x^2>4", "x<-2 or x>2"), Step::Right);
    assert_eq!(check_step("x^2>=4", "x<=-2 or x>=2"), Step::Right);
    assert_eq!(check_step("-x^2+4>0", "-2<x<2"), Step::Right);
    assert_eq!(check_step("-x^2+4<0", "x<-2 or x>2"), Step::Right);
    assert_eq!(check_step("x^3-4x<=0", "x<=-2 or 0<=x<=2"), Step::Right);
    assert_eq!(
        check_step("x^2<4", "x<2"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(-2))
        }
    );
    assert_eq!(
        check_step("x^2<=4", "x<2"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(2))
        }
    );
    assert_eq!(
        check_step("x^2<=0", "x^2<0"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::ZERO)
        }
    );
    assert_eq!(check_step("(x-1)^2>0", "x<1 or x>1"), Step::Right);
    assert_eq!(check_step("(x-1)^2<=0", "1<=x<=1"), Step::Right);
    assert_eq!(
        check_step("(x-1)^2>=0", "0=0"),
        Step::Unsupported(StepError::MixedRelations)
    );
    assert_eq!(check_step("x^2+1>0", "0<1"), Step::Right);
    assert_eq!(check_step("x^2+1<0", "0>1"), Step::Right);
}

#[test]
fn mixed_steps_and_unread_chains_stay_grey() {
    assert_eq!(
        check_step("x<1", "x=1"),
        Step::Unsupported(StepError::MixedRelations)
    );
    // A changed irrational endpoint is proven wrong with the exact point it
    // wrongly includes or leaves out.
    assert_eq!(
        algebraic_witness(&check_step("x^2<2", "x<2")),
        Some(("-√2".to_string(), false))
    );
    assert_eq!(
        algebraic_witness(&check_step("x^2<2", "x<1")),
        Some(("-√2".to_string(), false))
    );
    // A written chain this slice does not read stays grey instead of guessed.
    assert_eq!(
        check_step("x^2<2", "sqrt(2)>x>-sqrt(2)"),
        Step::Unsupported(StepError::NoRationalBoundary)
    );
    assert!(matches!(
        check_step("sin(x)<0", "x<0"),
        Step::Unsupported(_)
    ));
}

#[test]
fn radical_equations_filter_extraneous_roots() {
    assert_eq!(check_step("sqrt(x+1)=x-1", "x=3"), Step::Right);
    assert_eq!(
        check_step("sqrt(x+1)=x-1", "x=0"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(0))
        }
    );
    assert_eq!(check_step("sqrt(x)=x", "x=0 or x=1"), Step::Right);
    assert_eq!(check_step("sqrt(x)=-1", "0=1"), Step::Right);
    assert_eq!(check_step("sqrt(x)=sqrt(x-1)", "0=1"), Step::Right);
    assert_eq!(check_step("sqrt(x+1)=sqrt(2x-1)", "x=2"), Step::Right);
    assert_eq!(check_step("sqrt(x)=sqrt(2)", "x=2"), Step::Right);
    assert_eq!(check_step("sqrt(4)=2", "0=0"), Step::Right);
    assert_eq!(check_step("sqrt(4)=-2", "0=1"), Step::Right);
}

#[test]
fn squaring_and_the_like_may_add_a_root_but_an_answer_may_not() {
    for (before, after) in [
        ("sqrt(x+2) = x", "x+2 = x^2"),
        ("log_2(x) + log_2(x-1) = 1", "x(x-1) = 2"),
        ("ln(x) + ln(x-1) = ln(2)", "x(x-1) = 2"),
        ("x^2/(x-1) = 1/(x-1)", "x^2 = 1"),
    ] {
        assert_eq!(check_step(before, after), Step::Unsupported(StepError::ExtraSolutions), "{before}");
    }
    for (before, after) in [
        ("sqrt(x+2) = x", "x = -1"),
        ("sqrt(x+2) = x", "x = 2 or x = -1"),
        ("sqrt(x+2) = x", "x+2 = x"),
        ("sqrt(x+2) = x", "x^2 = 4x"),
        ("x^2 = 4", "x^3 = 4x"),
    ] {
        assert!(matches!(check_step(before, after), Step::Wrong { .. }), "{before}");
    }
}

#[test]
fn a_step_may_add_a_root_with_no_true_one_to_keep_or_with_the_logarithms_still_there() {
    for (before, after) in [
        ("log_2(x) + log_2(x-2) = 3", "log_2(x(x-2)) = 3"),
        ("2log_3(x) = 2", "log_3(x^2) = 2"),
        ("2x/(x-3) = 6/(x-3)", "2x = 6"),
        ("1/(x-2) = 3/(x+2) - 6x/(x^2-4)", "x+2 = 3(x-2) - 6x"),
        ("sqrt(2x+3) = -3", "2x+3 = 9"),
        ("2sqrt(x) = -6", "4x = 36"),
        ("sqrt(x-3) = sqrt(2x-1)", "x-3 = 2x-1"),
    ] {
        assert_eq!(check_step(before, after), Step::Unsupported(StepError::ExtraSolutions), "{before} ;; {after}");
    }
    // The same moves with a slip, and an answer that was never tried.
    for (before, after) in [
        ("log_2(x) + log_2(x-2) = 3", "log_2(x+x-2) = 3"),
        ("log_2(x) - log_2(x-3) = 0", "x(x-3) = 18"),
        ("2x/(x-3) = 6/(x-3)", "x = 3"),
        ("1/(x-2) = 3/(x+2) - 6x/(x^2-4)", "x+2 = 3x - 2 - 6x"),
        ("sqrt(2x+3) = -3", "2x+3 = -9"),
        ("sqrt(x^2+9) = 5", "x+3 = 5"),
        ("sqrt(x^2+7) = 4", "2x+7 = 16"),
        // A lost sign with nothing squared.
        ("sqrt(x+1)+5 = 2", "sqrt(x+1) = 3"),
        ("2sqrt(x) = -6", "sqrt(x) = 3"),
        ("x sqrt(x+1) = -2x", "x sqrt(x+1) = 2x"),
    ] {
        assert!(matches!(check_step(before, after), Step::Wrong { .. }), "{before} ;; {after}");
    }
}

#[test]
fn a_line_with_no_root_is_wrong_under_one_that_has_some() {
    for (before, after) in [
        ("e^x = 5", "e^x = -5"),
        ("sqrt(x^2+7) = 4", "x^2+7 = 4"),
        ("ln(x+3) = ln(x) + ln(2)", "x+3 = x+2"),
    ] {
        assert!(matches!(check_step(before, after), Step::Wrong { .. }), "{before} ;; {after}");
    }
    let Step::Wrong { counterexample } = check_step("e^x = 5", "e^x = -5") else { panic!() };
    assert_eq!(counterexample.algebraic(), Some(&AlgebraicEvidence::Root { at: "ln(5)".to_string(), missing: true }));
    assert_eq!(check_step("sqrt(x^2+9) = 5", "x = 4"), Step::Unsupported(StepError::IncompleteSolutions));
}

#[test]
fn answers_side_by_side_are_two_answers() {
    for (before, after) in [
        ("x^2-5x+6=0", "x=2 x=3"),
        ("x^2-5x+6=0", "x=2x=3"),
        ("t^2-9=0", "t=3t=-3"),
        ("y^2-5y=0", "y=0 y=5"),
        ("x^2=2", "x=sqrt(2) x=-sqrt(2)"),
        // Still one value carried by equals signs.
        ("x=2", "x=2=2"),
        ("x=1", "2x=x+1=2"),
        ("x=3", "6=2 x=6"),
    ] {
        assert_eq!(check_step(before, after), Step::Right, "{before} ;; {after}");
    }
    for (before, after) in [("x^2-5x+6=0", "x=2 x=4"), ("|x-3|=x-5", "x=8/3 x=4")] {
        assert!(matches!(check_step(before, after), Step::Wrong { .. }), "{before} ;; {after}");
    }
    for (before, after) in [("x^2-5x+6=0", "x-2=0 x-3=0"), ("(x-2)^2=36", "x-2=6 x-2=-6"), ("(2x-1)^2=25", "2x-1=52x-1=-5"), ("x^2-5x+6=0", "2x=4 3x=9")] {
        assert_eq!(check_step(before, after), Step::Unsupported(StepError::ManyEquals), "{before} ;; {after}");
    }
}

#[test]
fn y_is_an_unknown_like_x() {
    for (before, after) in [("y^2=9", "y=±3"), ("y=±3", "y=3 or y=-3"), ("y=2±1", "y=3, 1"), ("y^2-4y+3=0", "y=(4±2)/2"), ("t=(-4±sqrt(40))/4", "t(2t+4)=3")] {
        assert_eq!(check_step(before, after), Step::Right, "{before} ;; {after}");
    }
    for (before, after) in [("sqrt(y+6)=y", "y+6=y^2"), ("y^2/(y-1)=1/(y-1)", "y^2=1")] {
        assert_eq!(check_step(before, after), Step::Unsupported(StepError::ExtraSolutions), "{before}");
    }
    assert!(matches!(check_step("y^2=9", "y=±4"), Step::Wrong { .. }));
}

#[test]
fn both_answers_of_a_plus_minus_may_be_joined_by_and() {
    for (before, after) in [("y-1=±6", "y=-5 and y=7"), ("x-1=±6", "x=7 and x=-5"), ("x=3 and x=-3", "x=±3")] {
        assert_eq!(check_step(before, after), Step::Unsupported(StepError::MixedBranches), "{before} ;; {after}");
    }
    assert!(matches!(check_step("y-1=±6", "y=-5 and y=8"), Step::Wrong { .. }));
}

#[test]
fn a_limit_of_an_unknown_function_is_never_judged() {
    for line in ["lim_{x->3} f(x) = 1", "lim_{x->1^-} g(x) = 2", "lim_{x->2} f(x) = f(2)", "lim_{x->3} (f(x) + 1) = 4", "lim_{x->3} p(x) = 3p"] {
        assert!(limit_claim(line).is_err(), "{line}");
    }
    for line in ["lim_{h->0} h(x+1) = 0", "lim_{x->3} a(x+1) = 4a"] {
        assert!(limit_claim(line).is_ok_and(|claim| claim.holds()), "{line}");
    }
}

#[test]
fn equations_with_a_root_below_the_line_are_solved_by_sign_and_domain() {
    for (line, answer) in [
        ("1 - 1/sqrt(x) = 0", "x=1"),
        ("1 - 1/(2sqrt(x)) = 0", "x=1/4"),
        ("3(x-1)/(2sqrt(x)) = 0", "x=1"),
        ("(4-2x^2)/sqrt(4-x^2) = 0", "x=sqrt(2) or x=-sqrt(2)"),
        ("(3-2x^2)/sqrt(3-x^2) = 0", "x=sqrt(6)/2 or x=-sqrt(6)/2"),
        ("x/sqrt(x^2+1) = 1/2", "x=1/sqrt(3)"),
        ("x sqrt(3-x^2) = 0", "x=0 or x=sqrt(3) or x=-sqrt(3)"),
        ("x sqrt(x-1) = 0", "x=1"),
    ] {
        assert_eq!(check_step(line, answer), Step::Right, "{line}");
    }
    for (line, answer) in [
        ("1 + 1/sqrt(x) = 0", "x=1"),
        ("1 - 1/sqrt(x) = 0", "x=4"),
        ("(4-2x^2)/sqrt(4-x^2) = 0", "x=2"),
        ("x/sqrt(x^2+1) = 1/2", "x=-1/sqrt(3)"),
        ("x sqrt(x-1) = 0", "x=0 or x=1"),
    ] {
        assert!(matches!(check_step(line, answer), Step::Wrong { .. }), "{line} {answer}");
    }
    assert_eq!(check_step("(4-2x^2)/sqrt(4-x^2) = 0", "x=sqrt(2)"), Step::Unsupported(StepError::IncompleteSolutions));
    assert_eq!(check_step("x/sqrt(x^2+1) = 1/2", "4x^2 = x^2 + 1"), Step::Unsupported(StepError::ExtraSolutions));
}

#[test]
fn radical_domains_and_unsupported_roots_stay_grey() {
    // Its one root is `(3 + sqrt(5))/2`.
    assert!(matches!(check_step("sqrt(x)=x-1", "x=3"), Step::Wrong { .. }));
    assert_eq!(check_step("sqrt(x)=x-1", "x=(3+sqrt(5))/2"), Step::Right);
    assert!(matches!(check_step("sqrt(x)=x-1", "x=(3-sqrt(5))/2"), Step::Wrong { .. }));
    // A constant radical set equal to x has one exact solution, so it is
    // judged; a rounded decimal is not that solution.
    assert!(matches!(
        check_step("sqrt(2)=x", "x=2"),
        Step::Wrong { .. }
    ));
    assert_eq!(check_step("sqrt(2)=x", "x=sqrt(2)"), Step::Right);
    assert!(matches!(
        check_step("sqrt(x^2)=x", "x=1"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("sqrt(-1)=x", "x=0"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("sqrt(x^0)=1", "0=0"),
        Step::Unsupported(_)
    ));
}

#[test]
fn affine_radical_equations_isolate_the_sqrt_term() {
    assert_eq!(check_step("sqrt(x)+1=2", "x=1"), Step::Right);
    assert_eq!(
        check_step("sqrt(x)+1=2", "x=2"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(2))
        }
    );
    assert_eq!(check_step("2*sqrt(x+1)+1=7", "x=8"), Step::Right);
    assert_eq!(check_step("sqrt(x)-1=1", "x=4"), Step::Right);
    assert_eq!(check_step("1+sqrt(x)=3", "x=4"), Step::Right);
    assert_eq!(check_step("sqrt(x)+1=1", "x=0"), Step::Right);
    assert_eq!(check_step("sqrt(x)+2=1", "0=1"), Step::Right);
    assert_eq!(check_step("sqrt(x+1)+1=x", "x=3"), Step::Right);
    assert_eq!(
        check_step("sqrt(x+1)+1=x", "x=0"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(0))
        }
    );
    assert_eq!(check_step("sqrt(2x+1)-2=x", "0=1"), Step::Right);
    assert!(matches!(check_step("sqrt(x)+1=x", "x=1"), Step::Wrong { .. }));
    assert!(matches!(
        check_step("sqrt(x^2)+1=2", "x=1"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("sqrt(x^0)+1=2", "x=1"),
        Step::Unsupported(_)
    ));
}

#[test]
fn isolation_edge_shapes_keep_their_domains() {
    // A polynomial factor times a radical keeps both roots.
    assert_eq!(check_step("(x-1)*sqrt(x)=0", "x=0 or x=1"), Step::Right);
    // A reciprocal half power excludes zero, so `x=0` is not its answer.
    assert!(matches!(
        check_step("x^(-1/2)=1/2", "x=0"),
        Step::Wrong { .. }
    ));
    // A chain whose first link has a hole at zero is not all of the reals.
    assert!(matches!(check_step("x/x=1=1", "x=x"), Step::Wrong { .. }));
    // A power of two is never zero, so dividing by one hides nothing.
    assert_eq!(check_step("8/2^x=2", "x=2"), Step::Right);
    assert!(matches!(check_step("8/2^x=2", "x=3"), Step::Wrong { .. }));
    // Up to six logarithm terms in all are solved; past that stays grey.
    assert_eq!(
        check_step("log_2(x)+log_2(x)+log_2(x)+log_2(x)+log_2(x)=5", "x=2"),
        Step::Right
    );
    assert!(matches!(
        check_step(
            "log_2(x)+log_2(x)+log_2(x)+log_2(x)+log_2(x)+log_2(x)+log_2(x)=7",
            "x=2"
        ),
        Step::Unsupported(_)
    ));
}

#[test]
fn half_power_equations_use_principal_square_roots() {
    assert_eq!(check_step("x^(1/2)=2", "x=4"), Step::Right);
    assert_eq!(
        check_step("x^(1/2)=2", "x=2"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(2))
        }
    );
    assert_eq!(check_step("x^(1/2)=x", "x=0 or x=1"), Step::Right);
    assert_eq!(check_step("(x+1)^(1/2)=3", "x=8"), Step::Right);
    assert_eq!(check_step("x^(3/2)=8", "x=4"), Step::Right);
    assert_eq!(check_step("x^(-1/2)=1/2", "x=4"), Step::Right);
    assert_eq!(check_step("x^(1/2)=0", "x=0"), Step::Right);
    assert_eq!(check_step("x^(1/2)=-2", "0=1"), Step::Right);
    assert_eq!(
        check_step("x^(1/2)=-2", "x=4"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(4))
        }
    );
    assert!(matches!(
        check_step("x^(1/3)=2", "x=8"),
        Step::Unsupported(_)
    ));
    // The radical derivative lane reads a half power as a square root, so
    // the principal-root derivative is exact on its open domain `x > 0`.
    assert_eq!(
        derivative_claim("d/dx (x^(1/2)) = 1/(2sqrt(x))"),
        Ok(DerivativeCheck::Right {
            domain: DerivativeDomain::Unlisted
        })
    );
    // A missing factor of 2 is never green. No exact witness is found
    // for it, so it stays grey rather than red.
    assert!(!derivative_claim("d/dx (x^(1/2)) = 1/sqrt(x)").is_ok_and(|c| c.holds()));
}

#[test]
fn exponential_equations_are_exact_and_bounded() {
    assert_eq!(check_step("2^x=8", "x=3"), Step::Right);
    assert_eq!(check_step("2^(x+1)=8", "x=2"), Step::Right);
    assert_eq!(check_step("4^x=8", "x=3/2"), Step::Right);
    assert_eq!(check_step("(1/2)^x=8", "x=-3"), Step::Right);
    assert_eq!(check_step("2^x=1/8", "x=-3"), Step::Right);
    assert_eq!(check_step("2^x=-1", "0=1"), Step::Right);
    assert_eq!(
        check_step("2^x=8", "x=4"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(4))
        }
    );
    assert!(matches!(check_step("2^x=3", "x=2"), Step::Wrong { .. }));
    assert!(matches!(check_step("1^x=1", "x=0"), Step::Unsupported(_)));
    assert!(matches!(
        check_step("(-2)^x=4", "x=2"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("2^(x^2)=4", "x=2"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("2^(x^0)=2", "0=0"),
        Step::Unsupported(_)
    ));
}

#[test]
fn exponential_syntax_does_not_pull_outer_terms_into_the_exponent() {
    assert!(matches!(check_step("2^x+1=8", "x=2"), Step::Wrong { .. }));
    assert!(matches!(check_step("2^(x+1)+1=8", "x=3/2"), Step::Wrong { .. }));
    assert_eq!(check_step("2^x-1=3", "x=2"), Step::Right);
    assert_eq!(check_step("2^x/2=2", "x=2"), Step::Right);
    assert_eq!(check_step("2^(x+1)=8", "x=2"), Step::Right);
    assert_eq!(check_step("2^x=8", "x=3"), Step::Right);
}

#[test]
fn affine_exponential_equations_isolate_the_power_term() {
    assert_eq!(check_step("2^x+1=9", "x=3"), Step::Right);
    assert_eq!(
        check_step("2^x+1=9", "x=4"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(4))
        }
    );
    assert_eq!(check_step("2^x-1=7", "x=3"), Step::Right);
    assert_eq!(check_step("3*2^x+1=25", "x=3"), Step::Right);
    assert_eq!(check_step("2^(x+1)+1=17", "x=3"), Step::Right);
    assert_eq!(check_step("2^x+2^(x+1)=12", "x=2"), Step::Right);
    assert_eq!(
        check_step("2^x+2^(x+1)=12", "x=3"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(3))
        }
    );
    assert!(matches!(check_step("2^x+x=9", "x=2"), Step::Unsupported(_)));
    assert!(matches!(
        check_step("2^x+3^x=7", "x=1"),
        Step::Unsupported(_)
    ));
}

#[test]
fn special_equations_do_not_treat_zero_to_zero_as_one() {
    assert!(matches!(
        check_step("sqrt(0^0)=x", "x=1"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("2^(x+0^0)=8", "x=2"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("log_2(0^0)=0", "0=0"),
        Step::Unsupported(_)
    ));
    assert_eq!(check_step("sqrt(2^0)=x", "x=1"), Step::Right);
}

#[test]
fn logarithmic_equations_respect_domains_and_exact_powers() {
    assert_eq!(check_step("log_2(x)=3", "x=8"), Step::Right);
    assert_eq!(check_step("log_2(x+1)=3", "x=7"), Step::Right);
    assert_eq!(check_step("log_2(x)=-1", "x=1/2"), Step::Right);
    assert_eq!(check_step("log_2(x^2)=4", "x=-4 or x=4"), Step::Right);
    assert_eq!(check_step("log_2(8)=x", "x=3"), Step::Right);
    assert_eq!(check_step("log_2(4)=3", "0=1"), Step::Right);
    assert_eq!(check_step("log_2(8)=3", "0=0"), Step::Right);
    assert_eq!(check_step("log_2(x)=log_2(x^2)", "x=1"), Step::Right);
    assert_eq!(
        check_step("log_2(x)=3", "x=9"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(9))
        }
    );
    assert!(matches!(
        check_step("log_2(x)=1/2", "x=1"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("log_2(x^2)=3", "x=2"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("log_2(0)=x", "x=0"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("log_1(x)=0", "x=1"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("log_2(x^0)=0", "0=0"),
        Step::Unsupported(_)
    ));
}

#[test]
fn logarithm_sums_combine_over_one_base() {
    assert_eq!(check_step("log_2(x+3)+log_2(x-1)=5", "x=5"), Step::Right);
    assert_eq!(
        check_step("log_2(x+3)+log_2(x-1)=5", "x=6"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(6))
        }
    );
    assert_eq!(check_step("log_2(x)+1=4", "x=8"), Step::Right);
    assert_eq!(check_step("log_2(x+1)-log_2(x-1)=1", "x=3"), Step::Right);
    assert_eq!(check_step("2log_2(x)=6", "x=8"), Step::Right);
    assert!(matches!(
        check_step("log_2(x)+log_3(x)=3", "x=4"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("log_2(x)+log_2(x+1)=5", "x=4"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("log_2(x^0)+log_2(x)=1", "x=2"),
        Step::Unsupported(_)
    ));
}

#[test]
fn small_linear_systems_compare_exact_solution_sets() {
    assert_eq!(check_step("x+y=3 and x-y=1", "x=2 and y=1"), Step::Right);
    assert_eq!(check_step("x+y=3", "y=3-x"), Step::Right);
    assert_eq!(check_step("x+y=3", "2x+2y=6"), Step::Right);
    assert_eq!(
        check_step("x+y+z=6 and x-y=0 and z=2", "x=2 and y=2 and z=2"),
        Step::Right
    );
    assert_eq!(check_step("x+y+z=6", "x=6-y-z"), Step::Right);
    assert_eq!(check_step("2y=4", "y=2"), Step::Right);
    assert_eq!(check_step("x+y=3 and x+y=4", "0=1"), Step::Right);
    assert_eq!(
        check_step("x+y=3 and x+y=4 and x-y=1 and x-y=2", "0=1"),
        Step::Right
    );
}

#[test]
fn linear_system_differences_carry_exact_points() {
    assert_eq!(
        check_step("x+y=3 and x-y=1", "x=2 and y=2"),
        Step::Wrong {
            counterexample: Counterexample::point(vec![
                ('x', Rational::from_int(2)),
                ('y', Rational::from_int(1)),
            ]),
        }
    );
    assert_eq!(
        check_step("x+y=3", "x=2 and y=1"),
        Step::Wrong {
            counterexample: Counterexample::point(vec![
                ('x', Rational::from_int(3)),
                ('y', Rational::ZERO),
            ]),
        }
    );
    assert_eq!(
        check_step("x+y=3 and x+y=4", "x=2 and y=1"),
        Step::Wrong {
            counterexample: Counterexample::point(vec![
                ('x', Rational::from_int(2)),
                ('y', Rational::from_int(1)),
            ]),
        }
    );
}

#[test]
fn unsupported_linear_system_shapes_stay_grey() {
    assert_eq!(
        check_step("x+y=3", "x=3"),
        Step::Unsupported(StepError::VariableMismatch)
    );
    assert!(matches!(check_step("x+y=3", "xy=1"), Step::Unsupported(_)));
    assert!(matches!(check_step("x+y=3", "x/y=2"), Step::Unsupported(_)));
    assert!(matches!(check_step("x+y=3", "x+y<4"), Step::Unsupported(_)));
    assert!(matches!(
        check_step("x+y=3", "x+y=3 and x+y=4 and x+y=5 and x+y=6 and x+y=7"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("x+y+z+w=4", "x=1"),
        Step::Unsupported(_)
    ));
}

#[test]
fn cubic_and_real_only_solution_sets_compare_exactly() {
    assert_eq!(
        check_step("(x-1)(x-2)(x-3)=0", "x^3-6x^2+11x-6=0"),
        Step::Right
    );
    assert_eq!(check_step("x^3=8", "x=2"), Step::Right);
    assert_eq!(check_step("x^2+1=0", "x^2+2=0"), Step::Right);
}

#[test]
fn repeated_roots_and_unions_compare_exactly() {
    assert_eq!(check_step("x=2 or x=3", "(x-2)(x-3)=0"), Step::Right);
    assert_eq!(
        check_step("x=2 or x=3", "x=2"),
        Step::Unsupported(StepError::IncompleteSolutions)
    );
    assert_eq!(check_step("(x-2)^2 * (x-3)=0", "(x-2)(x-3)=0"), Step::Right);
}

#[test]
fn written_domains_survive_cancellation() {
    assert_eq!(
        check_step("x/x=1", "1=1"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::ZERO)
        }
    );
    assert_eq!(
        check_step("1/(1/x)=x", "x=x"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::ZERO)
        }
    );
    assert_eq!(
        check_step("(x^2-1)/(x-1)=2", "x=1"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(1))
        }
    );
}

#[test]
fn no_rational_witness_stays_grey_and_large_linears_are_exact() {
    assert_eq!(
        check_step("x^2=2", "x^2=3"),
        Step::Unsupported(StepError::NoCounterexample)
    );
    assert_eq!(
        check_step("x=4294967296", "x=4294967297"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(4294967297))
        }
    );
}

fn finite(n: i128, d: i128) -> LimitValue {
    LimitValue::Finite(Rational::new(n, d).unwrap())
}

fn actual(line: &str) -> LimitClaim {
    limit_claim(line).unwrap()
}

#[test]
fn limit_claims_use_exact_substitution_and_report_continuity() {
    let claim = actual("lim_{x->2} (3x+1) = 7");
    assert_eq!(claim.actual, finite(7, 1));
    assert!(claim.holds());
    assert_eq!(
        claim.continuity,
        Continuity::ContinuousAt(Rational::from_int(2))
    );
    assert!(actual("lim x->2 (3x+1) = 7").holds());
    assert!(!actual("lim_{x->2} (3x+1) = 8").holds());
    assert_eq!(actual("lim_{x->-1} (x^2+3)/(x+2) = 4").actual, finite(4, 1));
    assert_eq!(actual("lim_{x->2} (x^2+1)/(x-1) = 5").actual, finite(5, 1));
    assert!(actual("lim_{x->2+} (3x+1) = 7").holds());
    assert!(!actual("lim_{x->2} 1/(x-2)^2 = DNE").holds());
    assert!(!actual("lim_{x->inf} 1/x = DNE").holds());
}

#[test]
fn removable_holes_have_a_limit_without_continuity() {
    let claim = actual("lim_{x->1} (x^2-1)/(x-1) = 2");
    assert_eq!(claim.actual, finite(2, 1));
    assert!(claim.holds());
    assert_eq!(
        claim.continuity,
        Continuity::NotContinuousAt(Rational::from_int(1))
    );

    let claim = actual("lim_{x->0} x/x = 1");
    assert_eq!(claim.actual, finite(1, 1));
    assert_eq!(
        claim.continuity,
        Continuity::NotContinuousAt(Rational::ZERO)
    );

    let claim = actual("lim_{x->0} x^0 = 1");
    assert_eq!(claim.actual, finite(1, 1));
    assert_eq!(
        claim.continuity,
        Continuity::NotContinuousAt(Rational::ZERO)
    );
}

#[test]
fn one_sided_limits_and_poles_keep_their_exact_sign_and_order() {
    assert_eq!(
        actual("lim_{x->2} 1/(x-2)^2 = inf").actual,
        LimitValue::PositiveInfinity
    );
    assert_eq!(
        actual("lim_{x->2} -1/(x-2)^2 = -inf").actual,
        LimitValue::NegativeInfinity
    );
    assert_eq!(
        actual("lim_{x->2} 1/(x-2) = DNE").actual,
        LimitValue::DoesNotExist
    );
    assert_eq!(
        actual("lim_{x->2+} 1/(x-2) = inf").actual,
        LimitValue::PositiveInfinity
    );
    assert_eq!(
        actual("lim_{x->2-} 1/(x-2) = -inf").actual,
        LimitValue::NegativeInfinity
    );
    assert!(!actual("lim_{x->2} 1/(x-2) = inf").holds());
    assert_eq!(
        actual("lim_{x->2} (x-2)^2/(x-2)^3 = DNE").actual,
        LimitValue::DoesNotExist
    );
    assert_eq!(
        actual("lim_{x->2+} (x-2)^2/(x-2)^3 = inf").actual,
        LimitValue::PositiveInfinity
    );
    assert_eq!(
        actual("lim_{x->2+} -1/(x-2) = -inf").actual,
        LimitValue::NegativeInfinity
    );
    assert_eq!(
        actual("lim_{x->2-} -1/(x-2) = inf").actual,
        LimitValue::PositiveInfinity
    );
    assert_eq!(
        actual("lim_{x->2} (x-2)^3/(x-2)^2 = 0").actual,
        finite(0, 1)
    );
    assert_eq!(actual("lim_{x->2} 0/(x-2) = 0").actual, finite(0, 1));
    assert_eq!(
        actual("lim_{x->2} 0/(x-2) = 0").continuity,
        Continuity::NotContinuousAt(Rational::from_int(2))
    );
}

#[test]
fn limits_at_infinity_compare_degrees_and_leading_terms() {
    assert_eq!(actual("lim_{x->inf} 1/x = 0").actual, finite(0, 1));
    assert_eq!(
        actual("lim_{x->inf} (2x^2+1)/(x^2-3) = 2").actual,
        finite(2, 1)
    );
    assert_eq!(
        actual("lim_{x->inf} (x+1)/(2x-3) = 1/2").actual,
        Rational::new(1, 2).map(LimitValue::Finite).unwrap()
    );
    assert_eq!(
        actual("lim_{x->inf} (x^3+1)/x^2 = inf").actual,
        LimitValue::PositiveInfinity
    );
    assert_eq!(
        actual("lim_{x->-inf} x^3 = -inf").actual,
        LimitValue::NegativeInfinity
    );
    assert_eq!(
        actual("lim_{x->-inf} x^2 = inf").actual,
        LimitValue::PositiveInfinity
    );
    assert_eq!(
        actual("lim_{x->-inf} (x^3+1)/x^2 = -inf").actual,
        LimitValue::NegativeInfinity
    );
    assert_eq!(
        actual("lim_{x->inf} 1/x = 0").continuity,
        Continuity::AtInfinity
    );
    assert_eq!(actual("lim_{x->inf} 5 = 5").actual, finite(5, 1));
    assert_eq!(
        actual("lim_{x->-inf} -x^3 = inf").actual,
        LimitValue::PositiveInfinity
    );
    assert_eq!(actual("lim_{x->inf} 1/x = DNE").actual, finite(0, 1));
}

#[test]
fn the_documented_special_limit_needs_its_exact_preconditions() {
    let claim = actual("lim_{x->0} sin(x)/x = 1");
    assert_eq!(claim.actual, finite(1, 1));
    assert!(claim.holds());
    assert_eq!(
        claim.continuity,
        Continuity::NotContinuousAt(Rational::ZERO)
    );
    assert!(actual("lim_{x->0} sin x / x = 1").holds());
    assert!(!actual("lim_{x->0} sin(x)/x = 0").holds());
    // `sin(2x)/x` is no longer the documented special limit alone: the
    // bounded L'Hopital lane proves it and its wrong neighbour.
    let claim = actual("lim_{x->0} sin(2x)/x = 2");
    assert_eq!(claim.actual, finite(2, 1));
    assert!(claim.holds());
    assert!(!actual("lim_{x->0} sin(2x)/x = 1").holds());
    // A plain trigonometric body is continuous: exact substitution at
    // the point decides it, with the point value as the limit.
    let claim = actual("lim_{x->0} cos(x) = 1");
    assert!(claim.holds());
    assert_eq!(claim.continuity, Continuity::ContinuousAt(Rational::ZERO));
    // A plain square root at a positive point is a radical limit by
    // continuity, with the point value decided exactly.
    let claim = actual("lim_{x->1} sqrt(x) = 1");
    assert_eq!(claim.actual, finite(1, 1));
    assert!(claim.holds());
    assert_eq!(
        claim.continuity,
        Continuity::ContinuousAt(Rational::from_int(1))
    );
}

#[test]
fn radical_limits_hold_with_exact_evidence() {
    let claim = actual("lim_{x->1} (sqrt(x)-1)/(x-1) = 1/2");
    assert_eq!(claim.actual, finite(1, 2));
    assert!(claim.holds());
    assert_eq!(
        claim.continuity,
        Continuity::NotContinuousAt(Rational::from_int(1))
    );
    assert_eq!(
        actual("lim_{x->1} (sqrt(x)-1)/(x-1) = 1/3").actual,
        finite(1, 2)
    );
    assert!(!actual("lim_{x->1} (sqrt(x)-1)/(x-1) = 1/3").holds());
    assert!(actual("lim_{x->0} x/(sqrt(x+4)-2) = 4").holds());
    assert_eq!(
        actual("lim_{x->0} x/(sqrt(x+4)-2) = 5").actual,
        finite(4, 1)
    );
    assert!(actual("lim_{x->0} (sqrt(x+1)-1)/x = 1/2").holds());
    assert!(actual("lim_{x->0} (sqrt(x+9)-3)/x = 1/6").holds());
    assert!(actual("lim_{x->1} (sqrt(x)-1)/(sqrt(x)-1) = 1").holds());
}

#[test]
fn radical_limits_cover_poles_sides_and_irrational_values() {
    // A pole whose reduced value is irrational in sign only: the sign is
    // still exact, so infinity is decided.
    assert_eq!(
        actual("lim_{x->1} 1/(sqrt(x)-1) = DNE").actual,
        LimitValue::DoesNotExist
    );
    assert_eq!(
        actual("lim_{x->1+} 1/(sqrt(x)-1) = inf").actual,
        LimitValue::PositiveInfinity
    );
    assert_eq!(
        actual("lim_{x->1-} 1/(sqrt(x)-1) = -inf").actual,
        LimitValue::NegativeInfinity
    );
    assert_eq!(
        actual("lim_{x->1} 1/(sqrt(x)-1)^2 = inf").actual,
        LimitValue::PositiveInfinity
    );
    // One-sided limits at a radicand root, from the side where it holds.
    let claim = actual("lim_{x->0+} sqrt(x)/x = inf");
    assert_eq!(claim.actual, LimitValue::PositiveInfinity);
    assert!(claim.holds());
    assert_eq!(
        actual("lim_{x->0+} sqrt(x) = 0").actual,
        finite(0, 1)
    );
    assert!(actual("lim_{x->0-} sqrt(1-x) = 1").holds());
}

#[test]
fn unproven_radical_limits_stay_grey() {
    // The radicand is negative on the required side.
    let grey = StepError::UnsupportedLimit;
    assert_eq!(limit_claim("lim_{x->0} sqrt(x) = 0"), Err(grey));
    assert_eq!(limit_claim("lim_{x->1} sqrt(1-x) = 0"), Err(grey));
    assert_eq!(limit_claim("lim_{x->-1} sqrt(x+1) = 0"), Err(grey));
    assert_eq!(limit_claim("lim_{x->0-} sqrt(x) = 0"), Err(grey));
    // A quadratic radicand, two different radicands, and a nested
    // radical are continuous at the point with a positive radicand, so
    // exact substitution decides them (here against a wrong 0).
    assert!(!actual("lim_{x->1} sqrt(x^2+1) = 0").holds());
    assert!(!actual("lim_{x->1} sqrt(x)+sqrt(x+1) = 0").holds());
    assert!(!actual("lim_{x->1} sqrt(sqrt(x)+1) = 0").holds());
    // An infinite approach point with a radical is decided by growth
    // ordering: `sqrt(x)/x` vanishes.
    assert!(actual("lim_{x->inf} sqrt(x)/x = 0").holds());
    // A conjugate denominator that is the zero function stays grey.
    assert_eq!(limit_claim("lim_{x->1} 1/(sqrt(x)-sqrt(x)) = 0"), Err(grey));
    // A finite irrational limit is decided against a rational claim by
    // the exact constant: the limit is `sqrt(2)`, not 1.
    assert!(!actual("lim_{x->2} sqrt(x) = 1").holds());
    // A zero denominator function stays grey even in a product.
    assert_eq!(limit_claim("lim_{x->1} (sqrt(x)-1)/(x-x) = 0"), Err(grey));
}

#[test]
fn lhopital_limits_hold_with_exact_evidence() {
    let claim = actual("lim_{x->0} (e^x-1)/x = 1");
    assert_eq!(claim.actual, finite(1, 1));
    assert!(claim.holds());
    assert_eq!(
        claim.continuity,
        Continuity::NotContinuousAt(Rational::ZERO)
    );
    assert_eq!(actual("lim_{x->0} (e^x-1)/x = 2").actual, finite(1, 1));
    assert!(!actual("lim_{x->0} (e^x-1)/x = 2").holds());
    // Two applications: the first derivative quotient is still 0/0.
    assert!(actual("lim_{x->0} (e^x-1-x)/x^2 = 1/2").holds());
    assert_eq!(
        actual("lim_{x->0} (e^x-1-x)/x^2 = 1").actual,
        finite(1, 2)
    );
    assert!(!actual("lim_{x->0} (e^x-1-x)/x^2 = 1").holds());
    // Trigonometric numerators and denominators.
    assert!(actual("lim_{x->0} (1-cos(x))/x^2 = 1/2").holds());
    assert!(actual("lim_{x->0} sin(3x)/(2x) = 3/2").holds());
    assert!(actual("lim_{x->0} tan(x)/x = 1").holds());
    // A logarithmic numerator whose derivative is rational.
    assert!(actual("lim_{x->0} ln(1+x)/x = 1").holds());
    assert_eq!(
        actual("lim_{x->0} ln(1+x)/x = 2").actual,
        finite(1, 1)
    );
    // Three applications, the bounded maximum.
    assert!(actual("lim_{x->0} (x-sin(x))/x^3 = 1/6").holds());
    // A mixed numerator: `x` outside the sine.
    assert!(actual("lim_{x->0} (x*sin(x))/x^2 = 1").holds());
}

#[test]
fn lhopital_limits_decide_infinite_and_dne_claims() {
    // The derivative quotient `1/(2x(1+x))` is a rational pole: the
    // existing machinery decides the sign and the two-sided reading.
    assert_eq!(
        actual("lim_{x->0+} ln(1+x)/x^2 = inf").actual,
        LimitValue::PositiveInfinity
    );
    assert!(actual("lim_{x->0+} ln(1+x)/x^2 = inf").holds());
    assert_eq!(
        actual("lim_{x->0} ln(1+x)/x^2 = DNE").actual,
        LimitValue::DoesNotExist
    );
    assert!(!actual("lim_{x->0} ln(1+x)/x^2 = inf").holds());
}

#[test]
fn negated_exponential_and_logarithmic_limits_keep_their_sign() {
    // Both signs, in the numerator and in the denominator: the correct
    // (negated) value holds and the opposite sign is decided wrong with
    // the negated exact value, never grey. The first four route through
    // `Symbolic::neg` in the exponential/logarithmic canonical form.
    for (right, wrong) in [
        ("lim_{x->0} (-(e^x-1))/x = -1", "lim_{x->0} (-(e^x-1))/x = 1"),
        ("lim_{x->1} (-ln(x))/(x-1) = -1", "lim_{x->1} (-ln(x))/(x-1) = 1"),
        ("lim_{x->0} x/(-(e^x-1)) = -1", "lim_{x->0} x/(-(e^x-1)) = 1"),
        ("lim_{x->1} (x-1)/(-ln(x)) = -1", "lim_{x->1} (x-1)/(-ln(x)) = 1"),
        // A leading negation of the whole quotient takes the
        // `negate_limit` path instead.
        ("lim_{x->0} -((e^x-1)/x) = -1", "lim_{x->0} -((e^x-1)/x) = 1"),
        ("lim_{x->0} -(ln(1+x)/x) = -1", "lim_{x->0} -(ln(1+x)/x) = 1"),
    ] {
        let claim = actual(right);
        assert_eq!(claim.actual, finite(-1, 1), "{right}");
        assert!(claim.holds(), "{right}");
        let claim = actual(wrong);
        assert_eq!(claim.actual, finite(-1, 1), "{wrong}");
        assert!(!claim.holds(), "{wrong}");
    }
    // Negating a finite limit whose negation overflows the exact
    // rational range abstains; it never fabricates `DNE`.
    assert_eq!(
        negate_limit(LimitValue::Finite(Rational::from_int(i128::MIN))),
        None
    );
    assert_eq!(
        negate_limit(LimitValue::Finite(Rational::ONE)),
        Some(LimitValue::Finite(Rational::new(-1, 1).unwrap()))
    );
    assert_eq!(
        negate_limit(LimitValue::PositiveInfinity),
        Some(LimitValue::NegativeInfinity)
    );
    assert_eq!(
        negate_limit(LimitValue::NegativeInfinity),
        Some(LimitValue::PositiveInfinity)
    );
    assert_eq!(
        negate_limit(LimitValue::DoesNotExist),
        Some(LimitValue::DoesNotExist)
    );
}

#[test]
fn unproven_lhopital_limits_stay_grey() {
    let grey = StepError::UnsupportedLimit;
    // Not a 0/0 quotient: the numerator tends to 2 while the
    // denominator changes sign, so the limit does not exist and a
    // finite claim is wrong.
    let claim = actual("lim_{x->0} (e^x+1)/x = 0");
    assert!(!claim.holds());
    assert_eq!(claim.actual, LimitValue::DoesNotExist);
    // The denominator does not vanish at the point, so the body is
    // continuous there and exact substitution decides it.
    let claim = actual("lim_{x->0} (e^x-1)/(x+1) = 0");
    assert!(claim.holds());
    assert_eq!(claim.continuity, Continuity::ContinuousAt(Rational::ZERO));
    // The denominator is the zero function, so its derivative is too.
    assert_eq!(limit_claim("lim_{x->0} (e^x-1)/(x-x) = 0"), Err(grey));
    // More than three applications would be needed.
    assert_eq!(
        limit_claim("lim_{x->0} (e^x-1-x-x^2/2-x^3/6)/x^4 = 0"),
        Err(grey)
    );
    // The derivative quotient at `x = 1` is `e`, so the rational
    // claim `1` is decidedly wrong.
    let claim = actual("lim_{x->1} (e^x-e)/(x-1) = 1");
    assert!(!claim.holds());
    assert_eq!(claim.claimed, LimitValue::Finite(Rational::ONE));
    // A non-quotient body is decided by exact substitution when it is
    // continuous at the point.
    let claim = actual("lim_{x->0} e^x-1 = 0");
    assert!(claim.holds());
    assert_eq!(claim.continuity, Continuity::ContinuousAt(Rational::ZERO));
    // An infinite approach point stays grey.
    assert_eq!(limit_claim("lim_{x->inf} (e^x-1)/x = 0"), Err(grey));
}

#[test]
fn written_logarithmic_holes_are_decided_by_exact_orders() {
    // At `x = 1`, `ln(x)` vanishes to first order with reduced value 1
    // (it is asymptotic to `x - 1`), so each written factor's order is
    // exact and the hole cancels in a punctured neighbourhood: the
    // limit is 1 in both forms.
    let claim = actual("lim_{x->1} ln(x)/(((x-1)*ln(x))/ln(x)) = 1");
    assert!(claim.holds());
    assert!(!actual("lim_{x->1} ln(x)/(((x-1)*ln(x))/ln(x)) = 2").holds());
    assert!(actual("lim_{x->1} ln(x)/((x-1)*ln(x)^0) = 1").holds());
}

#[test]
fn radical_and_lhopital_limits_at_the_depth_cap_run_on_a_1_mib_stack() {
    // 120-fold flat sums stay inside the parser depth cap while driving
    // the radical builder and the mixed derivative conversion to their
    // deepest shapes. Each claim must finish on the small stack with its
    // exact verdict.
    let radical_sum = vec!["sqrt(x)"; 120].join("+");
    let radical_line = format!("lim_{{x->1}} ({radical_sum}) = 120");
    let mixed_sum = vec!["x*sin(x)"; 120].join("+");
    let lhopital_line = format!("lim_{{x->0}} ({mixed_sum})/x^2 = 120");
    for line in [radical_line, lhopital_line] {
        let handle = std::thread::Builder::new()
            .stack_size(1024 * 1024)
            .spawn(move || limit_claim(&line))
            .expect("spawn the small-stack limit check");
        let claim = handle
            .join()
            .expect("the small-stack limit check finished")
            .expect("the deep limit claim is decided");
        assert!(claim.holds());
        assert_eq!(claim.actual, finite(120, 1));
    }
}

#[test]
fn unsupported_limit_shapes_stay_grey() {
    // An exact irrational approach point is judged by the body's
    // value there, and any approach letter reads like `x`.
    let pi_claim = limit_claim("lim_{x->pi} x = 0").expect("pi point is exact");
    assert!(!pi_claim.holds());
    assert!(limit_claim("lim_{t->1} t = 1").expect("t reads as x").holds());
    assert_eq!(limit_claim("lim_{x->1} (x+1) ="), Err(StepError::LimitForm));
    assert_eq!(
        limit_claim("lim_{x->1} (x+1) = 2 = 3"),
        Err(StepError::LimitForm)
    );
    assert_eq!(
        limit_claim("lim_{x->1} (x+1) = 2x"),
        Err(StepError::LimitValue)
    );
    assert_eq!(
        limit_claim("lim_{x->inf+} x = inf"),
        Err(StepError::LimitPoint)
    );
    assert_eq!(
        limit_claim("lim_{x->1} 0/0 = 0"),
        Err(StepError::UnsupportedLimit)
    );
    assert_eq!(
        limit_claim("lim_{x->1} (x+1) < 2"),
        Err(StepError::LimitForm)
    );
}

#[test]
fn a_zero_to_zero_power_cannot_give_a_limit_point_or_value() {
    for line in [
        "lim_{x->1} (x+1) = 0^0+1",
        "lim_{x->1} (x+1) = 0^0",
        "lim_{x->1} (x+1) = 0^(1-1)+1",
    ] {
        assert_eq!(limit_claim(line), Err(StepError::LimitValue), "{line}");
    }
    assert_eq!(limit_claim("lim_{x->0^0} x = 1"), Err(StepError::LimitPoint));
    assert_eq!(check_step("", "lim_{x->2^0} x = 1"), Step::Right);
}

#[test]
fn limit_claims_do_not_share_a_lane_with_algebra() {
    assert_eq!(check_step("2x+6=14", "lim_{x->1} (x+1) = 2"), Step::Right);
    assert_eq!(
        check_step("lim_{x->1} (x+1) = 2", "2x=8"),
        Step::Unsupported(StepError::MixedForms)
    );
    assert_eq!(
        check_step("lim_{x->1} (x+1) = 2", "lim_{x->1} (x+1) = 3"),
        Step::Wrong {
            counterexample: Counterexample::limit(
                finite(2, 1),
                finite(3, 1),
                Continuity::ContinuousAt(Rational::from_int(1)),
            ),
        }
    );
}

#[test]
fn derivative_claims_follow_the_exact_power_product_and_quotient_rules() {
    let right = |line: &str, domain: DerivativeDomain| {
        assert_eq!(
            derivative_claim(line),
            Ok(DerivativeCheck::Right { domain }),
            "{line}"
        );
    };
    right("d/dx (x^2+1) = 2x", DerivativeDomain::AllReals);
    right("d/dx(x^3) = 3x^2", DerivativeDomain::AllReals);
    right("d/dx x^2 = 2x", DerivativeDomain::AllReals);
    right("d/dx (x(x+1)) = 2x+1", DerivativeDomain::AllReals);
    right("d/dx ((2x+1)^2) = 4(2x+1)", DerivativeDomain::AllReals);
    right("d/dx ((x^2+1)^3) = 6x(x^2+1)^2", DerivativeDomain::AllReals);
    right(
        "d/dx ((x^2+1)/(x-1)) = (x^2-2x-1)/(x-1)^2",
        DerivativeDomain::Excludes(vec![Rational::from_int(1)]),
    );
    right(
        "d/dx (x^0) = 0",
        DerivativeDomain::Excludes(vec![Rational::ZERO]),
    );
    right(
        "d/dx (x/x) = 0",
        DerivativeDomain::Excludes(vec![Rational::ZERO]),
    );
    right(
        "d/dx ((x^2-1)/(x-1)) = 1",
        DerivativeDomain::Excludes(vec![Rational::from_int(1)]),
    );
    right(
        "d/dx (1/x) = -1/x^2",
        DerivativeDomain::Excludes(vec![Rational::ZERO]),
    );
    right(
        "d/dx ((x^2-1)/(x-1)) = 1 + 0/(x-1)",
        DerivativeDomain::Excludes(vec![Rational::from_int(1)]),
    );
    right(
        "d/dx (1/(x^2-2)) = -2x/(x^2-2)^2",
        DerivativeDomain::Unlisted,
    );
    assert!(derivative_claim("\\frac{d}{dx}(x^2) = 2x").unwrap().holds());
    assert!(derivative_claim("(d/dx)(x^2) = 2x").unwrap().holds());
    assert!(derivative_claim("((d)/(dx))(x^2) = 2x").unwrap().holds());
}

#[test]
fn wrong_derivatives_report_an_exact_point_value_or_domain() {
    assert_eq!(
        derivative_claim("d/dx (x^2) = 3x"),
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Value {
                at: Rational::from_int(1),
                actual: Rational::from_int(2),
                claimed: Rational::from_int(3),
            },
        })
    );
    assert_eq!(
        derivative_claim("d/dx ((2x+1)^2) = 2(2x+1)"),
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Value {
                at: Rational::ZERO,
                actual: Rational::from_int(4),
                claimed: Rational::from_int(2),
            },
        })
    );
    assert_eq!(
        derivative_claim("d/dx (-x^2) = 2x"),
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Value {
                at: Rational::from_int(1),
                actual: Rational::from_int(-2),
                claimed: Rational::from_int(2),
            },
        })
    );
    assert_eq!(
        derivative_claim("d/dx (x) = x/x"),
        Ok(DerivativeCheck::undefined_at("0".into()))
    );
    assert_eq!(
        derivative_claim("d/dx (x^2) = 2x + 0/(x-1)"),
        Ok(DerivativeCheck::undefined_at("1".into()))
    );
}

#[test]
fn trig_derivative_claims_follow_exact_rules_and_show_their_domain() {
    let right = |line: &str, domain: DerivativeDomain| {
        assert_eq!(
            derivative_claim(line),
            Ok(DerivativeCheck::Right { domain }),
            "{line}"
        );
    };
    right("d/dx (sin(x)) = cos(x)", DerivativeDomain::AllReals);
    right("d/dx (cos(x)) = -sin(x)", DerivativeDomain::AllReals);
    right("d/dx (sin(2x)) = 2cos(2x)", DerivativeDomain::AllReals);
    right("d/dx (cos(3x)) = -3sin(3x)", DerivativeDomain::AllReals);
    right(
        "d/dx (sin(x+pi/2)) = cos(x+pi/2)",
        DerivativeDomain::AllReals,
    );
    right(
        "d/dx (sin(x)^2) = 2sin(x)cos(x)",
        DerivativeDomain::AllReals,
    );
    right("d/dx (sin(x)cos(x)) = cos(2x)", DerivativeDomain::AllReals);
    right("d/dx (sin(x)^2 + cos(x)^2) = 0", DerivativeDomain::AllReals);
    right("d/dx (tan(x)) = sec(x)^2", DerivativeDomain::Unlisted);
    right("d/dx (tan(x)) = 1 + tan(x)^2", DerivativeDomain::Unlisted);
    right("d/dx (sec(x)) = sec(x)tan(x)", DerivativeDomain::Unlisted);
    right("d/dx (csc(x)) = -csc(x)cot(x)", DerivativeDomain::Unlisted);
    right("d/dx (cot(x)) = -csc(x)^2", DerivativeDomain::Unlisted);
    right(
        "d/dx (sin(x)/cos(x)) = 1/cos(x)^2",
        DerivativeDomain::Unlisted,
    );
    right(
        "d/dx (tan(x)^2) = 2tan(x)sec(x)^2",
        DerivativeDomain::Unlisted,
    );
    right("d/dx (sin(x)/sin(x)) = 0", DerivativeDomain::Unlisted);
    right(
        "d/dx (tan(x)) = sec(x)^2*cos(x)/cos(x)",
        DerivativeDomain::Unlisted,
    );
}

#[test]
fn a_trig_domain_that_cannot_be_proven_stays_grey() {
    assert_eq!(
        derivative_claim("d/dx (sin(x)) = cos(x) + 0/(sin(x)-1/3)"),
        Err(StepError::UnprovenTrigDomain)
    );
}

#[test]
fn wrong_trig_derivatives_report_exact_angle_and_domain_evidence() {
    match derivative_claim("d/dx (sin(x)) = -cos(x)") {
        Ok(DerivativeCheck::Wrong {
            evidence:
                DerivativeEvidence::TrigValue {
                    at,
                    actual,
                    claimed,
                },
        }) => {
            assert_eq!(at.turns(), Rational::ZERO);
            assert_eq!(*actual, Algebraic::ONE);
            assert_eq!(*claimed, Algebraic::ONE.neg().unwrap());
        }
        other => panic!("expected an exact angle witness: {other:?}"),
    }
    match derivative_claim("d/dx (sin(2x)) = cos(2x)") {
        Ok(DerivativeCheck::Wrong {
            evidence:
                DerivativeEvidence::TrigValue {
                    at,
                    actual,
                    claimed,
                },
        }) => {
            assert_eq!(at.turns(), Rational::ZERO);
            assert_eq!(*actual, Algebraic::from_rat(Rational::from_int(2)));
            assert_eq!(*claimed, Algebraic::ONE);
        }
        other => panic!("expected a chain-factor witness: {other:?}"),
    }
    match derivative_claim("d/dx (tan(x)) = 1") {
        Ok(DerivativeCheck::Wrong {
            evidence:
                DerivativeEvidence::TrigValue {
                    at,
                    actual,
                    claimed,
                },
        }) => {
            assert_eq!(at.turns(), Rational::new(1, 6).unwrap());
            assert_eq!(*actual, Algebraic::from_rat(Rational::new(4, 3).unwrap()));
            assert_eq!(*claimed, Algebraic::ONE);
        }
        other => panic!("expected an exact tangent witness: {other:?}"),
    }
    assert_eq!(derivative_claim("d/dx (sin(x)) = cos(x) + 0/sin(x)"), Ok(DerivativeCheck::undefined_at("0".into())));
    assert_eq!(derivative_claim("d/dx (sin(x)) = cos(x)*sin(x)/sin(x)"), Ok(DerivativeCheck::undefined_at("0".into())));
}

#[test]
fn trig_zero_and_negative_powers_keep_their_value() {
    // A zeroth power is the constant 1 wherever its base is defined and
    // nonzero, and a negative power of a quotient is the reciprocal
    // quotient, not that quotient with a factor dropped.
    for line in [
        "d/dx (sin(x)^0) = 0",
        "d/dx ((sin(x)/cos(x))^0) = 0",
        "d/dx ((sin(x)/cos(x))^-1) = -1/sin(x)^2",
        "d/dx ((sin(x)/cos(x))^-2) = -2cos(x)/sin(x)^3",
        "d/dx (sin(x)^-1) = -cos(x)/sin(x)^2",
    ] {
        assert_eq!(
            derivative_claim(line),
            Ok(DerivativeCheck::Right {
                domain: DerivativeDomain::Unlisted
            }),
            "{line}"
        );
    }
    // At the witness angle `pi/6`, `-cos(x)/sin(x)^2` is `-2√3`.
    let minus_two_sqrt3 = Algebraic::sqrt_rational(Rational::from_int(3))
        .unwrap()
        .mul(Algebraic::from_rat(Rational::from_int(-2)))
        .unwrap();
    // The derivative of `1/sin(x)`, which a zeroth power is not.
    match derivative_claim("d/dx (sin(x)^0) = -cos(x)/sin(x)^2") {
        Ok(DerivativeCheck::Wrong {
            evidence:
                DerivativeEvidence::TrigValue {
                    at,
                    actual,
                    claimed,
                },
        }) => {
            assert_eq!(at.turns(), Rational::new(1, 6).unwrap());
            assert_eq!(*actual, Algebraic::ZERO);
            assert_eq!(*claimed, minus_two_sqrt3);
        }
        other => panic!("expected the constant derivative: {other:?}"),
    }
    // The derivative of `1/sin(x)`, which `(sin(x)/cos(x))^-1` is not.
    match derivative_claim("d/dx ((sin(x)/cos(x))^-1) = -cos(x)/sin(x)^2") {
        Ok(DerivativeCheck::Wrong {
            evidence:
                DerivativeEvidence::TrigValue {
                    at,
                    actual,
                    claimed,
                },
        }) => {
            assert_eq!(at.turns(), Rational::new(1, 6).unwrap());
            assert_eq!(*actual, Algebraic::from_rat(Rational::from_int(-4)));
            assert_eq!(*claimed, minus_two_sqrt3);
        }
        other => panic!("expected the reciprocal-quotient derivative: {other:?}"),
    }
    // An identically zero base raised to the zeroth power is undefined,
    // so the line stays grey rather than green or red.
    assert!(derivative_claim("d/dx ((sin(x)-sin(x))^0) = 0").is_err());
}

#[test]
fn mixed_trig_derivatives_follow_exact_product_and_quotient_rules() {
    let right = |line: &str, domain: DerivativeDomain| {
        assert_eq!(
            derivative_claim(line),
            Ok(DerivativeCheck::Right { domain }),
            "{line}"
        );
    };
    right(
        "d/dx (x*sin(x)) = sin(x) + x*cos(x)",
        DerivativeDomain::AllReals,
    );
    right(
        "d/dx (sin(x)/x) = (x*cos(x)-sin(x))/x^2",
        DerivativeDomain::Unlisted,
    );
    right("d/dx (sin(x) + x) = cos(x) + 1", DerivativeDomain::AllReals);
    right(
        "d/dx (x^2*sin(x)) = 2x*sin(x) + x^2*cos(x)",
        DerivativeDomain::AllReals,
    );
    right(
        "d/dx (sin(x)/x^2) = (x^2*cos(x)-2*x*sin(x))/x^4",
        DerivativeDomain::Unlisted,
    );
    right(
        "d/dx (x*sin(2x)) = sin(2x) + 2x*cos(2x)",
        DerivativeDomain::AllReals,
    );
    right("d/dx (atan(x)) = 1/(1+x^2)", DerivativeDomain::AllReals);
    right("d/dx (atan(2x)) = 2/(1+4x^2)", DerivativeDomain::AllReals);
    right(
        "d/dx (asin(x)) = 1/sqrt(1-x^2)",
        DerivativeDomain::Unlisted,
    );
    right(
        "d/dx (acos(x)) = -1/sqrt(1-x^2)",
        DerivativeDomain::Unlisted,
    );
    right(
        "d/dx (asin(2x)) = 2/sqrt(1-4x^2)",
        DerivativeDomain::Unlisted,
    );
    right(
        "d/dx (x*atan(x)) = atan(x) + x/(1+x^2)",
        DerivativeDomain::AllReals,
    );
    right(
        "d/dx (sqrt(x)) = 1/(2sqrt(x))",
        DerivativeDomain::Unlisted,
    );
}

#[test]
fn mixed_trig_at_the_depth_cap_runs_on_a_1_mib_stack() {
    // The shared parser budget is 128 constructors on the longest
    // root-to-leaf path (CHK-41). A flat sum of 127 `asin(x)` terms reaches
    // that cap through the argument leaf, and 126 flat product terms reach
    // it the same way. Every claim below runs on a 1 MiB thread:
    // overflowing it aborts the process, so completion is the stack proof
    // and the assertions pin the verdict or grey each path answers there.
    fn on_small_stack<F: FnOnce() + Send + 'static>(run: F) {
        std::thread::Builder::new()
            .stack_size(1024 * 1024)
            .spawn(run)
            .expect("spawn 1 MiB test thread")
            .join()
            .expect("1 MiB test thread panicked");
    }
    let asin_sum = format!("asin(x){}", "+asin(x)".repeat(126));
    let product_sum = format!("x*sin(x){}", "+x*sin(x)".repeat(125));
    let mixed_atoms = (0..127)
        .map(|i| ["asin(x)", "atan(x)", "acos(x)"][i % 3])
        .collect::<Vec<_>>()
        .join("+");
    let mixed_products = (0..126)
        .map(|i| ["x*sin(x)", "x*acos(x)"][i % 2])
        .collect::<Vec<_>>()
        .join("+");

    let line = format!("d/dx ({asin_sum}) = 127/sqrt(1-x^2)");
    on_small_stack(move || {
        assert!(
            matches!(derivative_claim(&line), Ok(DerivativeCheck::Right { .. })),
            "{line}"
        );
    });
    let line = format!("d/dx ({product_sum}) = 126*sin(x)+126*x*cos(x)");
    on_small_stack(move || {
        assert!(
            matches!(derivative_claim(&line), Ok(DerivativeCheck::Right { .. })),
            "{line}"
        );
    });
    let line = format!("d/dx ({asin_sum}) = 0");
    on_small_stack(move || {
        assert!(
            matches!(derivative_claim(&line), Ok(DerivativeCheck::Wrong { .. })),
            "{line}"
        );
    });
    on_small_stack(move || {
        let line = format!("d/dx ({mixed_atoms}) = 0");
        assert!(matches!(derivative_claim(&line), Ok(DerivativeCheck::Wrong { .. })), "{line}");
    });
    let line = format!("d/dx ({mixed_products}) = 0");
    on_small_stack(move || {
        assert!(matches!(derivative_claim(&line), Ok(DerivativeCheck::Wrong { .. })), "{line}");
    });

    let line = format!("int {asin_sum} dx = 127*(x*asin(x)+sqrt(1-x^2))");
    on_small_stack(move || {
        assert!(
            matches!(
                integral_claim(&line),
                Ok(IntegralCheck::Antiderivative { family: false, .. })
            ),
            "{line}"
        );
    });
    let line = format!("int {product_sum} dx = 126*(sin(x)-x*cos(x))");
    on_small_stack(move || {
        assert!(
            matches!(
                integral_claim(&line),
                Ok(IntegralCheck::Antiderivative { family: false, .. })
            ),
            "{line}"
        );
    });
    let line = format!("int {asin_sum} dx = 0");
    on_small_stack(move || {
        assert!(matches!(integral_claim(&line), Ok(IntegralCheck::Wrong { .. })), "{line}");
    });
    let line = format!("int_0^1 {asin_sum} dx = 0");
    on_small_stack(move || {
        // Re-proving the 127-term antiderivative reaches the canonical
        // prover's degree cap, so this extreme claim answers grey (or red
        // if it fits) but never green, and above all never aborts the
        // process: completing on this stack is the proof this test pins.
        assert!(
            !matches!(integral_claim(&line), Ok(IntegralCheck::Definite)),
            "{line}"
        );
    });
    let line = format!("int_0^1 {mixed_products} dx = 0");
    on_small_stack(move || {
        assert!(integral_claim(&line).is_err(), "{line}");
    });
    let line = format!("int_0^inf {asin_sum} dx = 0");
    on_small_stack(move || {
        assert!(improper_claim(&line).is_err(), "{line}");
    });
    let line = format!("int_0^inf {mixed_products} dx = 0");
    on_small_stack(move || {
        assert!(improper_claim(&line).is_err(), "{line}");
    });
    let line = format!("area under {asin_sum} from 0 to 1 = 0");
    on_small_stack(move || {
        assert!(integral_claim(&line).is_err(), "{line}");
    });
    let line = format!("area under {mixed_products} from 0 to 1 = 0");
    on_small_stack(move || {
        assert!(integral_claim(&line).is_err(), "{line}");
    });
}

#[test]
fn inverse_trig_arguments_report_their_reading_error_first() {
    // The argument is read as a rational function before its own walk, so
    // an argument that is both unreadable and undefined or oversized keeps
    // the same grey reason the recursive walk gave.
    for line in [
        "d/dx (asin(sqrt(-1-x^2))) = 0",
        "d/dx (atan(asin(2+x^2))) = 0",
        "d/dx (acos(acos(2))) = 0",
        "d/dx (asin(sin(x)*100000000000000000000*100000000000000000000)) = 0",
    ] {
        assert_eq!(
            derivative_claim(line),
            Err(StepError::UnsupportedDerivative),
            "{line}"
        );
    }
}

#[test]
fn wrong_mixed_trig_derivatives_report_exact_evidence_or_stay_grey() {
    match derivative_claim("d/dx (x*sin(x)) = cos(x)") {
        Ok(DerivativeCheck::Wrong {
            evidence:
                DerivativeEvidence::TrigValue {
                    at,
                    actual,
                    claimed,
                },
        }) => {
            assert_eq!(at.turns(), Rational::ZERO);
            assert_eq!(*actual, Algebraic::ZERO);
            assert_eq!(*claimed, Algebraic::ONE);
        }
        other => panic!("expected an exact mixed witness at zero: {other:?}"),
    }
    match derivative_claim("d/dx (sin(x)/x) = cos(x)/x") {
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::MixedTrigValue { at, .. },
        }) => assert_eq!(at.turns(), Rational::new(1, 6).unwrap()),
        other => panic!("expected an exact special-angle witness: {other:?}"),
    }
    assert!(matches!(
        derivative_claim("d/dx (atan(x)) = 1/(1+x)"),
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::MixedTrigValue { .. }
        })
    ));
    match derivative_claim("d/dx (asin(x)) = 1/sqrt(x^2-1)") {
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Domain { at },
        }) => assert_eq!(at, Rational::ZERO),
        other => panic!("expected a domain witness at zero: {other:?}"),
    }
    assert_eq!(derivative_claim("d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0/x"), Ok(DerivativeCheck::undefined_at("0".into())));
    // No point has a tidy value on both sides, but they are certainly apart.
    assert!(matches!(
        derivative_claim("d/dx (x*atan(x)) = x/(1+x^2)"),
        Ok(DerivativeCheck::Wrong { evidence: DerivativeEvidence::Symbolic { .. } })
    ));
    assert!(matches!(
        derivative_claim("d/dx (e^x*sin(x)) = e^x*sin(x) + e^x*cos(x)"),
        Ok(DerivativeCheck::Right { .. })
    ));
    assert_eq!(
        derivative_claim("d/dx (sin(x°)) = cos(x°)"),
        Err(StepError::UnsupportedDerivative)
    );
}

#[test]
fn mixed_zero_powers_are_constant_on_their_written_domain() {
    assert_eq!(
        derivative_claim("d/dx (x*sin(x)^0) = 1"),
        Ok(DerivativeCheck::Right {
            domain: DerivativeDomain::Unlisted
        })
    );
    // A base that is identically 1 has no written holes to preserve.
    assert_eq!(
        derivative_claim("d/dx (x*(sin(x)^2+cos(x)^2)^0) = 1"),
        Ok(DerivativeCheck::Right {
            domain: DerivativeDomain::AllReals
        })
    );
    // A negative power of a quotient next to a bare `x` is the reciprocal
    // quotient, differentiated as such.
    assert_eq!(
        derivative_claim("d/dx ((sin(x)/cos(x))^-1 + x) = 1 - 1/sin(x)^2"),
        Ok(DerivativeCheck::Right {
            domain: DerivativeDomain::Unlisted
        })
    );
    // The derivative of `x/sin(x)`, which `x*sin(x)^0` is not.
    assert!(matches!(
        derivative_claim("d/dx (x*sin(x)^0) = (sin(x)-x*cos(x))/sin(x)^2"),
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::MixedTrigValue { .. }
        })
    ));
    // An identically zero base raised to the zeroth power is undefined.
    assert!(derivative_claim("d/dx (x*(sin(x)-sin(x))^0) = 1").is_err());
}

#[test]
fn undefined_constant_inverse_trig_terms_never_turn_green() {
    // `asin(2)` has no real value; a zero factor must not erase it.
    for line in [
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*asin(2)",
        "d/dx (sqrt(x)) = 1/(2sqrt(x)) + 0*asin(2)",
        "d/dx (asin(2)) = 0",
        "d/dx (x*sin(x) + 0*acos(-3/2)) = sin(x) + x*cos(x)",
        // Constants reached only after cancellation: the decision is made
        // on the normalized argument, not the written expression.
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*asin((x+2)-x)",
        "d/dx (asin((x+2)-x)) = 0",
        "d/dx (x*sin(x) + 0*asin((x+2)-x)) = sin(x) + x*cos(x)",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*acos((x-2)-x)",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*asin(((x+2)-x)^2)",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*asin(0*x+2)",
        "d/dx (asin((x+2)-x)^0) = 0",
    ] {
        assert!(derivative_claim(line).is_err(), "{line}");
    }
    assert!(integral_claim("int x*sin(x) dx = sin(x) - x*cos(x) + 0*asin(2)").is_err());
    assert!(
        integral_claim("int x*sin(x) dx = sin(x) - x*cos(x) + 0*asin((x+2)-x)").is_err()
    );
    // Constants inside [-1, 1] are still defined.
    assert_eq!(
        derivative_claim("d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*asin(1/2)"),
        Ok(DerivativeCheck::Right {
            domain: DerivativeDomain::AllReals
        })
    );
}

#[test]
fn always_undefined_radicands_never_turn_green() {
    // A radicand that is never positive has no open domain, so the atom is
    // refused at construction on either side, behind any factor.
    for line in [
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*asin(2+x^2)",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*acos(2+x^2)",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*asin(-2-x^2)",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*asin(2*(2+x^2)/(1+x^2))",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*asin(2+x^2)^2",
        "d/dx (x*sin(x) + 0*asin(2+x^2)) = sin(x) + x*cos(x)",
        "d/dx (asin(2+x^2)) = 2*x/sqrt(1-(2+x^2)^2)",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*sqrt(-1-x^2)",
        "d/dx (x*sin(x) + 0*sqrt(-1-x^2)) = sin(x) + x*cos(x)",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*sqrt(-(x^2)-1)",
        "d/dx (0*sqrt(-(x-1)^2)) = 0",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*acos(1+x^2)",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*asin(x^2+1)/1",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*asin(1+x^2/(x^2+1))",
        // Each side is defined somewhere, but their domains never overlap
        // on an open interval.
        "d/dx (0*asin(x) + 0*sqrt(x-2)) = 0",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*asin(x) + 0*sqrt(x-2)",
    ] {
        assert!(derivative_claim(line).is_err(), "{line}");
    }
    assert!(
        integral_claim("int x*sin(x) dx = sin(x) - x*cos(x) + 0*asin(2+x^2)").is_err()
    );
    assert!(
        integral_claim("int x*sin(x) dx = sin(x) - x*cos(x) + 0*sqrt(-1-x^2)").is_err()
    );
    assert!(integral_claim("int asin(2+x^2) dx = 0").is_err());
    // Positive controls stay green: the radicand is positive on an open
    // interval, and `atan` is defined wherever its argument is.
    for (line, domain) in [
        (
            "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*asin(x^2/(1+x^2))",
            DerivativeDomain::AllReals,
        ),
        (
            "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*sqrt(1+x^2)",
            DerivativeDomain::AllReals,
        ),
        (
            "d/dx (sqrt(1+x^2)) = x/sqrt(1+x^2)",
            DerivativeDomain::Unlisted,
        ),
        (
            "d/dx (atan(2+x^2)) = 2*x/(1+(2+x^2)^2)",
            DerivativeDomain::AllReals,
        ),
        (
            "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 0*atan(2+x^2)",
            DerivativeDomain::AllReals,
        ),
        ("d/dx (asin(x)) = 1/sqrt(1-x^2)", DerivativeDomain::Unlisted),
        (
            "d/dx (0*asin(x) + 0*sqrt(1-x)) = 0",
            DerivativeDomain::Unlisted,
        ),
    ] {
        assert_eq!(
            derivative_claim(line),
            Ok(DerivativeCheck::Right { domain }),
            "{line}"
        );
    }
}

#[test]
fn red_witnesses_never_cite_undefined_zero_coefficient_atoms() {
    // The claimed side is undefined at `x = 0`, so the evidence is the two
    // functions, never an invented value at `x = 0`.
    for line in [
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 1 + 0*asin(2+x)",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 1 + 0*sqrt(x-1)",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + sin(x) + 0*asin(2+x)",
    ] {
        match derivative_claim(line) {
            Ok(DerivativeCheck::Wrong { evidence: DerivativeEvidence::Symbolic { .. } }) => {}
            other => panic!("expected two different functions: {line}: {other:?}"),
        }
    }
    // Everywhere-undefined atoms are refused outright, never red either.
    for line in [
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 1 + 0*asin(2+x^2)",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x) + 1 + 0*sqrt(-1-x^2)",
    ] {
        assert!(derivative_claim(line).is_err(), "{line}");
    }
    // A zero-coefficient atom that is defined at the witness still allows
    // an exact value witness there.
    match derivative_claim("d/dx (x*sin(x)) = sin(x) + x*cos(x) + 1 + 0*asin(x)") {
        Ok(DerivativeCheck::Wrong {
            evidence:
                DerivativeEvidence::TrigValue {
                    at,
                    actual,
                    claimed,
                },
        }) => {
            assert_eq!(at.turns(), Rational::ZERO);
            assert_eq!(*actual, Algebraic::ZERO);
            assert_eq!(*claimed, Algebraic::ONE);
        }
        other => panic!("expected an exact value witness at zero: {other:?}"),
    }
}

#[test]
fn inverse_trig_notation_is_unambiguous_in_the_parser() {
    assert_eq!(
        parse("sin(x)^-1"),
        Ok(Expr::Pow(
            Box::new(Expr::Sin(Box::new(Expr::X))),
            -1
        ))
    );
    assert_eq!(parse("sin^-1(x)"), Ok(Expr::Asin(Box::new(Expr::X))));
    assert_eq!(parse("sin⁻¹(x)"), Ok(Expr::Asin(Box::new(Expr::X))));
    assert_eq!(parse("asin(x)"), Ok(Expr::Asin(Box::new(Expr::X))));
    assert_eq!(parse("acos(x)"), Ok(Expr::Acos(Box::new(Expr::X))));
    assert_eq!(parse("arctan(x)"), Ok(Expr::Atan(Box::new(Expr::X))));
    assert!(is_trig_claim("asin(1/2) = pi/6"));
    assert!(is_trig_claim("sin⁻¹(1/2) = pi/6"));
}

#[test]
fn inverse_trig_values_are_exact_at_special_angles_only() {
    let angle = |line: &str, turns: Rational| match trig_claim(line) {
        Ok(TrigCheck::Right(TrigProof::Angle(at))) => assert_eq!(at.turns(), turns, "{line}"),
        other => panic!("expected an exact inverse angle: {line}: {other:?}"),
    };
    angle("asin(1/2) = pi/6", Rational::new(1, 6).unwrap());
    angle("acos(1/2) = pi/3", Rational::new(1, 3).unwrap());
    angle("atan(1) = pi/4", Rational::new(1, 4).unwrap());
    angle("asin(sqrt(3)/2) = pi/3", Rational::new(1, 3).unwrap());
    angle("acos(0) = pi/2", Rational::new(1, 2).unwrap());
    angle("asin(-1/2) = -pi/6", Rational::new(-1, 6).unwrap());
    angle("sin^-1(1/2) = pi/6", Rational::new(1, 6).unwrap());
    angle("sin⁻¹(1/2) = pi/6", Rational::new(1, 6).unwrap());
    angle("arcsin(1/2) = pi/6", Rational::new(1, 6).unwrap());
    angle("atan(0) = 0", Rational::ZERO);
    match trig_claim("asin(1/2) = pi/3") {
        Ok(TrigCheck::Wrong {
            evidence:
                TrigEvidence::Angle {
                    actual,
                    claimed,
                },
        }) => {
            assert_eq!(actual.turns(), Rational::new(1, 6).unwrap());
            assert_eq!(claimed.turns(), Rational::new(1, 3).unwrap());
        }
        other => panic!("expected a wrong exact angle: {other:?}"),
    }
    // Non-special values, undefined inputs and a bare radian amount have no
    // exact proof either way, so they stay grey rather than turning red.
    for line in [
        "asin(1/3) = pi/6",
        "asin(2) = pi/2",
        "acos(2) = 0",
        "atan(2) = pi/3",
        "asin(1/2) = 30",
        "asin(1/2) = 1/2",
    ] {
        assert_eq!(
            trig_claim(line),
            Err(StepError::UnsupportedTrig),
            "{line}"
        );
    }
}

#[test]
fn unsupported_derivative_forms_stay_grey() {
    // A trigonometric function of a polynomial is proved by its chain
    // factor in the composite lane.
    assert_eq!(
        derivative_claim("d/dx (sin(x^2)) = 2*x*cos(x^2)"),
        Ok(DerivativeCheck::Right {
            domain: DerivativeDomain::Unlisted
        })
    );
    // `sin(x) + x` and `sqrt(x)` are proved by the mixed lane now; see
    // `mixed_trig_derivatives_follow_exact_product_and_quotient_rules`.
    assert!(matches!(
        derivative_claim("d/dx (2^x) = 2^x"),
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Symbolic { .. }
        })
    ));
    // Any single letter may be the variable now; another letter in the
    // body is still refused grey.
    assert!(matches!(
        derivative_claim("d/dt (t^2) = 2t"),
        Ok(DerivativeCheck::Right { .. })
    ));
    assert!(matches!(
        derivative_claim("d/dt (t^2 + 3s) = 2t + 3"),
        Err(StepError::DerivativeForm | StepError::UnsupportedDerivative)
    ));
    assert!(matches!(
        derivative_claim("d/dr (pi r^2) = 2 pi r"),
        Ok(DerivativeCheck::Right { .. })
    ));
    assert_eq!(
        derivative_claim("d/dx (x^2)"),
        Err(StepError::DerivativeForm)
    );
    assert_eq!(derivative_claim("d/dx = 2"), Err(StepError::DerivativeForm));
    assert_eq!(
        derivative_claim("d/dx (x^2) = 2x = 4x"),
        Err(StepError::DerivativeForm)
    );
    assert_eq!(
        derivative_claim("d/dx (1/(x^2-2)) = (-2x*(x^2-3))/((x^2-2)^2*(x^2-3))"),
        Err(StepError::NoRationalRoots)
    );
}

#[test]
fn derivative_claims_do_not_share_a_lane_with_algebra_or_limits() {
    assert_eq!(check_step("2x+6=14", "d/dx (x^2) = 2x"), Step::Right);
    assert_eq!(
        check_step("d/dx (x^2) = 2x", "2x=8"),
        Step::Unsupported(StepError::MixedForms)
    );
    assert_eq!(
        check_step("lim_{x->1} (x+1) = 2", "d/dx (x^2) = 2x"),
        Step::Unsupported(StepError::MixedForms)
    );
    assert_eq!(
        check_step("d/dx (x^2) = 2x", "lim_{x->1} (x+1) = 2"),
        Step::Unsupported(StepError::MixedForms)
    );
}

#[test]
fn tangent_lines_are_verified_against_the_exact_derivative() {
    for line in [
        "tangent of x^2 at x = 3 is y = 6x - 9",
        "tangent of 1/x at x = 2 is y = -x/4 + 1",
        "tangent of x^2 at x = 0 is y = 0",
        "tangent to x^3 - x at x = 1 is y = 2x - 2",
        "tangent of (x^2+1)/(x-1) at x = 2 is y = -x + 7",
    ] {
        assert_eq!(
            application_claim(line),
            Ok(ApplicationCheck::Right),
            "{line}"
        );
    }
    assert_eq!(
        application_claim("tangent of x^2 at x = 3 is y = 6x - 8"),
        Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::Tangent {
                at: Rational::from_int(3),
                slope: Rational::from_int(6),
                intercept: Rational::from_int(-9),
            }
        })
    );
    // A zero slope is a horizontal tangent, not a failure.
    assert_eq!(
        application_claim("tangent of x^2 at x = 0 is y = x"),
        Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::Tangent {
                at: Rational::ZERO,
                slope: Rational::ZERO,
                intercept: Rational::ZERO,
            }
        })
    );
    // A non-linear claim and a body outside the exact forms stay grey.
    assert_eq!(
        application_claim("tangent of x^3 at x = 1 is y = 3x^2"),
        Err(StepError::ApplicationForm)
    );
    assert_eq!(
        application_claim("tangent of sin(x) at x = 0 is y = x"),
        Err(StepError::UnsupportedApplication)
    );
    // A point outside the written domain has no tangent to check.
    assert_eq!(
        application_claim("tangent of 1/x at x = 0 is y = 1"),
        Err(StepError::Undefined)
    );
}

#[test]
fn monotonic_intervals_are_checked_as_complete_exact_regions() {
    for line in [
        "x^2 - 4x + 3 decreases on x < 2",
        "x^2 - 4x + 3 increases on x > 2",
        "x^2 - 4x + 3 increases on x >= 2",
        "1/x decreases on x < 0 or x > 0",
        "x^3 increases on x < 0 or x > 0",
        "x^3 + 3x increases on all real x",
        "x^3 increases on all x",
    ] {
        assert_eq!(
            application_claim(line),
            Ok(ApplicationCheck::Right),
            "{line}"
        );
    }
    // A partial interval says nothing false, and names what it leaves out.
    assert_eq!(
        application_claim("x^2 - 4x + 3 increases on x > 3"),
        Err(StepError::LeavesOut { at: Rational::new(5, 2).unwrap() })
    );
    // An over-broad interval includes an exact point with the wrong sign.
    assert_eq!(
        application_claim("x^2 - 4x + 3 increases on x > 1"),
        Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::MonotonicExtra {
                at: Rational::new(3, 2).unwrap(),
                increases: true,
            }
        })
    );
    // A single span across a domain hole would include the hole itself.
    assert_eq!(
        application_claim("1/x decreases on -1 < x < 1"),
        Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::MonotonicExtra {
                at: Rational::ZERO,
                increases: false,
            }
        })
    );
    for line in [
        "x^3 - 2x increases on x > 1",
        "5 increases on x > 0",
        "tan(x) increases on x > 0",
    ] {
        assert_eq!(
            application_claim(line),
            Err(StepError::UnsupportedApplication),
            "{line}"
        );
    }
}

#[test]
fn local_extrema_need_a_critical_point_with_a_sign_change() {
    for line in [
        "x^2 - 4x + 3 has a minimum at x = 2",
        "x^2 - 4x + 3 has a local minimum at x = 2",
        "4x - x^2 has a maximum at x = 2",
        "x^4 has a minimum at x = 0",
    ] {
        assert_eq!(
            application_claim(line),
            Ok(ApplicationCheck::Right),
            "{line}"
        );
    }
    // A zero derivative without a sign change is not an extremum.
    assert_eq!(
        application_claim("x^3 has a minimum at x = 0"),
        Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::NoExtremum {
                at: Rational::ZERO,
            }
        })
    );
    // A nonzero derivative cannot be a local extremum, even at a written point.
    assert_eq!(
        application_claim("x^2 has a minimum at x = 1"),
        Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::NotCritical {
                at: Rational::from_int(1),
                slope: Rational::from_int(2),
            }
        })
    );
    // An undefined point is grey: there is no derivative to classify.
    assert_eq!(
        application_claim("1/x has a minimum at x = 0"),
        Err(StepError::Undefined)
    );
}

#[test]
fn absolute_extrema_use_endpoints_and_every_exact_critical_point() {
    for line in [
        "x^2 - 4x + 3 on [0, 3] has minimum -1 at x = 2",
        "x^2 - 4x + 3 on [0, 3] has maximum 3 at x = 0",
        "1/x on [1, 2] has maximum 1 at x = 1",
        "1/x on [1, 2] has minimum 1/2 at x = 2",
        "x^2 on [-1, 1] has maximum 1 at x = -1",
        "5 on [0, 1] has maximum 5 at x = 0",
    ] {
        assert_eq!(
            application_claim(line),
            Ok(ApplicationCheck::Right),
            "{line}"
        );
    }
    assert_eq!(
        application_claim("x^2 - 4x + 3 on [0, 2] has maximum 4 at x = 0"),
        Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::ExtremumValue {
                kind: ExtremumKind::Maximum,
                value: Rational::from_int(3),
            }
        })
    );
    assert_eq!(
        application_claim("x^2 - 4x + 3 on [0, 3] has minimum -1 at x = 1"),
        Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::ExtremumPoint {
                at: Rational::from_int(1),
                value: Rational::ZERO,
            }
        })
    );
    assert_eq!(
        application_claim("x^2 - 4x + 3 on [0, 2] has maximum 3 at x = 4"),
        Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::ExtremumOutside {
                at: Rational::from_int(4),
            }
        })
    );
    // A pole inside the interval, an irrational critical point, or a
    // degenerate interval cannot be checked exactly.
    for line in [
        "1/x on [-1, 1] has maximum 1 at x = 1",
        "x^3 - 2x on [-1, 1] has maximum 2 at x = -1",
        "x^2 on [1, 1] has maximum 1 at x = 1",
    ] {
        assert_eq!(
            application_claim(line),
            Err(StepError::UnsupportedApplication),
            "{line}"
        );
    }
}

fn right_value(line: &str) -> Algebraic {
    match trig_claim(line) {
        Ok(TrigCheck::Right(TrigProof::Value(value))) => value,
        other => panic!("expected an exact value for {line}: {other:?}"),
    }
}

fn right_identity(line: &str) -> bool {
    matches!(
        trig_claim(line),
        Ok(TrigCheck::Right(TrigProof::Identity { .. }))
    )
}

#[test]
fn trig_values_and_identities_are_checked_exactly() {
    assert_eq!(
        check_step("sin(pi/6) = 1/2", "sin(pi/6) = 1/2"),
        Step::Right
    );
    assert_eq!(
        check_step("sin(x)^2 + cos(x)^2 = 1", "sin(x)^2 + cos(x)^2 = 1"),
        Step::Right
    );
}

#[test]
fn bounded_trig_equations_compare_complete_finite_solution_sets() {
    assert_eq!(
        check_step(
            "sin(x) = 1/2 for 0 <= x <= 2pi",
            "x = pi/6 or x = 5pi/6"
        ),
        Step::Right
    );
    // One true angle alone writes nothing false: grey as incomplete.
    assert_eq!(
        check_step(
            "sin(x) = 1/2 for 0 <= x <= 2pi",
            "x = pi/6"
        ),
        Step::Unsupported(StepError::IncompleteSolutions)
    );
    assert_eq!(
        check_step(
            "sin(x) = 1/2 for 0 <= x <= 2pi",
            "x = pi/6 or x = 5pi/6 or x = 7pi/6"
        ),
        Step::Wrong {
            counterexample: Counterexample::trig(TrigEvidence::Solutions {
                missing: None,
                extra: Some(TrigAngle {
                    turns: Rational::new(7, 6).unwrap(),
                    unit: AngleUnit::Radians,
                }),
            }),
        }
    );
    assert_eq!(
        check_step(
            "sin(x degrees) = 1/2 for 0° <= x <= 360°",
            "x = 30° or x = 150°"
        ),
        Step::Right
    );
    assert_eq!(
        check_step(
            "sin(x) = 1/3 for 0 <= x <= 2pi",
            "x = pi/6"
        ),
        Step::Unsupported(StepError::UnsupportedTrig)
    );
    assert_eq!(
        check_step(
            "sin(x) = 1/2 for 0° <= x <= 360°",
            "x = pi/6 or x = 5pi/6"
        ),
        Step::Unsupported(StepError::UnsupportedTrig)
    );
}

#[test]
fn bounded_trig_solutions_cover_periods_endpoints_and_quadrants() {
    assert_eq!(
        check_step(
            "cos(x) = 1/2 for 0 <= x <= 2pi",
            "x = pi/3 or x = 5pi/3"
        ),
        Step::Right
    );
    assert_eq!(
        check_step(
            "sin(x) = -1/2 for 0 <= x <= 2pi",
            "x = 7pi/6 or x = 11pi/6"
        ),
        Step::Right
    );
    assert_eq!(
        check_step(
            "tan(x) = 1 for 0 <= x < 2pi",
            "x = pi/4 or x = 5pi/4"
        ),
        Step::Right
    );
    assert_eq!(
        check_step(
            "tan(x) = sqrt(3) for 0 <= x <= 2pi",
            "x = pi/3 or x = 4pi/3"
        ),
        Step::Right
    );
    // tan has period pi, and its pole at pi/2 is not a solution.
    assert_eq!(
        check_step(
            "tan(x) = 1 for 0 <= x <= pi",
            "x = pi/4 or x = pi/2"
        ),
        Step::Wrong {
            counterexample: Counterexample::trig(TrigEvidence::Solutions {
                missing: None,
                extra: Some(TrigAngle {
                    turns: Rational::new(1, 2).unwrap(),
                    unit: AngleUnit::Radians,
                }),
            }),
        }
    );
    // Closed endpoints are part of the set; open endpoints are not.
    assert_eq!(
        check_step(
            "sin(x) = 0 for 0 <= x <= 2pi",
            "x = 0 or x = pi or x = 2pi"
        ),
        Step::Right
    );
    assert_eq!(
        check_step(
            "sin(x) = 0 for 0 < x < 2pi",
            "x = 0 or x = pi or x = 2pi"
        ),
        Step::Wrong {
            counterexample: Counterexample::trig(TrigEvidence::Solutions {
                missing: None,
                extra: Some(TrigAngle {
                    turns: Rational::ZERO,
                    unit: AngleUnit::Radians,
                }),
            }),
        }
    );
    // A lost period omits solutions but writes nothing false: grey as
    // incomplete, in both the sine and tangent families.
    assert_eq!(
        check_step(
            "sin(x) = 1/2 for 0 <= x <= 4pi",
            "x = pi/6 or x = 5pi/6"
        ),
        Step::Unsupported(StepError::IncompleteSolutions)
    );
    assert_eq!(
        check_step(
            "tan(x) = 1 for 0 <= x <= 4pi",
            "x = pi/4 or x = 5pi/4"
        ),
        Step::Unsupported(StepError::IncompleteSolutions)
    );
    // A solution outside the written interval is extra even when it solves
    // the same equation on a wider interval.
    assert_eq!(
        check_step(
            "sin(x) = 1/2 for 0 <= x <= pi",
            "x = pi/6 or x = 5pi/6 or x = 13pi/6"
        ),
        Step::Wrong {
            counterexample: Counterexample::trig(TrigEvidence::Solutions {
                missing: None,
                extra: Some(TrigAngle {
                    turns: Rational::new(13, 6).unwrap(),
                    unit: AngleUnit::Radians,
                }),
            }),
        }
    );
    // Degree claims stay in degrees.
    assert_eq!(
        check_step(
            "cos(x degrees) = 1/2 for 0° <= x <= 360°",
            "x = 60° or x = 300°"
        ),
        Step::Right
    );
    // Repeating the same equation is its own premise, not a false step.
    assert_eq!(
        check_step(
            "sin(x) = 1/2 for 0 <= x <= 2pi",
            "sin(x) = 1/2 for 0 <= x <= 2pi"
        ),
        Step::Right
    );
}

#[test]
fn bounded_trig_solutions_keep_units_and_general_families_grey() {
    for line in [
        "sin(x) = 1/3 for 0 <= x <= 2pi",
        "sin(2x) = 1/2 for 0 <= x <= 2pi",
        "sec(x) = 2 for 0 <= x <= 2pi",
        "sin(x) = 1/2 for 0 <= x <= 2",
        "sin(x) = 1/2 for 0 <= x <= x",
    ] {
        assert_eq!(
            check_step(line, "x = pi/6"),
            Step::Unsupported(StepError::UnsupportedTrig),
            "{line}"
        );
    }
    assert_eq!(
        check_step("sin(x) = 1/2 for 2pi <= x <= 0", "x = pi/6"),
        Step::Unsupported(StepError::TrigForm)
    );
    // An equation without an interval is still an unsolved trig equation.
    assert_eq!(
        check_step("sin(x) = 1/2", "sin(x) = 1/2"),
        Step::Unsupported(StepError::TrigEquation)
    );
    // Mixed units are refused rather than converted silently.
    for (equation, solution) in [
        (
            "sin(x) = 1/2 for 0° <= x <= 360°",
            "x = 30° or x = 150°",
        ),
        (
            "sin(x degrees) = 1/2 for 0 <= x <= 2pi",
            "x = pi/6 or x = 5pi/6",
        ),
        (
            "sin(x) = 1/2 for 0 <= x <= 2pi",
            "x = 30° or x = 150°",
        ),
    ] {
        assert_eq!(
            check_step(equation, solution),
            Step::Unsupported(StepError::UnsupportedTrig),
            "{equation}"
        );
    }
    // A general periodic family is not a represented finite set.
    assert_eq!(
        check_step(
            "tan(x) = 1 for 0 <= x <= 2pi",
            "x = pi/4 + kpi"
        ),
        Step::Unsupported(StepError::UnsupportedTrig)
    );
}

#[test]
fn exact_trig_values_cover_special_angles_and_both_units() {
    let half = Algebraic::from_rat(Rational::new(1, 2).unwrap());
    assert_eq!(right_value("sin(pi/6) = 1/2"), half);
    assert_eq!(right_value("cos(pi/3) = 1/2"), half);
    assert_eq!(right_value("sin(30°) = 1/2"), half);
    assert_eq!(right_value("cos(120°) = -1/2"), half.neg().unwrap());
    assert_eq!(right_value("sin(150°) = 1/2"), half);
    assert_eq!(right_value("sin(7pi/6) = -1/2"), half.neg().unwrap());
    assert_eq!(right_value("sin(390°) = 1/2"), half);
    assert_eq!(right_value("sin(-pi/6) = -1/2"), half.neg().unwrap());
    assert_eq!(right_value("tan(45°) = 1"), Algebraic::ONE);
    assert_eq!(right_value("tan(135°) = -1"), Algebraic::ONE.neg().unwrap());
    assert_eq!(
        right_value("sec(60°) = 2"),
        Algebraic::from_rat(Rational::from_int(2))
    );
    assert_eq!(
        right_value("csc(30°) = 2"),
        Algebraic::from_rat(Rational::from_int(2))
    );
    assert_eq!(right_value("cot(45°) = 1"), Algebraic::ONE);
    assert_eq!(
        right_value("sin(pi/4) = sqrt(2)/2"),
        Algebraic::sqrt_rational(Rational::new(1, 2).unwrap()).unwrap()
    );
    assert_eq!(
        right_value("cos(pi/6) = sqrt(3)/2"),
        Algebraic::sqrt_rational(Rational::new(3, 4).unwrap()).unwrap()
    );
    assert_eq!(right_value("sin(pi/6) = 0.5"), half);
    assert_eq!(right_value("sin(30°) + cos(60°) = 1"), Algebraic::ONE);
    assert_eq!(right_value("sin(30°)^2 + cos(30°)^2 = 1"), Algebraic::ONE);
}

#[test]
fn trig_values_refuse_approximations_and_undefined_angles() {
    assert_eq!(
        trig_claim("sin(pi/4) = 0.707"),
        Err(StepError::UnsupportedTrig)
    );
    assert_eq!(
        trig_claim("sin(15°) = 0.2588"),
        Err(StepError::UnsupportedTrig)
    );
    assert_eq!(trig_claim("sin(30) = 1/2"), Err(StepError::UnsupportedTrig));
    assert_eq!(
        trig_claim("sin(pi/8) = 1/2"),
        Err(StepError::UnsupportedTrig)
    );
    assert_eq!(trig_claim("tan(90°) = 0"), Err(StepError::Undefined));
    assert_eq!(trig_claim("tan(pi/2) = 0"), Err(StepError::Undefined));
    assert_eq!(trig_claim("sec(90°) = 1"), Err(StepError::Undefined));
    assert_eq!(trig_claim("csc(0°) = 1"), Err(StepError::Undefined));
    assert_eq!(trig_claim("cot(0°) = 1"), Err(StepError::Undefined));
    assert_eq!(trig_claim("sin(pi/6) ≈ 0.5"), Err(StepError::TrigForm));
}

#[test]
fn bounded_trig_identities_are_proved_symbolically() {
    for line in [
        "sin(x)^2 + cos(x)^2 = 1",
        "1 - cos(x)^2 = sin(x)^2",
        "tan(x) = sin(x)/cos(x)",
        "sec(x) = 1/cos(x)",
        "csc(x) = 1/sin(x)",
        "cot(x) = cos(x)/sin(x)",
        "sin(2x) = 2sin(x)cos(x)",
        "cos(2x) = cos(x)^2 - sin(x)^2",
        "sin(x + pi/2) = cos(x)",
        "cos(x + pi) = -cos(x)",
        "1 + tan(x)^2 = sec(x)^2",
    ] {
        assert!(right_identity(line), "expected an exact identity: {line}");
    }
}

#[test]
fn false_trig_claims_carry_exact_evidence() {
    match trig_claim("sin(pi/6) = sqrt(3)/2") {
        Ok(TrigCheck::Wrong {
            evidence: TrigEvidence::Value { actual, claimed },
        }) => {
            assert_eq!(actual, Algebraic::from_rat(Rational::new(1, 2).unwrap()));
            assert_eq!(
                claimed,
                Algebraic::sqrt_rational(Rational::new(3, 4).unwrap()).unwrap()
            );
        }
        other => panic!("expected a wrong exact value: {other:?}"),
    }
    match trig_claim("sin(x)^2 + cos(x)^2 = 2") {
        Ok(TrigCheck::Wrong {
            evidence: TrigEvidence::Identity { at, left, right },
        }) => {
            assert_eq!(at.turns(), Rational::ZERO);
            assert_eq!(left, Algebraic::ONE);
            assert_eq!(right, Algebraic::from_rat(Rational::from_int(2)));
        }
        other => panic!("expected a wrong identity: {other:?}"),
    }
    match trig_claim("sin(x + pi/2) = -cos(x)") {
        Ok(TrigCheck::Wrong {
            evidence: TrigEvidence::Identity { at, left, right },
        }) => {
            assert_eq!(at.turns(), Rational::ZERO);
            assert_eq!(left, Algebraic::ONE);
            assert_eq!(right, Algebraic::ONE.neg().unwrap());
        }
        other => panic!("expected a sign witness: {other:?}"),
    }
    match trig_claim("tan(x)cos(x) = sin(x)") {
        Ok(TrigCheck::DomainOnly(evidence)) => match *evidence {
            TrigEvidence::Domain { at, left, right } => {
                assert_eq!(at.turns(), Rational::new(1, 2).unwrap());
                assert_eq!(left, None);
                assert_eq!(right, Some(Algebraic::ONE));
            }
            other => panic!("expected a domain witness: {other:?}"),
        },
        other => panic!("expected a yellow domain-only verdict: {other:?}"),
    }
    match trig_claim("sin(x)/sin(x) = 1") {
        Ok(TrigCheck::DomainOnly(evidence)) => match *evidence {
            TrigEvidence::Domain { at, left, right } => {
                assert_eq!(at.turns(), Rational::ZERO);
                assert_eq!(left, None);
                assert_eq!(right, Some(Algebraic::ONE));
            }
            other => panic!("expected a cancellation witness: {other:?}"),
        },
        other => panic!("expected a yellow domain-only verdict: {other:?}"),
    }
    // A false twin stays red: the sides differ at x = 0, where both are
    // defined, so the domain-only verdict never covers it.
    assert!(matches!(
        trig_claim("tan(x)cos(x) = cos(x)"),
        Ok(TrigCheck::Wrong {
            evidence: TrigEvidence::Identity { .. }
        })
    ));
    assert!(matches!(
        trig_claim("sin(x) = cos(x)"),
        Ok(TrigCheck::Wrong {
            evidence: TrigEvidence::Identity { at, .. }
        }) if at.turns() == Rational::ZERO
    ));
}

#[test]
fn trig_equations_and_unsupported_forms_stay_grey() {
    assert_eq!(trig_claim("sin(x) = 0"), Err(StepError::TrigEquation));
    assert_eq!(trig_claim("sin(x) = 1/2"), Err(StepError::TrigEquation));
    assert_eq!(trig_claim("tan(x) = 1"), Err(StepError::TrigEquation));
    assert_eq!(trig_claim("sin(x)^2 = 1/2"), Err(StepError::TrigEquation));
    for claim in [
        "sin(x) = sin(pi/6)",
        "cos(pi/3) = sin(x)",
        "cos(x) = sin(pi/2)",
    ] {
        assert_eq!(trig_claim(claim), Err(StepError::TrigEquation), "{claim}");
    }
    assert!(matches!(
        trig_claim("sin(x)^2 + cos(x)^2 = sin(pi/6)"),
        Ok(TrigCheck::Wrong { .. })
    ));
    assert_eq!(
        trig_claim("sin(x^2) = cos(x^2)"),
        Err(StepError::UnsupportedTrig)
    );
    assert_eq!(
        trig_claim("sin(4x) = sin(2x)"),
        Err(StepError::UnsupportedTrig)
    );
    assert_eq!(
        trig_claim("sin(x + 1) = cos(x)"),
        Err(StepError::UnsupportedTrig)
    );
    assert_eq!(
        trig_claim("sin(x + pi/8) = cos(x)"),
        Err(StepError::UnsupportedTrig)
    );
    assert_eq!(
        trig_claim("cos(x/2) = cos(x)/2"),
        Err(StepError::UnsupportedTrig)
    );
    assert_eq!(
        trig_claim("sin(x)^2 + cos(x)^2 = x"),
        Err(StepError::UnsupportedTrig)
    );
}

#[test]
fn two_angle_trig_identities_are_proved_symbolically() {
    for line in [
        "sin(x+y) = sin(x)cos(y) + cos(x)sin(y)",
        "sin(x-y) = sin(x)cos(y) - cos(x)sin(y)",
        "cos(x+y) = cos(x)cos(y) - sin(x)sin(y)",
        "cos(x-y) = cos(x)cos(y) + sin(x)sin(y)",
        "sin(y+x) = sin(y)cos(x) + cos(y)sin(x)",
        "sin(x)cos(y) + cos(x)sin(y) = sin(x+y)",
        "sin(x+y)^2 + cos(x+y)^2 = 1",
        "sin(x)^2 + cos(x)^2 + sin(y)^2 + cos(y)^2 = 2",
        "sec(x+y) = 1/cos(x+y)",
    ] {
        assert!(right_identity(line), "expected an exact identity: {line}");
    }
    // The tangent sum identity, expanded in sine and cosine, holds on its
    // written domain: both sides exclude exactly where cos(x + y) is zero.
    match trig_claim(
        "tan(x+y) = (sin(x)cos(y)+cos(x)sin(y))/(cos(x)cos(y)-sin(x)sin(y))",
    ) {
        Ok(TrigCheck::Right(TrigProof::Identity { exclusions })) => {
            assert!(exclusions);
        }
        other => panic!("expected the tangent sum identity: {other:?}"),
    }
    match trig_claim(
        "tan(x-y) = (sin(x)cos(y)-cos(x)sin(y))/(cos(x)cos(y)+sin(x)sin(y))",
    ) {
        Ok(TrigCheck::Right(TrigProof::Identity { exclusions })) => {
            assert!(exclusions);
        }
        other => panic!("expected the tangent difference identity: {other:?}"),
    }
    assert_eq!(
        check_step("", "sin(x+y) = sin(x)cos(y) + cos(x)sin(y)"),
        Step::Right
    );
}

#[test]
fn false_two_angle_trig_claims_carry_exact_pair_evidence() {
    // The sign swap: the x + y expansion claimed for sin(x - y).
    match trig_claim("sin(x-y) = sin(x)cos(y) + cos(x)sin(y)") {
        Ok(TrigCheck::Wrong {
            evidence: TrigEvidence::IdentityPair(pair),
        }) => {
            assert_eq!(pair.at_x.turns(), Rational::ZERO);
            assert_eq!(pair.at_y.turns(), Rational::new(1, 6).unwrap());
            assert_eq!(pair.left, Algebraic::from_rat(Rational::new(-1, 2).unwrap()));
            assert_eq!(pair.right, Algebraic::from_rat(Rational::new(1, 2).unwrap()));
        }
        other => panic!("expected a sign-swap pair: {other:?}"),
    }
    // The swapped factor: a cosine expansion claimed for sin(x + y).
    match trig_claim("sin(x+y) = cos(x)cos(y) + sin(x)sin(y)") {
        Ok(TrigCheck::Wrong {
            evidence: TrigEvidence::IdentityPair(pair),
        }) => {
            assert_eq!(pair.at_x.turns(), Rational::ZERO);
            assert_eq!(pair.at_y.turns(), Rational::ZERO);
            assert_eq!(pair.left, Algebraic::ZERO);
            assert_eq!(pair.right, Algebraic::ONE);
        }
        other => panic!("expected a swapped-factor pair: {other:?}"),
    }
    // The cosine sign swap.
    match trig_claim("cos(x+y) = cos(x)cos(y) + sin(x)sin(y)") {
        Ok(TrigCheck::Wrong {
            evidence: TrigEvidence::IdentityPair(pair),
        }) => {
            assert_eq!(pair.at_x.turns(), Rational::new(1, 6).unwrap());
            assert_eq!(pair.at_y.turns(), Rational::new(1, 6).unwrap());
            assert_eq!(pair.left, Algebraic::from_rat(Rational::new(1, 2).unwrap()));
            assert_eq!(pair.right, Algebraic::ONE);
        }
        other => panic!("expected a cosine sign-swap pair: {other:?}"),
    }
    assert!(matches!(
        check_step("", "sin(x-y) = sin(x)cos(y) + cos(x)sin(y)"),
        Step::Wrong { .. }
    ));
}

#[test]
fn two_angle_domain_only_rewrites_are_yellow_with_exact_pair() {
    // Cancelling cos(y) excludes y = pi/2, where the right side is defined.
    match trig_claim("(sin(x+y)*cos(y))/cos(y) = sin(x+y)") {
        Ok(TrigCheck::DomainOnly(evidence)) => match *evidence {
            TrigEvidence::DomainPair(pair) => {
                assert_eq!(pair.at_x.turns(), Rational::ZERO);
                assert_eq!(pair.at_y.turns(), Rational::new(1, 2).unwrap());
                assert_eq!(pair.left, None);
                assert_eq!(pair.right, Some(Algebraic::ONE));
            }
            other => panic!("expected a cancellation pair: {other:?}"),
        },
        other => panic!("expected a yellow domain-only verdict: {other:?}"),
    }
    match trig_claim("sin(x+y)/sin(x+y) = 1") {
        Ok(TrigCheck::DomainOnly(evidence)) => match *evidence {
            TrigEvidence::DomainPair(pair) => {
                assert_eq!(pair.at_x.turns(), Rational::ZERO);
                assert_eq!(pair.at_y.turns(), Rational::ZERO);
                assert_eq!(pair.left, None);
                assert_eq!(pair.right, Some(Algebraic::ONE));
            }
            other => panic!("expected a domain pair: {other:?}"),
        },
        other => panic!("expected a yellow domain-only verdict: {other:?}"),
    }
    // The tangent-atom form narrows the written domain: its right side is
    // undefined at x = pi/6, y = pi/2 (tan(y) has no value there) where
    // tan(x + y) is defined, mirroring tan(x)cos(x) = sin(x) in one angle.
    match trig_claim("tan(x+y) = (tan(x)+tan(y))/(1-tan(x)tan(y))") {
        Ok(TrigCheck::DomainOnly(evidence)) => match *evidence {
            TrigEvidence::DomainPair(pair) => {
                assert_eq!(pair.at_x.turns(), Rational::new(1, 6).unwrap());
                assert_eq!(pair.at_y.turns(), Rational::new(1, 2).unwrap());
                assert_eq!(
                    pair.left,
                    Some(Algebraic::sqrt_rational(Rational::from_int(3)).unwrap().neg().unwrap())
                );
                assert_eq!(pair.right, None);
            }
            other => panic!("expected a tangent domain pair: {other:?}"),
        },
        other => panic!("expected a yellow domain-only verdict: {other:?}"),
    }
    // A false twin stays red: the difference formula claimed for a sum
    // differs at x = y = pi/6, where both sides are defined.
    assert!(matches!(
        trig_claim("tan(x+y) = (tan(x)-tan(y))/(1+tan(x)tan(y))"),
        Ok(TrigCheck::Wrong {
            evidence: TrigEvidence::IdentityPair(_)
        })
    ));
}

#[test]
fn two_angle_trig_equations_and_unsupported_forms_stay_grey() {
    assert_eq!(trig_claim("sin(x+y) = 0"), Err(StepError::TrigEquation));
    assert_eq!(trig_claim("sin(x+y) = 1/2"), Err(StepError::TrigEquation));
    for claim in [
        // Three angles.
        "sin(x+y+z) = sin(x+y)",
        "sin(x+y) + sin(z) = sin(x+y) + sin(z)",
        // Arguments other than x, y, x + y and x - y.
        "sin(x+2y) = sin(x)cos(2y) + cos(x)sin(2y)",
        "sin(2x+2y) = sin(2x)cos(2y) + cos(2x)sin(2y)",
        "sin(x+y+pi/2) = cos(x+y)",
        "sin(x*y) = sin(x)sin(y)",
        "sin(x+1) = sin(x+y)",
        // Bare polynomial terms mixed into the identity.
        "sin(x+y) + x = sin(x)cos(y) + cos(x)sin(y) + x",
        "sin(x)^2 + cos(x)^2 + y = 1 + y",
    ] {
        assert_eq!(
            trig_claim(claim),
            Err(StepError::UnsupportedTrig),
            "{claim}"
        );
    }
    // A false identity whose difference vanishes at every special-angle
    // pair has no exact witness, so it stays grey instead of turning red.
    assert_eq!(
        trig_claim(
            "sin(x)^2*(sin(x)^2-1/4)*(sin(x)^2-1/2)*(sin(x)^2-3/4)*(sin(x)^2-1) + sin(x+y) = sin(x+y)"
        ),
        Err(StepError::UnprovenTrig)
    );
    // A domain-only rewrite whose excluded angle is not a special pair
    // also stays grey.
    assert_eq!(
        trig_claim("(sin(x+y)*(sin(x)^2-1/3))/(sin(x)^2-1/3) = sin(x+y)"),
        Err(StepError::UnprovenTrigDomain)
    );
}

#[test]
fn trig_claims_do_not_share_a_lane_with_algebra_limits_or_derivatives() {
    assert!(is_trig_claim("sin(pi/6) = 1/2"));
    assert!(is_relation("sin(pi/6) = 1/2"));
    assert!(!is_equation("sin(pi/6) = 1/2"));
    assert!(!is_identity("sin(x)"));
    assert_eq!(check_step("2x+6=14", "sin(pi/6) = 1/2"), Step::Right);
    assert_eq!(
        check_step("sin(pi/6) = 1/2", "2x=8"),
        Step::Unsupported(StepError::MixedForms)
    );
    assert_eq!(
        check_step("lim_{x->0} sin(x)/x = 1", "sin(pi/6) = 1/2"),
        Step::Unsupported(StepError::MixedForms)
    );
    assert_eq!(
        check_step("d/dx (sin(x)) = cos(x)", "sin(pi/6) = 1/2"),
        Step::Unsupported(StepError::MixedForms)
    );
}

#[test]
fn exponential_and_logarithmic_derivatives_keep_unary_negation() {
    for (right, wrong) in [
        ("d/dx (-e^x) = -e^x", "d/dx (-e^x) = e^x"),
        ("d/dx (-ln(x)) = -1/x", "d/dx (-ln(x)) = 1/x"),
        ("d/dx (-(e^x-x)) = 1-e^x", "d/dx (-(e^x-x)) = e^x-1"),
    ] {
        assert_eq!(check_step("", right), Step::Right, "{right}");
        assert!(matches!(check_step("", wrong), Step::Wrong { .. }), "{wrong}");
    }
}

#[test]
fn exponential_and_logarithmic_derivatives_are_exact_or_refused() {
    let right = |line: &str, domain: DerivativeDomain| {
        assert_eq!(
            derivative_claim(line),
            Ok(DerivativeCheck::Right { domain }),
            "{line}"
        );
    };
    right("d/dx (2^x) = 2^x ln(2)", DerivativeDomain::AllReals);
    right("d/dx (e^x) = e^x", DerivativeDomain::AllReals);
    right("d/dx (e^(2x)) = 2e^(2x)", DerivativeDomain::AllReals);
    right("d/dx (2^(3x)) = 3*2^(3x) ln(2)", DerivativeDomain::AllReals);
    right("d/dx (2^(x+1)) = 2*2^x ln(2)", DerivativeDomain::AllReals);
    right("d/dx (2^x * 3^x) = 6^x (ln(2)+ln(3))", DerivativeDomain::AllReals);
    right("d/dx (6^x) = 6^x ln(6)", DerivativeDomain::AllReals);
    right("d/dx (2^x * 3^x) = 6^x ln(6)", DerivativeDomain::AllReals);
    right("d/dx (6^x) = 2^x * 3^x ln(6)", DerivativeDomain::AllReals);
    right("d/dx (36^x) = 36^x ln(36)", DerivativeDomain::AllReals);
    right("d/dx (6^(2x)) = 2*6^(2x) ln(6)", DerivativeDomain::AllReals);
    right("d/dx (e^(x ln(6))) = 6^x ln(6)", DerivativeDomain::AllReals);
    right("d/dx (x*2^x) = 2^x + x*2^x ln(2)", DerivativeDomain::AllReals);
    right("d/dx (ln(x)) = 1/x", DerivativeDomain::Unlisted);
    right("d/dx (ln(x^2)) = 2/x", DerivativeDomain::Unlisted);
    right("d/dx (ln(2x)) = 1/x", DerivativeDomain::Unlisted);
    right("d/dx (log_2(x)) = 1/(x ln(2))", DerivativeDomain::Unlisted);
    right("d/dx (log_10(x)) = 1/(x ln(10))", DerivativeDomain::Unlisted);
    right("d/dx (x ln(x)) = ln(x) + 1", DerivativeDomain::Unlisted);
    right("d/dx (ln(x)^2) = 2 ln(x)/x", DerivativeDomain::Unlisted);
    right("d/dx (ln(x^2+1)) = 2x/(x^2+1)", DerivativeDomain::Unlisted);
    right("d/dx (ln(2)) = 0", DerivativeDomain::AllReals);
    right("d/dx (log_2(8)) = 0", DerivativeDomain::AllReals);
    right("d/dx (e^(x ln(2))) = 2^x ln(2)", DerivativeDomain::AllReals);

    assert!(matches!(
        derivative_claim("d/dx (2^x) = 2^x"),
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Symbolic { .. }
        })
    ));
    assert_eq!(
        derivative_claim("d/dx (e^(2x)) = e^(2x)"),
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Value {
                at: Rational::ZERO,
                actual: Rational::from_int(2),
                claimed: Rational::ONE,
            }
        })
    );
    assert!(matches!(
        derivative_claim("d/dx (2^x) = 3^x ln(2)"),
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Symbolic { .. }
        })
    ));
    assert!(matches!(
        derivative_claim("d/dx (2^x) = 2^x ln(4)"),
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Symbolic { .. }
        })
    ));
    assert_eq!(
        derivative_claim("d/dx (ln(x)) = 2/x"),
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Value {
                at: Rational::ONE,
                actual: Rational::ONE,
                claimed: Rational::from_int(2),
            }
        })
    );
    assert_eq!(
        derivative_claim("d/dx (ln(x)) = 1/x^2"),
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Value {
                at: Rational::from_int(2),
                actual: Rational::new(1, 2).unwrap(),
                claimed: Rational::new(1, 4).unwrap(),
            }
        })
    );
    assert_eq!(
        derivative_claim("d/dx (x ln(x)) = ln(x) + 2"),
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Value {
                at: Rational::ONE,
                actual: Rational::ONE,
                claimed: Rational::from_int(2),
            }
        })
    );
    assert_eq!(
        derivative_claim("d/dx (ln(x)) = 1/x + 0/(x-1)"),
        Ok(DerivativeCheck::undefined_at("1".into()))
    );
    // Undefined at `x = 1` too, but it is a different function everywhere.
    assert!(matches!(
        derivative_claim("d/dx (ln(x)) = 1/(x ln(x))"),
        Ok(DerivativeCheck::Wrong { evidence: DerivativeEvidence::Symbolic { .. } })
    ));
    assert_eq!(
        derivative_claim("d/dx (ln(x)) = 1/x + 0/ln(x-2)"),
        Ok(DerivativeCheck::undefined_at("1".into()))
    );
    assert_eq!(
        derivative_claim("d/dx (ln(x)) = 1/x + 0/(x^2-2)"),
        Err(StepError::UnprovenExpLogDomain)
    );
    assert!(matches!(
        derivative_claim("d/dx (2^(x^2)) = 2^(x^2) ln(2)"),
        Ok(DerivativeCheck::Wrong { .. })
    ));
    assert!(matches!(
        derivative_claim("d/dx (ln(ln(x))) = 1/(x ln(x))"),
        Ok(DerivativeCheck::Right { .. })
    ));
    assert_eq!(
        derivative_claim("d/dx (ln 2x) = ln(2)"),
        Err(StepError::DerivativeForm)
    );
    assert!(matches!(
        derivative_claim("d/dx (e^(x^2)) = 2x e^(x^2)"),
        Ok(DerivativeCheck::Right { .. })
    ));
    assert!(matches!(
        derivative_claim("d/dx (ln(2^x)) = ln(2)"),
        Ok(DerivativeCheck::Right { .. })
    ));
    assert!(matches!(
        derivative_claim("d/dx (ln(sin(x))) = cot(x)"),
        Ok(DerivativeCheck::Right { .. })
    ));
    assert_eq!(
        derivative_claim("d/dx (log_10(x)) = 1/x"),
        Err(StepError::UnprovenExpLog)
    );
    assert_eq!(
        derivative_claim("d/dx (6^x) = 6^x"),
        Err(StepError::UnprovenExpLog)
    );
    assert_eq!(
        derivative_claim("d/dx (6^x) = 6^x ln(2)"),
        Err(StepError::UnprovenExpLog)
    );
}

#[test]
fn exp_log_derivative_domains_are_checked_before_cancellation() {
    // Denominators that can never vanish, and a zeroth power on the body
    // side, keep their green verdicts.
    for line in [
        "d/dx (ln(x)) = 1/x",
        "d/dx (ln(x)) = 1/x + 0/(x^2+1)",
        "d/dx (ln(x)) = e^x/(x*e^x)",
        "d/dx ((ln(x))^0) = 0",
    ] {
        assert_eq!(
            derivative_claim(line),
            Ok(DerivativeCheck::Right {
                domain: DerivativeDomain::Unlisted
            }),
            "{line}"
        );
    }
    // Each written side simplifies symbolically to `1/x`, but it is
    // undefined at `x = 1`, where `ln(x)` and its derivative are defined:
    // `ln(1) = 0` in a denominator, a zero numerator, and a zeroth power
    // of zero are all disallowed there.
    for line in [
        "d/dx (ln(x)) = ln(x)/(x*ln(x))",
        "d/dx (ln(x)) = 1/x + 0/ln(x)",
        "d/dx (ln(x)) = (ln(x))^0/x",
        "d/dx (ln(x)) = 1/x + 0/(x*ln(x))",
    ] {
        assert_eq!(
            derivative_claim(line),
            Ok(DerivativeCheck::undefined_at("1".into())),
            "{line}"
        );
    }
    // The zero of `1 + ln(x)` is at `x = 1/e`, which no rational point
    // can name, so the narrower written domain cannot be proven or
    // refuted exactly and the line stays grey.
    assert_eq!(
        derivative_claim("d/dx (ln(x)) = (1+ln(x))^0/x"),
        Err(StepError::UnprovenExpLogDomain)
    );
    // A nested denominator vanishing only at `√2` is likewise grey: the
    // written side is undefined there while `ln(x)` is defined, but no
    // rational point can witness it.
    assert_eq!(
        derivative_claim("d/dx (ln(x)) = 1/x + 0/(e^x/(x^2-2))"),
        Err(StepError::UnprovenExpLogDomain)
    );
}

#[test]
fn exact_unit_conversions_are_checked_and_unsupported_units_stay_grey() {
    let right = |line: &str| {
        assert_eq!(unit_claim(line), Ok(UnitCheck::Right), "{line}");
    };
    right("100 cm = 1 m");
    right("1 m = 100 cm");
    right("1 m^2 = 10000 cm^2");
    right("1 m^(2) = 10000 cm^(2)");
    right("1 L = 1000 cm^3");
    right("1 mL = 1 cm^3");
    right("1 m^3 = 1000 L");
    right("1 kg = 1000 g");
    right("1 h = 60 min");
    right("1 min = 60 s");
    right("36 km/h = 10 m/s");
    right("1 m/s = 3.6 km/h");
    right("2 m + 3 m = 5 m");
    right("2 m * 3 m = 6 m^2");
    right("10 m / 2 s = 5 m/s");
    right("1 m - 100 cm = 0 m");

    assert!(matches!(
        unit_claim("100 cm = 2 m"),
        Ok(UnitCheck::Wrong { .. })
    ));
    assert!(matches!(
        unit_claim("1 m = 1 s"),
        Ok(UnitCheck::Wrong { .. })
    ));
    assert!(matches!(
        unit_claim("1 m + 1 s = 2 m"),
        Ok(UnitCheck::Wrong { .. })
    ));
    assert_eq!(unit_claim("1 m = 1"), Err(StepError::UnitForm));
    assert_eq!(unit_claim("2m = 10"), Err(StepError::UnitForm));

    assert_eq!(
        unit_claim("1 m = 1 furlong"),
        Err(StepError::UnsupportedUnit)
    );
    assert_eq!(
        unit_claim("1 m^2.5 = 1 m^2"),
        Err(StepError::UnitForm)
    );
    assert_eq!(unit_claim("0 °C = 32 °F"), Ok(UnitCheck::Right));
    // Parenthesis nesting far past any written quantity stays grey.
    let deep = format!("{}1 m{} = 100 cm", "(".repeat(5_000), ")".repeat(5_000));
    assert_eq!(unit_claim(&deep), Err(StepError::UnitForm));
    assert!(is_unit_claim("100 cm = 1 m"));
    assert!(!is_unit_claim("1 m = 1"));
    assert!(!is_unit_claim("m = 2"));
    assert!(!is_unit_claim("x = 2 m"));
    assert!(!is_unit_claim("2m = 10"));
    assert!(!is_unit_claim("1m = 1s"));
    assert!(!is_unit_claim("2x = 10"));
    assert!(!is_unit_claim("2^x = 8"));
}

#[test]
fn customary_units_and_temperatures_are_checked_exactly() {
    let right = |line: &str| {
        assert_eq!(unit_claim(line), Ok(UnitCheck::Right), "{line}");
    };
    // Length: 1 in = 2.54 cm, 1 ft = 12 in, 1 yd = 3 ft, 1 mi = 5280 ft.
    right("5 ft = 60 in");
    right("1 yd = 3 ft");
    right("1 mi = 5280 ft");
    right("1 in = 2.54 cm");
    right("1 mi = 1.609344 km");
    right("3 feet = 36 inches");
    // Mass: 1 lb = 0.45359237 kg and 1 oz = 1/16 lb.
    right("1 lb = 16 oz");
    right("1 lb = 0.45359237 kg");
    right("2 pounds = 32 ounces");
    // US liquid volume: 1 gal = 4 qt = 8 pt = 16 cup = 128 fl oz, and
    // 1 fl oz = 29.5735295625 mL.
    right("1 gal = 4 qt");
    right("1 gal = 8 pt");
    right("1 gal = 16 cup");
    right("1 gal = 128 fl oz");
    right("1 cup = 8 fl oz");
    right("1 fl oz = 29.5735295625 mL");
    right("1 fluid ounce = 29.5735295625 mL");

    assert!(matches!(
        unit_claim("5 ft = 50 in"),
        Ok(UnitCheck::Wrong { .. })
    ));
    assert!(matches!(
        unit_claim("1 lb = 15 oz"),
        Ok(UnitCheck::Wrong { .. })
    ));
    // A metric-customary mix has equal dimensions, so a wrong value is red.
    assert!(matches!(
        unit_claim("5 ft = 2 m"),
        Ok(UnitCheck::Wrong { .. })
    ));
    // Mass and volume need a density the claim does not give.
    assert_eq!(unit_claim("1 kg = 1 L"), Err(StepError::UnsupportedUnit));
    assert_eq!(unit_claim("1 lb = 1 gal"), Err(StepError::UnsupportedUnit));

    // Temperature offsets are separate from the scale: K = C + 273.15 and
    // K = (F + 459.67) * 5/9, all exact.
    right("100 °C = 212 °F");
    right("100°C = 212°F");
    right("32 °F = 0 °C");
    right("0 °C = 273.15 K");
    right("212 °F = 373.15 K");
    right("-40 °C = -40 °F");
    assert!(matches!(
        unit_claim("100 °C = 32 °F"),
        Ok(UnitCheck::Wrong { .. })
    ));
    assert!(matches!(
        unit_claim("32 °F = 100 °C"),
        Ok(UnitCheck::Wrong { .. })
    ));
    // Affine quantities do not multiply; that form stays grey.
    assert_eq!(unit_claim("2 °C * 3 = 6 °C"), Err(StepError::UnitForm));
    // A two-word fluid ounce needs its space; `1fl` is still a glued unit.
    assert!(is_unit_claim("1 fl oz = 5 mL"));
    assert!(!is_unit_claim("1fl oz = 5 mL"));
}

#[test]
fn unsupported_polynomials_fail_closed() {
    assert_eq!(canonical("1/x"), Err(CanonError::DivisorHasVariable));
    assert_eq!(
        canonical("(x+1)/(x-1)"),
        Err(CanonError::DivisorHasVariable)
    );
    assert_eq!(canonical("x/(x-x)"), Err(CanonError::ZeroDivisor));
    assert_eq!(canonical("x^-1"), Err(CanonError::NegativePower));
    assert_eq!(canonical("x^25"), Err(CanonError::DegreeTooLarge));
    assert_eq!(canonical("x^65"), Err(CanonError::PowerTooLarge));
    assert_eq!(canonical("2^200"), Err(CanonError::Overflow));
    assert_eq!(canonical("0^-1"), Err(CanonError::ZeroDivisor));
    assert_eq!(
        equivalent(&parse("1/x").unwrap(), &parse("x^-1").unwrap()),
        Err(CanonError::DivisorHasVariable)
    );
}

#[test]
fn givens_check_values_compositions_and_keep_grey_cases_grey() {
    let scope = GivenScope::new(&[
        "given f(x) = x^2 + 1",
        "given g(x) = x + 1",
        "given r(x) = 1/x",
    ]);
    assert_eq!(scope.check("f(2) = 5"), Ok(Step::Right));
    assert_eq!(scope.check("f(g(2)) = 10"), Ok(Step::Right));
    assert_eq!(scope.check("f(g(x)) = x^2 + 2x + 2"), Ok(Step::Right));
    assert_eq!(scope.check("f(f(2)) = 26"), Ok(Step::Right));
    assert_eq!(scope.check("f(f(x)) = (x^2 + 1)^2 + 1"), Ok(Step::Right));
    assert!(matches!(scope.check("f(f(2)) = 25"), Ok(Step::Wrong { .. })));
    assert_eq!(scope.check("r(2) = 1/2"), Ok(Step::Right));
    assert!(matches!(
        scope.check("f(g(x)) = x^2 + 1"),
        Ok(Step::Wrong { .. })
    ));
    // A value at a pole is not a red: the expression has no value there.
    assert_eq!(
        scope.check("r(0) = 1"),
        Err(StepError::Parse(ParseError::DivisionByZero))
    );
    // A single call on both sides is an equation to solve, not an identity.
    assert_eq!(scope.check("f(x) = x"), Err(StepError::UnsupportedGiven));
    assert_eq!(
        scope.check("f(x) = x^2 + 1"),
        Err(StepError::UnsupportedGiven)
    );
    // A call with no definition in this box is unknown, never borrowed.
    assert_eq!(scope.check("h(2) = 5"), Err(StepError::UnknownGiven));
    assert_eq!(
        GivenScope::default().check("f(2) = 5"),
        Err(StepError::UnknownGiven)
    );
    // A proposed answer is not a definition.
    let answers = GivenScope::new(&["f(x) = x^2", "f(2) = 4"]);
    assert!(!answers.is_definition(0));
    assert_eq!(answers.check("f(2) = 4"), Err(StepError::UnknownGiven));
}

#[test]
fn givens_refuse_conflicts_cycles_malformed_and_inexact_definitions() {
    let conflict = GivenScope::new(&["given f(x) = x^2", "given f(x) = x^3"]);
    assert_eq!(conflict.definition_error(0), Some(StepError::ConflictingGiven));
    assert_eq!(conflict.definition_error(1), Some(StepError::ConflictingGiven));
    assert_eq!(
        conflict.check("f(2) = 4"),
        Err(StepError::ConflictingGiven)
    );

    let cycle = GivenScope::new(&["given f(x) = g(x)", "given g(x) = f(x)"]);
    assert_eq!(cycle.definition_error(0), Some(StepError::CircularGiven));
    assert_eq!(cycle.definition_error(1), Some(StepError::CircularGiven));

    for bad in ["given f(2) = 3", "given f(e) = e", "given f(x) ="] {
        let scope = GivenScope::new(&[bad]);
        assert!(scope.is_definition(0), "{bad}");
        assert_eq!(scope.definition_error(0), Some(StepError::GivenForm), "{bad}");
    }
    for inexact in ["given f(x) = sqrt(x)", "given f(x) = sin(x)"] {
        let scope = GivenScope::new(&[inexact]);
        assert_eq!(
            scope.definition_error(0),
            Some(StepError::UnsupportedGiven),
            "{inexact}"
        );
    }
    assert!(is_definition_line("given f(x) = x^2"));
    assert!(!is_definition_line("givenchy = 1"));
    assert!(is_given_claim("f(2) = 5"));
    assert!(!is_given_claim("sin(x) = 1"));
}

#[test]
fn givens_check_restricted_values_and_inverses_exactly() {
    let scope = GivenScope::new(&["given f(x) = x^2, x >= 0"]);
    assert_eq!(scope.check("f(3) = 9"), Ok(Step::Right));
    assert_eq!(scope.check("f^-1(9) = 3"), Ok(Step::Right));
    // A point outside the written branch has no value at all, so both a
    // value claim and an inverse claim there are red with that exact point.
    for line in ["f(-3) = 9", "f^-1(9) = -3"] {
        let Ok(Step::Wrong { counterexample }) = scope.check(line) else {
            panic!("{line} must be red");
        };
        assert_eq!(counterexample.domain_point(), Some(Rational::from_int(-3)));
    }
    // A wrong inverse value is red with the exact body value and the written
    // argument.
    assert_eq!(
        scope.check("f^-1(9) = 4"),
        Ok(Step::Wrong {
            counterexample: Counterexample::numbers(
                Rational::from_int(16),
                Rational::from_int(9)
            ),
        })
    );
    // A strict branch below zero proves the other branch, and a non-strict
    // branch above a point does too.
    let below = GivenScope::new(&["given g(x) = x^2, x < 0"]);
    assert_eq!(below.check("g^-1(4) = -2"), Ok(Step::Right));
    assert!(matches!(below.check("g^-1(4) = 2"), Ok(Step::Wrong { .. })));
    let capped = GivenScope::new(&["given c(x) = x^2, x <= 0"]);
    assert_eq!(capped.check("c^-1(1) = -1"), Ok(Step::Right));
    assert!(matches!(capped.check("c^-1(1) = 1"), Ok(Step::Wrong { .. })));
    // A branch that reaches past the vertex keeps both branches.
    assert_eq!(
        GivenScope::new(&["given c(x) = x^2, x <= 2"]).check("c^-1(1) = -1"),
        Err(StepError::UnsupportedGiven)
    );
    // The vertex exactly on the bound is still one branch, and a negative
    // leading coefficient does not change the rule.
    assert_eq!(
        GivenScope::new(&["given v(x) = x^2 + 2x, x >= -1"]).check("v^-1(0) = 0"),
        Ok(Step::Right)
    );
    assert_eq!(
        GivenScope::new(&["given w(x) = -x^2, x >= 0"]).check("w^-1(-4) = 2"),
        Ok(Step::Right)
    );
    // A linear body is one-to-one without any branch, in both spellings.
    let line = GivenScope::new(&["given m(x) = 2x + 1"]);
    assert_eq!(line.check("m^-1(7) = 3"), Ok(Step::Right));
    assert_eq!(line.check("m^(-1)(7) = 3"), Ok(Step::Right));
    // A multi-byte character in the body must not shift the branch cut.
    let squared = GivenScope::new(&["given s(x) = x², x >= 0"]);
    assert_eq!(squared.definition_error(0), None);
    assert_eq!(squared.check("s^-1(9) = 3"), Ok(Step::Right));
    // A non-strict branch admits its own endpoint; a strict one does not.
    assert_eq!(
        GivenScope::new(&["given h(x) = x^2, x >= 0"]).check("h^-1(0) = 0"),
        Ok(Step::Right)
    );
    let strict = GivenScope::new(&["given h(x) = x^2, x > 0"]);
    assert_eq!(
        strict.check("h^-1(0) = 0"),
        Ok(Step::Wrong {
            counterexample: Counterexample::domain(Rational::ZERO)
        })
    );
}

#[test]
fn unproven_given_inverses_and_branches_stay_grey() {
    for (lines, line) in [
        // A quadratic without a written branch has two branches.
        (&["given h(x) = x^2"][..], "h^-1(4) = 2"),
        // The written branch contains the vertex, so the body is not
        // one-to-one on it.
        (&["given f(x) = x^2, x >= -1"][..], "f^-1(4) = 2"),
        // A body this slice cannot prove one-to-one.
        (&["given f(x) = 1/x, x > 0"][..], "f^-1(2) = 1/2"),
        (&["given f(x) = x^3"][..], "f^-1(8) = 2"),
        (&["given f(x) = 5"][..], "f^-1(5) = 1"),
        // A variable or nested argument is not an exact point.
        (&["given f(x) = x^2, x >= 0"][..], "f^-1(x) = 2"),
        (&["given f(x) = x^2, x >= 0"][..], "f^-1(f(2)) = 2"),
    ] {
        assert_eq!(
            GivenScope::new(lines).check(line),
            Err(StepError::UnsupportedGiven),
            "{line}"
        );
    }
    // A restricted name inside a composite claim is still bound by its branch,
    // so a value there is red with that exact point, not green by evaluation.
    let scope = GivenScope::new(&["given f(x) = x^2, x >= 0"]);
    for line in [
        "2*f(-3) = 18",
        "1 + f(-3) = 10",
        "f(2)*f(-2) = 16",
        "18 = 2*f(-3)",
    ] {
        let Ok(Step::Wrong { counterexample }) = scope.check(line) else {
            panic!("{line} must be red");
        };
        assert!(counterexample.domain_point().is_some(), "{line}");
    }
    assert_eq!(scope.check("2*f(3) = 18"), Ok(Step::Right));
    assert_eq!(scope.check("f(1/2) = 1/4"), Ok(Step::Right));
    // A restricted call whose argument is not one exact point stays grey.
    let nested_scope = GivenScope::new(&["given f(x) = x^2, x >= 0", "given g(x) = x - 3"]);
    assert_eq!(
        nested_scope.check("f(g(2)) = 1"),
        Err(StepError::UnsupportedGiven)
    );
    // An inverse call is read by its own path, not as a restricted argument.
    assert_eq!(scope.check("f^(-1)(9) = 3"), Ok(Step::Right));
    // A half-written line is not a claim, so it stays grey, not red.
    for line in ["f(-3)", "2*f(-3)", "f(-3) =", "= f(-3)"] {
        assert_eq!(scope.check(line), Err(StepError::GivenForm), "{line}");
    }
    // The wide comparison signs spell a branch the same way.
    assert_eq!(scope.check("2*f(-3) = 18"), Ok(Step::Wrong {
        counterexample: Counterexample::domain(Rational::from_int(-3)),
    }));
    let wide = GivenScope::new(&["given f(x) = x^2, x ≥ 0"]);
    assert_eq!(wide.definition_error(0), None);
    assert_eq!(wide.check("f^-1(9) = 3"), Ok(Step::Right));
    // A definition that calls a restricted name is limited by that name's
    // branch, so a claim about it stays grey instead of green.
    let alias = GivenScope::new(&["given f(x) = x^2, x >= 0", "given g(x) = f(x)"]);
    assert_eq!(alias.definition_error(1), None);
    for line in ["g(-3) = 9", "g(2) = 4", "g^-1(9) = 3"] {
        assert_eq!(
            alias.check(line),
            Err(StepError::UnsupportedGiven),
            "{line}"
        );
    }
    assert_eq!(alias.check("2*g(2) = 8"), Err(StepError::UnsupportedGiven));
    let line_alias = GivenScope::new(&["given m(x) = 2x + 1, x >= 0", "given n(x) = m(x)"]);
    for line in ["n(-3) = -5", "n^-1(-5) = -3", "2*n(2) = 10"] {
        assert_eq!(
            line_alias.check(line),
            Err(StepError::UnsupportedGiven),
            "{line}"
        );
    }
    // An inverse claim without a definition in its box is unknown.
    assert_eq!(
        GivenScope::default().check("f^-1(2) = 1"),
        Err(StepError::UnknownGiven)
    );
    // A branch that is not an exact relation in x refuses the definition, so
    // its dependents stay grey too.
    let malformed = GivenScope::new(&["given f(x) = x^2, y >= 0"]);
    assert_eq!(malformed.definition_error(0), Some(StepError::GivenForm));
    assert_eq!(malformed.check("f(2) = 4"), Err(StepError::UnknownGiven));
    // Two different branches for one name conflict, and a dependent line
    // stays grey rather than taking a colour from either branch.
    let conflicting = GivenScope::new(&["given f(x) = x^2, x >= 0", "given f(x) = x^2, x < 0"]);
    assert_eq!(
        conflicting.definition_error(1),
        Some(StepError::ConflictingGiven)
    );
    for line in ["f(2) = 4", "f(-3) = 9", "f^-1(9) = 3"] {
        assert_eq!(
            conflicting.check(line),
            Err(StepError::ConflictingGiven),
            "{line}"
        );
    }
    // The same branch written twice is one definition.
    let repeated = GivenScope::new(&["given f(x) = x^2, x >= 0", "given f(x) = x^2, x >= 0"]);
    assert_eq!(repeated.definition_error(1), None);
    assert_eq!(repeated.check("f^-1(9) = 3"), Ok(Step::Right));
    // The inverse shape belongs to this lane, and the bare variable does not.
    assert!(is_given_claim("f^-1(9) = 3"));
    assert!(is_given_claim("f^(-1)(9) = 3"));
    assert!(!is_given_claim("x^-1 = 2"));
}

#[test]
fn givens_check_symbolic_arithmetic_on_the_written_domain() {
    let scope = GivenScope::new(&["given f(x) = x^2", "given g(x) = 2x"]);
    for line in [
        "f(x) + g(x) = x^2 + 2x",
        "x^2 + 2x = f(x) + g(x)",
        "f(x) - g(x) = x^2 - 2x",
        "f(x)*g(x) = 2x^3",
        "2*f(x) = 2x^2",
        "f(x) + g(x) = g(x) + f(x)",
        "f(x)^2 = x^4",
        // A numeric point in arithmetic is still an exact value claim.
        "f(2) + g(2) = 8",
    ] {
        assert_eq!(scope.check(line), Ok(Step::Right), "{line}");
    }
    // A wrong sum is red with the exact point where the values differ.
    assert_eq!(
        scope.check("f(x) + g(x) = x^2 + 2x + 1"),
        Ok(Step::Wrong {
            counterexample: Counterexample::identity(Rational::ZERO),
        })
    );
    for line in ["f(x) - g(x) = x^2 + 2x", "f(x)*g(x) = 2x^2"] {
        let Ok(Step::Wrong { counterexample }) = scope.check(line) else {
            panic!("{line} must be red");
        };
        assert!(counterexample.is_identity(), "{line}");
    }
    // A bare single call is still an equation to solve, brackets included,
    // even when the other side is the same function written out.
    for line in ["f(x) = x^2", "(f(x)) = x^2", "f(x) = g(x)"] {
        assert_eq!(
            scope.check(line),
            Err(StepError::UnsupportedGiven),
            "{line}"
        );
    }
    assert_eq!(
        scope.check("f(x) + h(x) = x^2 + 2x"),
        Err(StepError::UnknownGiven)
    );
    assert_eq!(
        scope.check("f(x) + sin(x) = x^2 + sin(x)"),
        Err(StepError::UnsupportedGiven)
    );
    // An inverse call inside arithmetic is not an atom this lane judges.
    let linear = GivenScope::new(&["given m(x) = 2x + 1"]);
    assert!(matches!(
        linear.check("m^-1(x) + m^-1(x) = x - 1"),
        Err(StepError::Parse(_))
    ));
    // A quotient keeps the exclusions of both functions: dropping the
    // divisor's zero is red with that exact point, never green.
    let quotient = GivenScope::new(&["given f(x) = x^2 - 1", "given g(x) = x - 1"]);
    assert_eq!(
        scope.check("f(x)/g(x) = x/2"),
        Ok(Step::Wrong {
            counterexample: Counterexample::hole(Rational::ZERO),
        })
    );
    assert_eq!(
        quotient.check("f(x)/g(x) = (x^2 - 1)/(x - 1)"),
        Ok(Step::Right)
    );
    assert_eq!(
        quotient.check("f(x)/g(x) = x + 1"),
        Ok(Step::Wrong {
            counterexample: Counterexample::hole(Rational::ONE),
        })
    );
    // A product keeps a definition's denominator exclusion the same way.
    let product = GivenScope::new(&["given f(x) = x - 1", "given g(x) = (x + 1)/(x - 1)"]);
    assert_eq!(
        product.check("f(x)*g(x) = x + 1"),
        Ok(Step::Wrong {
            counterexample: Counterexample::hole(Rational::ONE),
        })
    );
    // Dividing by a function that is identically zero has no verdict.
    let zero = GivenScope::new(&["given f(x) = x^2", "given g(x) = 0"]);
    assert!(matches!(
        zero.check("f(x)/g(x) = x^2"),
        Err(StepError::Parse(_) | StepError::Canon(_))
    ));
    // The written branch restricts point claims, not this identity, which
    // is the composition rule; a definition calling a restricted name is
    // still grey here.
    let branched = GivenScope::new(&["given f(x) = x^2, x >= 0", "given g(x) = 2x"]);
    assert_eq!(branched.check("f(x) + g(x) = x^2 + 2x"), Ok(Step::Right));
    let alias = GivenScope::new(&["given f(x) = x^2, x >= 0", "given g(x) = f(x)"]);
    assert_eq!(
        alias.check("g(x) + g(x) = 2x^2"),
        Err(StepError::UnsupportedGiven)
    );
    let conflicting = GivenScope::new(&["given f(x) = x^2", "given f(x) = x^3"]);
    assert_eq!(
        conflicting.check("f(x) + f(x) = 2x^2"),
        Err(StepError::ConflictingGiven)
    );
    let cycle = GivenScope::new(&["given f(x) = g(x)", "given g(x) = f(x)"]);
    assert_eq!(
        cycle.check("f(x) + g(x) = 2x"),
        Err(StepError::CircularGiven)
    );
}

#[test]
fn givens_check_symbolic_inverses_only_when_proven() {
    // A linear body is one-to-one with or without a branch, in either
    // spelling and on either side of the claim.
    for lines in [
        &["given m(x) = 2x + 1"][..],
        &["given m(x) = 2x + 1, x >= 0"][..],
    ] {
        let scope = GivenScope::new(lines);
        for line in [
            "m^-1(x) = (x - 1)/2",
            "m^(-1)(x) = (x - 1)/2",
            "(x - 1)/2 = m^-1(x)",
        ] {
            assert_eq!(scope.check(line), Ok(Step::Right), "{line}");
        }
        // A provably wrong inverse expression is red with the exact point
        // where a composition differs from x.
        assert_eq!(
            scope.check("m^-1(x) = (x + 1)/2"),
            Ok(Step::Wrong {
                counterexample: Counterexample::identity(Rational::ZERO),
            })
        );
    }
    // Without a proven one-to-one branch, or outside the polynomial slice,
    // the claim stays grey even when the expression looks plausible.
    for (lines, line) in [
        (&["given h(x) = x^2"][..], "h^-1(x) = x"),
        (&["given f(x) = x^2, x >= -1"][..], "f^-1(x) = x"),
        (&["given f(x) = x^3"][..], "f^-1(x) = x"),
        (&["given f(x) = 5"][..], "f^-1(x) = x"),
        (&["given f(x) = 1/x, x > 0"][..], "f^-1(x) = x"),
        (&["given f(x) = x^2, x >= 0"][..], "f^-1(x) = sqrt(x)"),
        (&["given m(x) = 2x + 1"][..], "m^-1(x) = 3"),
        (&["given m(x) = 2x + 1"][..], "m^-1(2x) = x"),
        (&["given m(x) = 2x + 1"][..], "m^-1(m(x)) = x"),
        (&["given m(x) = 2x + 1"][..], "m^-1(x) = m^-1(x)"),
    ] {
        assert_eq!(
            GivenScope::new(lines).check(line),
            Err(StepError::UnsupportedGiven),
            "{line}"
        );
    }
    assert_eq!(
        GivenScope::default().check("f^-1(x) = (x - 1)/2"),
        Err(StepError::UnknownGiven)
    );
    let conflicting = GivenScope::new(&["given f(x) = 2x + 1", "given f(x) = 2x + 3"]);
    assert_eq!(
        conflicting.check("f^-1(x) = (x - 1)/2"),
        Err(StepError::ConflictingGiven)
    );
    // A definition that calls a restricted name cannot be inverted here.
    let alias = GivenScope::new(&["given f(x) = x^2, x >= 0", "given g(x) = f(x)"]);
    assert_eq!(alias.check("g^-1(x) = x"), Err(StepError::UnsupportedGiven));
    assert!(is_given_claim("f(x) + g(x) = x^2 + 2x"));
    assert!(is_given_claim("f^-1(x) = (x - 1)/2"));
}

#[test]
fn givens_refuse_oversized_substitution_before_building_it() {
    // Thousands of `x`s times a long argument is refused on the estimated
    // substituted length, before the product text is built.
    let body = format!("given f(x) = {}x", "x+".repeat(2_000));
    let argument = format!("{}1", "1+".repeat(2_000));
    let scope = GivenScope::new(&[&body]);
    assert_eq!(
        scope.check(&format!("f({argument}) = 1")),
        Err(StepError::GivenForm)
    );
}

#[test]
fn probability_models_check_moments_exactly() {
    let bernoulli = ProbabilityScope::new(&["B ~ Bernoulli(1/3)"]);
    assert_eq!(bernoulli.check("E[B] = 1/3"), Ok(ProbabilityCheck::Right));
    assert_eq!(bernoulli.check("E[B] = p"), Ok(ProbabilityCheck::Right));
    assert_eq!(
        bernoulli.check("E[B] = 2/3"),
        Ok(ProbabilityCheck::Wrong {
            evidence: ProbabilityEvidence::Values {
                actual: Rational::new(1, 3).unwrap(),
                claimed: Rational::new(2, 3).unwrap(),
            }
        })
    );
    for formula in ["Var(B) = p*(1-p)", "Var(B) = p*q", "Var(B) = p - p^2"] {
        assert_eq!(bernoulli.check(formula), Ok(ProbabilityCheck::Right), "{formula}");
    }
    assert_eq!(
        bernoulli.check("Var(B) = 1/3"),
        Ok(ProbabilityCheck::Wrong {
            evidence: ProbabilityEvidence::Values {
                actual: Rational::new(2, 9).unwrap(),
                claimed: Rational::new(1, 3).unwrap(),
            }
        })
    );
    // Bernoulli has no trial count, so an `n` formula is unreadable here.
    assert_eq!(
        bernoulli.check("E[B] = n*p"),
        Err(StepError::UnsupportedProbability)
    );

    let binomial = ProbabilityScope::new(&["X ~ Binomial(10, 1/2)"]);
    assert_eq!(binomial.check("E[X] = 5"), Ok(ProbabilityCheck::Right));
    assert_eq!(binomial.check("E(X) = np"), Ok(ProbabilityCheck::Right));
    assert_eq!(binomial.check("Var(X) = 5/2"), Ok(ProbabilityCheck::Right));
    for formula in ["Var(X) = npq", "Var(X) = np(1-p)", "Var(X) = np - np^2"] {
        assert_eq!(binomial.check(formula), Ok(ProbabilityCheck::Right), "{formula}");
    }
    // At p = 1/2 the wrong formula `n*q` has the same value as the mean,
    // but as a formula in p it is not the mean: exact formula evidence.
    assert_eq!(
        binomial.check("E[X] = n*q"),
        Ok(ProbabilityCheck::Wrong {
            evidence: ProbabilityEvidence::Formula {
                expected: "np".to_string(),
                claimed: "n*q".to_string(),
            }
        })
    );
    assert!(matches!(
        binomial.check("Var(X) = pq"),
        Ok(ProbabilityCheck::Wrong {
            evidence: ProbabilityEvidence::Values { .. }
        })
    ));
    // A percent probability is still an exact rational.
    let percent = ProbabilityScope::new(&["X ~ Binomial(4, 50%)"]);
    assert_eq!(percent.check("E[X] = 2"), Ok(ProbabilityCheck::Right));
}

#[test]
fn probability_models_check_mass_and_cumulative_events_exactly() {
    let scope = ProbabilityScope::new(&["X ~ Binomial(10, 1/2)"]);
    for line in [
        "P(X = 2) = 45/1024",
        "P(X = 2) = binom(10, 2)*(1/2)^2*(1/2)^8",
        "P(X = 2) = binom(n, 2)*p^2*(1-p)^(n-2)",
        "P(X <= 1) = 11/1024",
        "P(X < 1) = 1/1024",
        "P(X >= 9) = 11/1024",
        "P(X > 9) = 1/1024",
        "P(X >= 1) = 1023/1024",
        "P(X >= 1) = 1 - P(X = 0)",
        "P(X <= 8) = 1 - P(X >= 9)",
        "P(X <= 1) = binom(n, 0)*(1-p)^n + binom(n, 1)*p*(1-p)^(n-1)",
        "P(X = 11) = 0",
        "P(X < 0) = 0",
        "P(X >= 0) = 1",
    ] {
        assert_eq!(scope.check(line), Ok(ProbabilityCheck::Right), "{line}");
    }
    assert_eq!(
        scope.check("P(X = 2) = binom(10, 3)*(1/2)^2*(1/2)^8"),
        Ok(ProbabilityCheck::Wrong {
            evidence: ProbabilityEvidence::Values {
                actual: Rational::new(45, 1024).unwrap(),
                claimed: Rational::new(15, 128).unwrap(),
            }
        })
    );
    assert_eq!(
        scope.check("P(X <= 1) = 5/512"),
        Ok(ProbabilityCheck::Wrong {
            evidence: ProbabilityEvidence::Values {
                actual: Rational::new(11, 1024).unwrap(),
                claimed: Rational::new(5, 512).unwrap(),
            }
        })
    );
    // Swapped powers agree numerically at p = 1/2 but are the wrong mass
    // formula in p, so the exact formula evidence makes the line red.
    assert!(matches!(
        scope.check("P(X = 2) = binom(n, 2)*p^8*(1-p)^2"),
        Ok(ProbabilityCheck::Wrong {
            evidence: ProbabilityEvidence::Formula { .. }
        })
    ));
    assert!(matches!(
        scope.check("P(X <= 1) = binom(n, 0)*p^n + binom(n, 1)*(1-p)*p^(n-1)"),
        Ok(ProbabilityCheck::Wrong {
            evidence: ProbabilityEvidence::Formula { .. }
        })
    ));

    let bernoulli = ProbabilityScope::new(&["B ~ Bernoulli(1/2)"]);
    assert_eq!(bernoulli.check("P(B = 1) = p"), Ok(ProbabilityCheck::Right));
    assert_eq!(bernoulli.check("P(B = 0) = 1-p"), Ok(ProbabilityCheck::Right));
    assert_eq!(bernoulli.check("P(B >= 1) = p"), Ok(ProbabilityCheck::Right));
    assert!(matches!(
        bernoulli.check("P(B = 1) = q"),
        Ok(ProbabilityCheck::Wrong {
            evidence: ProbabilityEvidence::Formula { .. }
        })
    ));
}

#[test]
fn probability_edges_zero_and_one_are_exact() {
    let zero = ProbabilityScope::new(&["X ~ Binomial(5, 0)"]);
    for line in ["E[X] = 0", "Var(X) = 0", "P(X = 0) = 1", "P(X >= 1) = 0"] {
        assert_eq!(zero.check(line), Ok(ProbabilityCheck::Right), "{line}");
    }
    assert!(matches!(
        zero.check("P(X = 0) = 0"),
        Ok(ProbabilityCheck::Wrong {
            evidence: ProbabilityEvidence::Values {
                actual,
                claimed
            }
        }) if actual == Rational::ONE && claimed == Rational::ZERO
    ));

    let one = ProbabilityScope::new(&["X ~ Binomial(5, 1)"]);
    for line in ["E[X] = 5", "Var(X) = 0", "P(X = 5) = 1", "P(X < 5) = 0"] {
        assert_eq!(one.check(line), Ok(ProbabilityCheck::Right), "{line}");
    }
}

#[test]
fn probability_scope_refuses_conflicts_missing_and_unreadable_models() {
    let conflict = ProbabilityScope::new(&[
        "X ~ Binomial(10, 1/2)",
        "X ~ Binomial(9, 1/2)",
    ]);
    assert_eq!(conflict.model_error(0), Some(StepError::ConflictingProbability));
    assert_eq!(conflict.model_error(1), Some(StepError::ConflictingProbability));
    assert_eq!(
        conflict.check("E[X] = 5"),
        Err(StepError::ConflictingProbability)
    );

    // Repeating the identical model is not a conflict, and a model may be
    // written after its use in the same box.
    let repeated = ProbabilityScope::new(&[
        "E[X] = 5",
        "X ~ Binomial(10, 1/2)",
        "X ~ Binomial(10, 1/2)",
    ]);
    assert_eq!(repeated.model_error(1), None);
    assert_eq!(repeated.model_error(2), None);
    assert_eq!(repeated.check("E[X] = 5"), Ok(ProbabilityCheck::Right));

    // A proposed answer never becomes a model.
    let answers = ProbabilityScope::new(&["E[X] = 5"]);
    assert!(!answers.is_model(0));
    assert_eq!(answers.check("E[X] = 5"), Err(StepError::UnknownProbability));
    assert_eq!(
        ProbabilityScope::default().check("P(X = 2) = 1/2"),
        Err(StepError::UnknownProbability)
    );

    for (line, error) in [
        ("X ~ Binomial(10, 3/2)", StepError::ProbabilityRange),
        ("X ~ Binomial(5/2, 1/2)", StepError::ProbabilityRange),
        ("X ~ Binomial(-1, 1/2)", StepError::ProbabilityRange),
        ("X ~ Binomial(65, 1/2)", StepError::ProbabilityRange),
        ("X ~ Binomial(10)", StepError::ProbabilityForm),
        ("X ~ Bernoulli(1/2, 1/3)", StepError::ProbabilityForm),
        ("X ~ Binomial(10, y)", StepError::UnsupportedProbability),
    ] {
        let scope = ProbabilityScope::new(&[line]);
        assert!(scope.is_model(0), "{line}");
        assert_eq!(scope.model_error(0), Some(error), "{line}");
        assert_eq!(scope.check("E[X] = 5"), Err(error), "{line}");
    }
}

#[test]
fn probability_claims_refuse_unreadable_expressions_and_overflow_stays_grey() {
    let scope = ProbabilityScope::new(&["X ~ Binomial(10, 1/2)"]);
    for line in [
        "P(X = 2) = p^",
        "E[X] = z + 1",
        "P(X = 3/2) = 1/2",
        "P(X = 2) = binom(10, 12)",
    ] {
        assert_eq!(
            scope.check(line),
            Err(StepError::UnsupportedProbability),
            "{line}"
        );
    }
    // A claim about a variable with no model in this box is unknown here.
    assert_eq!(
        scope.check("P(Y = 2) = 1/2"),
        Err(StepError::UnknownProbability)
    );
    assert_eq!(
        scope.check("P(X = 2) = 45/1024 = 1/2"),
        Err(StepError::ProbabilityForm)
    );
    assert_eq!(
        scope.check("P(X = 2) = binom(200, 100)*(1/2)^2*(1/2)^8"),
        Err(StepError::Overflow)
    );
    let steep = ProbabilityScope::new(&["X ~ Binomial(64, 63/64)"]);
    assert_eq!(steep.model_error(0), None);
    assert_eq!(steep.check("P(X = 64) = 1/2"), Err(StepError::Overflow));

    assert!(is_probability_model_line("X ~ Binomial(10, 1/2)"));
    assert!(is_probability_model_line("B ~ Bernoulli(1/3)"));
    assert!(!is_probability_model_line("X ~ Normal(0, 1)"));
    assert!(!is_probability_model_line("E[X] = 5"));
    assert!(is_probability_claim("E[X] = 5"));
    assert!(is_probability_claim("Var(X) = npq"));
    assert!(is_probability_claim("P(X <= 2) = 11/1024"));
    assert!(is_probability_claim("P(X = 2) ="));
    assert!(!is_probability_claim("f(2) = 5"));
    assert!(!is_probability_claim("x = 2"));
}

#[test]
fn probability_rhs_digits_never_fuse_across_tokens() {
    // A binom coefficient is its own factor: `2binom(5, 0)` is two, not
    // twenty-one, and the red evidence names the exact claimed value.
    let twenty_one = ProbabilityScope::new(&["X ~ Binomial(21, 1)"]);
    assert_eq!(
        twenty_one.check("E[X] = 2binom(5,0)"),
        Ok(ProbabilityCheck::Wrong {
            evidence: ProbabilityEvidence::Values {
                actual: Rational::from_int(21),
                claimed: Rational::from_int(2),
            }
        })
    );
    let twenty = ProbabilityScope::new(&["X ~ Binomial(20, 1)"]);
    assert_eq!(twenty.check("E[X] = 2binom(5,2)"), Ok(ProbabilityCheck::Right));
    // The same boundary after an exponent: `2^1binom(2, 1)` is four.
    let four = ProbabilityScope::new(&["X ~ Binomial(4, 1)"]);
    assert_eq!(four.check("E[X] = 2^1binom(2,1)"), Ok(ProbabilityCheck::Right));

    // Digits separated by a space are two numbers with no operator, which
    // the shared parser refuses: grey, never one fused number.
    let half = ProbabilityScope::new(&["X ~ Binomial(20, 1/2)"]);
    assert_eq!(half.check("E[X] = 1 0"), Err(StepError::UnsupportedProbability));
    let three = ProbabilityScope::new(&["X ~ Binomial(3, 1/2)"]);
    assert_eq!(three.check("E[X] = 1 .5"), Err(StepError::UnsupportedProbability));
    let two = ProbabilityScope::new(&["X ~ Binomial(2, 1/2)"]);
    assert_eq!(
        two.check("P(X = 1) = (1/2)^1 0"),
        Err(StepError::UnsupportedProbability)
    );
}

#[test]
fn expanded_givens_count_against_the_node_cap() {
    // Each written line is short, but the substituted text is long: the
    // parser cap applies to the expanded parse, so this stays grey. A
    // smaller expansion inside the cap still proves.
    let body = format!("x{}", "+x".repeat(29));
    let ones = format!("1{}", "+1".repeat(29));
    let scope = GivenScope::new(&[&format!("given f(x) = {body}")]);
    assert_eq!(
        scope.check(&format!("f({ones}) = 900")),
        Err(StepError::Parse(ParseError::TooDeep))
    );
    let small = GivenScope::new(&["given f(x) = x+x+x"]);
    assert_eq!(small.check("f(1+1+1) = 9"), Ok(Step::Right));
}

#[test]
fn probability_deep_nesting_is_refused_without_a_crash() {
    let scope = ProbabilityScope::new(&["X ~ Binomial(10, 1/2)"]);
    let mut nested = "P(X = 0)".to_string();
    for _ in 0..3000 {
        nested = format!("P(X = {nested})");
    }
    let claim = format!("P(X = 2) = {nested}");
    assert_eq!(scope.check(&claim), Err(StepError::UnsupportedProbability));
}

#[test]
fn probability_undefined_forms_and_symbolic_bounds_stay_grey() {
    // `0^0` has no value, even where the model makes it look like `1`.
    let never = ProbabilityScope::new(&["X ~ Binomial(5, 0)"]);
    assert_eq!(never.check("P(X = 0) = 0^0"), Err(StepError::Undefined));
    assert_eq!(never.check("E[X] = 0^0"), Err(StepError::Undefined));
    assert_eq!(never.check("P(X = 0) = 1"), Ok(ProbabilityCheck::Right));
    let always = ProbabilityScope::new(&["X ~ Binomial(5, 1)"]);
    assert_eq!(always.check("P(X = 5) = (1-1)^0"), Err(StepError::Undefined));
    assert!(always.check("P(X = 5) = 1/(1-1)").is_err());
    let sure = ProbabilityScope::new(&["B ~ Bernoulli(1)"]);
    assert_eq!(sure.check("E[B] = 0^0"), Err(StepError::Undefined));
    // An event bound is an exact count, never `p`, `q` or a nested event.
    let half = ProbabilityScope::new(&["X ~ Binomial(4, 1/2)"]);
    assert_eq!(half.check("P(X = 2) = 3/8"), Ok(ProbabilityCheck::Right));
    for line in ["P(X = np) = 3/8", "P(X = 4q) = 3/8", "P(X = 32P(X = 4)) = 1/16"] {
        assert_eq!(
            half.check(line),
            Err(StepError::UnsupportedProbability),
            "{line}"
        );
    }
}

#[test]
fn probability_long_flat_sides_stay_grey_without_a_crash() {
    let scope = ProbabilityScope::new(&["X ~ Binomial(64, 1)"]);
    let short = format!("E[X] = {}", vec!["1"; 64].join("+"));
    assert_eq!(scope.check(&short), Ok(ProbabilityCheck::Right));
    for terms in [2_000, 100_000] {
        let long = format!("E[X] = {}", vec!["1"; terms].join("+"));
        assert_eq!(
            scope.check(&long),
            Err(StepError::UnsupportedProbability),
            "{terms} terms"
        );
    }
}

#[test]
fn probability_p_hidden_in_exponent_or_binom_arg_stays_grey() {
    let scope = ProbabilityScope::new(&["X ~ Binomial(10, 1/2)"]);
    // Both claims equal the mean numerically at p = 1/2, but their `p` is
    // inside an exponent or a binom argument, so no formula proof exists:
    // grey, never a numeric-only green.
    for line in ["E[X] = (1/2)^(2p-1)*5", "E[X] = binom(5,2p)"] {
        assert_eq!(
            scope.check(line),
            Err(StepError::UnsupportedProbability),
            "{line}"
        );
    }
}

#[test]
fn probability_bracket_mismatches_are_refused() {
    let mismatched = ProbabilityScope::new(&["X ~ Binomial(10, 1/2]"]);
    assert!(mismatched.is_model(0));
    assert_eq!(mismatched.model_error(0), Some(StepError::ProbabilityForm));
    assert_eq!(mismatched.check("E[X] = 5"), Err(StepError::ProbabilityForm));

    let scope = ProbabilityScope::new(&["X ~ Binomial(10, 1/2)"]);
    for line in [
        "P(X = 2) = binom(10, 2]*(1/2)^2*(1/2)^8",
        "P(X = 2) = [45/1024]",
    ] {
        assert_eq!(
            scope.check(line),
            Err(StepError::UnsupportedProbability),
            "{line}"
        );
    }
}

#[test]
fn probability_zero_trials_and_refused_forms_are_exact() {
    let zero = ProbabilityScope::new(&["X ~ Binomial(0, 1/2)"]);
    for line in ["E[X] = 0", "Var(X) = 0", "P(X = 0) = 1", "P(X >= 1) = 0"] {
        assert_eq!(zero.check(line), Ok(ProbabilityCheck::Right), "{line}");
    }
    assert!(matches!(
        zero.check("P(X = 0) = 0"),
        Ok(ProbabilityCheck::Wrong { .. })
    ));

    let scope = ProbabilityScope::new(&["X ~ Binomial(10, 1/2)"]);
    // `C(n, k)` notation is not claimed: grey rather than guessed.
    assert_eq!(
        scope.check("P(X = 2) = C(n, 2)*p^2*(1-p)^(n-2)"),
        Err(StepError::UnsupportedProbability)
    );
    // Symbolic mass beyond the degree-24 comparison cap stays grey; the
    // numeric claim at the same `n` is still exact.
    let wide = ProbabilityScope::new(&["X ~ Binomial(30, 1/2)"]);
    assert_eq!(
        wide.check("P(X = 2) = binom(n, 2)*p^2*(1-p)^(n-2)"),
        Err(StepError::UnsupportedProbability)
    );
    assert_eq!(
        wide.check("P(X = 2) = 435/1073741824"),
        Ok(ProbabilityCheck::Right)
    );
}

#[test]
fn handwritten_probability_lines_stay_grey() {
    // The reader path has no probability lane in this slice: transcripts
    // are never marked right or wrong here, only grey.
    let outcome = crate::check::check(&["X ~ Binomial(10, 1/2)", "E[X] = 5"]);
    for state in &outcome.lines {
        assert!(
            matches!(
                state,
                crate::check::LineState::Unsupported(_) | crate::check::LineState::Premise
            ),
            "{state:?}"
        );
        assert!(!matches!(
            state,
            crate::check::LineState::Proven
                | crate::check::LineState::Recovered
                | crate::check::LineState::Wrong { .. }
                | crate::check::LineState::Probability
        ));
    }
}

#[test]
fn rational_inequalities_exclude_written_denominator_zeros() {
    // The cancelled factor still leaves a hole at x = 1, so the true set is
    // (-1, 1) union (1, infinity), not every x > -1.
    assert_eq!(
        check_step("(x^2-1)/(x-1) > 0", "x > -1"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(1))
        }
    );
    assert_eq!(
        check_step("(x^2-1)/(x-1) > 0", "-1 < x < 1 or x > 1"),
        Step::Right
    );
    assert_eq!(check_step("1/x < 2", "x < 0 or x > 1/2"), Step::Right);
    assert_eq!(
        check_step("1/x < 2", "x > 1/2"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(-1))
        }
    );
    assert_eq!(check_step("1/(x-1) <= 0", "x < 1"), Step::Right);
    assert_eq!(check_step("(x-1)^2/(x-1) <= 0", "x < 1"), Step::Right);
    assert_eq!(check_step("(x-1)^2/(x-1) >= 0", "x > 1"), Step::Right);
    assert_eq!(
        check_step("1/x^2 < 0", "x < 0"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(-1))
        }
    );
    assert_eq!(check_step("1/x^2 > 0", "x < 0 or x > 0"), Step::Right);
    assert_eq!(
        check_step("x^2/(x^2+1) < 0", "x < 0"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(-1))
        }
    );
    // 0^0 is excluded, so x^0 is 1 everywhere except zero.
    assert_eq!(
        check_step("x^0 <= 1", "0 <= 0"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::ZERO)
        }
    );
    // A denominator with only irrational zeros has no exact real-interval
    // answer, so the step stays grey rather than guessing.
    assert_eq!(
        check_step("1/(x^2-2) < 0", "-2 < x < 2"),
        Step::Unsupported(StepError::NoRationalBoundary)
    );
}

#[test]
fn absolute_value_relations_compare_both_exact_branches() {
    assert_eq!(
        check_step("|2x-3| = 5", "x = 4 or x = -1"),
        Step::Right
    );
    // Dropping a branch writes nothing false: grey as incomplete.
    assert_eq!(
        check_step("|2x-3| = 5", "x = 4"),
        Step::Unsupported(StepError::IncompleteSolutions)
    );
    // An invented root is red at that exact false value.
    assert_eq!(
        check_step("|x| = 2", "x = 2 or x = 3"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(3))
        }
    );
    assert_eq!(check_step("|x-1| < 2", "-1 < x < 3"), Step::Right);
    assert_eq!(
        check_step("|x-1| < 2", "-1 <= x <= 3"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(-1))
        }
    );
    assert_eq!(check_step("|x| > 2", "x < -2 or x > 2"), Step::Right);
    assert_eq!(check_step("|x| >= 2", "x <= -2 or x >= 2"), Step::Right);
    // An absolute value on the right reverses the written relation.
    assert_eq!(check_step("2 < |x|", "x < -2 or x > 2"), Step::Right);
    assert_eq!(check_step("2 <= |x|", "x <= -2 or x >= 2"), Step::Right);
    assert_eq!(
        check_step("5 = |2x-3|", "x = 4 or x = -1"),
        Step::Right
    );
    assert_eq!(check_step("|x| > 0", "x < 0 or x > 0"), Step::Right);
    assert_eq!(check_step("|x| <= 0", "0 <= x <= 0"), Step::Right);
    assert_eq!(check_step("|x| >= 0", "x <= 0 or x >= 0"), Step::Right);
    assert_eq!(check_step("|0| = 0", "0 = 0"), Step::Right);
    assert_eq!(
        check_step("|2| = 1", "x = 1"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(1))
        }
    );
    // A negative bound has no solutions.
    assert_eq!(
        check_step("|x| = -1", "x = 1"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(1))
        }
    );
    assert_eq!(
        check_step("|x| < -2", "x < 0"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(-1))
        }
    );
}

#[test]
fn bars_around_numbers_are_judged_on_their_values() {
    for line in ["|-5| = 5", "4 = |3-7|", "|-7| < 10", "|-3| = |3|", "|1-sqrt(2)| = sqrt(2)-1"] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
    for line in ["|-5| = -5", "|3-7| = 10", "-3 = |-3|", "|5| < 3", "|1/2-3/4| = 3/4", "|1-sqrt(2)| = 1-sqrt(2)"] {
        assert!(matches!(check_step(line, line), Step::Wrong { .. }), "{line}");
    }
    // A check of an answer stands on its own under the equation it came from.
    let work = crate::check::check(&["|x-1| = 3", "x = 4 or x = -2", "|-2-1| = 3", "|-2-1| = -3"]);
    assert_eq!(work.lines[2], crate::check::LineState::Proven);
    assert!(matches!(work.lines[3], crate::check::LineState::Wrong { .. }));
}

#[test]
fn a_logarithm_of_bars_never_loses_its_negative_root() {
    for (before, after) in [("ln|x| = 0", "x = 1"), ("ln|x| = 0", "x = 1 or x = -1"), ("x = 2", "ln|x| = ln(2)")] {
        assert!(matches!(check_step(before, after), Step::Unsupported(_)), "{before} ;; {after}");
    }
    assert_eq!(check_step("ln(x) = 0", "x = 1"), Step::Right);
}

#[test]
fn opening_bars_into_two_cases_may_add_a_root_but_an_answer_may_not() {
    for after in ["x-1 = 2x or x-1 = -2x", "(x-1)^2 = 4x^2"] {
        assert_eq!(check_step("|x-1| = 2x", after), Step::Unsupported(StepError::ExtraSolutions), "{after}");
    }
    // A sign slip loses the root, and a case of its own never came from the bars.
    for after in ["x = -1 or x = 1/3", "x-1 = 2x", "x-1 = 2x or x-1 = -3x", "1-x = 2x or x-7 = 0"] {
        assert!(matches!(check_step("|x-1| = 2x", after), Step::Wrong { .. }), "{after}");
    }
}

#[test]
fn absolute_equations_with_interval_solutions_are_exact() {
    // A linear bound can make one branch an identity, so the solution is a
    // half-line rather than a finite list of roots.
    assert_eq!(check_step("|x| = x", "x >= 0"), Step::Right);
    assert_eq!(check_step("|x| = -x", "x <= 0"), Step::Right);
    assert_eq!(check_step("|x-1| = x-1", "x >= 1"), Step::Right);
    assert_eq!(check_step("|x-1| = 1-x", "x <= 1"), Step::Right);
    // A non-identity branch still contributes its one exact point, and a
    // branch whose condition fails contributes nothing.
    assert_eq!(check_step("|x| = 2x", "x = 0"), Step::Right);
    assert_eq!(check_step("|x| = x + 1", "x = -1/2"), Step::Right);
    assert_eq!(check_step("|2x-3| = x", "x = 1 or x = 3"), Step::Right);
    assert_eq!(check_step("|x| = -2x + 1", "x = 1/3"), Step::Right);
    assert_eq!(
        check_step("|x| = -2x + 1", "x = -1 or x = 1/3"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(-1))
        }
    );
    assert_eq!(
        check_step("|x| = x - 1", "x = 1"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::from_int(1))
        }
    );
    // The endpoint belongs to a closed half-line; the open claim is red there.
    assert_eq!(
        check_step("|x| = x", "x > 0"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::ZERO)
        }
    );
    assert_eq!(
        check_step("|x| = -x", "x < 0"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::ZERO)
        }
    );
    // A finite claim cannot cover a half-line; 0 is a concrete witness.
    assert_eq!(
        check_step("|x| = x", "x >= 1"),
        Step::Wrong {
            counterexample: Counterexample::x(Rational::ZERO)
        }
    );
}

#[test]
fn unsupported_absolute_forms_stay_grey() {
    for line in ["|x^2-1| = 3", "|x| = x^2", "|x| = 1/(x-1)", "|x| = sqrt(2)"] {
        assert_eq!(
            check_step(line, "x = 1"),
            Step::Unsupported(StepError::UnsupportedAbs),
            "{line}"
        );
    }
    for line in ["|x| + 1 = 2", "||x|| = 1"] {
        assert_eq!(
            check_step(line, "x = 1"),
            Step::Unsupported(StepError::AbsForm),
            "{line}"
        );
    }
    assert_eq!(
        check_step("|x| = 1 or |x| = 2", "x = 1"),
        Step::Unsupported(StepError::UnsupportedAbs)
    );
    assert_eq!(
        check_step("|x = 2", "x = 2"),
        Step::Unsupported(StepError::AbsForm)
    );
}

#[test]
fn absolute_and_rational_empty_or_full_sets_are_exact() {
    let interval = |line: &str| match rational_abs::line_set(line) {
        Ok(LineSet::Inequality(set)) => set,
        other => panic!("expected an exact interval set for {line}: {other:?}"),
    };
    assert_eq!(interval("|x| < -2"), InequalitySet::empty());
    assert_eq!(interval("|x| <= -2"), InequalitySet::empty());
    assert_eq!(interval("1/x^2 < 0"), InequalitySet::empty());
    assert_eq!(interval("x^2/(x^2+1) < 0"), InequalitySet::empty());
    assert_eq!(interval("(x-1)/(x-1) < 0"), InequalitySet::empty());
    assert_eq!(interval("|x| >= -2"), InequalitySet::all());

    let equation = |line: &str| match rational_abs::line_set(line) {
        Ok(LineSet::Equation(list)) => list,
        other => panic!("expected an exact solution list for {line}: {other:?}"),
    };
    let none = equation("|x| = -1");
    assert!(!none.everything);
    assert_eq!(none.roots, Polynomial::constant(Rational::ONE));
}

#[test]
fn antiderivatives_are_checked_by_exact_differentiation() {
    for line in [
        "int x^2 dx = x^3/3",
        "int x^2 dx = x^3/3 + 5",
        "int x^2 dx = x^3/3 - 7",
        "int x dx = x^2/2 + 100",
        "int sin(x) dx = -cos(x)",
        "int cos(2x) dx = sin(2x)/2",
        "int e^x dx = e^x",
        "int e^(2x) dx = e^(2x)/2",
        "int sec(x)^2 dx = tan(x)",
        "int ln(x) dx = x ln(x) - x",
        "int 1/(x+1) dx = ln(x+1)",
        "int 1/x dx = ln(x)",
        "int 1/x^2 dx = -1/x",
    ] {
        assert!(
            matches!(
                integral_claim(line),
                Ok(IntegralCheck::Antiderivative { family: false, .. })
            ),
            "{line}"
        );
    }
    // An explicit family is not the same claim as one chosen constant.
    assert!(matches!(
        integral_claim("int x^2 dx = x^3/3 + C"),
        Ok(IntegralCheck::Antiderivative { family: true, .. })
    ));
    assert!(matches!(
        integral_claim("int x dx = x^2/2 + c"),
        Ok(IntegralCheck::Antiderivative { family: true, .. })
    ));
    assert!(matches!(
        integral_claim("int 0 dx = C"),
        Ok(IntegralCheck::Antiderivative { family: true, .. })
    ));
    assert!(matches!(
        integral_claim("int 0 dx = 5"),
        Ok(IntegralCheck::Antiderivative { family: false, .. })
    ));
    // An explicit `+ C` is green exactly when the primitive is proved on
    // the integrand's whole domain: `-1/x + C` for `1/x^2` covers both
    // intervals of `x != 0`, and `tan(x) + C` for `sec(x)^2` excludes
    // exactly the integrand's poles. A primitive on a proper part of the
    // domain stays grey: `ln(x) + C` for `1/x` is proven only where
    // `x > 0`. The same primitives without `+ C` stay green above, on
    // their written domain.
    for line in ["int 1/x^2 dx = -1/x + C", "int sec(x)^2 dx = tan(x) + C"] {
        assert!(matches!(
            integral_claim(line),
            Ok(IntegralCheck::Antiderivative { family: true, .. })
        ));
    }
    for line in [
        "int 1/x dx = ln(x) + C",
        "int 1/x dx = ln(x) + c",
        "int 1/(x+1) dx = ln(x+1) + C",
        "int 2/x dx = 2ln(x) + C",
    ] {
        assert_eq!(
            integral_claim(line),
            Err(StepError::UnsupportedIntegral),
            "{line}"
        );
    }
    // A wrong primitive is still red when it carries the `+ C`.
    assert!(matches!(
        integral_claim("int 1/x dx = x + C"),
        Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::Antiderivative(_)
        })
    ));
    // A constant that is not a trailing `+ C` is not silently dropped.
    assert_eq!(
        integral_claim("int x^2 dx = x^3/3 + C + 1"),
        Err(StepError::UnsupportedIntegral)
    );
    // A genuinely wrong coefficient is red, with an exact point.
    assert!(matches!(
        integral_claim("int x dx = x^2/2 + x"),
        Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::Antiderivative(_)
        })
    ));
    let wrong = integral_claim("int x^2 dx = x^3/2");
    let Ok(IntegralCheck::Wrong {
        evidence: IntegralEvidence::Antiderivative(DerivativeEvidence::Value { at, actual, claimed }),
    }) = wrong
    else {
        panic!("a wrong antiderivative must be red with exact evidence: {wrong:?}");
    };
    assert!(!at.is_zero());
    assert_ne!(actual, claimed);
    assert!(matches!(
        integral_claim("int sin(x) dx = cos(x)"),
        Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::Antiderivative(_)
        })
    ));
    // The mixed lane proves this one false at `x = 0`: the derivative of
    // the claimed `x` is 1 there, while `sqrt(0)` is 0.
    match integral_claim("int sqrt(x) dx = x") {
        Ok(IntegralCheck::Wrong {
            evidence:
                IntegralEvidence::Antiderivative(DerivativeEvidence::TrigValue {
                    at,
                    actual,
                    claimed,
                }),
        }) => {
            assert_eq!(at.turns(), Rational::ZERO);
            assert_eq!(*actual, Algebraic::ONE);
            assert_eq!(*claimed, Algebraic::ZERO);
        }
        other => panic!("expected exact sqrt evidence: {other:?}"),
    }
    assert_eq!(
        integral_claim("int x^2 dx ="),
        Err(StepError::IntegralForm)
    );
}

#[test]
fn mixed_antiderivatives_are_checked_by_exact_differentiation() {
    for line in [
        "int sin(x)^2 dx = x/2 - sin(2x)/4",
        "int cos(x)^2 dx = x/2 + sin(2x)/4",
        "int x*sin(x) dx = sin(x) - x*cos(x)",
        "int 1/(1+x^2) dx = atan(x)",
        "int 1/sqrt(1-x^2) dx = asin(x)",
    ] {
        assert!(
            matches!(
                integral_claim(line),
                Ok(IntegralCheck::Antiderivative { family: false, .. })
            ),
            "{line}"
        );
    }
    assert!(matches!(
        integral_claim("int sin(x)^2 dx = x/2 - sin(2x)/4 + C"),
        Ok(IntegralCheck::Antiderivative { family: true, .. })
    ));
    // A planted coefficient error is red with the exact angle evidence.
    match integral_claim("int sin(x)^2 dx = x/2 - sin(2x)/3") {
        Ok(IntegralCheck::Wrong {
            evidence:
                IntegralEvidence::Antiderivative(DerivativeEvidence::TrigValue {
                    at,
                    actual,
                    claimed,
                }),
        }) => {
            assert_eq!(at.turns(), Rational::ZERO);
            assert_eq!(
                *actual,
                Algebraic::from_rat(Rational::new(-1, 6).unwrap())
            );
            assert_eq!(*claimed, Algebraic::ZERO);
        }
        other => panic!("expected exact antiderivative evidence: {other:?}"),
    }
    assert!(matches!(
        integral_claim("int x*sin(x) dx = -cos(x)"),
        Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::Antiderivative(_)
        })
    ));
}

#[test]
fn fundamental_theorem_does_not_cross_zero_power_holes() {
    // A zero-power body is not entire when the written base may be zero.
    // A fixed endpoint at that zero has no integrand value.
    for line in [
        "d/dx (int_0^x t^0 dt) = x^0",
        "d/dx (int_x^0 t^0 dt) = -x^0",
        "d/dx (int_1^x (t-1)^0 dt) = (x-1)^0",
    ] {
        assert!(matches!(check_step(line, line), Step::Unsupported(_)), "{line}");
    }
    // The whole-line route remains valid when the zero-power base is
    // proved nonzero everywhere, and ordinary positive powers are intact.
    for line in [
        "d/dx (int_0^x (t^2+1)^0 dt) = 1",
        "d/dx (int_0^x t^2 dt) = x^2",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
}

#[test]
fn definite_integrals_use_an_exact_primitive_and_endpoints() {
    for line in [
        "int_0^1 x^2 dx = 1/3",
        "int_1^0 x^2 dx = -1/3",
        "int_2^2 x^2 dx = 0",
        "int_0^1 -x^2 dx = -1/3",
        "int_-1^1 x^3 dx = 0",
        "int_1^2 1/x^2 dx = 1/2",
        "int_1^2 (x^2+1)/x^2 dx = 3/2",
        "int_1^2 x^0 dx = 1",
    ] {
        assert_eq!(integral_claim(line), Ok(IntegralCheck::Definite), "{line}");
    }
    assert_eq!(
        integral_claim("int_0^1 x^2 dx = 1/2"),
        Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::Value {
                actual: Rational::new(1, 3).unwrap(),
                claimed: Rational::new(1, 2).unwrap(),
            }
        })
    );
    // Where the integrand has no bound there is no value to claim.
    for line in ["int_0^1 1/x dx = 1", "int_-1^1 1/x^2 dx = -2", "int_2^5 1/(x-3) dx = ln(2)"] {
        assert!(
            matches!(
                integral_claim(line),
                Ok(IntegralCheck::Wrong { evidence: IntegralEvidence::Unbounded { .. } })
            ),
            "{line}"
        );
    }
    // A written hole makes the theorem inapplicable: grey, never evaluated.
    assert_eq!(integral_claim("int_0^2 (x^2-1)/(x-1) dx = 4"), Err(StepError::ImproperIntegral));
    // `x^0` has no value at zero (`0^0`), so an interval through zero is
    // grey, never a green value.
    assert!(matches!(
        integral_claim("int_0^1 x^0 dx = 1"),
        Err(StepError::UnsupportedIntegral | StepError::ImproperIntegral)
    ));
    // An unrepresentable bound or primitive is grey too: never substitute a
    // decimal, and never apply the theorem to an unsupported integrand.
    // A proved antiderivative with an exact constant value decides the
    // claim either way: `int_0^pi x dx` is `pi^2/2`, not `0`, and
    // `int_0^1 e^x dx` is `e - 1`, not `e`. The square-root integrand has
    // no proved continuity on the interval here, so it stays grey.
    for (line, actual) in [
        ("int_0^pi x dx = 0", "pi^2/2"),
        ("int_0^1 e^x dx = e", "e - 1"),
    ] {
        assert_eq!(
            integral_claim(line),
            Ok(IntegralCheck::Wrong {
                evidence: IntegralEvidence::ValueConst {
                    actual: actual.to_string(),
                    claimed: match line {
                        "int_0^pi x dx = 0" => "0".to_string(),
                        _ => "e".to_string(),
                    },
                },
            }),
            "{line}"
        );
    }
    assert_eq!(
        integral_claim("int_0^1 sqrt(x) dx = 2/3"),
        Ok(IntegralCheck::Definite)
    );
}

#[test]
fn attached_definite_bounds_are_not_antiderivatives() {
    // Immediate numeric bounds are a definite integral, never the zero
    // integrand `0^1 x^2`: the audited `= 5` claim is red with the exact
    // value, and the true value is green.
    for line in [
        "∫0^1 x^2 dx = 1/3",
        "∫-1^1 x^3 dx = 0",
        "∫1/2^3/2 x dx = 1",
        "int0^1 x^2 dx = 1/3",
    ] {
        assert!(is_integral_claim(line), "{line}");
        assert_eq!(integral_claim(line), Ok(IntegralCheck::Definite), "{line}");
    }
    for line in ["∫0^1 x^2 dx = 5", "int0^1 x^2 dx = 5"] {
        assert_eq!(
            integral_claim(line),
            Ok(IntegralCheck::Wrong {
                evidence: IntegralEvidence::Value {
                    actual: Rational::new(1, 3).unwrap(),
                    claimed: Rational::from_int(5),
                }
            }),
            "{line}"
        );
    }
    assert_eq!(
        check_step("∫0^1 x^2 dx = 5", "∫0^1 x^2 dx = 5"),
        Step::Wrong {
            counterexample: Counterexample::integral(IntegralEvidence::Value {
                actual: Rational::new(1, 3).unwrap(),
                claimed: Rational::from_int(5),
            })
        }
    );
    assert_eq!(
        check_step("∫0^1 x^2 dx = 1/3", "∫0^1 x^2 dx = 1/3"),
        Step::Right
    );
    // Ambiguous attached bounds stay grey instead of falling through to the
    // antiderivative lane: a glued integrand, a second `^`, a non-numeric
    // bound, or bounds with no integrand.
    for line in [
        "∫0^1x^2 dx = 5",
        "∫0^1^2 x^2 dx = 1/3",
        "∫0^pi x dx = 0",
        "∫0^1 dx = 5",
    ] {
        assert_eq!(integral_claim(line), Err(StepError::IntegralForm), "{line}");
    }
    // Ordinary antiderivatives whose integrand starts with a number or a
    // power are unaffected.
    for line in [
        "∫x^2 dx = x^3/3",
        "∫2x^2 dx = 2x^3/3",
        "∫2x dx = x^2",
        "∫(x+1)^2 dx = (x+1)^3/3",
    ] {
        assert!(
            matches!(
                integral_claim(line),
                Ok(IntegralCheck::Antiderivative { family: false, .. })
            ),
            "{line}"
        );
    }
}

#[test]
fn improper_integrals_split_each_endpoint_and_never_use_a_principal_value() {
    let right = |line: &str, verdict: ImproperVerdict| {
        assert_eq!(
            improper_claim(line),
            Ok(ImproperCheck::Right(verdict)),
            "{line}"
        );
    };
    let converges = |value: Rational| ImproperVerdict::Converges { value };
    let diverges = ImproperVerdict::Diverges;
    // Power-law tails converge exactly only when the exponent is below -1.
    right("int_1^inf 1/x^2 dx = 1", converges(Rational::ONE));
    right("∫_1^∞ 1/x^2 dx = 1", converges(Rational::ONE));
    right(
        "int_1^inf 2/x^3 dx = 1",
        converges(Rational::ONE),
    );
    right(
        "int_-inf^-1 1/x^2 dx = 1",
        converges(Rational::ONE),
    );
    right("int_-∞^-1 1/x^2 dx = 1", converges(Rational::ONE));
    right(
        "int_1^inf 1/x^2 dx converges",
        converges(Rational::ONE),
    );
    // The harmonic tail and every endpoint pole in this family diverge.
    for line in [
        "int_1^inf 1/x dx diverges",
        "int_1^inf 1/x dx = diverges",
        "int_0^1 1/x dx diverges",
        "int_0^1 1/x^2 dx diverges",
        "int_-1^1 1/x dx diverges",
        "int_-1^1 1/x^2 dx diverges",
        "int_-inf^inf 1/x^2 dx diverges",
    ] {
        right(line, diverges);
    }
    // A removable written hole is not a divergent pole: the improper
    // integral still has its exact limiting value.
    right("int_0^1 0/x dx = 0", converges(Rational::ZERO));
    right("int_0^1 x/x dx = 1", converges(Rational::ONE));
    // Reversing the bounds negates the exact value.
    right("int_inf^1 1/x^2 dx = -1", converges(Rational::from_int(-1)));
    // The false result from treating the singularity as proper is red with
    // the exact divergent verdict, never a fabricated finite value.
    assert_eq!(
        improper_claim("int_0^1 1/x^2 dx = -1"),
        Ok(ImproperCheck::Wrong {
            evidence: ImproperEvidence::Verdict {
                actual: diverges,
                claimed: ImproperClaim::Value(Rational::from_int(-1)),
            },
        })
    );
    assert_eq!(
        improper_claim("int_-1^1 1/x dx = 0"),
        Ok(ImproperCheck::Wrong {
            evidence: ImproperEvidence::Verdict {
                actual: diverges,
                claimed: ImproperClaim::Value(Rational::ZERO),
            },
        })
    );
    assert_eq!(
        improper_claim("int_1^inf 1/x dx = 5"),
        Ok(ImproperCheck::Wrong {
            evidence: ImproperEvidence::Verdict {
                actual: diverges,
                claimed: ImproperClaim::Value(Rational::from_int(5)),
            },
        })
    );
    assert_eq!(
        improper_claim("int_1^inf 1/x^2 dx diverges"),
        Ok(ImproperCheck::Wrong {
            evidence: ImproperEvidence::Verdict {
                actual: converges(Rational::ONE),
                claimed: ImproperClaim::Diverges,
            },
        })
    );
    assert_eq!(
        improper_claim("int_1^inf 1/x dx converges"),
        Ok(ImproperCheck::Wrong {
            evidence: ImproperEvidence::Verdict {
                actual: diverges,
                claimed: ImproperClaim::Converges,
            },
        })
    );
    // Each side of a symmetric pole is independently divergent; that is why
    // the two divergent pieces must never be cancelled into a principal value.
    right("int_-1^0 1/x dx diverges", diverges);
    right("int_0^1 1/x dx diverges", diverges);
    // A proper integral is not stolen by this lane.
    assert_eq!(
        improper_claim("int_0^1 x^2 dx = 1/3"),
        Err(StepError::NotImproper)
    );
    // Fractional endpoint powers, rational integrands with non-monomial
    // denominators, irrational bounds and uncertain claims stay grey.
    for line in [
        "int_0^1 1/sqrt(x) dx = 2",
        "int_1^inf 1/(x^2+1) dx = pi/4",
        "int_0^1 1/(x-1) dx = 0",
        "int_pi^inf 1/x^2 dx = 1",
        "int_1^inf 1/x^2 dx = sqrt(2)",
        "int_1^inf 1/x^2 dx = DNE",
        "int_1^inf 1/x^2 dx ≈ 1",
        "int_0^0 1/x dx = 0",
    ] {
        assert!(
            improper_claim(line).is_err(),
            "{line} must stay grey: {:?}",
            improper_claim(line)
        );
    }
}

#[test]
fn improper_claims_do_not_share_a_lane_with_proper_integrals_or_algebra() {
    assert_eq!(
        check_step("int_1^inf 1/x^2 dx = 1", "int_1^inf 1/x^2 dx = 1"),
        Step::Right
    );
    assert_eq!(
        check_step("int_0^1 1/x dx diverges", "int_0^1 1/x dx = 0"),
        Step::Wrong {
            counterexample: Counterexample::integral(IntegralEvidence::Improper(
                ImproperEvidence::Verdict {
                    actual: ImproperVerdict::Diverges,
                    claimed: ImproperClaim::Value(Rational::ZERO),
                }
            ))
        }
    );
    for (previous, current) in [
        ("int_0^1 x^2 dx = 1/3", "int_1^inf 1/x^2 dx = 1"),
        ("int_1^inf 1/x^2 dx = 1", "int_0^1 x^2 dx = 1/3"),
        ("int_1^inf 1/x^2 dx = 1", "2x=8"),
    ] {
        assert_eq!(
            check_step(previous, current),
            Step::Unsupported(StepError::MixedForms),
            "{previous} -> {current}"
        );
    }
    assert_eq!(
        check_step("2x=8", "int_1^inf 1/x^2 dx = 1"),
        Step::Right
    );
}

#[test]
fn area_claims_are_not_signed_integrals() {
    for line in [
        "area under x^2 from 0 to 1 = 1/3",
        "area under -x^2 from 0 to 1 = 1/3",
        "area under 1/x^2 from 1 to 2 = 1/2",
        "area under x^2 from 1 to 0 = 1/3",
        "area under x^2 from -1 to 1 = 2/3",
    ] {
        assert_eq!(integral_claim(line), Ok(IntegralCheck::Area), "{line}");
    }
    assert_eq!(
        integral_claim("area under x^2 from 0 to 1 = -1/3"),
        Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::Area {
                actual: Rational::new(1, 3).unwrap(),
                claimed: Rational::new(-1, 3).unwrap(),
            }
        })
    );
    // The same negative area is not a signed integral value.
    assert_eq!(
        integral_claim("int_0^1 -x^2 dx = 1/3"),
        Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::Value {
                actual: Rational::new(-1, 3).unwrap(),
                claimed: Rational::new(1, 3).unwrap(),
            }
        })
    );
    // An even zero only touches zero, so the integrand keeps one sign.
    assert_eq!(
        integral_claim("area under x^2 from -1 to 1 = 0"),
        Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::Area {
                actual: Rational::new(2, 3).unwrap(),
                claimed: Rational::ZERO,
            }
        })
    );
    // A sign-changing integrand needs a split the lane does not claim.
    assert_eq!(
        integral_claim("area under x from -1 to 1 = 0"),
        Err(StepError::UnsupportedArea)
    );
}

#[test]
fn finite_sums_are_exact_over_the_written_range() {
    for line in [
        "sum_{n=1}^5 n = 15",
        "sum_{n=1}^4 1/2^n = 15/16",
        "sum_{n=0}^3 2^n = 15",
        "sum_{n=1}^3 1/n = 11/6",
        "sum_{n=1}^3 (-1)^(n+1) = 1",
        "sum_{n=2}^4 n^2 = 29",
    ] {
        assert!(
            matches!(
                series_claim(line),
                Ok(SeriesCheck::Right(SeriesResult::FiniteSum { .. }))
            ),
            "{line}"
        );
    }
    assert_eq!(
        series_claim("sum_{n=1}^3 1/n = 2"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::FiniteSum {
                actual: Rational::new(11, 6).unwrap(),
                claimed: Rational::from_int(2),
            }
        })
    );
    // An empty or reversed finite range is not silently summed as zero.
    assert_eq!(
        series_claim("sum_{n=3}^1 n = 0"),
        Err(StepError::SeriesRange)
    );
    // Any single-letter index other than `x` and `e` binds the term, exactly
    // as the symbolic lane already reads its header. Uppercase counts too.
    assert_eq!(
        series_claim("sum_{k=1}^3 k = 6"),
        Ok(SeriesCheck::Right(SeriesResult::FiniteSum {
            value: Rational::from_int(6)
        }))
    );
    assert_eq!(
        series_claim("sum_{K=1}^3 K = 6"),
        Ok(SeriesCheck::Right(SeriesResult::FiniteSum {
            value: Rational::from_int(6)
        }))
    );
    assert_eq!(
        series_claim("sum_{k=1}^3 k = 5"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::FiniteSum {
                actual: Rational::from_int(6),
                claimed: Rational::from_int(5)
            }
        })
    );
    // `e` is Euler's number and `x` is the parser variable; neither is ever
    // the summation index. A literal `x` in the term refuses likewise.
    assert_eq!(
        series_claim("sum_{e=1}^3 e = 6"),
        Err(StepError::SeriesVariable)
    );
    assert_eq!(
        series_claim("sum_{x=1}^3 x = 6"),
        Err(StepError::SeriesVariable)
    );
    assert_eq!(
        series_claim("sum_{k=1}^3 k+x = 7"),
        Err(StepError::SeriesVariable)
    );
    // A missing upper bound is a form refusal once the index itself reads.
    assert_eq!(
        series_claim("sum_{k=1} n"),
        Err(StepError::SeriesForm)
    );
    assert_eq!(
        series_claim("sum_{n=1}^100001 n = 1"),
        Err(StepError::SeriesRange)
    );
    assert_eq!(
        series_claim("sum_{n=1}^3 n"),
        Err(StepError::SeriesForm)
    );
    assert_eq!(
        series_claim("sum_{n=1}^3 n + x = 6"),
        Err(StepError::SeriesVariable)
    );
    // An undefined term, an irrational claimed value or an unsupported form
    // stays grey; none of these is a red verdict.
    for line in [
        "sum_{n=0}^2 1/n = 3/2",
        "sum_{n=1}^3 1/n = pi",
        "sum_{n=1}^3 sqrt(n) = 4",
    ] {
        assert_eq!(
            series_claim(line),
            Err(StepError::UnsupportedSeries),
            "{line}"
        );
    }
}

#[test]
fn infinite_sums_bind_any_admissible_index_letter() {
    // A geometric infinite sum over `k` is the same exact sum over `n`.
    assert_eq!(
        series_claim("sum_{k=0}^inf (1/2)^k = 2"),
        Ok(SeriesCheck::Right(SeriesResult::Series {
            verdict: SeriesVerdict::ConvergesAbsolutely,
            sum: Some(Rational::from_int(2)),
        }))
    );
    assert_eq!(
        series_claim("sum_{k=0}^inf (1/2)^k = 1"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Value {
                actual: Rational::from_int(2),
                claimed: Rational::from_int(1),
            }
        })
    );
    // An alternating claim over `k` keeps its exact verdict.
    assert_eq!(
        series_claim("sum_{k=1}^inf (-1)^(k+1)/k converges"),
        Ok(SeriesCheck::Right(SeriesResult::Series {
            verdict: SeriesVerdict::ConvergesConditionally,
            sum: None,
        }))
    );
    // `e` in a term is Euler's number, never the bound index, so a term
    // that needs its value stays grey rather than summing `e` as `k`.
    assert_eq!(
        series_claim("sum_{k=1}^2 e^k = 7"),
        Err(StepError::UnsupportedSeries)
    );
}

#[test]
fn a_sequence_leaves_sums_quartiles_and_other_quantities_alone() {
    let last = |lines: &[&str]| {
        let at = lines.len() - 1;
        SequenceScope::new(lines).check_at(at, lines[at])
    };
    for lines in [
        &["2, 5, 8, 11", "S_10 = 155"][..],
        &["2, 4, 6, 8", "Q_1 = 3"],
        &["2, 5, 8, 11", "a_10 = 29", "b_3 = 7"],
        &["r = 3", "m_1 = 5", "m_2 = 10"],
        &["d = 50", "v_1 = 10", "v_2 = 20"],
    ] {
        assert_eq!(last(lines), Ok(SequenceVerdict::Context), "{lines:?}");
    }
    for lines in [
        &["2, 5, 8, 11", "a_10 = 30"][..],
        &["2, 5, 8, 11", "u_2 = 6"],
        &["d = 4", "a_1 = 3", "a_2 = 8"],
        &["d = 3", "t_1 = 1", "t_10 = 29"],
        &["d = 3", "t_1 = 1", "t_n = 3n"],
    ] {
        assert!(matches!(last(lines), Ok(SequenceVerdict::Wrong { .. })), "{lines:?}");
    }
}

#[test]
fn nth_term_claims_are_exact_against_the_stated_sequence() {
    let right_a = Ok(SequenceVerdict::Right { name: 'a' });
    // A listed arithmetic start: exact identity green, off-by-one red at the
    // first index where the values differ.
    let scope = SequenceScope::new(&["2, 5, 8, 11", "a_n = 3n - 1"]);
    assert_eq!(scope.check_at(1, "a_n = 3n - 1"), right_a);
    let scope = SequenceScope::new(&["2, 5, 8, 11", "a_n = 3n"]);
    assert_eq!(
        scope.check_at(1, "a_n = 3n"),
        Ok(SequenceVerdict::Wrong {
            evidence: SeriesEvidence::NthTerm {
                at: 1,
                actual: Rational::from_int(2),
                claimed: Rational::from_int(3),
            },
            used: vec![0],
        })
    );
    // Matching the listed points alone is never green: a polynomial through
    // the same four points is red where it leaves the arithmetic term.
    let scope = SequenceScope::new(&[
        "2, 5, 8, 11",
        "a_n = 3n - 1 + (n-1)(n-2)(n-3)(n-4)",
    ]);
    assert!(matches!(
        scope.check_at(1, "a_n = 3n - 1 + (n-1)(n-2)(n-3)(n-4)"),
        Ok(SequenceVerdict::Wrong {
            evidence: SeriesEvidence::NthTerm { at: 5, .. },
            ..
        })
    ));
    // A listed geometric start, with the ratio judged exactly.
    let scope = SequenceScope::new(&["3, 6, 12, 24", "a_n = 3*2^(n-1)"]);
    assert_eq!(scope.check_at(1, "a_n = 3*2^(n-1)"), right_a);
    let scope = SequenceScope::new(&["3, 6, 12, 24", "a_n = 3*2^n"]);
    assert_eq!(
        scope.check_at(1, "a_n = 3*2^n"),
        Ok(SequenceVerdict::Wrong {
            evidence: SeriesEvidence::NthTerm {
                at: 1,
                actual: Rational::from_int(3),
                claimed: Rational::from_int(6),
            },
            used: vec![0],
        })
    );
    // A stated first term and common difference, in either order. The
    // stating lines themselves are context.
    for lines in [
        &["a_1 = 2", "d = 3", "a_n = 3n - 1"][..],
        &["d = 3", "a_1 = 2", "a_n = 3n - 1"][..],
    ] {
        let scope = SequenceScope::new(lines);
        assert_eq!(scope.check_at(2, "a_n = 3n - 1"), right_a);
        assert_eq!(scope.check_at(0, lines[0]), Ok(SequenceVerdict::Context));
        assert_eq!(scope.check_at(1, lines[1]), Ok(SequenceVerdict::Context));
    }
    // A stated first term and common ratio.
    let scope = SequenceScope::new(&["a_1 = 3", "r = 2", "a_n = 3*2^(n-1)"]);
    assert_eq!(scope.check_at(2, "a_n = 3*2^(n-1)"), right_a);
    let scope = SequenceScope::new(&["a_1 = 3", "r = 2", "a_n = 3*2^n"]);
    assert!(matches!(
        scope.check_at(2, "a_n = 3*2^n"),
        Ok(SequenceVerdict::Wrong { .. })
    ));
    // A `given` definition with a sequence parameter states the general
    // term directly.
    let scope = SequenceScope::new(&["given a(n) = 3n - 1", "a_n = 3n - 1"]);
    assert_eq!(scope.check_at(1, "a_n = 3n - 1"), right_a);
    let scope = SequenceScope::new(&["given a(n) = 3n - 1", "a_n = 3n"]);
    assert_eq!(
        scope.check_at(1, "a_n = 3n"),
        Ok(SequenceVerdict::Wrong {
            evidence: SeriesEvidence::NthTerm {
                at: 0,
                actual: Rational::from_int(-1),
                claimed: Rational::ZERO,
            },
            used: vec![0],
        })
    );
    // Point claims are exact substitution at the written index.
    let scope = SequenceScope::new(&["2, 5, 8, 11", "a_2 = 5"]);
    assert_eq!(scope.check_at(1, "a_2 = 5"), right_a);
    let scope = SequenceScope::new(&["2, 5, 8, 11", "a_2 = 6"]);
    assert_eq!(
        scope.check_at(1, "a_2 = 6"),
        Ok(SequenceVerdict::Wrong {
            evidence: SeriesEvidence::NthTerm {
                at: 2,
                actual: Rational::from_int(5),
                claimed: Rational::from_int(6),
            },
            used: vec![0],
        })
    );
    // A parameter line against a list is judged when the list decides it.
    let scope = SequenceScope::new(&["2, 5, 8, 11", "d = 3"]);
    assert_eq!(
        scope.check_at(1, "d = 3"),
        Ok(SequenceVerdict::Right { name: 'd' })
    );
    let scope = SequenceScope::new(&["2, 5, 8, 11", "d = 4"]);
    assert_eq!(
        scope.check_at(1, "d = 4"),
        Ok(SequenceVerdict::Wrong {
            evidence: SeriesEvidence::NthTermParameter {
                ratio: false,
                actual: Rational::from_int(3),
                claimed: Rational::from_int(4),
            },
            used: vec![0],
        })
    );
    // A constant list states the constant term in both families.
    let scope = SequenceScope::new(&["4, 4, 4", "a_n = 4"]);
    assert_eq!(scope.check_at(1, "a_n = 4"), right_a);
    // A list fitting neither family, and a two-term list fitting both with
    // different continuations, state no general term: never a guess. A
    // point inside a two-term list is still exact substitution.
    let scope = SequenceScope::new(&["1, 2, 4, 7", "a_n = n^2 - n + 1"]);
    assert_eq!(
        scope.check_at(1, "a_n = n^2 - n + 1"),
        Err(StepError::UnsupportedSeries)
    );
    let scope = SequenceScope::new(&["2, 5", "a_n = 3n - 1"]);
    assert_eq!(
        scope.check_at(1, "a_n = 3n - 1"),
        Err(StepError::UnsupportedSeries)
    );
    let scope = SequenceScope::new(&["2, 5", "a_2 = 5"]);
    assert_eq!(scope.check_at(1, "a_2 = 5"), right_a);
    // Conflicting context sources stay grey, never a silent choice.
    let scope = SequenceScope::new(&["2, 5, 8, 11", "a_1 = 9", "d = 3", "a_n = 3n - 1"]);
    assert_eq!(
        scope.check_at(3, "a_n = 3n - 1"),
        Err(StepError::ConflictingSequence)
    );
    // Index letters `x` and `e`, a literal `x`, and recursive forms refuse.
    let scope = SequenceScope::new(&["2, 5, 8, 11", "a_x = 3x - 1"]);
    assert_eq!(
        scope.check_at(1, "a_x = 3x - 1"),
        Err(StepError::SeriesVariable)
    );
    let scope = SequenceScope::new(&["2, 5, 8, 11", "a_n = 3x - 1"]);
    assert_eq!(
        scope.check_at(1, "a_n = 3x - 1"),
        Err(StepError::SeriesVariable)
    );
    let scope = SequenceScope::new(&["2, 5, 8, 11", "a_n = a_{n-1} + 3"]);
    assert_eq!(
        scope.check_at(1, "a_n = a_{n-1} + 3"),
        Err(StepError::SeriesVariable)
    );
    // The pair checker judges the two-line forms and refuses a mixed step.
    assert_eq!(check_step("2, 5, 8, 11", "a_n = 3n - 1"), Step::Right);
    assert_eq!(
        check_step("a_n = 3n - 1", "x = 3"),
        Step::Unsupported(StepError::MixedForms)
    );
}

#[test]
fn givens_accept_a_parameter_other_than_x() {
    let scope = GivenScope::new(&["given f(n) = n^2"]);
    assert_eq!(scope.definition_error(0), None);
    assert_eq!(scope.check("f(3) = 9"), Ok(Step::Right));
    assert_eq!(
        scope.check("f(3) = 8"),
        Ok(Step::Wrong {
            counterexample: Counterexample::numbers(Rational::from_int(9), Rational::from_int(8))
        })
    );
    // A literal `x` word in a non-`x` body refuses the definition.
    let scope = GivenScope::new(&["given f(t) = t + x"]);
    assert_eq!(scope.definition_error(0), Some(StepError::GivenForm));
    // A branch is written in the parameter letter.
    let scope = GivenScope::new(&["given f(t) = t^2, t >= 0"]);
    assert_eq!(scope.definition_error(0), None);
    assert_eq!(scope.check("f(3) = 9"), Ok(Step::Right));
    // A non-`x` body may call an `x` body, and inverses read the body in
    // its own parameter.
    let scope = GivenScope::new(&["given g(t) = t^2", "given f(x) = g(x) + 1"]);
    assert_eq!(scope.check("f(3) = 10"), Ok(Step::Right));
    let scope = GivenScope::new(&["given f(t) = 2t + 1"]);
    assert_eq!(scope.check("f^-1(7) = 3"), Ok(Step::Right));
}

#[test]
fn symbolic_closed_forms_are_proven_by_exact_polynomial_identity() {
    for line in [
        "sum_{k=1}^n 1 = n",
        "sum_{k=1}^n k = n(n+1)/2",
        "sum_{k=1}^n k^2 = n(n+1)(2n+1)/6",
        "sum_{k=1}^n k^3 = (n(n+1)/2)^2",
        "sum_{k=1}^n (2k-1) = n^2",
        "sum_{k=1}^n 3 = 3n",
        // A shifted start needs the empty-sum offset.
        "sum_{k=2}^n k = n(n+1)/2 - 1",
        "sum_{k=0}^n k = n(n+1)/2",
    ] {
        assert_eq!(
            series_claim(line),
            Ok(SeriesCheck::Right(SeriesResult::ClosedForm {
                index: 'k',
                bound: 'n'
            })),
            "{line}"
        );
    }
    // The numeric lane sums the written range whatever the index letter.
    assert_eq!(
        series_claim("sum_{n=1}^5 n = 15"),
        Ok(SeriesCheck::Right(SeriesResult::FiniteSum {
            value: Rational::from_int(15)
        }))
    );
    assert_eq!(
        series_claim("sum_{k=1}^5 k = 15"),
        Ok(SeriesCheck::Right(SeriesResult::FiniteSum {
            value: Rational::from_int(15)
        }))
    );
}

#[test]
fn wrong_closed_forms_are_red_at_one_exact_integer() {
    // A wrong coefficient, red at the first bound.
    assert_eq!(
        series_claim("sum_{k=1}^n k = n(n-1)/2"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::ClosedForm {
                at: 1,
                actual: Rational::ONE,
                claimed: Rational::ZERO,
            }
        })
    );
    // A form that matches at the first integer but breaks the recurrence.
    assert_eq!(
        series_claim("sum_{k=1}^n k = n"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::ClosedForm {
                at: 2,
                actual: Rational::from_int(3),
                claimed: Rational::from_int(2),
            }
        })
    );
    // A missing empty-sum offset after an index shift.
    assert_eq!(
        series_claim("sum_{k=2}^n k = n(n+1)/2"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::ClosedForm {
                at: 2,
                actual: Rational::from_int(2),
                claimed: Rational::from_int(3),
            }
        })
    );
    // A constant offset that matches no bound.
    assert_eq!(
        series_claim("sum_{k=1}^n k^2 = n(n+1)(2n+1)/6 + 1"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::ClosedForm {
                at: 1,
                actual: Rational::ONE,
                claimed: Rational::from_int(2),
            }
        })
    );
    // A nonzero empty sum can still cancel at the written start, so the
    // witness is the first bound where the two exact values really differ.
    assert_eq!(
        series_claim("sum_{k=1}^n k = n(n+1)/2 + 1 - n"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::ClosedForm {
                at: 2,
                actual: Rational::from_int(3),
                claimed: Rational::from_int(2),
            }
        })
    );
}

#[test]
fn closed_form_evidence_always_names_two_different_values() {
    for line in [
        "sum_{k=1}^n k = n(n-1)/2",
        "sum_{k=1}^n k = n",
        "sum_{k=2}^n k = n(n+1)/2",
        "sum_{k=1}^n k^2 = n(n+1)(2n+1)/6 + 1",
        "sum_{k=1}^n k = n(n+1)/2 + 1 - n",
        "sum_{k=1}^n 1 = 1",
        "sum_{k=1}^n k = 15",
    ] {
        let Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::ClosedForm { actual, claimed, .. },
        }) = series_claim(line)
        else {
            panic!("a planted closed-form error must be red: {line}");
        };
        assert_ne!(actual, claimed, "{line}");
    }
}

#[test]
fn unproven_symbolic_sums_stay_grey() {
    for (line, error) in [
        // A variable lower bound is not this slice.
        ("sum_{k=a}^n k = n(n+1)/2", StepError::SeriesVariable),
        // A non-polynomial term and a non-polynomial claimed form.
        ("sum_{k=1}^n k! = n", StepError::UnsupportedSeries),
        ("sum_{k=1}^n k = 2^n", StepError::UnsupportedSeries),
        // A second free letter on the claimed side.
        (
            "sum_{k=1}^n k = n(n+1)/2 + q",
            StepError::SeriesVariable,
        ),
        // The bound letter is also the index.
        ("sum_{n=1}^n n = n(n+1)/2", StepError::SeriesVariable),
        // Over the degree cap on either side.
        ("sum_{k=1}^n k^9 = n^10", StepError::SeriesRange),
    ] {
        assert_eq!(series_claim(line), Err(error), "{line}");
    }
}

#[test]
fn geometric_series_have_exact_sums_or_exact_divergence() {
    for (line, sum) in [
        ("sum_{n=1}^inf 1/2^n = 1", Rational::ONE),
        ("sum_{n=0}^inf 1/2^n = 2", Rational::from_int(2)),
        (
            "sum_{n=2}^inf 1/2^n = 1/2",
            Rational::new(1, 2).unwrap(),
        ),
        ("sum_{n=1}^inf 3*(1/2)^(n-1) = 6", Rational::from_int(6)),
        (
            "sum_{n=0}^inf (1/2)^(2n) = 4/3",
            Rational::new(4, 3).unwrap(),
        ),
        (
            "sum_{n=0}^inf (1/2)^(2(n+1)) = 1/3",
            Rational::new(1, 3).unwrap(),
        ),
        (
            "sum_{n=0}^inf 2^(-2n) = 4/3",
            Rational::new(4, 3).unwrap(),
        ),
        (
            "sum_{n=1}^inf (-1/2)^n = -1/3",
            Rational::new(-1, 3).unwrap(),
        ),
        ("sum_{n=1}^inf 0 = 0", Rational::ZERO),
    ] {
        assert_eq!(
            series_claim(line),
            Ok(SeriesCheck::Right(SeriesResult::Series {
                verdict: SeriesVerdict::ConvergesAbsolutely,
                sum: Some(sum),
            })),
            "{line}"
        );
    }
    assert_eq!(
        series_claim("sum_{n=1}^inf 1/2^n = 2"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Value {
                actual: Rational::ONE,
                claimed: Rational::from_int(2),
            }
        })
    );
    assert_eq!(
        series_claim("sum_{n=0}^inf (1/2)^(2n) = 2"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Value {
                actual: Rational::new(4, 3).unwrap(),
                claimed: Rational::from_int(2),
            }
        })
    );
    // A divergent geometric series cannot accept a finite sum, and a
    // convergence claim is red rather than grey.
    assert_eq!(
        series_claim("sum_{n=1}^inf 2^n = -1"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::Diverges,
                claimed: SeriesClaim::Sum(Rational::new(-1, 1).unwrap()),
            }
        })
    );
    assert!(matches!(
        series_claim("sum_{n=1}^inf 2^n diverges"),
        Ok(SeriesCheck::Right(SeriesResult::Series {
            verdict: SeriesVerdict::Diverges,
            sum: None
        }))
    ));
    assert!(matches!(
        series_claim("sum_{n=1}^inf 2^n converges"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::Diverges,
                claimed: SeriesClaim::Converges
            }
        })
    ));
    assert!(matches!(
        series_claim("sum_{n=1}^inf 1/2^n converges conditionally"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::ConvergesAbsolutely,
                claimed: SeriesClaim::ConvergesConditionally
            }
        })
    ));
    // The telescoping family has an exact partial-sum value, unlike a
    // convergence proof alone.
    assert_eq!(
        series_claim("sum_{n=1}^inf 1/(n(n+1)) = 1"),
        Ok(SeriesCheck::Right(SeriesResult::Series {
            verdict: SeriesVerdict::ConvergesAbsolutely,
            sum: Some(Rational::ONE),
        }))
    );
    assert_eq!(
        series_claim("sum_{n=1}^inf 1/2^n = pi"),
        Err(StepError::UnsupportedSeries)
    );
    // An exponent edge that cannot be represented exactly stays grey rather
    // than overflowing the affine exponent arithmetic.
    assert!(
        series_claim("sum_{n=0}^inf 2^((-2147483648n)/(-1)) converges").is_err()
    );
}

#[test]
fn p_series_verdicts_require_the_exact_exponent() {
    for line in [
        "sum_{n=1}^inf 1/n diverges",
        "sum_{n=1}^inf 1/n^2 converges",
        "sum_{n=1}^inf 1/n^2 converges absolutely",
        "sum_{n=1}^inf 1/n^0 diverges",
    ] {
        assert!(
            matches!(series_claim(line), Ok(SeriesCheck::Right(_))),
            "{line}"
        );
    }
    assert!(matches!(
        series_claim("sum_{n=1}^inf 1/n converges"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::Diverges,
                claimed: SeriesClaim::Converges
            }
        })
    ));
    assert!(matches!(
        series_claim("sum_{n=1}^inf 1/n^2 converges conditionally"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::ConvergesAbsolutely,
                claimed: SeriesClaim::ConvergesConditionally
            }
        })
    ));
    // Convergence is proven but the exact sum is not in this tree: grey, not
    // a guessed value and not a red mark.
    assert_eq!(
        series_claim("sum_{n=1}^inf 1/n^2 = 1"),
        Err(StepError::UnsupportedSeriesSum)
    );
    assert!(matches!(
        series_claim("sum_{n=1}^inf 1/n = 0"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::Diverges,
                ..
            }
        })
    ));
    // A p-series is only defined from index 1 or later.
    assert_eq!(
        series_claim("sum_{n=0}^inf 1/n^2 diverges"),
        Err(StepError::UnsupportedSeries)
    );
}

#[test]
fn alternating_p_series_separate_absolute_from_conditional() {
    for line in [
        "sum_{n=1}^inf (-1)^(n+1)/n converges conditionally",
        "sum_{n=1}^inf (-1)^(n+1)/n converges",
        "sum_{n=1}^inf (-1)^(n+1)/n^2 converges absolutely",
        "sum_{n=1}^inf (-1)^(n+1) diverges",
    ] {
        assert!(
            matches!(series_claim(line), Ok(SeriesCheck::Right(_))),
            "{line}"
        );
    }
    assert!(matches!(
        series_claim("sum_{n=1}^inf (-1)^(n+1)/n^2 converges conditionally"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::ConvergesAbsolutely,
                claimed: SeriesClaim::ConvergesConditionally
            }
        })
    ));
    assert!(matches!(
        series_claim("sum_{n=1}^inf (-1)^(n+1)/n diverges"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::ConvergesConditionally,
                claimed: SeriesClaim::Diverges
            }
        })
    ));
    // A valid alternating test proves convergence, never the sum.
    assert_eq!(
        series_claim("sum_{n=1}^inf (-1)^(n+1)/n = 0"),
        Err(StepError::UnsupportedSeriesSum)
    );
    assert_eq!(
        series_claim("sum_{n=1}^inf (-1)^(n+1)/n^2 = 0"),
        Err(StepError::UnsupportedSeriesSum)
    );
}

#[test]
fn ratio_test_proves_verdicts_for_rational_times_geometric_terms() {
    // The exact ratio limit is the geometric factor's magnitude: the
    // rational factor's shifted ratio tends to 1.
    for line in [
        "sum_{n=1}^inf n^2/2^n converges",
        "sum_{n=1}^inf n^2/2^n converges absolutely",
        "sum_{n=1}^inf n/2^n converges absolutely",
        "sum_{n=0}^inf n^2/2^n converges",
        "sum_{n=1}^inf (n+1)/3^n converges absolutely",
        "sum_{n=1}^inf n^2*(-1/2)^n converges absolutely",
        "sum_{n=1}^inf n^2*2^(-2n) converges absolutely",
        "sum_{n=1}^inf 1/(n*2^n) converges absolutely",
        // Degree 16 is the cap; the shifted ratio must stay within it.
        "sum_{n=1}^inf n^16/2^n converges absolutely",
    ] {
        assert_eq!(
            series_claim(line),
            Ok(SeriesCheck::Right(SeriesResult::Series {
                verdict: SeriesVerdict::ConvergesAbsolutely,
                sum: None,
            })),
            "{line}"
        );
    }
    for line in [
        "sum_{n=1}^inf 2^n/n diverges",
        "sum_{n=1}^inf 3^n/n^2 diverges",
        "sum_{n=1}^inf (-2)^n/n diverges",
    ] {
        assert_eq!(
            series_claim(line),
            Ok(SeriesCheck::Right(SeriesResult::Series {
                verdict: SeriesVerdict::Diverges,
                sum: None,
            })),
            "{line}"
        );
    }
    // Planted-error twins are red with the proven verdict.
    assert!(matches!(
        series_claim("sum_{n=1}^inf 2^n/n converges"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::Diverges,
                claimed: SeriesClaim::Converges
            }
        })
    ));
    assert!(matches!(
        series_claim("sum_{n=1}^inf 2^n/n converges conditionally"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::Diverges,
                claimed: SeriesClaim::ConvergesConditionally
            }
        })
    ));
    assert!(matches!(
        series_claim("sum_{n=1}^inf n^2/2^n diverges"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::ConvergesAbsolutely,
                claimed: SeriesClaim::Diverges
            }
        })
    ));
    assert!(matches!(
        series_claim("sum_{n=1}^inf n^2*2^(-2n) diverges"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::ConvergesAbsolutely,
                claimed: SeriesClaim::Diverges
            }
        })
    ));
    assert!(matches!(
        series_claim("sum_{n=1}^inf n^2/2^n converges conditionally"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::ConvergesAbsolutely,
                claimed: SeriesClaim::ConvergesConditionally
            }
        })
    ));
    assert!(matches!(
        series_claim("sum_{n=1}^inf 2^n/n = 0"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::Diverges,
                claimed: SeriesClaim::Sum(Rational::ZERO)
            }
        })
    ));
    // A ratio proof proves the verdict, never the sum.
    assert_eq!(
        series_claim("sum_{n=1}^inf n^2/2^n = 6"),
        Err(StepError::UnsupportedSeriesSum)
    );
    // A ratio limit of exactly one, a non-rational factor and an irrational
    // geometric base stay grey.
    for line in [
        "sum_{n=1}^inf 1/(n+1)^2 converges",
        "sum_{n=1}^inf sqrt(n)/2^n converges",
        "sum_{n=1}^inf n^2/e^n converges",
    ] {
        assert!(
            series_claim(line).is_err(),
            "{line} must be grey: {:?}",
            series_claim(line)
        );
    }
}

#[test]
fn telescoping_series_have_exact_partial_sum_values() {
    for (line, sum) in [
        ("sum_{n=1}^inf 1/(n(n+1)) = 1", Rational::ONE),
        (
            "sum_{n=2}^inf 1/(n(n+1)) = 1/2",
            Rational::new(1, 2).unwrap(),
        ),
        (
            "sum_{n=1}^inf 1/((n+1)(n+2)) = 1/2",
            Rational::new(1, 2).unwrap(),
        ),
        ("sum_{n=0}^inf 1/((n+1)(n+2)) = 1", Rational::ONE),
        ("sum_{n=1}^inf 2/(n(n+1)) = 2", Rational::from_int(2)),
        (
            "sum_{n=1}^inf 1/(n(n+2)) = 3/4",
            Rational::new(3, 4).unwrap(),
        ),
        (
            "sum_{n=1}^inf 1/((n+1)(n+3)) = 5/12",
            Rational::new(5, 12).unwrap(),
        ),
        (
            "sum_{n=1}^inf 1/((n+1/2)(n+3/2)) = 2/3",
            Rational::new(2, 3).unwrap(),
        ),
        (
            "sum_{n=1}^inf 1/((n-1/2)(n+1/2)) = 2",
            Rational::from_int(2),
        ),
        (
            "sum_{n=1}^inf 1/(2(n+1)(n+2)) = 1/4",
            Rational::new(1, 4).unwrap(),
        ),
        (
            "sum_{n=2}^inf (n-1)/((n-1)n(n+1)) = 1/2",
            Rational::new(1, 2).unwrap(),
        ),
        (
            "sum_{n=1}^inf 1/(n(n+7)) = 363/980",
            Rational::new(363, 980).unwrap(),
        ),
        (
            "sum_{n=1}^inf 1/(n(n+8)) = 761/2240",
            Rational::new(761, 2240).unwrap(),
        ),
        (
            "sum_{n=1}^inf 1/(n(n+16)) = 2436559/11531520",
            Rational::new(2_436_559, 11_531_520).unwrap(),
        ),
        ("sum_{n=1}^inf 1/n - 1/(n+1) = 1", Rational::ONE),
    ] {
        assert_eq!(
            series_claim(line),
            Ok(SeriesCheck::Right(SeriesResult::Series {
                verdict: SeriesVerdict::ConvergesAbsolutely,
                sum: Some(sum),
            })),
            "{line}"
        );
    }
    assert_eq!(
        series_claim("sum_{n=1}^inf 1/(n(n+1)) converges"),
        Ok(SeriesCheck::Right(SeriesResult::Series {
            verdict: SeriesVerdict::ConvergesAbsolutely,
            sum: Some(Rational::ONE),
        }))
    );
    // Wrong-value and wrong-verdict twins are red with exact evidence.
    assert_eq!(
        series_claim("sum_{n=1}^inf 1/(n(n+1)) = 3/2"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Value {
                actual: Rational::ONE,
                claimed: Rational::new(3, 2).unwrap(),
            }
        })
    );
    assert_eq!(
        series_claim("sum_{n=1}^inf 1/(n(n+2)) = 1"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Value {
                actual: Rational::new(3, 4).unwrap(),
                claimed: Rational::ONE,
            }
        })
    );
    assert!(matches!(
        series_claim("sum_{n=1}^inf 1/(n(n+1)) diverges"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: SeriesVerdict::ConvergesAbsolutely,
                claimed: SeriesClaim::Diverges
            }
        })
    ));
    // An undefined index, irrational poles and a non-rational value stay grey.
    assert_eq!(
        series_claim("sum_{n=1}^inf 1/(n(n+1)) = pi"),
        Err(StepError::UnsupportedSeries)
    );
    for line in [
        "sum_{n=0}^inf 1/(n(n+1)) = 1",
        "sum_{n=1}^inf 1/(n(n-1)) = 1",
        "sum_{n=1}^inf (n-1)/((n-1)n(n+1)) = 1",
        "sum_{n=1}^inf 1/(n^2+1) converges",
        "sum_{n=1}^inf 1/(n(n+17)) converges",
    ] {
        assert!(
            series_claim(line).is_err(),
            "{line} must be grey: {:?}",
            series_claim(line)
        );
    }
}

#[test]
fn taylor_polynomials_and_power_series_are_exact_or_grey() {
    for line in [
        "taylor x^2 at 1 degree 2 = 1 + 2(x-1) + (x-1)^2",
        "taylor (x+1)^2 at 0 degree 2 = 1 + 2x + x^2",
        "maclaurin e^x degree 3 = 1 + x + x^2/2 + x^3/6",
        "maclaurin sin(x) degree 3 = x - x^3/6",
        "maclaurin cos(x) degree 4 = 1 - x^2/2 + x^4/24",
        "maclaurin ln(1+x) degree 4 = x - x^2/2 + x^3/3 - x^4/4",
        "maclaurin 1/(1-x) degree 3 = 1 + x + x^2 + x^3",
        "taylor 1/(1-x) at 0 degree 2 = 1 + x + x^2",
    ] {
        assert!(
            matches!(
                taylor_claim(line),
                Ok(SeriesCheck::Right(SeriesResult::Taylor { .. }))
            ),
            "{line}"
        );
    }
    // An omitted factorial and a changed center are red with exact evidence.
    assert_eq!(
        taylor_claim("maclaurin e^x degree 3 = 1 + x + x^2/2 + x^3/3"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::TaylorCoefficient {
                power: 3,
                actual: Rational::new(1, 6).unwrap(),
                claimed: Rational::new(1, 3).unwrap(),
            }
        })
    );
    assert_eq!(
        taylor_claim("maclaurin x^3 degree 3 = (x-1)^3"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::TaylorCoefficient {
                power: 0,
                actual: Rational::ZERO,
                claimed: Rational::new(-1, 1).unwrap(),
            }
        })
    );
    // Equality with the function, an omitted term, a remainder, a non-supported
    // family or an undefined center stays grey rather than becoming red.
    for line in [
        "maclaurin e^x degree 3 = e^x",
        "taylor 1/(x-1) at 1 degree 2 = 1 + x + x^2",
        "maclaurin e^x degree 3 = 1 + x + x^2/2 + x^3/6 + R",
        "taylor x^2 at 1 degree 2",
        "taylor x^2 at 1 degree 13 = 1",
    ] {
        assert!(
            taylor_claim(line).is_err(),
            "{line} must be grey: {:?}",
            taylor_claim(line)
        );
    }
    assert!(matches!(
        taylor_claim("taylor x^2 at 1 degree 2 = 1 + 2(x-1)"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::TaylorCoefficient { power: 0, .. }
        })
    ));
    // Radius is checked separately from endpoints.
    for line in [
        "power series for e^x has radius infinity",
        "power series for sin(x) has radius infinity",
        "power series for x^2 has radius infinity",
        "power series for 1/(1-x) has radius 1",
        "power series for ln(1+x) has radius 1",
    ] {
        assert!(
            matches!(
                taylor_claim(line),
                Ok(SeriesCheck::Right(SeriesResult::PowerSeriesRadius { .. }))
            ),
            "{line}"
        );
    }
    assert_eq!(
        taylor_claim("power series for e^x has radius 1"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Radius {
                actual: RadiusValue::Infinite,
                claimed: RadiusValue::Finite(Rational::ONE),
            }
        })
    );
    assert_eq!(
        taylor_claim("power series for ln(1+x) has radius 2"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Radius {
                actual: RadiusValue::Finite(Rational::ONE),
                claimed: RadiusValue::Finite(Rational::from_int(2)),
            }
        })
    );
    for line in [
        "power series for ln(1+x) converges at x = 1",
        "power series for ln(1+x) diverges at x = -1",
        "power series for 1/(1-x) diverges at x = 1",
        "power series for 1/(1+x) diverges at x = -1",
    ] {
        assert!(
            matches!(
                taylor_claim(line),
                Ok(SeriesCheck::Right(SeriesResult::PowerSeriesEndpoint { .. }))
            ),
            "{line}"
        );
    }
    assert!(matches!(
        taylor_claim("power series for ln(1+x) converges absolutely at x = 1"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Endpoint {
                actual: SeriesVerdict::ConvergesConditionally,
                ..
            }
        })
    ));
    assert!(matches!(
        taylor_claim("power series for 1/(1-x) converges at x = 1"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Endpoint {
                actual: SeriesVerdict::Diverges,
                ..
            }
        })
    ));
    // There is no finite endpoint to judge for an everywhere-convergent series.
    assert!(taylor_claim("power series for e^x converges at x = 1").is_err());
}

#[test]
fn affine_scaled_maclaurin_and_power_series_are_exact_or_grey() {
    // An affine argument scales every coefficient by the matching power of
    // the scale, exactly.
    for line in [
        "maclaurin sin(2x) degree 3 = 2x - 4x^3/3",
        "maclaurin sin(2x) degree 5 = 2x - 4x^3/3 + 4x^5/15",
        "maclaurin cos(2x) degree 4 = 1 - 2x^2 + 2x^4/3",
        "maclaurin e^(2x) degree 3 = 1 + 2x + 2x^2 + 4x^3/3",
        "maclaurin ln(1+2x) degree 3 = 2x - 2x^2 + 8x^3/3",
        "maclaurin 1/(1-2x) degree 3 = 1 + 2x + 4x^2 + 8x^3",
        "maclaurin 1/(1+2x) degree 3 = 1 - 2x + 4x^2 - 8x^3",
        "maclaurin sin(x/2) degree 3 = x/2 - x^3/48",
        "taylor sin(2x) at 0 degree 3 = 2x - 4x^3/3",
    ] {
        assert!(
            matches!(
                taylor_claim(line),
                Ok(SeriesCheck::Right(SeriesResult::Taylor { .. }))
            ),
            "{line}"
        );
    }
    // Unscaled coefficients are red with the exact scaled coefficient.
    assert_eq!(
        taylor_claim("maclaurin sin(2x) degree 3 = x - (2x)^3/6"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::TaylorCoefficient {
                power: 1,
                actual: Rational::from_int(2),
                claimed: Rational::ONE,
            }
        })
    );
    assert_eq!(
        taylor_claim("maclaurin sin(2x) degree 3 = 2x - x^3/6"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::TaylorCoefficient {
                power: 3,
                actual: Rational::new(-4, 3).unwrap(),
                claimed: Rational::new(-1, 6).unwrap(),
            }
        })
    );
    assert_eq!(
        taylor_claim("maclaurin ln(1+2x) degree 2 = 2x - x^2"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::TaylorCoefficient {
                power: 2,
                actual: Rational::from_int(-2),
                claimed: Rational::from_int(-1),
            }
        })
    );
    // A shifted argument, a nonlinear argument and a nonzero center for a
    // scaled family would need a transcendental coefficient: grey.
    for line in [
        "maclaurin sin(2x+1) degree 3 = 2x - 4x^3/3",
        "maclaurin ln(1+x^2) degree 2 = x^2",
        "maclaurin sin(x^2) degree 3 = 0",
        "taylor sin(2x) at 1 degree 3 = 2x - 4x^3/3",
    ] {
        assert!(
            taylor_claim(line).is_err(),
            "{line} must be grey: {:?}",
            taylor_claim(line)
        );
    }
    // The radius scales by the reciprocal of the argument scale.
    for line in [
        "power series for ln(1+2x) has radius 1/2",
        "power series for 1/(1-2x) has radius 1/2",
        "power series for 1/(1+2x) has radius 1/2",
        "power series for sin(2x) has radius infinity",
        "power series for e^(2x) has radius infinity",
    ] {
        assert!(
            matches!(
                taylor_claim(line),
                Ok(SeriesCheck::Right(SeriesResult::PowerSeriesRadius { .. }))
            ),
            "{line}"
        );
    }
    assert_eq!(
        taylor_claim("power series for ln(1+2x) has radius 1"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Radius {
                actual: RadiusValue::Finite(Rational::new(1, 2).unwrap()),
                claimed: RadiusValue::Finite(Rational::ONE),
            }
        })
    );
    assert_eq!(
        taylor_claim("power series for 1/(1-2x) has radius 2"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Radius {
                actual: RadiusValue::Finite(Rational::new(1, 2).unwrap()),
                claimed: RadiusValue::Finite(Rational::from_int(2)),
            }
        })
    );
    for line in [
        "power series for ln(1+2x) converges conditionally at x = 1/2",
        "power series for ln(1+2x) diverges at x = -1/2",
        "power series for 1/(1-2x) diverges at x = 1/2",
        "power series for 1/(1-2x) diverges at x = -1/2",
    ] {
        assert!(
            matches!(
                taylor_claim(line),
                Ok(SeriesCheck::Right(SeriesResult::PowerSeriesEndpoint { .. }))
            ),
            "{line}"
        );
    }
    assert!(matches!(
        taylor_claim("power series for ln(1+2x) converges absolutely at x = 1/2"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Endpoint {
                actual: SeriesVerdict::ConvergesConditionally,
                ..
            }
        })
    ));
    assert!(matches!(
        taylor_claim("power series for 1/(1-2x) converges at x = 1/2"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Endpoint {
                actual: SeriesVerdict::Diverges,
                ..
            }
        })
    ));
}

#[test]
fn the_term_test_and_sequences_use_exact_limits() {
    for line in [
        "sum_{n=1}^inf n/(n+1) diverges",
        "sum_{n=1}^inf 1/n^2 + 1 diverges",
        "sequence 1/n converges to 0",
        "sequence n diverges",
        "sequence (1/2)^n converges to 0",
        "sequence (-1)^n diverges",
    ] {
        assert!(
            matches!(series_claim(line), Ok(SeriesCheck::Right(_))),
            "{line}"
        );
    }
    assert_eq!(
        series_claim("sequence 1/n converges to 1"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Sequence {
                actual: LimitValue::Finite(Rational::ZERO),
                claimed: SequenceClaim::Value(Rational::ONE),
            }
        })
    );
    assert!(matches!(
        series_claim("sequence 1/n diverges"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Sequence {
                actual: LimitValue::Finite(Rational::ZERO),
                claimed: SequenceClaim::Diverges
            }
        })
    ));
    assert!(matches!(
        series_claim("sequence n converges"),
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Sequence {
                actual: LimitValue::PositiveInfinity,
                claimed: SequenceClaim::Converges
            }
        })
    ));
    // A term-test limit of zero is conclusive for nothing; a shifted p-series
    // and a general rational form stay grey until a test proves a verdict.
    for line in [
        "sum_{n=1}^inf (n+1)/(n^2+1) converges",
        "sum_{n=1}^inf 1/(n+1) diverges",
        "sum_{n=1}^inf (n^2-1)/(n-1) diverges",
        "sequence 1/(n-1) converges to 0",
        "sequence 0^(n-2) converges to 0",
        "sequence (-1)^n/n converges to 0",
        "sequence sin(n) diverges",
        "sequence 1/n converges to pi",
    ] {
        assert!(
            series_claim(line).is_err(),
            "{line} must be grey: {:?}",
            series_claim(line)
        );
    }
}

fn stats_value(line: &str) -> StatsEvidence {
    match stats_claim(line) {
        Ok(StatsCheck::Wrong { evidence }) => evidence,
        other => panic!("{line} must be proven wrong: {other:?}"),
    }
}

#[test]
fn stats_inline_mean_median_mode_and_range() {
    for line in [
        "mean of [2, 3, 3, 7, 10] = (2+3+3+7+10)/5 = 5",
        "median of [2, 3, 3, 7, 10] = 3",
        "mode of [2, 3, 3, 7, 10] = 3",
        "range of [2, 3, 3, 7, 10] = 10-2 = 8",
        "mean of [3, 1, 2] = 2",
        "median of [7] = 7",
        "range of [7] = 0",
        "mean of [-3, 1, 2] = 0",
        "range of [-3, 1, 2] = 5",
        "median of [-1, -2, -3] = -2",
    ] {
        assert_eq!(stats_claim(line), Ok(StatsCheck::Right), "{line}");
    }
    assert_eq!(
        stats_value("mean of [2, 3, 3, 7, 10] = (2+3+3+7+10)/5 = 4"),
        StatsEvidence::Value {
            statistic: StatKind::Mean,
            actual: Rational::from_int(5),
            claimed: Rational::from_int(4),
        }
    );
    assert_eq!(
        stats_value("median of [2, 3, 3, 7, 10] = 4"),
        StatsEvidence::Value {
            statistic: StatKind::Median,
            actual: Rational::from_int(3),
            claimed: Rational::from_int(4),
        }
    );
    assert_eq!(
        stats_value("mode of [2, 3, 3, 7, 10] = 2"),
        StatsEvidence::Value {
            statistic: StatKind::Mode,
            actual: Rational::from_int(3),
            claimed: Rational::from_int(2),
        }
    );
    assert_eq!(
        stats_value("range of [2, 3, 3, 7, 10] = 9"),
        StatsEvidence::Value {
            statistic: StatKind::Range,
            actual: Rational::from_int(8),
            claimed: Rational::from_int(9),
        }
    );
}

#[test]
fn stats_even_median_and_exact_fraction_and_decimal_data() {
    // An even count averages the two middle values exactly.
    assert_eq!(
        stats_claim("median of [4, 6, 7, 9] = (6+7)/2 = 6.5"),
        Ok(StatsCheck::Right)
    );
    assert_eq!(
        stats_value("median of [4, 6, 7, 9] = 7"),
        StatsEvidence::Value {
            statistic: StatKind::Median,
            actual: Rational::new(13, 2).unwrap(),
            claimed: Rational::from_int(7),
        }
    );
    // Fractions and terminating decimals are the same exact rationals.
    assert_eq!(
        stats_claim("mean of [1/2, 0.5, 1/4] = 5/12"),
        Ok(StatsCheck::Right)
    );
    assert_eq!(
        stats_claim("mode of [1/2, 0.5, 2] = 0.5"),
        Ok(StatsCheck::Right)
    );
    // A decimal claim is exact, never a tolerance: 0.41 is not 5/12.
    assert_eq!(
        stats_value("mean of [1/2, 0.5, 1/4] = 0.41"),
        StatsEvidence::Value {
            statistic: StatKind::Mean,
            actual: Rational::new(5, 12).unwrap(),
            claimed: Rational::new(41, 100).unwrap(),
        }
    );
    // 0.1 + 0.2 is exactly 3/10 here; no float rounding is involved.
    assert_eq!(
        stats_claim("mean of [0.1, 0.2] = 3/20 = 0.15"),
        Ok(StatsCheck::Right)
    );
    assert_eq!(
        stats_value("mean of [0.1, 0.2] = 0.1500000001"),
        StatsEvidence::Value {
            statistic: StatKind::Mean,
            actual: Rational::new(3, 20).unwrap(),
            claimed: Rational::new(1500000001, 10000000000).unwrap(),
        }
    );
}

#[test]
fn stats_mode_needs_one_value_repeated_most() {
    // Tied modes, all-distinct data and a lone value have no mode to check.
    for line in [
        "mode of [1, 2, 2, 3, 3] = 2",
        "mode of [1, 2, 2, 3, 3] = 3",
        "mode of [1, 2, 3] = 1",
        "mode of [7] = 7",
    ] {
        assert_eq!(
            stats_claim(line),
            Err(StepError::UnsupportedStats),
            "{line} must stay grey"
        );
    }
    assert_eq!(
        stats_claim("mode of [5, 5, 5] = 5"),
        Ok(StatsCheck::Right)
    );
}

#[test]
fn stats_median_of_halves_quartiles_iqr_and_fences() {
    for line in [
        "Q1 of [1, 2, 3, 4, 5, 6, 7, 8] = 2.5",
        "Q3 of [1, 2, 3, 4, 5, 6, 7, 8] = 13/2",
        "IQR of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 - Q1 = 4",
        "lower fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q1 - 1.5*IQR = -7/2",
        "lower fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q1 - 3/2*IQR = -3.5",
        "upper fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 + 1.5(IQR) = 25/2",
        "upper fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 + 1.5IQR = 12.5",
        "Q1 of [1, 2, 3, 4] = 3/2",
        "Q3 of [1, 2, 3, 4] = 7/2",
        "IQR of [1, 2, 3, 4] = 2",
        // With an odd count the overall median is in neither half.
        "Q1 of [1, 2, 3, 4, 5] = 3/2",
        "Q3 of [1, 2, 3, 4, 5] = 9/2",
        "IQR of [1, 2, 3, 4, 5] = 3",
    ] {
        assert_eq!(stats_claim(line), Ok(StatsCheck::Right), "{line}");
    }
}

#[test]
fn stats_quartile_convention_differences_stay_grey() {
    // Values another quartile convention could explain are never red.
    for line in [
        "Q1 of [1, 2, 3, 4, 5, 6, 7, 8] = 11/4",
        "Q3 of [1, 2, 3, 4, 5, 6, 7, 8] = 25/4",
        "IQR of [1, 2, 3, 4, 5, 6, 7, 8] = 7/2",
        "lower fence of [1, 2, 3, 4, 5, 6, 7, 8] = -3",
        "upper fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 + 1.5*IQR = 23/2",
        "Q1 of [1, 2, 3, 4, 5] = 2",
    ] {
        assert_eq!(
            stats_claim(line),
            Err(StepError::UnsupportedStats),
            "{line} must stay grey"
        );
    }
    // Too few values for halves at all is likewise grey.
    for line in [
        "Q1 of [1, 2, 3] = 3/2",
        "IQR of [1, 2] = 1/2",
        "upper fence of [9] = 9",
    ] {
        assert_eq!(
            stats_claim(line),
            Err(StepError::UnsupportedStats),
            "{line} must stay grey"
        );
    }
}

#[test]
fn stats_wrong_fence_multiplier_is_red() {
    assert_eq!(
        stats_value("upper fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 + IQR = 21/2"),
        StatsEvidence::FenceMultiplier {
            statistic: StatKind::UpperFence,
            expected: Rational::new(3, 2).unwrap(),
            claimed: Rational::ONE,
            fence: Rational::new(25, 2).unwrap(),
        }
    );
    assert_eq!(
        stats_value("upper fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 + 2*IQR = 29/2"),
        StatsEvidence::FenceMultiplier {
            statistic: StatKind::UpperFence,
            expected: Rational::new(3, 2).unwrap(),
            claimed: Rational::from_int(2),
            fence: Rational::new(25, 2).unwrap(),
        }
    );
    // The lower fence subtracts the same multiple.
    assert_eq!(
        stats_value("lower fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q1 + 1.5*IQR = 17/2"),
        StatsEvidence::FenceMultiplier {
            statistic: StatKind::LowerFence,
            expected: Rational::new(-3, 2).unwrap(),
            claimed: Rational::new(3, 2).unwrap(),
            fence: Rational::new(-7, 2).unwrap(),
        }
    );
    assert_eq!(
        stats_value("lower fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q1 - IQR = 3/2"),
        StatsEvidence::FenceMultiplier {
            statistic: StatKind::LowerFence,
            expected: Rational::new(-3, 2).unwrap(),
            claimed: Rational::new(-1, 1).unwrap(),
            fence: Rational::new(-7, 2).unwrap(),
        }
    );
    // The reported multiple is the coefficient of the parsed expression,
    // wherever it is written.
    assert_eq!(
        stats_value("upper fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 + IQR*2 = 29/2"),
        StatsEvidence::FenceMultiplier {
            statistic: StatKind::UpperFence,
            expected: Rational::new(3, 2).unwrap(),
            claimed: Rational::from_int(2),
            fence: Rational::new(25, 2).unwrap(),
        }
    );
    assert_eq!(
        stats_value("upper fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 + (-1.5)*IQR = 1/2"),
        StatsEvidence::FenceMultiplier {
            statistic: StatKind::UpperFence,
            expected: Rational::new(3, 2).unwrap(),
            claimed: Rational::new(-3, 2).unwrap(),
            fence: Rational::new(25, 2).unwrap(),
        }
    );
}

#[test]
fn stats_fence_spellings_of_the_right_multiple_are_green() {
    // Every exact spelling of the signed 3/2 multiple is the fence.
    for line in [
        "upper fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 + IQR + IQR/2 = 25/2",
        "upper fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 + IQR*1.5 = 25/2",
        "upper fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 + IQR*3/2 = 25/2",
        "upper fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 + (1.5)*IQR = 25/2",
        "upper fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 + (3/2)*IQR = 25/2",
        "upper fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 - -1.5*IQR = 25/2",
        "lower fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q1 + IQR*(-1.5) = -7/2",
    ] {
        assert_eq!(stats_claim(line), Ok(StatsCheck::Right), "{line}");
    }
    // With IQR = 0 the multiple does not change the fence value.
    for line in [
        "upper fence of [5, 5, 5, 5] = Q3 + IQR = 5",
        "upper fence of [5, 5, 5, 5] = Q3 + 2*IQR = 5",
        "lower fence of [5, 5, 5, 5] = Q1 - IQR = 5",
    ] {
        assert_eq!(stats_claim(line), Ok(StatsCheck::Right), "{line}");
    }
}

#[test]
fn stats_data_size_boundary_and_shared_grammar() {
    let ones = |count: usize| {
        format!(
            "mean of [{}] = 1",
            vec!["1"; count].join(", ")
        )
    };
    assert_eq!(stats_claim(&ones(512)), Ok(StatsCheck::Right));
    assert_eq!(stats_claim(&ones(513)), Err(StepError::StatsForm));
    // Percentages and implicit multiplication are exact shared grammar.
    for line in [
        "mean of [50%, 2] = 5/4",
        "mean of [1, 2, 3] = 200%",
        "mean of [2(3), 0] = 3",
    ] {
        assert_eq!(stats_claim(line), Ok(StatsCheck::Right), "{line}");
    }
}

#[test]
fn stats_malformed_lists_chains_and_contexts_stay_grey() {
    for line in [
        "mean of [1, 2,] = 3/2",
        "mean of [1 2] = 3/2",
        "mean of [] = 0",
        "mean of [1, x] = 1",
        "mean of [1, 2 = 3/2",
        "mean of [1, 2] ≈ 1.5",
        "mean of [1, 2] = x",
        "mean of [1, 2] =",
        "mean of [1, 2] = 1 < 2",
        "mean of [0^0, 1] = 1/2",
        "mean of [1, 2] = 0^0 + 3/2",
        "mean of [1/(1-1)] = 0",
    ] {
        assert_eq!(
            stats_claim(line),
            Err(StepError::StatsForm),
            "{line} must stay grey"
        );
    }
    // A scoped claim without a box scope has no data to check against.
    assert_eq!(stats_claim("mean = 2"), Err(StepError::StatsContext));
    // An unreadable link in an otherwise matching chain is grey, while a
    // readable wrong link is red even when another link cannot be read.
    assert_eq!(
        stats_claim("mean of [1, 2, 3] = G = 2"),
        Err(StepError::StatsForm)
    );
    assert_eq!(
        stats_value("mean of [1, 2, 3] = G = 3"),
        StatsEvidence::Value {
            statistic: StatKind::Mean,
            actual: Rational::from_int(2),
            claimed: Rational::from_int(3),
        }
    );
    // Overflow is grey, never a wrapped value.
    assert_eq!(
        stats_claim("mean of [170141183460469231731687303715884105727, 1] = 0"),
        Err(StepError::Overflow)
    );
    assert_eq!(
        stats_claim("mean of [999999999999999999999999999999999999999] = 0"),
        Err(StepError::StatsForm)
    );
}

#[test]
fn stats_claim_shapes_belong_to_one_lane() {
    for line in [
        "mean = 2",
        "Median = 2",
        "mean of [1, 2] = 3/2",
        "Q1 = 2",
        "q3 = 2",
        "IQR = 4",
        "lower fence = 0",
        "upper fence of [1, 2, 3, 4] = 7",
        "mean of [1,2 = 2",
        "mean of[1, 2] = 3/2",
        "median of   [1, 2] = 3/2",
        // A variance or standard deviation without a stated divisor is
        // claimed here so it stays grey instead of falling to algebra.
        "variance of [1, 2] = 1",
        "variance = 1/4",
        "standard deviation = 1/2",
        "population variance of [1, 2, 3, 4] = 5/4",
        "sample variance = 5/3",
        "weighted mean = 7/2",
    ] {
        assert!(is_stats_claim(line), "{line}");
    }
    for line in [
        "mean",
        "the mean is 2",
        "2x = 4",
        "data [1, 2]",
        "range of motion = 5",
        "mean of the values is 2",
        "median of x = 3",
        "mean of = 2",
    ] {
        assert!(!is_stats_claim(line), "{line}");
    }
    assert!(is_stats_declaration("data = [1, 2]"));
    assert!(is_stats_declaration("data=[1,2]"));
    assert!(is_stats_declaration("data = [1,"));
    assert!(is_stats_declaration("weights = [1, 3]"));
    assert!(is_stats_declaration("weights=[1,3]"));
    assert!(!is_stats_declaration("weighted mean = 7/2"));
    assert!(!is_stats_declaration("database = [1, 2]"));
    assert!(!is_stats_declaration("mean = 2"));
}

#[test]
fn stats_scope_reads_one_list_per_box() {
    let scope = StatsScope::new(&[
        "data = [2, 3, 3, 7, 10]",
        "mean = 5",
    ]);
    assert!(scope.is_declaration(0));
    assert_eq!(scope.declaration_error(0), None);
    assert_eq!(scope.check("mean = 5"), Ok(StatsCheck::Right));
    assert_eq!(
        scope.check("median = 4"),
        Ok(StatsCheck::Wrong {
            evidence: StatsEvidence::Value {
                statistic: StatKind::Median,
                actual: Rational::from_int(3),
                claimed: Rational::from_int(4),
            },
        })
    );
    // The declaration may follow its claims in the same box.
    let later = StatsScope::new(&["mean = 2", "data = [1, 2, 3]"]);
    assert_eq!(later.check("mean = 2"), Ok(StatsCheck::Right));
    // Repeating the same list is one context, in any exact notation.
    let repeated = StatsScope::new(&["data = [1, 2]", "data = [2/2, 2]"]);
    assert_eq!(repeated.declaration_error(1), None);
    assert_eq!(repeated.check("mean = 3/2"), Ok(StatsCheck::Right));
    // Inline claims carry their own list and ignore a broken scope.
    let broken = StatsScope::new(&["data = [1,", "data = [9]"]);
    assert_eq!(
        broken.check("mean of [1, 2, 3] = 2"),
        Ok(StatsCheck::Right)
    );
}

#[test]
fn stats_scope_conflicts_and_bad_lists_make_claims_grey() {
    // No declaration at all.
    let missing = StatsScope::new(&["mean = 2"]);
    assert_eq!(missing.check("mean = 2"), Err(StepError::StatsContext));
    // Two different lists in one box cannot both be the data.
    let conflict = StatsScope::new(&["data = [1, 2]", "data = [1, 3]"]);
    assert_eq!(
        conflict.declaration_error(0),
        Some(StepError::StatsContext)
    );
    assert_eq!(
        conflict.declaration_error(1),
        Some(StepError::StatsContext)
    );
    assert_eq!(conflict.check("mean = 2"), Err(StepError::StatsContext));
    // A malformed or empty declaration is grey where written and leaves no
    // usable context, even beside a valid declaration.
    for bad in ["data = [1,", "data = []", "data = [1,,2]", "data [1, 2]"] {
        let scope = StatsScope::new(&[bad]);
        assert!(scope.is_declaration(0), "{bad}");
        assert_eq!(
            scope.declaration_error(0),
            Some(StepError::StatsForm),
            "{bad}"
        );
        assert_eq!(scope.check("mean = 1"), Err(StepError::StatsContext));
    }
    let mixed = StatsScope::new(&["data = [1, 2]", "data = [3,"]);
    assert_eq!(mixed.check("mean = 3/2"), Err(StepError::StatsContext));
}

#[test]
fn stats_lines_route_as_one_self_contained_lane() {
    assert_eq!(
        check_step("mean of [1, 2, 3] = 2", "mean of [1, 2, 3] = 2"),
        Step::Right
    );
    assert_eq!(
        check_step("2x+6=14", "mean of [1, 2, 3] = 2"),
        Step::Right
    );
    assert!(matches!(
        check_step("2x+6=14", "mean of [1, 2, 3] = 3"),
        Step::Wrong { .. }
    ));
    assert_eq!(
        check_step("mean of [1, 2, 3] = 2", "2x=8"),
        Step::Unsupported(StepError::MixedForms)
    );
    // The pair checker has no box, so a scoped claim stays grey there.
    assert_eq!(
        check_step("2x+6=14", "mean = 2"),
        Step::Unsupported(StepError::StatsContext)
    );
    assert!(is_relation("mean of [1, 2, 3] = 2"));
    assert!(!is_equation("mean of [1, 2, 3] = 2"));
}

#[test]
fn stats_variance_and_sample_variance_are_exact() {
    let scope = StatsScope::new(&["data = [1, 2, 3, 4]"]);
    for line in ["population variance = 5/4", "population variance = 1.25"] {
        assert_eq!(scope.check(line), Ok(StatsCheck::Right), "{line}");
    }
    assert_eq!(
        scope.check("population variance = 5/3"),
        Ok(StatsCheck::Wrong {
            evidence: StatsEvidence::Value {
                statistic: StatKind::PopulationVariance,
                actual: Rational::new(5, 4).unwrap(),
                claimed: Rational::new(5, 3).unwrap(),
            }
        })
    );
    assert_eq!(
        scope.check("sample variance = 5/3"),
        Ok(StatsCheck::Right)
    );
    // The classic `n` versus `n - 1` swap is red with both exact values.
    assert_eq!(
        scope.check("sample variance = 5/4"),
        Ok(StatsCheck::Wrong {
            evidence: StatsEvidence::Value {
                statistic: StatKind::SampleVariance,
                actual: Rational::new(5, 3).unwrap(),
                claimed: Rational::new(5, 4).unwrap(),
            }
        })
    );
    // Even, odd, negative and decimal lists stay exact.
    assert_eq!(
        StatsScope::new(&["data = [0.1, 0.2]"]).check("population variance = 1/400"),
        Ok(StatsCheck::Right)
    );
    assert_eq!(
        StatsScope::new(&["data = [-1, 1]"]).check("population variance = 1"),
        Ok(StatsCheck::Right)
    );
    assert_eq!(
        StatsScope::new(&["data = [5]"]).check("population variance = 0"),
        Ok(StatsCheck::Right)
    );
    // A chain of exact values is judged link by link, like every other
    // statistic.
    assert_eq!(
        StatsScope::new(&["data = [2, 4, 6]"]).check("population variance = 8/3 = 2*(4/3)"),
        Ok(StatsCheck::Right)
    );
    // An odd-length list has an exact sample variance too.
    assert_eq!(
        StatsScope::new(&["data = [2, 4, 6]"]).check("sample variance = 4"),
        Ok(StatsCheck::Right)
    );
    assert_eq!(
        StatsScope::new(&["data = [2, 4, 6]"]).check("sample variance = 8/3"),
        Ok(StatsCheck::Wrong {
            evidence: StatsEvidence::Value {
                statistic: StatKind::SampleVariance,
                actual: Rational::from_int(4),
                claimed: Rational::new(8, 3).unwrap(),
            }
        })
    );
}

#[test]
fn stats_weighted_means_use_one_exact_weights_list() {
    let scope = StatsScope::new(&["data = [2, 4]", "weights = [1, 3]"]);
    assert_eq!(scope.check("weighted mean = 7/2"), Ok(StatsCheck::Right));
    assert_eq!(
        scope.check("weighted mean = 3"),
        Ok(StatsCheck::Wrong {
            evidence: StatsEvidence::Value {
                statistic: StatKind::WeightedMean,
                actual: Rational::new(7, 2).unwrap(),
                claimed: Rational::from_int(3),
            }
        })
    );
    // The same data with the weights applied to the wrong positions is red
    // with the exact value those weights give.
    let swapped = StatsScope::new(&["data = [2, 4]", "weights = [3, 1]"]);
    assert_eq!(
        swapped.check("weighted mean = 7/2"),
        Ok(StatsCheck::Wrong {
            evidence: StatsEvidence::Value {
                statistic: StatKind::WeightedMean,
                actual: Rational::new(5, 2).unwrap(),
                claimed: Rational::new(7, 2).unwrap(),
            }
        })
    );
    // Odd counts and negative data are still exact.
    assert_eq!(
        StatsScope::new(&["data = [-2, 0, 4]", "weights = [1, 2, 1]"])
            .check("weighted mean = 1/2"),
        Ok(StatsCheck::Right)
    );
    // Weights bind to the written positions, so a descending list pairs the
    // weights the other way round.
    assert_eq!(
        StatsScope::new(&["data = [4, 2]", "weights = [3, 1]"]).check("weighted mean = 7/2"),
        Ok(StatsCheck::Right)
    );
    assert_eq!(
        StatsScope::new(&["data = [4, 2]", "weights = [1, 3]"]).check("weighted mean = 7/2"),
        Ok(StatsCheck::Wrong {
            evidence: StatsEvidence::Value {
                statistic: StatKind::WeightedMean,
                actual: Rational::new(5, 2).unwrap(),
                claimed: Rational::new(7, 2).unwrap(),
            }
        })
    );
    // Decimal data and decimal weights are still exact rationals.
    assert_eq!(
        StatsScope::new(&["data = [0.1, 0.2]", "weights = [1, 3]"])
            .check("weighted mean = 7/40"),
        Ok(StatsCheck::Right)
    );
    // Weights do not change any other statistic.
    assert_eq!(scope.check("mean = 3"), Ok(StatsCheck::Right));
    assert_eq!(scope.check("population variance = 1"), Ok(StatsCheck::Right));
}

#[test]
fn stats_standard_deviation_needs_an_exact_rational_square() {
    let scope = StatsScope::new(&["data = [0, 2]"]);
    assert_eq!(
        scope.check("population standard deviation = 1"),
        Ok(StatsCheck::Right)
    );
    assert_eq!(
        scope.check("population standard deviation = 2"),
        Ok(StatsCheck::Wrong {
            evidence: StatsEvidence::Value {
                statistic: StatKind::PopulationStdDev,
                actual: Rational::ONE,
                claimed: Rational::from_int(2),
            }
        })
    );
    // The sample variance of `[1, 2]` is `2`, whose square root is not a
    // rational, so every claim about it stays grey, including a rounded
    // decimal.
    for line in [
        "sample standard deviation = 1",
        "sample standard deviation = 1.41",
    ] {
        assert_eq!(
            StatsScope::new(&["data = [1, 2]"]).check(line),
            Err(StepError::UnsupportedStats),
            "{line}"
        );
    }
    for line in [
        "population standard deviation = 0.82",
        "population standard deviation = 4/5",
    ] {
        assert_eq!(
            StatsScope::new(&["data = [1, 2, 3]"]).check(line),
            Err(StepError::UnsupportedStats),
            "{line}"
        );
    }
}

#[test]
fn stats_divisor_conventions_and_bad_weights_stay_grey() {
    let scope = StatsScope::new(&["data = [1, 2, 3, 4]"]);
    // A bare name does not state whether the divisor is `n` or `n - 1`.
    assert_eq!(scope.check("variance = 5/4"), Err(StepError::StatsForm));
    assert_eq!(
        scope.check("standard deviation = 1"),
        Err(StepError::StatsForm)
    );
    // A one-value sample variance has a zero divisor.
    assert_eq!(
        StatsScope::new(&["data = [5]"]).check("sample variance = 1"),
        Err(StepError::UnsupportedStats)
    );
    // Missing, mismatched and zero-total weights are not judged.
    assert_eq!(
        StatsScope::new(&["data = [2, 4]"]).check("weighted mean = 3"),
        Err(StepError::StatsContext)
    );
    assert_eq!(
        StatsScope::new(&["data = [2, 4]", "weights = [1, 2, 3]"])
            .check("weighted mean = 3"),
        Err(StepError::StatsContext)
    );
    assert_eq!(
        StatsScope::new(&["data = [2, 4]", "weights = [0, 0]"]).check("weighted mean = 3"),
        Err(StepError::UnsupportedStats)
    );
    // Conflicting data lists and conflicting weights lists each keep the
    // dependent claims grey.
    assert_eq!(
        StatsScope::new(&["data = [1, 2]", "data = [1, 2, 3]"]).check("population variance = 1"),
        Err(StepError::StatsContext)
    );
    assert_eq!(
        StatsScope::new(&["data = [1, 2]", "weights = [1, 1]", "weights = [2, 1]"])
            .check("weighted mean = 1"),
        Err(StepError::StatsContext)
    );
    // An unreadable or empty list is grey, never a guessed value.
    assert_eq!(
        StatsScope::new(&["data = [1, x]"]).check("population variance = 0"),
        Err(StepError::StatsContext)
    );
    assert_eq!(
        StatsScope::new(&["data = [1, 2]", "weights = [1, y]"]).check("weighted mean = 1"),
        Err(StepError::StatsContext)
    );
    assert_eq!(
        StatsScope::new(&["data = []"]).check("population variance = 0"),
        Err(StepError::StatsContext)
    );
    // Exact arithmetic that overflows stays grey.
    assert_eq!(
        StatsScope::new(&["data = [170141183460469231731687303715884105727, 0, 0]"])
            .check("population variance = 1"),
        Err(StepError::Overflow)
    );
}

#[test]
fn stats_variance_lines_route_as_one_self_contained_lane() {
    for line in [
        "population variance = 5/4",
        "sample variance = 5/3",
        "weighted mean = 7/2",
        "variance = 5/4",
    ] {
        assert!(is_stats_claim(line), "{line}");
        assert!(is_relation(line), "{line}");
        assert!(!is_equation(line), "{line}");
        assert!(!is_identity(line), "{line}");
    }
    assert!(is_stats_declaration("weights = [1, 3]"));
    assert!(is_stats_declaration("weights [1, 3]"));
    assert!(!is_stats_declaration("weighted mean = 7/2"));
    // A scoped variance claim without a list is grey, never guessed.
    assert_eq!(
        check_step("2x+6=14", "population variance = 5/4"),
        Step::Unsupported(StepError::StatsContext)
    );
    // An inline list is checked on its own.
    assert_eq!(
        check_step("2x+6=14", "population variance of [1, 2, 3, 4] = 5/4"),
        Step::Right
    );
}


#[test]
fn discrete_logic_equivalences_use_exhaustive_truth_tables() {
    for line in [
        "(p ∧ q) ↔ (q ∧ p)",
        "p ↔ p",
        "¬¬p ↔ p",
        "p ∨ q ∧ r ↔ q ∧ r ∨ p",
        "(p → q) ↔ (¬q → ¬p)",
        "p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r)",
        "p & q <-> q & p",
        "p -> q ↔ ¬p ∨ q",
    ] {
        assert_eq!(discrete_claim(line), Ok(DiscreteCheck::Right), "{line}");
    }
    assert_eq!(
        discrete_claim("¬(p ∧ q) ↔ (¬p ∧ ¬q)"),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::Logic {
                assignment: vec![('p', true), ('q', false)],
                left: true,
                right: false,
            },
        })
    );
    assert!(matches!(
        discrete_claim("(p → q) ↔ (q → p)"),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::Logic { left: true, right: false, .. } | DiscreteEvidence::Logic { left: false, right: true, .. }
        })
    ));
    assert!(matches!(
        discrete_claim("p ↔ ¬p"),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::Logic { .. }
        })
    ));
    // Eleven variables exceed the documented truth-table cap.
    let vars: Vec<char> = ('a'..='k').collect();
    let chain = vars
        .iter()
        .map(char::to_string)
        .collect::<Vec<_>>()
        .join(" ↔ ");
    assert_eq!(discrete_claim(&chain), Err(StepError::DiscreteRange));
    // A bare formula and adjacent atoms are not equivalence claims.
    assert!(!is_discrete_claim("p ∧ q"));
    assert!(!is_discrete_claim("p → q"));
    assert_eq!(discrete_claim("pq ↔ qp"), Err(StepError::DiscreteForm));
    assert_eq!(discrete_claim("p ∧ q"), Err(StepError::UnsupportedDiscrete));
}

#[test]
fn discrete_finite_sets_and_identities_are_exact() {
    for line in [
        "{1,2} ∪ {3} = {1,2,3}",
        "{1,2} ⊆ {1,2,3}",
        "{2,1} = {1,2}",
        "∅ ∪ {1} = {1}",
        "A ∪ B = B ∪ A",
        "A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)",
        "A ∩ B ⊆ A",
        "{1,2} ∖ {2} = {1}",
        "{} = ∅",
    ] {
        assert_eq!(discrete_claim(line), Ok(DiscreteCheck::Right), "{line}");
    }
    assert_eq!(
        discrete_claim("{1,2} ∪ {3} = {1,2,4}"),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::SetWitness {
                element: DiscreteElement::Integer(3),
                assignment: vec![],
                in_left: true,
                in_right: false,
            },
        })
    );
    assert_eq!(
        discrete_claim("A ∪ B = A ∩ B"),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::SetWitness {
                element: DiscreteElement::Fresh,
                assignment: vec![('A', true), ('B', false)],
                in_left: true,
                in_right: false,
            },
        })
    );
    assert!(matches!(
        discrete_claim("{1,2} ⊆ {1,3}"),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::SetWitness {
                element: DiscreteElement::Integer(2),
                in_left: true,
                in_right: false,
                ..
            }
        })
    ));
    assert!(matches!(
        discrete_claim("A ∖ B = B ∖ A"),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::SetWitness { .. }
        })
    ));
    // A subset claim between unconstrained sets is particular, not a law:
    // it stays grey instead of becoming a false identity verdict.
    assert_eq!(discrete_claim("A ⊆ B"), Err(StepError::UnsupportedDiscrete));
    // Complement without a stated universe, and the ambiguous strict-subset
    // spelling, stay grey.
    assert_eq!(discrete_claim("A' = B"), Err(StepError::UnsupportedDiscrete));
    assert_eq!(discrete_claim("{1}' = {2,3}"), Err(StepError::UnsupportedDiscrete));
    assert_eq!(discrete_claim("A ⊂ B"), Err(StepError::UnsupportedDiscrete));
    // More than 64 elements in one literal exceeds the exact bound.
    let many = (1..=65)
        .map(|n| n.to_string())
        .collect::<Vec<_>>()
        .join(",");
    assert_eq!(
        discrete_claim(&format!("{{{many}}} = {{{many}}}")),
        Err(StepError::DiscreteRange)
    );
}

#[test]
fn discrete_set_definitions_are_scoped_to_one_box() {
    let lines = [
        "U = {1,2,3}",
        "{1}' = {2,3}",
        "{1}' = {2}",
        "A = {1,2}",
        "A ⊆ {1,2,3}",
        "(A ∪ B)' = A' ∩ B'",
    ];
    let scope = DiscreteScope::new(&lines);
    assert!(scope.is_definition(0));
    assert_eq!(scope.definition_error(0), None);
    assert!(scope.is_definition(3));
    assert_eq!(scope.check(lines[1]), Ok(DiscreteCheck::Right));
    assert!(matches!(
        scope.check(lines[2]),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::SetWitness {
                element: DiscreteElement::Integer(3),
                in_left: true,
                in_right: false,
                ..
            }
        })
    ));
    assert_eq!(scope.check(lines[4]), Ok(DiscreteCheck::Right));
    assert_eq!(scope.check(lines[5]), Ok(DiscreteCheck::Right));
    // The same complement claim without the box's universe stays grey.
    assert_eq!(
        discrete_claim("{1}' = {2,3}"),
        Err(StepError::UnsupportedDiscrete)
    );
    // Two different universes in one box conflict wherever they are used.
    let conflict = DiscreteScope::new(&["U = {1,2,3}", "U = {1,2}", "{1}' = {2,3}"]);
    assert_eq!(
        conflict.definition_error(0),
        Some(StepError::ConflictingDiscreteSet)
    );
    assert_eq!(
        conflict.check("{1}' = {2,3}"),
        Err(StepError::ConflictingDiscreteSet)
    );
    // A malformed definition is claimed by this lane and stays grey.
    let malformed = DiscreteScope::new(&["U = {1,,2}"]);
    assert!(malformed.is_definition(0));
    assert_eq!(malformed.definition_error(0), Some(StepError::DiscreteForm));
}

#[test]
fn discrete_congruences_are_checked_over_every_residue() {
    for line in [
        "17 ≡ 5 (mod 6)",
        "3x ≡ x (mod 2)",
        "x^2 ≡ x (mod 2)",
        "x^2 + x ≡ 0 (mod 2)",
        "5 ≡ 2 (mod 1)",
        "2000006x ≡ 0 (mod 1000003)",
    ] {
        assert_eq!(discrete_claim(line), Ok(DiscreteCheck::Right), "{line}");
    }
    assert_eq!(
        discrete_claim("17 ≡ 4 (mod 6)"),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::Congruence {
                at: 0,
                modulus: 6,
                left: 5,
                right: 4,
            },
        })
    );
    assert_eq!(
        discrete_claim("2x ≡ x (mod 2)"),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::Congruence {
                at: 1,
                modulus: 2,
                left: 0,
                right: 1,
            },
        })
    );
    assert!(matches!(
        discrete_claim("x ≡ 0 (mod 1000003)"),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::Congruence { at: 1, .. }
        })
    ));
    // At a large modulus a small residue can still refute the claim.
    assert_eq!(
        discrete_claim("x^2 + x ≡ 0 (mod 1000003)"),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::Congruence {
                at: 1,
                modulus: 1000003,
                left: 2,
                right: 0,
            },
        })
    );
    // A modulus past the documented bound stays grey.
    assert_eq!(
        discrete_claim("x ≡ 0 (mod 1000000007)"),
        Err(StepError::UnsupportedDiscrete)
    );
    for line in [
        "17 ≡ 5 (mod 0)",
        "17 ≡ 5 (mod 5/2)",
        "17 ≡ 5 (mod -6)",
        "x/2 ≡ 0 (mod 2)",
    ] {
        assert_eq!(
            discrete_claim(line),
            Err(StepError::UnsupportedDiscrete),
            "{line}"
        );
    }
    assert_eq!(discrete_claim("x ≡ 1"), Err(StepError::DiscreteForm));
}

#[test]
fn discrete_counting_arithmetic_is_checked_and_bounded() {
    for line in [
        "5! = 120",
        "0! = 1",
        "C(5,2) = 10",
        "binom(5,2) = 10",
        "P(5,2) = 20",
        "perm(5,2) = 20",
        "factorial(5) = 120",
        "C(2,5) = 0",
        "P(2,5) = 0",
        "C(5,2) + 3! = 16",
        "(3+2)! = 120",
        "(3!)! = 720",
        "C(20000,2) = 199990000",
    ] {
        assert_eq!(discrete_claim(line), Ok(DiscreteCheck::Right), "{line}");
    }
    assert_eq!(
        discrete_claim("C(5,2) = 12"),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::Values {
                left: Rational::from_int(10),
                right: Rational::from_int(12),
            },
        })
    );
    assert!(matches!(
        discrete_claim("5! = 24"),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::Values { .. }
        })
    ));
    // Overflow, negative arguments and symbolic arguments stay grey.
    assert_eq!(discrete_claim("34! = 1"), Err(StepError::Overflow));
    assert_eq!(
        discrete_claim("(-1)! = 1"),
        Err(StepError::UnsupportedDiscrete)
    );
    assert_eq!(
        discrete_claim("C(n,1) = n"),
        Err(StepError::UnsupportedDiscrete)
    );
    assert_eq!(discrete_claim("C(5) = 1"), Err(StepError::DiscreteForm));
    // A second consecutive postfix `!` is double-factorial spelling, not an
    // iterated factorial, so it stays grey under either reading. The
    // parenthesised iteration above stays green.
    for line in ["3!! = 6", "3!! = 3", "4!! = 8", "4!! = 24"] {
        assert_eq!(discrete_claim(line), Err(StepError::DiscreteForm), "{line}");
    }
    // `0^0` is undefined here exactly as in the main checker.
    for line in ["(0^0)! = 1", "C(0^0,0) = 1"] {
        assert_eq!(discrete_claim(line), Err(StepError::Undefined), "{line}");
    }
    assert!(!is_discrete_claim("0^0 = 1"));
}

#[test]
fn discrete_long_operator_chains_stay_grey_without_overflowing() {
    // Each chain is far past the node cap. The parsers must refuse (grey)
    // rather than build a tree deep enough to overflow the stack while
    // evaluating or dropping it.
    let logic = format!("{} ↔ p", "p ∧ ".repeat(200_000) + "p");
    assert_eq!(discrete_claim(&logic), Err(StepError::DiscreteRange));
    let sets = format!("{} = A", "A ∪ ".repeat(200_000) + "A");
    assert_eq!(discrete_claim(&sets), Err(StepError::DiscreteRange));
    let complements = format!("A{} = A", "'".repeat(200_000));
    assert_eq!(discrete_claim(&complements), Err(StepError::DiscreteRange));
    let counting = format!("{}! = 1", "1+".repeat(200_000) + "1");
    assert_eq!(discrete_claim(&counting), Err(StepError::DiscreteRange));
}

#[test]
fn discrete_long_polynomial_sides_stay_grey_without_overflowing() {
    // Congruence and Big-O sides convert through the shared polynomial
    // lane, whose conversion recurses per term. A side past the length
    // bound is refused before conversion, in every profile.
    let big_o = format!("{} ∈ O(x)", "x+".repeat(1_001) + "x");
    assert_eq!(discrete_claim(&big_o), Err(StepError::DiscreteRange));
    let congruence = format!("{} ≡ 0 (mod 2)", "x+".repeat(10_001) + "x");
    assert_eq!(
        discrete_claim(&congruence),
        Err(StepError::DiscreteRange)
    );
    // A short side on the same lanes still judges.
    assert_eq!(
        discrete_claim("x+x ≡ 0 (mod 2)"),
        Ok(DiscreteCheck::Right)
    );
    assert!(matches!(
        discrete_claim("x+x+x ≡ 0 (mod 2)"),
        Ok(DiscreteCheck::Wrong { .. })
    ));
}

#[test]
fn discrete_polynomial_sides_and_moduli_near_the_cap_on_a_small_stack() {
    // The 128-character side bound keeps the recursive polynomial and
    // rational-function conversions at about 64 written operators: a flat
    // side spends two characters per operator, so 64 terms (127 chars)
    // judge and 65 terms (129 chars) stay grey. Both conversions judge
    // flat chains at 128 terms on this stack size, so the bound keeps
    // clear headroom under the observed overflow. The modulus spends
    // from the same bound. All of this runs on a 1 MiB stack.
    fn on_small_stack<F: FnOnce() + Send + 'static>(run: F) {
        std::thread::Builder::new()
            .stack_size(1024 * 1024)
            .spawn(run)
            .expect("spawn small-stack thread")
            .join()
            .expect("small-stack thread panicked");
    }
    let big_o_add_under = format!("{} ∈ O(x)", "x+".repeat(63) + "x");
    on_small_stack(move || {
        assert_eq!(discrete_claim(&big_o_add_under), Ok(DiscreteCheck::Right));
    });
    let big_o_add_over = format!("{} ∈ O(x)", "x+".repeat(64) + "x");
    on_small_stack(move || {
        assert_eq!(
            discrete_claim(&big_o_add_over),
            Err(StepError::DiscreteRange)
        );
    });
    // The review's aborting shape at the old bound: a 511-character,
    // 256-term Big-O side.
    let big_o_reported = format!("{} ∈ O(x)", "x+".repeat(255) + "x");
    on_small_stack(move || {
        assert_eq!(
            discrete_claim(&big_o_reported),
            Err(StepError::DiscreteRange)
        );
    });
    let big_o_mul_under = format!("{} ∈ O(1)", "1*".repeat(63) + "1");
    on_small_stack(move || {
        assert_eq!(discrete_claim(&big_o_mul_under), Ok(DiscreteCheck::Right));
    });
    let big_o_mul_over = format!("{} ∈ O(x)", "x*".repeat(64) + "x");
    on_small_stack(move || {
        assert_eq!(
            discrete_claim(&big_o_mul_over),
            Err(StepError::DiscreteRange)
        );
    });
    let cong_side_under = format!("{} ≡ 0 (mod 2)", "x+".repeat(63) + "x");
    on_small_stack(move || {
        assert_eq!(
            discrete_claim(&cong_side_under),
            Ok(DiscreteCheck::Right)
        );
    });
    let cong_side_over = format!("{} ≡ 0 (mod 2)", "x+".repeat(64) + "x");
    on_small_stack(move || {
        assert_eq!(
            discrete_claim(&cong_side_over),
            Err(StepError::DiscreteRange)
        );
    });
    let modulus_under = format!("x ≡ 0 (mod {})", "1+".repeat(63) + "1");
    on_small_stack(move || {
        assert_eq!(
            discrete_claim(&modulus_under),
            Ok(DiscreteCheck::Wrong {
                evidence: DiscreteEvidence::Congruence {
                    at: 1,
                    modulus: 64,
                    left: 1,
                    right: 0,
                },
            })
        );
    });
    let modulus_over = format!("x ≡ 0 (mod {})", "1+".repeat(64) + "1");
    on_small_stack(move || {
        assert_eq!(
            discrete_claim(&modulus_over),
            Err(StepError::DiscreteRange)
        );
    });
    // The review's unbounded modulus: 1,000 additions reaching the shared
    // parser would abort the process in debug and, at 50,000 additions
    // in release; here it is refused by its own length first.
    let modulus_huge = format!("x ≡ 0 (mod {})", "1+".repeat(1000) + "1");
    on_small_stack(move || {
        assert_eq!(
            discrete_claim(&modulus_huge),
            Err(StepError::DiscreteRange)
        );
    });
}

#[test]
fn discrete_counting_chains_near_the_cap_on_a_small_stack() {
    // Just-under-cap chains once aborted recursive evaluation in debug
    // builds (400 additions). They now fold iteratively, and just-over-cap
    // chains refuse at parse. Both run on a 1 MiB stack, the test-profile
    // thread size that exposes the overflow.
    fn on_small_stack<F: FnOnce() + Send + 'static>(run: F) {
        std::thread::Builder::new()
            .stack_size(1024 * 1024)
            .spawn(run)
            .expect("spawn small-stack thread")
            .join()
            .expect("small-stack thread panicked");
    }
    // The review's aborting shape: 400 additions under a factorial term.
    // The sum is 401, so the exact verdict is red at values 401 and 1.
    let under_add = format!("{}! = 1", "1+".repeat(400) + "1");
    on_small_stack(move || {
        assert_eq!(
            discrete_claim(&under_add),
            Ok(DiscreteCheck::Wrong {
                evidence: DiscreteEvidence::Values {
                    left: Rational::from_int(401),
                    right: Rational::ONE,
                },
            })
        );
    });
    let under_mul = format!("{}! = 1", "1*".repeat(400) + "1");
    on_small_stack(move || {
        assert_eq!(discrete_claim(&under_mul), Ok(DiscreteCheck::Right));
    });
    let over = format!("{}! = 1", "1+".repeat(600) + "1");
    on_small_stack(move || {
        assert_eq!(discrete_claim(&over), Err(StepError::DiscreteRange));
    });
    // The exact node-cap boundary: 512 terms judge, 513 stay grey.
    let at_cap = format!("{}! = 1", "1+".repeat(511) + "1");
    on_small_stack(move || {
        assert_eq!(
            discrete_claim(&at_cap),
            Ok(DiscreteCheck::Wrong {
                evidence: DiscreteEvidence::Values {
                    left: Rational::from_int(512),
                    right: Rational::ONE,
                },
            })
        );
    });
    let past_cap = format!("{}! = 1", "1+".repeat(512) + "1");
    on_small_stack(move || {
        assert_eq!(discrete_claim(&past_cap), Err(StepError::DiscreteRange));
    });
}

#[test]
fn discrete_big_o_uses_exact_degree_comparison() {
    for line in [
        "3n^2+2n+1 ∈ O(n^2)",
        "n ∈ O(n^2)",
        "n^2 ∈ O(n^2)",
        "5 ∈ O(1)",
        "0 ∈ O(0)",
        "3x^2+1 in O(x^2)",
    ] {
        assert_eq!(discrete_claim(line), Ok(DiscreteCheck::Right), "{line}");
    }
    assert_eq!(
        discrete_claim("n^3 ∈ O(n^2)"),
        Ok(DiscreteCheck::Wrong {
            evidence: DiscreteEvidence::BigO {
                numerator_degree: 3,
                denominator_degree: 2,
            },
        })
    );
    // Exponential terms, a zero bound for a nonzero term, and a bound in a
    // different variable stay grey.
    for line in ["2^n ∈ O(n^5)", "n ∈ O(0)", "n ∈ O(x^2)", "sqrt(n) ∈ O(n)"] {
        assert_eq!(
            discrete_claim(line),
            Err(StepError::UnsupportedDiscrete),
            "{line}"
        );
    }
}

#[test]
fn discrete_lines_never_steal_algebra_lines() {
    for line in [
        "x = 4",
        "2x+6=14",
        "1/2 + 1/4 = 3/4",
        "lim_{x->1} (x^2-1)/(x-1) = 2",
        "sum_{n=1}^5 n = 15",
        "f(2) = 5",
        "sin(x) = 1/2",
        "P = 5",
        "f'(x) = 2x",
        "2^{x+1} = 8",
        "x^{2} = 4",
        "x^c = 5",
        "A = (1,2)",
        "\\frac{d}{dx}(x^2) = 2x",
        "F'(x) = 2x",
        "P'(x) = 3x^2",
        "(x+1)' = 2x",
        "P(A ∪ B) = 0.7",
        "P(A ∪ B) = P(A) + P(B) - P(A ∩ B)",
        "P(A') = 1 - P(A)",
        "f({1,2}) = 3",
        "3! != 7",
        "3! != 6",
        "P(X = 2) = binom(10, 2)*(1/2)^2*(1/2)^8",
        "E[X] = 2binom(5,2)",
        "\\frac{1}{2}=0.5",
        "\\frac{x}{2}=1",
        "\\frac{1}{x}=2",
        "2 + \\frac{1}{2} = 1.5",
        "\\binom{5}{2}=10",
        "mean of [{}] = 1",
        "E[X] = {}",
    ] {
        assert!(!is_discrete_claim(line), "{line}");
    }
    // The scoped set-claim entry path mirrors the same exclusions, so a
    // reader line cannot be claimed as a set claim either.
    for line in ["mean of [{}] = 1", "E[X] = {}", "\\frac{1}{2}=0.5"] {
        assert!(!is_discrete_set_claim(line), "{line}");
    }
    assert!(is_discrete_set_claim("{1} = {1}"));
    // An uppercase letter is a set name, not an element: `{A} = {A}` is a
    // discrete claim the grammar refuses, so it stays grey.
    assert!(is_discrete_claim("{A} = {A}"));
    assert_eq!(discrete_claim("{A} = {A}"), Err(StepError::DiscreteForm));
    // Complement spellings on set-shaped operands stay in this lane.
    for line in ["A^c = B", "A^{c} = B", "{1}^{c} = {2,3}"] {
        assert!(is_discrete_claim(line), "{line}");
    }
    // Discrete claims are not equations for hint purposes, like every
    // other self-contained lane.
    assert!(!is_equation("5! = 120"));
    assert!(!is_equation("C(5,2) = 10"));
    assert!(!is_equation("p ↔ p"));
    assert!(is_equation("2x+6=14"));
    for line in ["5! = 120", "p ↔ p", "A ∪ B = B ∪ A", "17 ≡ 5 (mod 6)"] {
        assert!(is_discrete_claim(line), "{line}");
        assert!(is_relation(line), "{line}");
    }
    // A discrete claim is self-contained: it neither supplies algebra
    // context nor is judged by the algebra lane.
    assert_eq!(check_step("5! = 120", "5! = 120"), Step::Right);
    assert_eq!(check_step("2x+6=14", "5! = 120"), Step::Right);
    assert_eq!(
        check_step("5! = 120", "2x=8"),
        Step::Unsupported(StepError::MixedForms)
    );
    assert_eq!(check_step("2x+6=14", "2x=8"), Step::Right);
}
#[test]
fn one_unknown_colon_proportions_are_solved_exactly() {
    use crate::check::{check, LineState};

    for (previous, current) in [
        ("2:3 = x:6", "x = 4"),
        ("3:x = 4:8", "x = 6"),
        ("x:3 = 4:6", "x = 2"),
        ("2:3 = 4:x", "x = 6"),
        ("a:3 = 4:6", "a = 2"),
        ("2/3 = x/6", "x = 4"),
        ("2:3 = x/6", "x = 4"),
        ("x/6 = 2:3", "x = 4"),
        ("2/3 = 4:x", "x = 6"),
        ("theta:3 = 4:6", "theta = 2"),
        ("θ:3 = 4:6", "θ = 2"),
    ] {
        assert_eq!(
            check_step(previous, current),
            Step::Right,
            "{previous} -> {current}"
        );
    }
    assert!(matches!(
        check_step("2:3 = x/6", "x = 5"),
        Step::Wrong { .. }
    ));
    assert_eq!(check_step("2:3 = x:6", "2/3 = x/6"), Step::Right);
    let Step::Wrong { counterexample } = check_step("a:3 = 4:6", "a = 3") else {
        panic!("a wrong written name is red");
    };
    assert_eq!(counterexample.values, vec![('a', Rational::from_int(3))]);

    // Two unknown slots, two names, or a second name in the pair stay grey.
    assert!(matches!(
        check_step("2:x = x:8", "x = 4"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("a:3 = b:6", "a = 2"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("2:3 = x:6", "x = y"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("y:3 = 4:6", "y = 2"),
        Step::Unsupported(_)
    ));

    assert_eq!(
        check(&["2:3 = x:6", "x = 4"]).lines,
        vec![LineState::Premise, LineState::Proven]
    );
    assert!(matches!(
        check(&["2:3 = x:6", "x = 5"]).lines[1],
        LineState::Wrong { .. }
    ));
    assert_eq!(
        check(&["a:3 = 4:6", "a = 2"]).lines,
        vec![LineState::Premise, LineState::Proven]
    );
}

#[test]
fn percent_of_and_percent_change_are_exact_claims() {
    use crate::check::{check, LineState};

    assert!(is_percent_claim("25% of 80 = 20"));
    assert!(is_percent_claim("percent change from 80 to 100 = 25%"));
    assert!(is_percent_claim("percentage change from 100 to 80 = -20%"));
    assert!(!is_percent_claim("50% = 1/2"));
    assert!(is_percent_claim("increase 80 by 25% = 100"));
    assert!(is_percent_claim("decrease 80 by 25% = 60"));

    assert_eq!(percent_claim("25% of 80 = 20"), Ok(Step::Right));
    assert_eq!(percent_claim("12.5% of 64 = 8"), Ok(Step::Right));
    assert_eq!(percent_claim("increase 80 by 25% = 100"), Ok(Step::Right));
    assert_eq!(percent_claim("decrease 80 by 25% = 60"), Ok(Step::Right));
    assert!(matches!(
        percent_claim("increase 80 by 25% = 90"),
        Ok(Step::Wrong { .. })
    ));
    assert_eq!(
        percent_claim("percent change from 80 to 100 = 25%"),
        Ok(Step::Right)
    );
    assert_eq!(
        percent_claim("percent change from 100 to 80 = -20%"),
        Ok(Step::Right)
    );
    let Step::Wrong { counterexample } = percent_claim("25% of 80 = 25").unwrap() else {
        panic!("a wrong percent claim is red");
    };
    assert_eq!(
        counterexample.sides,
        Some(Box::new((Rational::from_int(20), Rational::from_int(25))))
    );
    assert!(matches!(
        percent_claim("percent change from 80 to 100 = 20%"),
        Ok(Step::Wrong { .. })
    ));
    assert_eq!(
        percent_claim("percent change from 0 to 5 = 10%"),
        Err(StepError::Undefined)
    );
    assert_eq!(percent_claim("25% of 80"), Err(StepError::NumericForm));

    assert_eq!(check(&["25% of 80 = 20"]).lines, vec![LineState::Proven]);
    assert!(matches!(
        check(&["25% of 80 = 25"]).lines[0],
        LineState::Wrong { .. }
    ));
    assert_eq!(
        check(&["increase 80 by 25% = 100"]).lines,
        vec![LineState::Proven]
    );
    assert_eq!(
        check(&["x = 1", "25% of 80 = 20", "2x = 2"]).lines,
        vec![LineState::Premise, LineState::Proven, LineState::Proven]
    );
}

#[test]
fn named_quantities_are_checked_in_a_handwritten_derivation() {
    let done = crate::check::check(&["A=pi*r^2", "r=3", "A=9*pi"]);
    assert_eq!(done.lines[0], crate::check::LineState::Premise);
    assert_eq!(done.lines[1], crate::check::LineState::Premise);
    assert_eq!(done.lines[2], crate::check::LineState::Proven);

    let wrong = crate::check::check(&["A=pi*r^2", "r=3", "A=18*pi"]);
    assert!(matches!(
        wrong.lines[2],
        crate::check::LineState::Wrong { .. }
    ));

    let conflict = crate::check::check(&["r=3", "r=4", "A=pi*r^2", "A=9*pi"]);
    assert_eq!(
        conflict.lines[0],
        crate::check::LineState::Unsupported(StepError::ConflictingQuantity)
    );
    assert_eq!(
        conflict.lines[3],
        crate::check::LineState::Unsupported(StepError::ConflictingQuantity)
    );
    // Quantity lines are transparent to a following algebra derivation.
    let after = crate::check::check(&["A=pi*r^2", "r=3", "A=9*pi", "2x=8"]);
    assert_eq!(after.lines[3], crate::check::LineState::Premise);

    // A bounded trig premise keeps its solution across quantity lines.
    let after = crate::check::check(&[
        "sin(x) = 1/2 for 0 <= x <= 2pi",
        "A=pi*r^2",
        "r=3",
        "A=9*pi",
        "x=pi/6 or x=5pi/6",
    ]);
    assert_eq!(after.lines[4], crate::check::LineState::Proven);
}

#[test]
fn given_and_model_names_are_not_scalar_quantities() {
    let given = crate::check::check(&["given f(x) = x^2", "r=3", "f=pi*r^2", "f=9*pi"]);
    assert!(!matches!(given.lines[3], crate::check::LineState::Proven));

    let model = crate::check::check(&["B ~ Bernoulli(1/3)", "r=3", "B=pi*r^2", "B=9*pi"]);
    assert!(!matches!(model.lines[3], crate::check::LineState::Proven));
}

#[test]
fn one_sided_unit_lines_do_not_reach_algebra() {
    for (previous, current) in [("m=2", "2 m=10"), ("2 m=10", "m=5")] {
        assert_eq!(
            check_step(previous, current),
            Step::Unsupported(StepError::UnsupportedQuantity),
            "{previous} then {current}"
        );
    }
}

// ---- verdict oracle ----

/// A small deterministic die, so a failure is reproducible.
struct Dice(u64);

impl Dice {
    fn roll(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn up_to(&mut self, n: u64) -> u64 {
        self.roll() % n
    }
}

/// A random polynomial in `x`, as written text.
fn dice_poly(r: &mut Dice) -> String {
    let terms = 1 + r.up_to(3) as usize;
    let mut s = String::new();
    for k in 0..terms {
        let c = 1 + r.up_to(5);
        let term = match r.up_to(3) {
            0 => format!("{c}"),
            1 => format!("{c}x"),
            _ => format!("{c}x^{}", 2 + r.up_to(2)),
        };
        if k == 0 {
            s.push_str(&term);
        } else if r.up_to(2) == 0 {
            s.push_str(" + ");
            s.push_str(&term);
        } else {
            s.push_str(" - ");
            s.push_str(&term);
        }
    }
    s
}

/// The exact value of one side at `at`, or None where it is undefined.
fn point_value(side: &str, at: Rational) -> Option<Rational> {
    let e = parse(side).ok()?;
    let f = super::algebra::RationalFunction::from_expr(&e).ok()?;
    if !super::algebra::defined_at(&f, at) {
        return None;
    }
    let d = f.denominator.evaluate(at)?;
    f.numerator.evaluate(at)?.over(d)
}

/// Whether `line` is true at `at`: both sides defined and equal.
fn point_sat(line: &str, at: Rational) -> bool {
    let Some((l, r)) = line.split_once('=') else { return false };
    matches!((point_value(l, at), point_value(r, at)), (Some(a), Some(b)) if a == b)
}

/// Points to probe. Zero and both signs, whole and fractional: extraneous
/// roots of small polynomials are small rationals like these.
fn probes() -> Vec<Rational> {
    let mut v: Vec<Rational> = (-8..=8).map(Rational::from_int).collect();
    for (n, d) in [(1, 2), (-1, 2), (1, 3), (-1, 3), (2, 3), (-2, 3), (3, 2), (-3, 2), (4, 3), (-4, 3), (5, 4), (-5, 4)] {
        v.push(Rational::new(n, d).unwrap());
    }
    v
}

/// Random equation pairs, checked against pointwise truth: a Right verdict
/// must never disagree at a probed point (a false green), and a Wrong
/// verdict's named witness must really satisfy one line and not the other.
/// This compares two paths - solution-set comparison against evaluation -
/// so it catches a checker that proves the wrong thing.
#[test]
fn random_steps_agree_with_pointwise_truth() {
    let mut r = Dice(0x0dd_ba11_cafe_f00d);
    let at = probes();
    let (mut right, mut wrong, mut other) = (0u32, 0u32, 0u32);
    for _ in 0..2000 {
        let (l, q) = (dice_poly(&mut r), dice_poly(&mut r));
        let previous = format!("{l} = {q}");
        let k = 1 + r.up_to(4);
        let c = r.up_to(5);
        let current = match r.up_to(10) {
            // Same equation, written differently.
            0 => format!("{q} = {l}"),
            1 => format!("{l} + {k} = {q} + {k}"),
            2 => format!("{k}({l}) = {k}({q})"),
            3 => format!("{l}/{k} = {q}/{k}"),
            4 => format!("{q} + 0 = {l}"),
            // Planted traps.
            5 => format!("(x - {c})({l}) = (x - {c})({q})"),
            6 => format!("({l})/x = ({q})/x"),
            7 => format!("({l})^2 = ({q})^2"),
            8 => format!("-({l}) = {q}"),
            _ => format!("{l} + {k} = {q}"),
        };
        match check_step(&previous, &current) {
            Step::Right => {
                right += 1;
                for &p in &at {
                    assert_eq!(
                        point_sat(&previous, p),
                        point_sat(&current, p),
                        "false green at x = {p:?}: {previous:?} -> {current:?}"
                    );
                }
            }
            Step::Wrong { counterexample } => {
                wrong += 1;
                if let Some(('x', p)) = counterexample.values.first() {
                    assert_ne!(
                        point_sat(&previous, *p),
                        point_sat(&current, *p),
                        "bogus witness x = {p:?}: {previous:?} -> {current:?}"
                    );
                }
            }
            _ => other += 1,
        }
    }
    // The oracle must actually have judged something, not just greyed.
    assert!(right > 100, "only {right} Right verdicts: right={right} wrong={wrong} other={other}");
    assert!(wrong > 100, "only {wrong} Wrong verdicts: right={right} wrong={wrong} other={other}");
    // Most pairs, not just the easy lanes: greying all the traps would
    // drop this below the bound. Today right=1108 wrong=570.
    assert!(right + wrong > 1600, "too many grey verdicts: right={right} wrong={wrong} other={other}");
}

#[test]
fn audit_math_soundness_and_hardening_regressions() {
    use crate::check::{check, CheckCache, LineState};
    use crate::hint::{hint, Hint};

    // 1. Unit parser: unary minus binds outside exponentiation.
    assert!(matches!(
        unit_claim("-(2 m)^2 = 4 m^2"),
        Ok(UnitCheck::Wrong { .. })
    ));
    assert_eq!(unit_claim("-(2 m)^2 = -4 m^2"), Ok(UnitCheck::Right));
    assert!(matches!(
        unit_claim("-2^2 m = 4 m"),
        Ok(UnitCheck::Wrong { .. })
    ));
    assert_eq!(unit_claim("-2^2 m = -4 m"), Ok(UnitCheck::Right));

    // 2. Single-letter units do not hijack algebra or series using `m`, `s`, etc.
    assert!(!is_unit_claim("(m + 1)^2 = m^2 + 2 * m + 1"));
    assert_eq!(
        check(&["(m + 1)^2 = m^2 + 2 * m + 1"]).lines,
        vec![LineState::Premise]
    );
    assert_eq!(
        check(&["3 * m = m + 10", "2 * m = 10", "m = 5"]).lines,
        vec![LineState::Premise, LineState::Proven, LineState::Proven]
    );
    assert_eq!(
        check(&["m^2 = 2 * m", "m = 0 or m = 2"]).lines,
        vec![LineState::Premise, LineState::Proven]
    );
    assert!(matches!(
        check(&["sum_{k=1}^m k = m*(m+1)/2"]).lines.as_slice(),
        [LineState::Series {
            result: SeriesResult::ClosedForm { .. },
        }]
    ));

    // 3. Substitution respects constant denominator in u = (x + 1)/2.
    assert!(matches!(
        method_claim("substitution u = (x + 1)/2 in int (x + 1) dx = int u du"),
        Ok(MethodCheck::Wrong { .. })
    ));
    assert!(matches!(
        method_claim("substitution u = (x + 1)/2 in int_1^3 (x + 1) dx = int_2^4 u du"),
        Ok(MethodCheck::Wrong { .. })
    ));
    assert!(matches!(
        method_claim("substitution u = (x + 1)/2 in int (x + 1)/2 dx = int 2*u du"),
        Ok(MethodCheck::Right)
    ));

    // 4. All-reals absolute-value identity uses excluded = ONE, not ZERO.
    // A page judges `|0| = 0` on its own as a constant claim, so the step
    // itself carries the check: it gains the hole at x = 5.
    assert!(matches!(
        check_step("(x - 5)/(x - 5) = 1", "|0| = 0"),
        Step::Wrong { .. }
    ));
    assert_eq!(
        check_step("|0| = 0", "x = 1"),
        Step::Unsupported(StepError::IncompleteSolutions)
    );
    // A constant claim first is judged on its own; the step from it to
    // `x = x` holds for every x.
    assert_eq!(check_step("|0| = 0", "x = x"), Step::Right);

    // 5. Exp/log normalization never zeros out terms on i128 overflow and cancels exact inverse logs.
    assert!(!matches!(
        derivative_claim(
            "d/dx (100000000000000000000000000000000000000*x*ln(12) + 100000000000000000000000000000000000000*x*ln(3)) = 0"
        ),
        Ok(DerivativeCheck::Right { .. })
    ));
    assert!(!matches!(
        derivative_claim(
            "d/dx (x^2 + 100000000000000000000000000000000000000*x*ln(12) + 100000000000000000000000000000000000000*x*ln(3)) = 2x"
        ),
        Ok(DerivativeCheck::Right { .. })
    ));
    assert!(matches!(
        derivative_claim("d/dx (x*ln(6) + x*ln(1/6)) = 0"),
        Ok(DerivativeCheck::Right { .. })
    ));

    // 6. Mixed trig tracks non-negative radicand constraints for sqrt and asin/acos.
    for false_domain in [
        "d/dx (1/x) = -1 / (x * sqrt(x)^2)",
        "d/dx (1/x) = 1 / (x * sqrt(-x)^2)",
        "d/dx (1 / (1 - x^2)) = 2x / (1 - x^2)^2 + 0 * asin(x)",
        "d/dx (1 / (x^2 - 1)) = -2x / (sqrt(1 - x^2)^2)^2",
    ] {
        assert!(
            !matches!(derivative_claim(false_domain), Ok(DerivativeCheck::Right { .. })),
            "must not prove false domain: {false_domain}"
        );
    }

    // 7 & 28. SequenceScope: duplicate stated entries cannot override lists/general terms,
    // and 2-term lists never fix a general term or parameter.
    for lines in [
        &["2, 5, 8, 11", "a_1 = 99", "a_1 = 99"][..],
        &["given a(n) = 3n - 1", "a_5 = 999", "a_5 = 999"][..],
        &["a_1 = 99", "a_1 = 99"][..],
    ] {
        let got = check(lines).lines;
        assert!(
            !got.iter().any(|s| matches!(s, LineState::Series { .. })),
            "must not be green: {lines:?} -> {got:?}"
        );
    }
    assert!(matches!(
        SequenceScope::new(&["0, 3", "a_n = 3n - 3"]).check_at(1, "a_n = 3n - 3"),
        Err(StepError::UnsupportedSeries)
    ));
    assert!(matches!(
        SequenceScope::new(&["0, 3", "a_n = n^2 - 1"]).check_at(1, "a_n = n^2 - 1"),
        Err(StepError::UnsupportedSeries)
    ));
    assert_eq!(
        SequenceScope::new(&["2, 4", "d = 2"]).check_at(1, "d = 2"),
        Ok(SequenceVerdict::Context)
    );
    assert_eq!(
        SequenceScope::new(&["2, 4", "r = 2"]).check_at(1, "r = 2"),
        Ok(SequenceVerdict::Context)
    );

    // 8 & 9. Discrete sets respect universe U and congruences reject mixed x/n.
    for law in ["(A')' = A", "A ∪ A' = U", "A ∩ U = A", "A ∪ U = U"] {
        let scope = DiscreteScope::new(&["U = {1, 2, 3}", law]);
        assert_eq!(scope.check(law), Ok(DiscreteCheck::Right), "{law}");
    }
    for mixed in [
        "x ≡ n (mod 5)",
        "x^2 + 1 ≡ n^2 + 1 (mod 7)",
        "2*x ≡ 2*n + 6 (mod 6)",
    ] {
        assert_eq!(
            discrete_claim(mixed),
            Err(StepError::UnsupportedDiscrete),
            "{mixed}"
        );
    }

    // 10. Vectors reject single trailing characters after the second vector.
    for bad_vec in [
        "[1, 2] + [3, 4]² = [4, 6]",
        "[1, 2] + [3, 4]' = [4, 6]",
        "(3, 4) - (1, 1)³ = (2, 3)",
        "[1, 2] . [3, 4]2 = 11",
        "[1, 2, 3] x [4, 5, 6]* = [-3, 6, -3]",
    ] {
        assert!(
            vector_claim(bad_vec).is_err(),
            "trailing char must not prove green: {bad_vec}"
        );
    }

    // 11. Vertical slope checks RHS validity and y-coordinate definedness.
    for grey_slope in [
        "slope((1, 2), (1, 5)) = slope((1, 2), (1, 5))",
        "slope((1, 2), (1, 5)) = (5 - 2)/(1 - 1)",
        "slope((1, 2), (1, 5)) = DNE",
        "slope((1, 1/0), (1, 2)) = 5",
        "slope((x1, 1/0), (x1, y2)) = undefined",
    ] {
        assert!(
            coord_claim(grey_slope).is_err(),
            "vertical slope edge case must stay grey: {grey_slope}"
        );
    }

    // 12 & 13 & 14. Parser half_power explosion, multivar recursion depth, and exact.rs i128::MAX overflow.
    let mut nested = "x".to_string();
    for _ in 0..30 {
        nested = format!("({nested})^(3/2)");
    }
    assert!(parse(&nested).is_err());
    let deep_parens = format!("{}x+y{}", "(".repeat(200), ")".repeat(200));
    assert!(multivar_claim(&format!("partial dx of {deep_parens} = 1")).is_err());
    let _ = check_step(
        "sin(pi / 170141183460469231731687303715884105727) = 0",
        "sin(pi / 170141183460469231731687303715884105727) = 0",
    );

    // 15 & 16 & 23b. Multivar render unit fractions, Reader::term after `/`, and rational 2-var given RHS.
    let Ok(Step::Wrong { counterexample }) = Ok::<_, StepError>(check_step(
        "partial dx of x^2/4 = x",
        "partial dx of x^2/4 = x",
    )) else {
        panic!("partial dx of x^2/4 = x must be wrong");
    };
    assert_eq!(
        counterexample.integral_evidence(),
        Some(&IntegralEvidence::TwoVariable {
            expected: "1/2x".to_string(),
            claimed: "x".to_string(),
        })
    );
    assert_eq!(
        check_step("partial dx of 1/2 * x^2 = x", "partial dx of 1/2 * x^2 = x"),
        Step::Right
    );
    assert_eq!(
        GivenScope::new(&["given f(x, y) = x / y"]).check("f(1, 2) = 1/2"),
        Ok(Step::Right)
    );
    assert!(matches!(
        GivenScope::new(&["given f(x, y) = x / y"]).check("f(1, 2) = 1/3"),
        Ok(Step::Wrong { .. })
    ));

    // 17. Systemic 0^0 and (1/u)^0 refusal.
    for zero_pow in [
        "maclaurin x^0 / (1 - x) degree 2 = 1 + x + x^2",
        "sum_{k=0}^n k^0 = n + 1",
        "0^0 ≡ 1 (mod 5)",
        "(pi - pi)^0 = 1",
        "0^0 + pi = 1 + pi",
        "0^0 + ln(2) = 1 + ln(2)",
        "0^0 + sqrt(2) = 1 + sqrt(2)",
        "sin(0^0 - 1) = 0",
        "cos(x) + sin(x^0 - 1) = cos(x)",
        "sum_{n=1}^3 0^0 = 3",
        "0^0 m = 1 m",
        "partial dx of x*0^0 + y = 1",
        "(y2 - y1)/(x2 - x1) + (1/x1)^0 = (y2 - y1)/(x2 - x1) + 1",
        "distance((0, 0), (3, 4)) = 5 * 0^0",
    ] {
        assert_ne!(
            check_step(zero_pow, zero_pow),
            Step::Right,
            "0^0 or dropped exclusion must not prove green: {zero_pow}"
        );
    }
    assert_ne!(
        check(&["y + (1/y)^0", "y + 1"]).lines[1],
        LineState::Proven
    );
    assert!(GivenScope::new(&["given f(x) = 2x + x^0"])
        .check("f^-1(1) = 0")
        .is_err());

    // 18 & 35. Hints never mutate the question on self-contained claims, and don't starve RHS edits.
    assert_eq!(
        hint("sum_{n=1}^inf 1/n^2 diverges", "sum_{n=1}^inf 1/n^2 diverges"),
        Some(Hint::Generic)
    );
    assert_eq!(
        hint("-x^2 is increasing on x > 0", "-x^2 is increasing on x > 0"),
        Some(Hint::Generic)
    );
    assert_eq!(
        hint("int_1^inf 1/x^2 dx diverges", "int_1^inf 1/x^2 dx diverges"),
        Some(Hint::Generic)
    );
    if let Some(Hint::Repair(r)) = hint("ln(2) + ln(3) = ln(4)", "ln(2) + ln(3) = ln(4)") {
        let eq_pos = "ln(2) + ln(3) = ln(4)".find('=').unwrap();
        assert!(r.start > eq_pos, "must only repair RHS, got {r:?}");
    }
    if let Some(Hint::Repair(r)) = hint(
        "power series for 1/(1 - 2x) has radius 1",
        "power series for 1/(1 - 2x) has radius 1",
    ) {
        let clause = "power series for 1/(1 - 2x) has radius ".len();
        assert!(r.start >= clause, "must not mutate question: {r:?}");
    }
    assert!(matches!(
        hint(
            "mean of [1, 2, 3, 4, 5, 6, 7, 8] = 99",
            "mean of [1, 2, 3, 4, 5, 6, 7, 8] = 99",
        ),
        Some(Hint::Generic | Hint::Repair(_))
    ));
    // RHS edit must not be starved by >MAX_EDITS LHS edits.
    let long_lhs = "mean of [10, 20, 30, 40, 50, 60, 70, 80, 90, 100] = 54";
    assert!(matches!(hint(long_lhs, long_lhs), Some(Hint::Repair(r)) if r.to == "55"));

    // 19. Bare `r = ...` and `d = ...` do not hijack algebra boxes.
    assert_eq!(
        check(&["2r + 6 = 14", "2r = 8", "r = 4"]).lines,
        vec![LineState::Premise, LineState::Proven, LineState::Proven]
    );
    assert!(matches!(
        check(&["2r + 6 = 14", "2r = 8", "r = 999"]).lines[2],
        LineState::Wrong { .. }
    ));
    assert_eq!(
        check(&["2d + 6 = 14", "2d = 8", "d = 4"]).lines,
        vec![LineState::Premise, LineState::Proven, LineState::Proven]
    );
    assert_eq!(
        check(&["mean(2, 4, r) = 5", "r = 9"]).lines,
        vec![LineState::Premise, LineState::Proven]
    );

    // 21. Stationary point alone with empty computed region is wrong, not green.
    assert!(matches!(
        application_claim("x^3 is decreasing on 0 <= x <= 0"),
        Ok(ApplicationCheck::Wrong { .. })
    ));

    // 22. Mean equation unknown matching is case-sensitive and ignores function calls.
    assert_ne!(
        check(&["mean(2, 4, a) = 5", "A = 9"]).lines[1],
        LineState::Proven
    );
    assert_ne!(
        check(&["mean(2, 4, a) = 5", "a(2) = 18"]).lines[1],
        LineState::Proven
    );

    // 23a. Restricted given cannot be bypassed via symbolic expressions.
    let restricted = GivenScope::new(&["given f(x) = x^2, x >= 0"]);
    assert_ne!(
        restricted.check("f(-x^2 - 1) + f(x) = (x^2 + 1)^2 + x^2"),
        Ok(Step::Right)
    );
    assert!(matches!(
        restricted.check("f(x - x - 3) + x = 9 + x"),
        Ok(Step::Wrong { .. })
    ));

    // 24. Negative percent base refused; stats claims with `%` not hijacked by percent lane.
    assert!(percent_claim("percent change from -10 to -5 = -50%").is_err());
    assert!(percent_claim("percent change from -10 to -5 = 50%").is_err());
    assert!(percent_claim("increase -10 by 50% = -15").is_err());
    assert!(!is_percent_claim("mean of [50%, 100%] = 75%"));

    // 25. False first numeric line is red Wrong, not grey NoCounterexample.
    for false_num in ["2 + 2 = 5", "1/2 + 1/4 = 2/3", "2:3 = 4:5", "1/3 ≈ 0.34"] {
        assert!(
            matches!(check(&[false_num]).lines[0], LineState::Wrong { .. }),
            "false first numeric claim must be red: {false_num}"
        );
    }

    // 26. Partial fractions witness avoids poles so wrong decompositions are red.
    assert!(matches!(
        method_claim("partial fractions 1/(x*(x - 1)) = 1/(x - 1)"),
        Ok(MethodCheck::Wrong { .. })
    ));
    assert!(matches!(
        method_claim("partial fractions 1/x = 1/(x - 1)"),
        Ok(MethodCheck::Wrong { .. })
    ));

    // 29. Reversed coordinate claims are not hijacked by vector lane.
    assert_eq!(
        check(&["(3, 4) = ((1+5)/2, (2+6)/2)"]).lines,
        vec![LineState::Proven]
    );
    assert_eq!(
        check(&["(3, 4) = midpoint((1, 2), (5, 6))"]).lines,
        vec![LineState::Proven]
    );
    assert_eq!(
        check(&["(3/2, 2) = (1.5, 2)"]).lines,
        vec![LineState::Proven]
    );

    // 30. English article "a" does not break one_unknown on applications claims.
    assert_eq!(
        check(&["t^2 has a local minimum at t = 0"]).lines,
        vec![LineState::Application]
    );
    assert_eq!(
        check(&["a^2 has a local minimum at a = 0"]).lines,
        vec![LineState::Application]
    );

    // 31. Unit parser handles parenthesised numeric denominators/factors.
    assert_eq!(unit_claim("10 m / (2 s) = 5 m/s"), Ok(UnitCheck::Right));
    assert_eq!(unit_claim("2 m * (3 s) = 6 m*s"), Ok(UnitCheck::Right));
    assert_eq!(unit_claim("2 m (3 s) = 6 m*s"), Ok(UnitCheck::Right));
    assert!(matches!(
        unit_claim("10 m / (2 s) = 9 m/s"),
        Ok(UnitCheck::Wrong { .. })
    ));

    // 32. Radical lane catches half-integer power spellings.
    assert!(matches!(check(&["2^(0.5) = 1.414"]).lines[0], LineState::Wrong { .. }));
    assert!(matches!(check(&["2^(1 / 2) = 1.414"]).lines[0], LineState::Wrong { .. }));
    assert!(matches!(check(&["2^(3/2) = 5"]).lines[0], LineState::Wrong { .. }));
    assert_eq!(check(&["2^(0.5) < 3/2"]).lines, vec![LineState::Proven]);

    // 33. Squared/unreduced shared denominators prove green across trig, multivar, and coord.
    assert!(matches!(
        trig_claim("tan(x) + tan(x) = 2*tan(x)"),
        Ok(TrigCheck::Right(_))
    ));
    assert!(matches!(
        trig_claim("sec(x) - tan(x) = (1 - sin(x))/cos(x)"),
        Ok(TrigCheck::Right(_))
    ));
    assert!(matches!(
        trig_claim("tan(x) + tan(x) + tan(y) = 2*tan(x) + tan(y)"),
        Ok(TrigCheck::Right(_))
    ));
    assert_eq!(
        check(&["1/y + 1/y", "2/y"]).lines,
        vec![LineState::Premise, LineState::Proven]
    );
    assert!(matches!(
        coord_claim("(y2 - y1)/(x2 - x1) = y2/(x2 - x1) - y1/(x2 - x1)"),
        Ok(MethodCheck::Right)
    ));
    assert!(matches!(
        coord_claim("(y2 - y1)/(x2 - x1) = (y2 - y1)*(x2 - x1)/(x2 - x1)^2"),
        Ok(MethodCheck::Right)
    ));

    // 34. CheckCache::flags stays bounded across >5000 unique lines.
    let mut cache = CheckCache::new();
    for k in 0..4200 {
        let s = format!("x + {k} = {k}");
        let _ = crate::check::check_with_cache(&[s.as_str()], &mut cache);
    }
    assert!(cache.flags_len() <= 4096);
}

#[test]
fn conic_equations_compare_in_every_form() {
    // Standard form to scaled general form.
    assert_eq!(
        check_step("x^2/9 + y^2/4 = 1", "4x^2 + 9y^2 = 36"),
        Step::Right
    );
    // A planted wrong constant is red with an exact point on one conic.
    match check_step("x^2/9 + y^2/4 = 1", "4x^2 + 9y^2 = 13") {
        Step::Wrong { counterexample } => {
            let evidence = counterexample.precalc_evidence().expect("conic evidence");
            assert!(
                matches!(evidence, PrecalcEvidence::ConicPoint { at, .. } if at == "(3, 0)"),
                "{evidence:?}"
            );
        }
        other => panic!("expected Wrong, got {other:?}"),
    }
    // A completed square meets the expanded parabola.
    assert_eq!(
        check_step("y = x^2 - 4x + 7", "y = (x-2)^2 + 3"),
        Step::Right
    );
    assert!(matches!(
        check_step("y = x^2 - 4x + 7", "y = (x-2)^2 + 4"),
        Step::Wrong { .. }
    ));
    // A moved graph under the first is the next one in a list, not a slip.
    for (a, b) in [("y = x^2", "y = x^2 + 3"), ("y = x^2", "y = (x-2)^2"), ("y = x^2 - 4x", "y = 2x^2 - 4x")] {
        assert!(matches!(check_step(a, b), Step::Unsupported(_)), "{a} then {b}");
    }
    // Hyperbola in two forms. A different kind of conic may be the other
    // half of a system, so it is grey.
    assert_eq!(
        check_step("x^2/9 - y^2/16 = 1", "16x^2 - 9y^2 = 144"),
        Step::Right
    );
    assert!(matches!(
        check_step("x^2/9 - y^2/16 = 1", "16x^2 + 9y^2 = 144"),
        Step::Unsupported(_)
    ));
    // Shifted ellipse, standard to general.
    assert_eq!(
        check_step("(x-1)^2/9 + (y+2)^2/4 = 1", "4x^2 - 8x + 9y^2 + 36y + 40 = 36"),
        Step::Right
    );
    // An xy term is grey, never judged.
    assert!(matches!(
        check_step("xy = 4", "x^2 + xy = 4"),
        Step::Unsupported(_)
    ));
    // Circles stay with the coordinate lane.
    assert_eq!(
        check_step("(x-1)^2 + (y-2)^2 = 9", "x^2 - 2x + y^2 - 4y = 4"),
        Step::Right
    );
    // One-variable lines are never claimed as conics.
    assert_eq!(check_step("x^2 = 4", "x = 2 or x = -2"), Step::Right);
}

#[test]
fn conic_property_claims_are_exact() {
    let ellipse = "x^2/9 + y^2/4 = 1";
    assert_eq!(check_step(ellipse, "centre: (0, 0)"), Step::Right);
    assert_eq!(check_step(ellipse, "center = (0, 0)"), Step::Right);
    assert!(matches!(
        check_step(ellipse, "centre: (1, 0)"),
        Step::Wrong { .. }
    ));
    assert_eq!(check_step(ellipse, "major axis length: 6"), Step::Right);
    assert_eq!(check_step(ellipse, "minor axis length: 4"), Step::Right);
    assert!(matches!(
        check_step(ellipse, "major axis length: 3"),
        Step::Wrong { .. }
    ));
    // Foci at (±sqrt(5), 0); one named focus is a true singular claim.
    assert_eq!(
        check_step(ellipse, "foci: (sqrt(5), 0), (-sqrt(5), 0)"),
        Step::Right
    );
    assert_eq!(check_step(ellipse, "focus: (sqrt(5), 0)"), Step::Right);
    assert!(matches!(
        check_step(ellipse, "foci: (sqrt(5), 0)"),
        Step::Wrong { .. }
    ));
    assert_eq!(check_step(ellipse, "vertices: (3, 0), (-3, 0)"), Step::Right);
    // e^2 = 1 - 4/9 = 5/9, so e = sqrt(5)/3.
    assert_eq!(
        check_step(ellipse, "eccentricity: sqrt(5)/3"),
        Step::Right
    );
    assert!(matches!(
        check_step(ellipse, "eccentricity: 5/9"),
        Step::Wrong { .. }
    ));
    // Hyperbola asymptotes and foci.
    let hyperbola = "x^2/9 - y^2/16 = 1";
    assert_eq!(
        check_step(hyperbola, "asymptotes: y = 4/3x, y = -4/3x"),
        Step::Right
    );
    assert_eq!(
        check_step(hyperbola, "asymptote: y = -4/3x"),
        Step::Right
    );
    assert!(matches!(
        check_step(hyperbola, "asymptote: y = 3/4x"),
        Step::Wrong { .. }
    ));
    assert_eq!(
        check_step(hyperbola, "foci: (5, 0), (-5, 0)"),
        Step::Right
    );
    assert_eq!(
        check_step(hyperbola, "transverse axis length: 6"),
        Step::Right
    );
    // An ellipse has no asymptote: claiming one is false.
    assert!(matches!(
        check_step(ellipse, "asymptote: y = x"),
        Step::Wrong { .. }
    ));
    // Lines with unit or fractional slopes and a leading minus are read
    // exactly, including ones with no digit at all.
    let unit = "x^2 - y^2 = 1";
    assert_eq!(check_step(unit, "asymptote: y = x"), Step::Right);
    assert_eq!(check_step(unit, "asymptote: y = -x"), Step::Right);
    let half = "x^2/4 - y^2 = 1";
    assert_eq!(check_step(half, "asymptote: y = x/2"), Step::Right);
    assert_eq!(check_step(half, "asymptote: y = -x/2"), Step::Right);
    assert!(matches!(
        check_step(half, "asymptote: y = 2x"),
        Step::Wrong { .. }
    ));
    // Parabola vertex, focus, directrix and eccentricity.
    let parabola = "y = x^2 - 4x + 7";
    assert_eq!(check_step(parabola, "vertex: (2, 3)"), Step::Right);
    assert_eq!(check_step(parabola, "focus: (2, 13/4)"), Step::Right);
    assert_eq!(check_step(parabola, "directrix: y = 11/4"), Step::Right);
    assert_eq!(check_step(parabola, "eccentricity: 1"), Step::Right);
    assert!(matches!(
        check_step(parabola, "vertex: (2, 4)"),
        Step::Wrong { .. }
    ));
    assert!(matches!(
        check_step(parabola, "directrix: y = 3"),
        Step::Wrong { .. }
    ));
    // Horizontal parabola.
    assert_eq!(check_step("x = y^2 + 2y + 2", "vertex: (1, -1)"), Step::Right);
    assert_eq!(
        check_step("x = (y+1)^2 + 1", "x = y^2 + 2y + 2"),
        Step::Right
    );
    // A property claim with no conic above it is grey.
    assert!(matches!(
        check_step("2x = 8", "centre: (0, 0)"),
        Step::Unsupported(_)
    ));
    // A malformed property value is grey, not a guess.
    assert!(matches!(
        check_step(ellipse, "centre: (0,"),
        Step::Unsupported(_)
    ));
    // Through the typed box the pair reads as a derivation.
    let states = crate::words::checks("x^2/9 + y^2/4 = 1\ncentre: (0, 0)\ncentre: (1, 0)");
    assert_eq!(states[1], Some(crate::check::LineState::Proven));
    assert!(matches!(states[2], Some(crate::check::LineState::Wrong { .. })));
}

#[test]
fn conic_fractional_slope_refuses_ungrouped_divisor_products() {
    let unit = "x^2 - y^2 = 1";
    let three_halves = "x^2/4 - y^2/9 = 1";
    // A following multiplication or division must not become part of
    // the divisor. These unsupported chains stay grey rather than being
    // interpreted as x/(2*2), x/(2/2), or x/(2/3).
    for (curve, claim) in [
        (unit, "asymptote: y = x/2*2"),
        (unit, "asymptote: y = x/2/2"),
        (three_halves, "asymptote: y = x/2/3"),
        (unit, "asymptote: y = x/2(2)"),
        (unit, "asymptote: y = x/(2)*2"),
    ] {
        assert!(matches!(check_step(curve, claim), Step::Unsupported(_)), "{curve}; {claim}");
    }
    // A parenthesised denominator and a single scalar factor are exact.
    assert_eq!(check_step(three_halves, "asymptote: y = x/(2/3)"), Step::Right);
    assert_eq!(check_step(three_halves, "asymptote: y = -x/(2/3)"), Step::Right);
    assert_eq!(check_step("x^2/4 - y^2 = 1", "asymptote: y = x/sqrt(4)"), Step::Right);
    assert!(matches!(check_step(unit, "asymptote: y = x/(2*2)"), Step::Wrong { .. }));
    assert!(matches!(check_step(unit, "asymptote: y = x/0"), Step::Unsupported(_)));
    let states = crate::words::checks("x^2 - y^2 = 1\nasymptote: y = x/2/2");
    assert!(matches!(states[1], Some(crate::check::LineState::Unsupported(_))));
}

#[test]
fn conic_explicit_slope_multiplication_requires_a_factor() {
    let half = "x^2/4 - y^2 = 1";
    for claim in [
        "asymptote: y = *x/2",
        "asymptote: y = 2**x/4",
        "asymptote: y = +*x/2",
        "asymptote: y = -*x/2",
    ] {
        assert!(matches!(check_step(half, claim), Step::Unsupported(_)), "{claim}");
    }
    assert_eq!(check_step(half, "asymptote: y = 2*x/4"), Step::Right);
    assert_eq!(check_step(half, "asymptote: y = -2*x/4"), Step::Right);
    assert_eq!(check_step(half, "asymptote: y = x/2"), Step::Right);
    let typed = crate::words::checks("x^2/4 - y^2 = 1\nasymptote: y = *x/2");
    assert!(matches!(typed[1], Some(crate::check::LineState::Unsupported(_))));
}

#[test]
fn conic_malformed_huge_and_deep_inputs_stay_grey() {
    let ellipse = "x^2/9 + y^2/4 = 1";
    for bad in [
        "x^2/9 + y^2/4 =",
        "x^2/9 + y^2/4 = 1 = 2",
        "x^2/999999999999999999999999999999999999999999999999999999999 + y^2/4 = 1",
        "x^2/9 + y^2/4 ≈ 1",
        "x^2/(y-2) + y^2/4 = 1",
    ] {
        assert!(
            matches!(check_step(ellipse, bad), Step::Unsupported(_)),
            "{bad:?} must stay grey, got {:?}",
            check_step(ellipse, bad)
        );
    }
    let deep = format!("{}x^2 + y^2 = 1", "(".repeat(60)) + &")".repeat(60);
    assert!(matches!(
        check_step(ellipse, &deep),
        Step::Unsupported(_)
    ));
}

#[test]
fn conic_randomised_cross_check() {
    // Seeded generator with known truth: equivalent rewrites must be
    // right, perturbed equations must never be right, and a wrong
    // property value must never be right. 2000 cases.
    let mut state: u64 = 0x5eed_1234_5678_9abc;
    let mut next = move |range: u64| -> u64 {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) % range
    };
    let render = |a: i128, b: i128, d: i128, e: i128, f: i128| -> String {
        let term = |coef: i128, var: &str, first: &mut bool, out: &mut String| {
            if coef == 0 {
                return;
            }
            let body = if var.is_empty() {
                coef.unsigned_abs().to_string()
            } else if coef.unsigned_abs() == 1 {
                var.to_string()
            } else {
                format!("{}{var}", coef.unsigned_abs())
            };
            if *first {
                if coef < 0 {
                    out.push('-');
                }
                *first = false;
            } else {
                out.push_str(if coef < 0 { " - " } else { " + " });
            }
            out.push_str(&body);
        };
        let mut out = String::new();
        let mut first = true;
        term(a, "x^2", &mut first, &mut out);
        term(b, "y^2", &mut first, &mut out);
        term(d, "x", &mut first, &mut out);
        term(e, "y", &mut first, &mut out);
        term(f, "", &mut first, &mut out);
        if out.is_empty() {
            out.push('0');
        }
        format!("{out} = 0")
    };
    let axis_vals = [1i128, 2, 4, 5, 9, 16, 25];
    for case in 0..2000u32 {
        let h = next(7) as i128 - 3;
        let k = next(7) as i128 - 3;
        let a_sq = axis_vals[next(7) as usize];
        let mut b_sq = axis_vals[next(7) as usize];
        if a_sq == b_sq {
            b_sq = axis_vals.iter().copied().find(|v| *v != a_sq).unwrap();
        }
        let hyperbola = next(2) == 1;
        let (a, b, f0) = if hyperbola {
            (b_sq, -a_sq, -(a_sq * b_sq))
        } else {
            (b_sq, a_sq, a_sq * b_sq)
        };
        // A(x-h)^2 + B(y-k)^2 = F expands with D = -2Ah, E = -2Bk and
        // constant S - F where S = Ah^2 + Bk^2.
        let (d0, e0, f00) = (
            -2 * a * h,
            -2 * b * k,
            a * h * h + b * k * k - f0,
        );
        let premise = render(a, b, d0, e0, f00);
        match next(4) {
            0 => {
                // Scaled rewrite: must be right.
                let m = (next(5) as i128 + 1) * if next(2) == 0 { 1 } else { -1 };
                let variant = render(a * m, b * m, d0 * m, e0 * m, f00 * m);
                assert_eq!(
                    check_step(&premise, &variant),
                    Step::Right,
                    "case {case}: {premise} vs {variant}"
                );
            }
            1 => {
                // Perturbed constant: never right; red is allowed only
                // with an exact witness, which the lane guarantees.
                let delta = next(5) as i128 + 1;
                let variant = render(a, b, d0, e0, f00 + delta);
                let verdict = check_step(&premise, &variant);
                assert!(
                    !matches!(verdict, Step::Right),
                    "case {case}: {premise} vs {variant} must not be right"
                );
                if let Step::Wrong { counterexample } = &verdict {
                    assert!(
                        counterexample.precalc_evidence().is_some(),
                        "case {case}: wrong without conic evidence"
                    );
                }
            }
            2 => {
                // Centre claim: right exactly at (h, k).
                let wrong_centre = next(2) == 0;
                let (cx, cy) = if wrong_centre {
                    (h + 1 + next(3) as i128, k)
                } else {
                    (h, k)
                };
                let claim = format!("centre: ({cx}, {cy})");
                let verdict = check_step(&premise, &claim);
                if wrong_centre {
                    assert!(
                        matches!(verdict, Step::Wrong { .. }),
                        "case {case}: {premise} vs {claim}"
                    );
                } else {
                    assert_eq!(verdict, Step::Right, "case {case}: {premise} vs {claim}");
                }
            }
            _ => {
                // Parabola in vertex form against its expansion.
                let p_num = next(5) as i128 + 1;
                let (ph, pk) = (h, k);
                let premise = format!("y = (x - {ph})^2 * {p_num} + {pk}");
                let premise = premise.replace("- -", "+ ");
                let expanded = format!(
                    "y = {}x^2 + {}x + {}",
                    p_num,
                    -2 * p_num * ph,
                    p_num * ph * ph + pk
                );
                assert_eq!(
                    check_step(&premise, &expanded),
                    Step::Right,
                    "case {case}: {premise} vs {expanded}"
                );
            }
        }
    }
}


#[test]
fn triangle_area_rejects_unused_givens() {
    for line in [
        "triangle area a=6,b=8,C=pi/6,c=999 -> 12",
        "triangle area a=6,b=8,C=pi/6,A=pi/2 -> 12",
        "triangle area a=6,b=8,C=pi/6,c=999 -> 999",
    ] {
        assert_eq!(
            check_step(line, line),
            Step::Unsupported(StepError::TrigForm),
            "{line} must stay grey"
        );
    }
    for line in [
        "triangle area a=6,b=8,C=pi/6 -> 12",
        "triangle area b=6,c=8,A=pi/6 -> 12",
        "triangle area c=6,a=8,B=pi/6 -> 12",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line}");
    }
}

#[test]
fn rectangular_conversion_evidence_checks_back_projected_claim() {
    let line = "rectangular (1, 1) = (2, pi/4)";
    match check_step(line, line) {
        Step::Wrong { counterexample } => assert_eq!(
            counterexample.integral_evidence(),
            Some(&IntegralEvidence::TwoVariable {
                expected: "(1, 1)".to_string(),
                claimed: "(√2, √2)".to_string(),
            })
        ),
        other => panic!("expected wrong evidence, got {other:?}"),
    }
    let right = "rectangular (1, 1) = (sqrt(2), pi/4)";
    assert_eq!(check_step(right, right), Step::Right);
}

#[test]
fn polar_point_conversions_are_exact() {
    let polar = "(r, theta) = (2, pi/3)";
    let rect = "(x, y) = (1, sqrt(3))";
    assert_eq!(check_step(polar, rect), Step::Right);
    // The reverse accepts every equivalent polar name of the point.
    assert_eq!(check_step(rect, polar), Step::Right);
    assert_eq!(check_step(rect, "(r, theta) = (-2, 4pi/3)"), Step::Right);
    assert_eq!(check_step(rect, "(r, theta) = (2, 7pi/3)"), Step::Right);
    assert_eq!(check_step(rect, "(r, theta) = (2, -5pi/3)"), Step::Right);
    assert_eq!(check_step(rect, "(r, θ) = (2, 60°)"), Step::Right);
    assert_eq!(check_step(rect, "(r, theta) = (2, 60 deg)"), Step::Right);
    // A wrong rectangular name is red with the exact actual point.
    match check_step(polar, "(x, y) = (1, 3)") {
        Step::Wrong { counterexample } => {
            let evidence = counterexample.precalc_evidence().expect("polar evidence");
            assert!(
                matches!(evidence, PrecalcEvidence::PolarValue { actual, .. } if actual.contains('3')),
                "{evidence:?}"
            );
        }
        other => panic!("expected Wrong, got {other:?}"),
    }
    // A polar name of a different point is red too.
    assert!(matches!(
        check_step(rect, "(r, theta) = (3, pi/3)"),
        Step::Wrong { .. }
    ));
    // The origin has every theta at r = 0.
    assert_eq!(
        check_step("(x, y) = (0, 0)", "(r, theta) = (0, pi/7)"),
        Step::Right
    );
    // A non-special angle stays grey: sin and cos are not algebraic here.
    assert!(matches!(
        check_step("(r, theta) = (2, 1)", rect),
        Step::Unsupported(_)
    ));
    // Through the typed box.
    let states = crate::words::checks(&format!("{polar}\n{rect}"));
    assert_eq!(states[1], Some(crate::check::LineState::Proven));
}

#[test]
fn polar_equation_conversions_are_exact() {
    assert_eq!(
        check_step("r = 2cos(theta)", "x^2 + y^2 = 2x"),
        Step::Right
    );
    assert_eq!(
        check_step("x^2 + y^2 = 2x", "r = 2cos(theta)"),
        Step::Right
    );
    assert_eq!(
        check_step("r = 2sin(theta)", "x^2 + y^2 = 2y"),
        Step::Right
    );
    assert_eq!(check_step("r = 3", "x^2 + y^2 = 9"), Step::Right);
    assert_eq!(
        check_step("r = cos(theta) + 2sin(theta)", "x^2 + y^2 = x + 2y"),
        Step::Right
    );
    assert_eq!(
        check_step("r = 2cos(theta)", "r = 4cos(theta) - 2cos(theta)"),
        Step::Right
    );
    assert!(matches!(
        check_step("r = 2cos(theta)", "x^2 + y^2 = 3x"),
        Step::Wrong { .. }
    ));
    assert!(matches!(
        check_step("r = 2cos(theta)", "x^2 + y^2 = 2y"),
        Step::Wrong { .. }
    ));
    // Lines.
    assert_eq!(
        check_step("r cos(theta) = 2", "x = 2"),
        Step::Unsupported(StepError::MixedForms)
    );
    assert_eq!(check_step("theta = pi/4", "y = x"), Step::Right);
    assert!(matches!(
        check_step("theta = pi/3", "y = sqrt(3)x"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step("theta = pi/4", "y = -x"),
        Step::Wrong { .. }
    ));
    assert_eq!(
        check_step("r = 5", "x^2 + y^2 = 25"),
        Step::Right
    );
    // A limaçon-style constant inside r = a cos b sin is outside: grey.
    assert!(matches!(
        check_step("r = 1 + 2cos(theta)", "x^2 + y^2 = 2x"),
        Step::Unsupported(_)
    ));
    // Malformed and huge inputs stay grey.
    for bad in [
        "r = cos(theta",
        "r = 999999999999999999999999999999999999999999999999999cos(theta)",
        "r = 2cos(2theta)",
    ] {
        assert!(
            matches!(check_step(bad, "x^2 + y^2 = 2x"), Step::Unsupported(_)),
            "{bad:?}"
        );
    }
}

#[test]
fn parametric_elimination_is_exact() {
    let linear = "x = t + 1 and y = t^2";
    assert_eq!(check_step(linear, "y = (x-1)^2"), Step::Right);
    assert!(matches!(
        check_step(linear, "y = (x-1)^2 + 1"),
        Step::Wrong { .. }
    ));
    assert_eq!(
        check_step("y = t^2 and x = t + 1", "y = (x-1)^2"),
        Step::Right
    );
    // A claimed restriction narrows a full graph: grey, not green.
    assert!(matches!(
        check_step(linear, "y = (x-1)^2, x >= 0"),
        Step::Unsupported(_)
    ));
    // The widening elimination needs its restriction.
    let even = "x = t^2 and y = t^4";
    assert!(matches!(
        check_step(even, "y = x^2"),
        Step::Unsupported(_)
    ));
    assert_eq!(check_step(even, "y = x^2, x >= 0"), Step::Right);
    assert_eq!(check_step(even, "y = x^2 and x >= 0"), Step::Right);
    assert!(matches!(
        check_step(even, "y = x^2, x >= 1"),
        Step::Unsupported(_)
    ));
    assert!(matches!(
        check_step(even, "y = x^2 + 1, x >= 0"),
        Step::Wrong { .. }
    ));
    // The unit circle from sine and cosine.
    let circle = "x = cos(t) and y = sin(t)";
    assert_eq!(check_step(circle, "x^2 + y^2 = 1"), Step::Right);
    assert_eq!(
        check_step("x = 2cos(t) and y = 2sin(t)", "x^2 + y^2 = 4"),
        Step::Right
    );
    assert!(matches!(
        check_step(circle, "x^2 + y^2 = 2"),
        Step::Wrong { .. }
    ));
    // A linear pair is a line.
    assert_eq!(
        check_step("x = 2t and y = t + 3", "y = x/2 + 3"),
        Step::Right
    );
    // Not a parametric pair: plain system steps stay with their lane.
    assert!(matches!(
        check_step("x + y = 5 and x - y = 1", "x = 3 and y = 2"),
        Step::Right
    ));
    // Deep nesting in the parameter stays grey.
    let deep = format!("x = {}t{} and y = t^2", "(".repeat(60), ")".repeat(60));
    assert!(matches!(
        check_step(&deep, "y = x^2"),
        Step::Unsupported(_)
    ));
}

#[test]
fn a_radius_and_an_angle_are_two_values() {
    for (previous, current) in [("r = 6", "theta = pi/3"), ("theta = pi/3", "r = 6"), ("r = 4cos(theta)", "theta = pi/3"), ("r = 4cos(theta)", "r = 2")] {
        assert!(matches!(check_step(previous, current), Step::Unsupported(_)), "{previous} -> {current}");
    }
    assert!(matches!(check_step("r = 6", "r = 5"), Step::Wrong { .. }));
    assert!(matches!(check_step("r = 4cos(theta)", "r = 4sin(theta)"), Step::Wrong { .. }));
}

#[test]
fn polar_randomised_cross_check() {
    // Seeded generator with known truth over 2000 cases: equivalent
    // names and conversions must be right; perturbed ones never right.
    let mut state: u64 = 0x9e37_85b9_7f4a_7c15;
    let mut next = move |range: u64| -> u64 {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) % range
    };
    let rat_text = |v: Rational| -> String {
        if v.denom() == 1 {
            format!("{}", v.numer())
        } else {
            format!("{}/{}", v.numer(), v.denom())
        }
    };
    let turns_text = |turns: Rational| -> String {
        let coef = turns.times(Rational::from_int(2)).unwrap_or(Rational::ZERO);
        if coef == Rational::ONE {
            "pi".to_string()
        } else if coef == Rational::from_int(-1) {
            "-pi".to_string()
        } else {
            format!("{}pi", rat_text(coef))
        }
    };
    for case in 0..2000u32 {
        match next(4) {
            0 => {
                // Point conversion at a special angle.
                let k = next(12) as i128;
                let turns = Rational::new(k, 12).unwrap();
                let r_int = next(7) as i128 - 3;
                let (sin, cos) = special_sin_cos(turns.times(Rational::from_int(2)).unwrap()).expect("special");
                let r_alg = Algebraic::from_rat(Rational::from_int(r_int));
                let x = r_alg.mul(cos).unwrap();
                let y = r_alg.mul(sin).unwrap();
                let polar = format!("(r, theta) = ({r_int}, {})", turns_text(turns));
                let rect = format!("(x, y) = ({}, {})", x.display(), y.display());
                assert_eq!(
                    check_step(&polar, &rect),
                    Step::Right,
                    "case {case}: {polar} vs {rect}"
                );
                // An equivalent polar name (negative r, opposite angle).
                let alt_turns = turns.plus(Rational::new(1, 2).unwrap()).unwrap();
                let alt = format!("(r, theta) = ({}, {})", -r_int, turns_text(alt_turns));
                assert_eq!(
                    check_step(&rect, &alt),
                    Step::Right,
                    "case {case}: {rect} vs {alt}"
                );
            }
            1 => {
                // Diagonal polar circle to rectangular.
                let a = next(7) as i128 - 3;
                let b = next(7) as i128 - 3;
                if a == 0 && b == 0 {
                    continue;
                }
                let polar = format!("r = {}cos(theta) + {}sin(theta)", rat_text(Rational::from_int(a)), rat_text(Rational::from_int(b)));
                let rect = format!("x^2 + y^2 = {}x + {}y", a, b);
                assert_eq!(
                    check_step(&polar, &rect),
                    Step::Right,
                    "case {case}: {polar} vs {rect}"
                );
                let wrong_rect = format!("x^2 + y^2 = {}x + {}y", a, b + 1);
                let verdict = check_step(&polar, &wrong_rect);
                assert!(
                    !matches!(verdict, Step::Right),
                    "case {case}: {polar} vs {wrong_rect} must not be right"
                );
                if let Step::Wrong { counterexample } = &verdict {
                    assert!(counterexample.precalc_evidence().is_some(), "case {case}");
                }
            }
            2 => {
                // Parametric linear elimination.
                let a = [1i128, 2, -1, 3][next(4) as usize];
                let bb = next(7) as i128 - 3;
                let (p2, p1, p0) = (
                    next(5) as i128 - 2,
                    next(5) as i128 - 2,
                    next(5) as i128 - 2,
                );
                let prev = format!("x = {}t + {} and y = {}t^2 + {}t + {}", a, bb, p2, p1, p0);
                // Q(x) = p2 ((x-b)/a)^2 + p1 (x-b)/a + p0, expanded.
                let ar = Rational::from_int(a);
                let br = Rational::from_int(bb);
                let inv = Rational::ONE.over(ar).unwrap();
                let q2 = Rational::from_int(p2).times(inv.times(inv).unwrap()).unwrap();
                let q1 = Rational::from_int(p2)
                    .times(inv.times(inv).unwrap())
                    .and_then(|v| v.times(Rational::from_int(-2 * bb)))
                    .and_then(|v| {
                        v.plus(Rational::from_int(p1).times(inv).unwrap())
                    })
                    .unwrap();
                let q0 = Rational::from_int(p2)
                    .times(inv.times(inv).unwrap())
                    .and_then(|v| v.times(br.times(br).unwrap_or(Rational::ZERO)))
                    .and_then(|v| {
                        v.plus(Rational::from_int(p1).times(inv).unwrap().times(br.negated().unwrap()).unwrap())
                    })
                    .and_then(|v| v.plus(Rational::from_int(p0)))
                    .unwrap();
                let _ = (q2, q1);
                let claim = format!(
                    "y = {}(((x - ({}))/({})))^2 + {}((x - ({}))/({})) + {}",
                    rat_text(Rational::from_int(p2)),
                    bb,
                    a,
                    rat_text(Rational::from_int(p1)),
                    bb,
                    a,
                    p0
                );
                let _ = q0;
                let verdict = check_step(&prev, &claim);
                // The unexpanded claim is accepted by the poly reader.
                assert_eq!(verdict, Step::Right, "case {case}: {prev} vs {claim}");
                let wrong_claim = format!("y = {}(((x - ({}))/({})))^2 + {}((x - ({}))/({})) + {}", p2, bb, a, p1, bb, a, p0 + 1);
                let wrong_verdict = check_step(&prev, &wrong_claim);
                assert!(
                    matches!(wrong_verdict, Step::Wrong { .. }),
                    "case {case}: {prev} vs {wrong_claim} got {wrong_verdict:?}"
                );
            }
            _ => {
                // Origin circle and through-origin lines at quarters.
                match next(3) {
                    0 => {
                        let k = next(6) as i128 + 1;
                        let polar = format!("r = {k}");
                        let rect = format!("x^2 + y^2 = {}", k * k);
                        assert_eq!(
                            check_step(&polar, &rect),
                            Step::Right,
                            "case {case}: {polar} vs {rect}"
                        );
                    }
                    1 => {
                        let (theta, rect) = [
                            ("theta = pi/4", "y = x"),
                            ("theta = 3pi/4", "y = -x"),
                            ("theta = pi/2", "x = 0"),
                            ("theta = 0", "y = 0"),
                        ][next(4) as usize];
                        assert_eq!(
                            check_step(theta, rect),
                            Step::Right,
                            "case {case}: {theta} vs {rect}"
                        );
                    }
                    _ => {
                        let k = next(5) as i128 + 1;
                        let polar = format!("r = {}cos(theta)", k);
                        let rect = format!("x^2 + y^2 = {}x", k);
                        assert_eq!(
                            check_step(&polar, &rect),
                            Step::Right,
                            "case {case}: {polar} vs {rect}"
                        );
                    }
                }
            }
        }
    }
}


fn triangle_scope(lines: &[&str]) -> TriangleScope {
    TriangleScope::new(lines)
}

fn triangle_verdict(lines: &[&str], claim: &str) -> Result<MethodCheck, StepError> {
    triangle_scope(lines).check(claim)
}

#[test]
fn triangle_ratios_and_laws_are_exact() {
    // SAS with a special included angle: c^2 = 49 exactly.
    let lines = ["given a = 5, b = 8, C = 60 deg"];
    assert!(matches!(triangle_verdict(&lines, "c^2 = 49"), Ok(MethodCheck::Right)));
    assert!(matches!(triangle_verdict(&lines, "c = 7"), Ok(MethodCheck::Right)));
    assert!(matches!(triangle_verdict(&lines, "c = sqrt(49)"), Ok(MethodCheck::Right)));
    // A planted wrong step is red with the exact actual value.
    match triangle_verdict(&lines, "c = 8") {
        Ok(MethodCheck::Wrong { evidence }) => {
            assert!(matches!(evidence, IntegralEvidence::Precalc(PrecalcEvidence::TriangleValue { ref actual, ref claimed, .. }) if actual == "7" && claimed == "8"), "{evidence:?}");
        }
        _other => panic!("expected Wrong (non-right verdict)"),
    }
    assert!(matches!(
        triangle_verdict(&lines, "c^2 = 50"),
        Ok(MethodCheck::Wrong { .. })
    ));
    // Area 1/2 * 5 * 8 * sin(60deg) = 10 sqrt(3).
    assert!(matches!(triangle_verdict(&lines, "area = 10sqrt(3)"), Ok(MethodCheck::Right)));
    assert!(matches!(
        triangle_verdict(&lines, "area = 20"),
        Ok(MethodCheck::Wrong { .. })
    ));
    // A decimal with `=` is not the irrational exact value.
    assert!(matches!(
        triangle_verdict(&lines, "area = 17.32"),
        Ok(MethodCheck::Wrong { .. })
    ));
    // The given angle itself, in degrees or pi form.
    assert!(matches!(triangle_verdict(&lines, "C = 60 deg"), Ok(MethodCheck::Right)));
    assert!(matches!(triangle_verdict(&lines, "C = pi/3"), Ok(MethodCheck::Right)));
    assert!(matches!(
        triangle_verdict(&lines, "C = 90 deg"),
        Ok(MethodCheck::Wrong { .. })
    ));
    // Right-triangle ratios from the 3-4-5 triangle fed through SSS.
    let right = ["given a = 3, b = 4, c = 5"];
    assert!(matches!(triangle_verdict(&right, "sin(A) = 3/5"), Ok(MethodCheck::Right)));
    assert!(matches!(triangle_verdict(&right, "cos(A) = 4/5"), Ok(MethodCheck::Right)));
    assert!(matches!(triangle_verdict(&right, "tan(A) = 3/4"), Ok(MethodCheck::Right)));
    assert!(matches!(triangle_verdict(&right, "area = 6"), Ok(MethodCheck::Right)));
    assert!(matches!(
        triangle_verdict(&right, "sin(A) = 4/5"),
        Ok(MethodCheck::Wrong { .. })
    ));
    // ASA: angles and a side scale the rest by the sine law.
    let asa = ["given A = 30 deg, B = 60 deg, c = 2"];
    assert!(matches!(triangle_verdict(&asa, "C = 90 deg"), Ok(MethodCheck::Right)));
    assert!(matches!(triangle_verdict(&asa, "a = 1"), Ok(MethodCheck::Right)));
    assert!(matches!(triangle_verdict(&asa, "b = sqrt(3)"), Ok(MethodCheck::Right)));
    assert!(matches!(triangle_verdict(&asa, "area = sqrt(3)/2"), Ok(MethodCheck::Right)));
    // SSS with a special angle hides in Heron too.
    let sss = ["given a = 5, b = 8, c = 7"];
    assert!(matches!(triangle_verdict(&sss, "area = 10sqrt(3)"), Ok(MethodCheck::Right)));
    assert!(matches!(triangle_verdict(&sss, "C = 60 deg"), Ok(MethodCheck::Right)));
}

#[test]
fn triangle_ambiguous_ssa_needs_both_answers() {
    // a = 3 opposite A = 30deg, b = 4: sin(B) = 2/3 is not special, so
    // the case stays grey rather than guessing a branch.
    let grey = ["given a = 2, b = 3, A = 30 deg"];
    // sin(B) = 3/4: also not special.
    assert!(triangle_verdict(&grey, "b = 3").is_err());
    // A classic two-triangle case with special branches through the
    // supplement: A = 30deg, a = 5, b = 5*sqrt(3) gives sin(B) = sqrt(3)/2,
    // B = 60deg or 120deg; both are valid triangles (C = 90deg or 30deg).
    let both = ["given a = 5, b = 5sqrt(3), A = 30 deg"];
    // One valid answer out of two is grey, never green, never red.
    assert!(matches!(triangle_verdict(&both, "C = 90 deg"), Err(StepError::UnsupportedTriangle)));
    assert!(matches!(triangle_verdict(&both, "C = 30 deg"), Err(StepError::UnsupportedTriangle)));
    // An answer neither triangle has is red with both actuals.
    match triangle_verdict(&both, "C = 45 deg") {
        Ok(MethodCheck::Wrong { evidence }) => {
            assert!(matches!(evidence, IntegralEvidence::Precalc(PrecalcEvidence::TriangleValue { ref actual, .. }) if actual == "30° or 90°" || actual == "90° or 30°"), "{evidence:?}");
        }
        _other => panic!("expected Wrong (non-right verdict)"),
    }
    // An impossible SSA (sin(B) > 1) contradicts itself: grey, not red.
    let none = ["given a = 1, b = 5, A = 90 deg"];
    assert!(triangle_verdict(&none, "c = 2").is_err());
}

#[test]
fn triangle_malformed_huge_and_conflicting_stay_grey() {
    // Malformed givens are grey where written and poison claims.
    let bad = ["given a = , b = 2, C = 60 deg"];
    assert_eq!(triangle_scope(&bad).given_error(0), Some(StepError::UnsupportedTriangle));
    assert!(triangle_verdict(&bad, "c = 3").is_err());
    // Conflicting restatements are grey; agreeing ones are fine.
    let conflict = ["given a = 5", "given a = 6, b = 8, C = 60 deg"];
    assert!(triangle_verdict(&conflict, "c = 7").is_err());
    let agree = ["given a = 5", "given a = 5, b = 8, C = 60 deg"];
    assert!(matches!(triangle_verdict(&agree, "c = 7"), Ok(MethodCheck::Right)));
    // A non-special given angle decides nothing through sin/cos.
    let plain = ["given a = 5, b = 8, C = 50 deg"];
    assert!(triangle_verdict(&plain, "c = 7").is_err());
    assert!(matches!(triangle_verdict(&plain, "C = 50 deg"), Ok(MethodCheck::Right)));
    // Huge numbers and deep nesting stay bounded and grey.
    let huge = ["given a = 999999999999999999999999999999, b = 8, C = 60 deg"];
    assert!(triangle_verdict(&huge, "c = 7").is_err());
    let deep = format!("given a = {}, b = 8, C = 60 deg", "(".repeat(400) + "5" + &")".repeat(400));
    let deep_lines = [deep.as_str()];
    assert!(triangle_verdict(&deep_lines, "c = 7").is_err());
    // A claim with no givens in the box is not this lane's.
    assert!(!triangle_scope(&["x = 3"]).claims_line("c = 7"));
    // Function givens keep their own lane.
    assert!(!triangle_scope(&["given f(x) = x^2"]).is_given_line(0));
    // Negative or zero stated sides are malformed.
    let neg = ["given a = -3, b = 4, C = 60 deg"];
    assert!(triangle_verdict(&neg, "c = 3").is_err());
}

#[test]
fn triangle_randomised_cross_check() {
    // Seeded generator: SAS triangles with a special included angle.
    // Truth is computed independently with integer/rational arithmetic
    // (c^2 = a^2 + b^2 - ab for 60deg, a^2 + b^2 + ab for 120deg).
    let mut state: u64 = 0x5eed_1234_5678_9abc;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state >> 11) % 900 + 1
    };
    for case in 0..2000u32 {
        let a = next() as i64;
        let b = next() as i64;
        let (degrees, sign) = if case % 2 == 0 { (60i64, -1i64) } else { (120, 1) };
        let c_sq = a * a + b * b + sign * a * b;
        let given = format!("given a = {a}, b = {b}, C = {degrees} deg");
        let lines = [given.as_str()];
        // The exact c^2 claim is always green.
        let claim = format!("c^2 = {c_sq}");
        assert!(
            matches!(triangle_verdict(&lines, &claim), Ok(MethodCheck::Right)),
            "case {case}: {given} then {claim}"
        );
        // A perturbed claim is always red (never green, never grey).
        let claim = format!("c^2 = {}", c_sq + 1);
        assert!(
            matches!(triangle_verdict(&lines, &claim), Ok(MethodCheck::Wrong { .. })),
            "case {case}: {given} then {claim}"
        );
        // The included angle claim is green in degrees and pi form.
        let claim = format!("C = {degrees}°");
        assert!(
            matches!(triangle_verdict(&lines, &claim), Ok(MethodCheck::Right)),
            "case {case}"
        );
    }
}


fn sign_scope(lines: &[&str]) -> SignChartScope {
    SignChartScope::new(lines)
}

#[test]
fn sign_charts_are_exact() {
    let chart = "signs: (-inf, -2) +, (-2, 3) -, (3, inf) +";
    let box_lines = ["x^2 - x - 6 > 0", chart];
    assert!(matches!(sign_scope(&box_lines).check(chart), Ok(MethodCheck::Right)));
    // A flipped sign is red at an exact sample inside the interval.
    let flipped = "signs: (-inf, -2) +, (-2, 3) +, (3, inf) +";
    let flipped_lines = ["x^2 - x - 6 > 0", flipped];
    match sign_scope(&flipped_lines).check(flipped) {
        Ok(MethodCheck::Wrong { evidence }) => {
            assert!(
                matches!(evidence, IntegralEvidence::Precalc(PrecalcEvidence::SignSample { at, .. }) if at == Rational::new(1, 2).unwrap() || at == Rational::from_int(0) || at == Rational::ONE),
                "{evidence:?}"
            );
        }
        _ => panic!("expected a wrong sign verdict"),
    }
    // A missing interval is grey, never red.
    let missing = "signs: (-inf, -2) +, (3, inf) +";
    let missing_lines = ["x^2 - x - 6 > 0", missing];
    assert!(sign_scope(&missing_lines).check(missing).is_err());
    // An endpoint bracketed under a strict inequality is red.
    let closed = "signs: (-inf, -2] +, (-2, 3) -, (3, inf) +";
    let closed_lines = ["x^2 - x - 6 > 0", closed];
    match sign_scope(&closed_lines).check(closed) {
        Ok(MethodCheck::Wrong { evidence }) => {
            assert!(matches!(evidence, IntegralEvidence::Precalc(PrecalcEvidence::SignEndpoint { at, .. }) if at == Rational::from_int(-2)), "{evidence:?}");
        }
        _ => panic!("expected a wrong endpoint verdict"),
    }
    // Under >= the root must be included, and then the chart is right.
    let ge_chart = "signs: (-inf, -2] +, (-2, 3) -, [3, inf) +";
    let ge_lines = ["x^2 - x - 6 >= 0", ge_chart];
    assert!(matches!(sign_scope(&ge_lines).check(ge_chart), Ok(MethodCheck::Right)));
    // Open ends name the signs between the roots and claim nothing at them.
    let ge_open = "signs: (-inf, -2) +, (-2, 3) -, (3, inf) +";
    let ge_open_lines = ["x^2 - x - 6 >= 0", ge_open];
    assert!(matches!(
        sign_scope(&ge_open_lines).check(ge_open),
        Ok(MethodCheck::Right)
    ));
    // A pole can never be included.
    let pole_chart = "signs: (-inf, 1) +, (1, 2] -, (2, inf) +";
    let pole_lines = ["(x - 1)/(x - 2) > 0", pole_chart];
    match sign_scope(&pole_lines).check(pole_chart) {
        Ok(MethodCheck::Wrong { evidence }) => {
            assert!(matches!(evidence, IntegralEvidence::Precalc(PrecalcEvidence::SignEndpoint { at, .. }) if at == Rational::from_int(2)), "{evidence:?}");
        }
        _ => panic!("expected a pole inclusion verdict"),
    }
    // The solution line after a chart matches the exact solution set.
    let with_solution = ["x^2 - x - 6 > 0", chart, "x < -2 or x > 3"];
    assert!(matches!(
        sign_scope(&with_solution).check("x < -2 or x > 3"),
        Ok(MethodCheck::Right)
    ));
    assert!(matches!(
        sign_scope(&with_solution).check("x < -2 or x > 2"),
        Ok(MethodCheck::Wrong { .. })
    ));
    // A solution line after a chart is compared by its solution set even
    // when it is scaled differently from the stated inequality.
    let scaled = [
        "2x > 4",
        "signs: (-inf, 2) -, (2, inf) +",
        "x > 2",
    ];
    assert!(matches!(
        sign_scope(&scaled).check("x > 2"),
        Ok(MethodCheck::Right)
    ));
    let scaled_wrong = [
        "2x > 4",
        "signs: (-inf, 2) -, (2, inf) +",
        "x > 3",
    ];
    assert!(matches!(
        sign_scope(&scaled_wrong).check("x > 3"),
        Ok(MethodCheck::Wrong { .. })
    ));
    // Infinity glyphs read the same way.
    let glyph = "signs: (-\u{221e}, -2) +, (-2, 3) -, (3, \u{221e}) +";
    let glyph_lines = ["x^2 - x - 6 > 0", glyph];
    assert!(matches!(sign_scope(&glyph_lines).check(glyph), Ok(MethodCheck::Right)));
}

#[test]
fn sign_charts_with_an_ambiguous_second_premise_stay_grey() {
    let lines = [
        "2x > 4",
        "signs: (-inf,2) -, (2,inf) +",
        "x > 2",
        "4-2x > 0",
        "signs: (-inf,2) +, (2,inf) -",
        "x < 2",
    ];
    // A second chart may be another problem, not a correction of the
    // first chart. Never judge it against an unrelated first premise.
    let scope = sign_scope(&lines);
    for line in [lines[1], lines[2], lines[4], lines[5]] {
        assert!(scope.check(line).is_err(), "{line}");
    }
    let typed = crate::words::checks(&lines.join("\n"));
    for index in [1, 2, 4, 5] {
        assert!(matches!(typed[index], Some(crate::check::LineState::Unsupported(_))), "{}", lines[index]);
    }

    // Multiple chart attempts for a single unambiguous premise retain
    // their verdicts; so does the existing single-chart scaled solution.
    let corrected = [
        "2x > 4",
        "signs: (-inf,2) +, (2,inf) -",
        "signs: (-inf,2) -, (2,inf) +",
        "x > 2",
    ];
    let scope = sign_scope(&corrected);
    assert!(matches!(scope.check(corrected[1]), Ok(MethodCheck::Wrong { .. })));
    assert!(matches!(scope.check(corrected[2]), Ok(MethodCheck::Right)));
    assert!(matches!(scope.check(corrected[3]), Ok(MethodCheck::Right)));
}

#[test]
fn sign_charts_refuse_intervening_compound_or_unsupported_relations() {
    let premise = "x^2 - 1 > 0";
    let first = "signs: (-inf,-1) +, (-1,1) -, (1,inf) +";
    let second = "signs: (-inf,-1) -, (-1,1) +, (1,inf) -";
    // A chain or disjunction is an exact solution-line shape but not a
    // single stated rational inequality. If another chart follows it,
    // the second chart may belong to a different problem.
    for intervening in ["-1 < x < 1", "x < -1 or x > 1", "sin(x) > 0"] {
        let lines = [premise, first, intervening, second];
        let scope = sign_scope(&lines);
        assert!(scope.check(second).is_err(), "{intervening}");
        let typed = crate::words::checks(&lines.join("\n"));
        assert!(matches!(typed[3], Some(crate::check::LineState::Unsupported(_))), "{intervening}");
    }

    // A compound solution after the only chart is still judged exactly.
    let chain = ["x^2 - 1 < 0", first, "-1 < x < 1"];
    assert!(matches!(sign_scope(&chain).check(chain[2]), Ok(MethodCheck::Right)));
    let union = [premise, first, "x < -1 or x > 1"];
    assert!(matches!(sign_scope(&union).check(union[2]), Ok(MethodCheck::Right)));
}

#[test]
fn rational_function_claims_are_exact() {
    // (x^2 - 1)/(x - 1): hole at (1, 2), no pole, domain excludes 1.
    let hole_box = ["given f(x) = (x^2 - 1)/(x - 1)"];
    assert!(matches!(sign_scope(&hole_box).check("domain: x != 1"), Ok(MethodCheck::Right)));
    assert!(matches!(sign_scope(&hole_box).check("domain: x != 2"), Ok(MethodCheck::Wrong { .. })));
    assert!(matches!(sign_scope(&hole_box).check("hole: (1, 2)"), Ok(MethodCheck::Right)));
    assert!(matches!(sign_scope(&hole_box).check("hole: (1, 3)"), Ok(MethodCheck::Wrong { .. })));
    assert!(matches!(
        sign_scope(&hole_box).check("vertical asymptote: x = 1"),
        Ok(MethodCheck::Wrong { .. })
    ));
    // Reduced to x + 1, so there is no horizontal asymptote.
    assert!(matches!(
        sign_scope(&hole_box).check("horizontal asymptote: y = 1"),
        Ok(MethodCheck::Wrong { .. })
    ));
    let equal_deg = ["given f(x) = (x^2 + 1)/(x^2 - 1)"];
    assert!(matches!(
        sign_scope(&equal_deg).check("horizontal asymptote: y = 1"),
        Ok(MethodCheck::Right)
    ));
    assert!(matches!(
        sign_scope(&hole_box).check("horizontal asymptote: y = 2"),
        Ok(MethodCheck::Wrong { .. })
    ));
    // 1/(x - 2): pole at 2, horizontal asymptote y = 0.
    let pole_box = ["given f(x) = 1/(x - 2)"];
    assert!(matches!(
        sign_scope(&pole_box).check("vertical asymptote: x = 2"),
        Ok(MethodCheck::Right)
    ));
    assert!(matches!(
        sign_scope(&pole_box).check("vertical asymptotes: x = 2"),
        Ok(MethodCheck::Right)
    ));
    assert!(matches!(
        sign_scope(&pole_box).check("horizontal asymptote: y = 0"),
        Ok(MethodCheck::Right)
    ));
    assert!(matches!(sign_scope(&pole_box).check("hole: (2, 0)"), Ok(MethodCheck::Wrong { .. })));
    assert!(matches!(sign_scope(&pole_box).check("domain: x != 2"), Ok(MethodCheck::Right)));
    // (2x + 3)/(x - 1): horizontal asymptote y = 2.
    let ratio_box = ["given f(x) = (2x + 3)/(x - 1)"];
    assert!(matches!(
        sign_scope(&ratio_box).check("horizontal asymptote: y = 2"),
        Ok(MethodCheck::Right)
    ));
    // Two distinct given functions make claims grey.
    let two = ["given f(x) = 1/(x - 2)", "given g(x) = 1/(x - 3)"];
    assert!(sign_scope(&two).check("domain: x != 2").is_err());
}

#[test]
fn rational_function_constant_denominator_preserves_written_holes() {
    // Both written expressions reduce to a polynomial with denominator 1,
    // but their original domains still exclude x = 0.
    for (given, hole, wrong_hole) in [
        ("given f(x) = 1/(1/x)", "hole: (0, 0)", "hole: (0, 1)"),
        ("given f(x) = x^0", "hole: (0, 1)", "hole: (0, 0)"),
    ] {
        let scope = sign_scope(&[given]);
        assert!(matches!(scope.check("domain: x != 0"), Ok(MethodCheck::Right)), "{given}");
        assert!(matches!(scope.check(hole), Ok(MethodCheck::Right)), "{given}");
        assert!(matches!(scope.check("domain: x != 1"), Ok(MethodCheck::Wrong { .. })), "{given}");
        assert!(matches!(scope.check(wrong_hole), Ok(MethodCheck::Wrong { .. })), "{given}");
        assert!(matches!(scope.check("vertical asymptote: x = 0"), Ok(MethodCheck::Wrong { .. })), "{given}");

        // The typed-box path uses the same scoped checker result.
        let states = crate::words::checks(&format!("{given}\ndomain: x != 0\n{hole}"));
        assert_eq!(states[1], Some(crate::check::LineState::Proven), "{given}");
        assert_eq!(states[2], Some(crate::check::LineState::Proven), "{given}");
    }
    // An ordinary polynomial has no written hole.
    let plain = sign_scope(&["given f(x) = x+1"]);
    assert!(matches!(plain.check("hole: (0, 1)"), Ok(MethodCheck::Wrong { .. })));
}

#[test]
fn sign_chart_malformed_huge_and_deep_stay_grey() {
    // Irrational boundaries cannot be charted exactly here.
    let huge = ["x^2 - 999999999999999999999 > 0", "signs: (-inf, 0) +, (0, inf) -"];
    assert!(sign_scope(&huge).check("signs: (-inf, 0) +, (0, inf) -").is_err());
    // Deep nesting refuses to parse, so no inequality is stated.
    let deep = format!("{} > 0", "(".repeat(300) + "x" + &")".repeat(300));
    let deep_lines = [deep.as_str(), "signs: (-inf, 0) -, (0, inf) +"];
    assert!(sign_scope(&deep_lines).check("signs: (-inf, 0) -, (0, inf) +").is_err());
    // Malformed charts and claims are grey or not this lane's at all.
    let plain = ["x^2 - x - 6 > 0"];
    assert!(sign_scope(&plain).check("signs: nonsense").is_err());
    assert!(!sign_scope(&plain).claims_line("domain: x != "));
    assert!(!sign_scope(&plain).claims_line("x > 3"));
    // A chart with no stated inequality stays grey.
    assert!(sign_scope(&["signs: (-inf, 0) +, (0, inf) -"]).check("signs: (-inf, 0) +, (0, inf) -").is_err());
    // A second, different inequality makes the chart ambiguous.
    let ambiguous = ["x^2 - x - 6 > 0", "x - 1 > 0", "signs: (-inf, 1) -, (1, inf) +"];
    assert!(sign_scope(&ambiguous).check("signs: (-inf, 1) -, (1, inf) +").is_err());
}

#[test]
fn sign_chart_randomised_cross_check() {
    // Seeded generator: (x - r1)(x - r2) with relation > 0, >= 0, < 0
    // or <= 0. The true chart signs are known by construction:
    // outside the roots the product is positive, inside negative.
    let mut state: u64 = 0xabcd_4321_8765_2109;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state >> 11) as i64
    };
    for case in 0..2000u32 {
        let r1_raw = next().rem_euclid(19) - 9;
        let r2_raw = next().rem_euclid(19) - 9;
        let (r1, r2) = if r1_raw < r2_raw { (r1_raw, r2_raw) } else { (r2_raw, r1_raw) };
        if r1 == r2 {
            continue;
        }
        let rel = ["<", "<=", ">", ">="][(case % 4) as usize];
        let factor = |r: i64| {
            if r < 0 {
                format!("(x + {})", -r)
            } else {
                format!("(x - {r})")
            }
        };
        let expression = format!("{}{}", factor(r1), factor(r2));
        let inequality = format!("{expression} {rel} 0");
        // The chart describes the expression: positive outside the
        // roots, negative between them, whatever the relation is.
        let (s1, s2, s3) = ("+", "-", "+");
        let left_close = if rel == "<" || rel == ">" { ")" } else { "]" };
        let right_open = if rel == "<" || rel == ">" { "(" } else { "[" };
        let chart = format!(
            "signs: (-inf, {r1}{left_close} {s1}, {right_open}{r1}, {r2}{left_close} {s2}, {right_open}{r2}, inf) {s3}"
        );
        let lines = [inequality.as_str(), chart.as_str()];
        assert!(
            matches!(sign_scope(&lines).check(&chart), Ok(MethodCheck::Right)),
            "case {case}: {inequality} then {chart}"
        );
        // Flipping the middle sign is always red.
        let flipped = format!(
            "signs: (-inf, {r1}{left_close} {s1}, {right_open}{r1}, {r2}{left_close} {}, {right_open}{r2}, inf) {s3}",
            if s2 == "+" { "-" } else { "+" }
        );
        assert!(
            matches!(sign_scope(&lines).check(&flipped), Ok(MethodCheck::Wrong { .. })),
            "case {case}: {inequality} then {flipped}"
        );
        // Dropping the middle interval is always grey.
        let missing = format!(
            "signs: (-inf, {r1}{left_close} {s1}, {right_open}{r2}, inf) {s3}"
        );
        assert!(
            sign_scope(&lines).check(&missing).is_err(),
            "case {case}: {inequality} then {missing}"
        );
    }
}
