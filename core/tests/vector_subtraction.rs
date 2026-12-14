//! A student's coordinate vector subtraction and scalar product must get an
//! exact verdict. Named `AB` vectors need a scope the vector lane does not
//! have and stay grey; bracket subtraction stays outside the existing slice.

use smartnotes::math::{check_step, IntegralEvidence, Rational, Step, VectorEvidence};

fn is_grey(line: &str) -> bool {
    matches!(check_step(line, line), Step::Unsupported(_))
}

#[test]
fn coordinate_vector_subtraction_and_scalar_products_are_proved() {
    for line in [
        "(3,4)-(1,1)=(2,3)",
        "(3,4)−(1,1)=(2,3)",
        "(3,4) - (1,1) = (2,3)",
        "(3,4)+(1,1)=(4,5)",
        "(1,2)*3=(3,6)",
        "3*(1,2)=(3,6)",
        "(1,2)*1/2=(1/2,1)",
        "[1,2]*3=[3,6]",
        "3*[1,2]=[3,6]",
        // Existing coordinate and complex lanes keep their lines.
        "midpoint((1,2),(5,6))=(3,4)",
        "distance((1,2),(4,6))=5",
        "((1+5)/2,(2+6)/2)=(3,4)",
        "(1+2i)+(3+4i)=4+6i",
    ] {
        assert_eq!(check_step(line, line), Step::Right, "{line} must be green");
    }
}

#[test]
fn a_wrong_coordinate_vector_claim_is_red_with_the_exact_component() {
    let step = check_step("(3,4)-(1,1)=(2,4)", "(3,4)-(1,1)=(2,4)");
    match step {
        Step::Wrong { counterexample } => assert_eq!(
            counterexample.integral_evidence(),
            Some(&IntegralEvidence::Vector(VectorEvidence::Component {
                index: 2,
                actual: Rational::from_int(3),
                claimed: Rational::from_int(4),
            })),
            "the second component is 3, not 4"
        ),
        other => panic!("a wrong subtraction must be red, got {other:?}"),
    }
    let step = check_step("(1,2)*3=(3,5)", "(1,2)*3=(3,5)");
    match step {
        Step::Wrong { counterexample } => assert_eq!(
            counterexample.integral_evidence(),
            Some(&IntegralEvidence::Vector(VectorEvidence::Component {
                index: 2,
                actual: Rational::from_int(6),
                claimed: Rational::from_int(5),
            })),
            "the second component is 6, not 5"
        ),
        other => panic!("a wrong scalar product must be red, got {other:?}"),
    }
}

#[test]
fn mixed_and_unreadable_vector_shapes_stay_grey() {
    for line in [
        // The existing bracket subtraction is outside the slice.
        "[1, 2] - [3, 4] = [-2, -2]",
        // Brackets and parentheses are not mixed in one claim.
        "(3,4)-[1,1]=(2,3)",
        "(3,4)-(1,1)=[2,3]",
        "(1,2) . (3,4) = [3,8]",
        "(3,4)=(3,4",
        "(3,4)-(1,1)=(2,3) +",
        // A variable component is not an exact rational.
        "(x,4)-(1,1)=(x-1,3)",
        // Named vectors need a definition scope this lane does not have.
        "AB=(1,2)",
        "CD=(3,1)",
        "AB-CD=(-2,1)",
    ] {
        assert!(is_grey(line), "{line} must stay grey");
    }
}
