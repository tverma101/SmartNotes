//! CHK-43 (#203): measured high-school coverage of the exact checker.
//!
//! Every case runs the real typed-box entry point, `words::checks`, over a
//! small box of ordinary school steps and records the verdict class the
//! checker gives today: green (proven right), red (proven wrong) or grey
//! (premise, unsupported, or unmarked). A case with `→` in its label is a
//! two-line derivation: the line before the arrow is the premise and the
//! judged line is the one after it. A lone claim is judged on its own line;
//! an equation claim with no arrow is written twice, once as the premise a
//! typed box needs and once as the step, exactly as the checker tests in
//! `core/src/math/tests.rs` do.
//!
//! The expected verdicts encode today's behaviour honestly, including the
//! greys. `docs/high-school-coverage.md` is generated from this table: the
//! sync test below fails if any row of the table is missing from the doc or
//! carries a different verdict there. Update both together.

use smartnotes::check::LineState;
use smartnotes::words::checks;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Green,
    Red,
    Yellow,
    Grey,
}

impl Verdict {
    fn word(self) -> &'static str {
        match self {
            Verdict::Green => "green",
            Verdict::Red => "red",
            Verdict::Yellow => "yellow",
            Verdict::Grey => "grey",
        }
    }
}

struct Case {
    topic: &'static str,
    step: &'static str,
    text: String,
    line: usize,
    expect: Verdict,
}

/// A two-line derivation: `premise` is context, `step` is the judged line.
fn two(topic: &'static str, premise: &'static str, step: &'static str, expect: Verdict) -> Case {
    Case {
        topic,
        step: Box::leak(format!("{premise} → {step}").into_boxed_str()),
        text: format!("{premise}\n{step}"),
        line: 1,
        expect,
    }
}

/// A two-line derivation whose label reads `premise, then step`.
fn then(topic: &'static str, premise: &str, step: &str, expect: Verdict) -> Case {
    Case {
        topic,
        step: Box::leak(format!("{premise}, then {step}").into_boxed_str()),
        text: format!("{premise}\n{step}"),
        line: 1,
        expect,
    }
}

/// A self-contained claim judged on its own line.
fn one(topic: &'static str, step: &'static str, expect: Verdict) -> Case {
    Case {
        topic,
        step,
        text: step.to_string(),
        line: 0,
        expect,
    }
}

/// An equation claim judged as a step from itself as premise.
fn twice(topic: &'static str, claim: &'static str, expect: Verdict) -> Case {
    Case {
        topic,
        step: claim,
        text: format!("{claim}\n{claim}"),
        line: 1,
        expect,
    }
}

/// A claim judged at `line` of a multi-line box (givens, models, data).
fn at(topic: &'static str, step: &'static str, text: &str, line: usize, expect: Verdict) -> Case {
    Case {
        topic,
        step,
        text: text.to_string(),
        line,
        expect,
    }
}

/// The verdict class of one typed-box line. Green and red are the proven
/// states `app.rs` colours; everything else (unmarked, premise, unsupported)
/// is grey.
fn verdict_of(text: &str, line: usize) -> Verdict {
    match checks(text).get(line) {
        Some(Some(
            LineState::Proven
            | LineState::Recovered
            | LineState::Limit { .. }
            | LineState::Derivative { .. }
            | LineState::Trig { .. }
            | LineState::Unit
            | LineState::Application
            | LineState::Integral { .. }
            | LineState::Definite
            | LineState::Improper { .. }
            | LineState::Area
            | LineState::Series { .. }
            | LineState::Discrete
            | LineState::Given
            | LineState::Probability
            | LineState::Stats
            | LineState::LongDivision,
        )) => Verdict::Green,
        Some(Some(LineState::Wrong { .. } | LineState::Carried { .. })) => Verdict::Red,
        Some(Some(LineState::TrigDomainOnly { .. })) => Verdict::Yellow,
        _ => Verdict::Grey,
    }
}

use Verdict::{Green, Grey, Red, Yellow};

fn cases() -> Vec<Case> {
    vec![
        // Arithmetic and fractions.
        twice("Arithmetic and fractions", "2/3 + 1/6 = 5/6", Green),
        two(
            "Arithmetic and fractions",
            "2/3 + 1/6 = 5/6",
            "2/3 + 1/6 = 3/9",
            Red,
        ),
        twice("Arithmetic and fractions", "12/18 = 2/3", Green),
        two(
            "Arithmetic and fractions",
            "12/18 = 2/3",
            "12/18 = 1/3",
            Red,
        ),
        twice("Arithmetic and fractions", "0.25 + 0.5 = 0.75", Green),
        twice("Arithmetic and fractions", "50% = 1/2", Green),
        two("Arithmetic and fractions", "50% = 1/2", "50% = 1/5", Red),
        // Linear equations.
        two("Linear equations", "2x + 6 = 14", "2x = 8", Green),
        two("Linear equations", "2x + 6 = 14", "2x = 20", Red),
        two("Linear equations", "2x + 6 = 14", "x = 4", Green),
        two("Linear equations", "2x + 6 = 14", "x = 5", Red),
        two("Linear equations", "2n + 3 = 11", "n = 4", Green),
        two("Linear equations", "2n + 3 = 11", "n = 5", Red),
        // Quadratic equations.
        two(
            "Quadratic equations",
            "x^2 - 5x + 6 = 0",
            "(x-2)(x-3) = 0",
            Green,
        ),
        two(
            "Quadratic equations",
            "x^2 - 5x + 6 = 0",
            "(x+2)(x+3) = 0",
            Red,
        ),
        two("Quadratic equations", "(x+2)(x+3)", "x^2 + 5x + 6", Green),
        two("Quadratic equations", "(x+2)(x+3)", "x^2 + 5x - 6", Red),
        two(
            "Quadratic equations",
            "x^2 - 5x + 6 = 0",
            "x = 2 or x = 3",
            Green,
        ),
        two("Quadratic equations", "x^2 - 5x + 6 = 0", "x = 2", Grey),
        two(
            "Quadratic equations",
            "x^2 - 2 = 0",
            "x = sqrt(2) or x = -sqrt(2)",
            Green,
        ),
        // Systems of equations: one `and` line, or the same equations on
        // consecutive lines judged against the system as a whole (CHK-51).
        two(
            "Systems of equations",
            "x + y = 5 and x - y = 1",
            "2x = 6 and x - y = 1",
            Green,
        ),
        two(
            "Systems of equations",
            "x + y = 5 and x - y = 1",
            "x = 3 and y = 2",
            Green,
        ),
        two(
            "Systems of equations",
            "x + y = 5 and x - y = 1",
            "x = 4 and y = 2",
            Red,
        ),
        at(
            "Systems of equations",
            "x + y = 5, then x - y = 1, then x = 3 (three separate lines)",
            "x + y = 5\nx - y = 1\nx = 3",
            2,
            Green,
        ),
        at(
            "Systems of equations",
            "x + y = 5, then x - y = 1, then x = 3 and y = 2 (three separate lines)",
            "x + y = 5\nx - y = 1\nx = 3 and y = 2",
            2,
            Green,
        ),
        at(
            "Systems of equations",
            "x + y = 5, then x - y = 1, then x = 3, then y = 2 (four separate lines)",
            "x + y = 5\nx - y = 1\nx = 3\ny = 2",
            3,
            Green,
        ),
        at(
            "Systems of equations",
            "x + y = 5, then x - y = 1, then 2x = 6 (elimination step)",
            "x + y = 5\nx - y = 1\n2x = 6",
            2,
            Green,
        ),
        at(
            "Systems of equations",
            "x + y = 5, then x - y = 1, then x = 4 (three separate lines)",
            "x + y = 5\nx - y = 1\nx = 4",
            2,
            Red,
        ),
        at(
            "Systems of equations",
            "x + y = 5, then x - y = 1, then 2x = 7 (elimination step)",
            "x + y = 5\nx - y = 1\n2x = 7",
            2,
            Red,
        ),
        // Inequalities.
        two("Inequalities", "2x < 8", "x < 4", Green),
        two("Inequalities", "-2x > 6", "x < -3", Green),
        two("Inequalities", "-2x > 6", "x > -3", Red),
        two("Inequalities", "1 < x + 2 < 4", "-1 < x < 2", Green),
        two("Inequalities", "1 < x + 2 < 4", "-1 < x < 6", Red),
        two("Inequalities", "|x| < 3", "-3 < x < 3", Green),
        // Proportions and percent: one unknown in a colon proportion, in
        // any slot, and exact percent values. Two names, or an unknown on
        // both sides, stay grey.
        then("Proportions and percent", "2:3 = x:6", "x = 4", Green),
        then("Proportions and percent", "2:3 = x:6", "x = 5", Red),
        then("Proportions and percent", "3:x = 4:8", "x = 6", Green),
        then("Proportions and percent", "x:3 = 4:6", "x = 2", Green),
        then("Proportions and percent", "2:3 = x/6", "x = 4", Green),
        then("Proportions and percent", "x/6 = 2:3", "x = 4", Green),
        then("Proportions and percent", "2/3 = 4:x", "x = 6", Green),
        then("Proportions and percent", "a:3 = 4:6", "a = 2", Green),
        then("Proportions and percent", "theta:3 = 4:6", "theta = 2", Green),
        then("Proportions and percent", "2:x = x:8", "x = 4", Grey),
        then("Proportions and percent", "a:3 = b:6", "a = 2", Grey),
        then("Proportions and percent", "y:3 = 4:6", "y = 2", Grey),
        one("Proportions and percent", "25% of 80 = 20", Green),
        one("Proportions and percent", "25% of 80 = 25", Red),
        one("Proportions and percent", "percent change from 80 to 100 = 25%", Green),
        one("Proportions and percent", "percent change from 100 to 80 = -20%", Green),
        one("Proportions and percent", "percent change from 80 to 100 = 20%", Red),
        one("Proportions and percent", "increase 80 by 25% = 100", Green),
        one("Proportions and percent", "increase 80 by 25% = 110", Red),
        one("Proportions and percent", "decrease 80 by 25% = 60", Green),
        // Polynomials and rational expressions.
        two(
            "Polynomials and rational expressions",
            "(x+1)^2",
            "x^2 + 2x + 1",
            Green,
        ),
        two(
            "Polynomials and rational expressions",
            "(x+1)^2",
            "x^2 + 1",
            Red,
        ),
        two(
            "Polynomials and rational expressions",
            "x^2 - 9",
            "(x-3)(x+3)",
            Green,
        ),
        two(
            "Polynomials and rational expressions",
            "(x^2-1)/(x-1)",
            "x+1",
            Yellow,
        ),
        twice(
            "Polynomials and rational expressions",
            "(x^2-1)/(x-1) = x+1",
            Green,
        ),
        two(
            "Polynomials and rational expressions",
            "(x^2-1)/(x-1) = x+1",
            "(x^2-1)/(x-1) = x+2",
            Red,
        ),
        // Radicals and surds.
        twice("Radicals and surds", "sqrt(50) = 5sqrt(2)", Green),
        two(
            "Radicals and surds",
            "sqrt(50) = 5sqrt(2)",
            "sqrt(50) = 2sqrt(5)",
            Red,
        ),
        twice(
            "Radicals and surds",
            "2sqrt(3) + 3sqrt(3) = 5sqrt(3)",
            Green,
        ),
        two(
            "Radicals and surds",
            "2sqrt(3) + 3sqrt(3) = 5sqrt(3)",
            "2sqrt(3) + 3sqrt(3) = 5sqrt(9)",
            Red,
        ),
        twice("Radicals and surds", "sqrt(2)*sqrt(8) = 4", Green),
        two("Radicals and surds", "sqrt(x) = 3", "x = 9", Green),
        twice("Radicals and surds", "sqrt(x^2) = x", Grey),
        // Exponents and logarithms.
        twice("Exponents and logarithms", "2^3 * 2^4 = 2^7", Green),
        two(
            "Exponents and logarithms",
            "2^3 * 2^4 = 2^7",
            "2^3 * 2^4 = 2^12",
            Red,
        ),
        twice("Exponents and logarithms", "10^(-2) = 1/100", Green),
        twice("Exponents and logarithms", "8^(1/3) = 2", Green),
        twice("Exponents and logarithms", "8^(1/3) = 3", Red),
        two("Exponents and logarithms", "2^x = 16", "x = 4", Green),
        two("Exponents and logarithms", "2^x = 16", "x = 8", Red),
        two("Exponents and logarithms", "log_2(x) = 3", "x = 8", Green),
        two(
            "Exponents and logarithms",
            "log_10(x) = 2",
            "x = 100",
            Green,
        ),
        twice("Exponents and logarithms", "log_10(100) = 2", Green),
        twice("Exponents and logarithms", "log_10(100) = 3", Red),
        twice("Exponents and logarithms", "ln(2) + ln(3) = ln(6)", Green),
        twice("Exponents and logarithms", "ln(2) + ln(3) = ln(5)", Red),
        // Functions, composition and inverses (question-scoped givens).
        at(
            "Functions, composition and inverses",
            "given f(x) = x^2 + 1, then f(2) = 5",
            "given f(x) = x^2 + 1\nf(2) = 5",
            1,
            Green,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = x^2 + 1, then f(2) = 6",
            "given f(x) = x^2 + 1\nf(2) = 6",
            1,
            Red,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = x + 1 and g(x) = x^2, then f(g(x)) = x^2 + 1",
            "given f(x) = x + 1\ngiven g(x) = x^2\nf(g(x)) = x^2 + 1",
            2,
            Green,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = x + 1 and g(x) = x^2, then f(g(x)) = 2x^2",
            "given f(x) = x + 1\ngiven g(x) = x^2\nf(g(x)) = 2x^2",
            2,
            Red,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = 2x + 1 with x >= 0, then f^-1(9) = 4",
            "given f(x) = 2x + 1, x >= 0\nf^-1(9) = 4",
            1,
            Green,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = 2x + 1 with x >= 0, then f^-1(9) = 5",
            "given f(x) = 2x + 1, x >= 0\nf^-1(9) = 5",
            1,
            Red,
        ),
        at(
            "Functions, composition and inverses",
            "given f(n) = n^2, then f(3) = 9",
            "given f(n) = n^2\nf(3) = 9",
            1,
            Green,
        ),
        at(
            "Functions, composition and inverses",
            "given f(n) = n^2, then f(3) = 8",
            "given f(n) = n^2\nf(3) = 8",
            1,
            Red,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = x^2 and g(x) = 2x, then f(x) + g(x) = x^2 + 2x",
            "given f(x) = x^2\ngiven g(x) = 2x\nf(x) + g(x) = x^2 + 2x",
            2,
            Green,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = x^2 and g(x) = 2x, then f(x) + g(x) = x^2 + 3x",
            "given f(x) = x^2\ngiven g(x) = 2x\nf(x) + g(x) = x^2 + 3x",
            2,
            Red,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = x^2 and g(x) = 2x, then f(x) - g(x) = x^2 - 2x",
            "given f(x) = x^2\ngiven g(x) = 2x\nf(x) - g(x) = x^2 - 2x",
            2,
            Green,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = x^2 and g(x) = 2x, then f(x) - g(x) = x^2 + 2x",
            "given f(x) = x^2\ngiven g(x) = 2x\nf(x) - g(x) = x^2 + 2x",
            2,
            Red,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = x^2 and g(x) = 2x, then f(x)*g(x) = 2x^3",
            "given f(x) = x^2\ngiven g(x) = 2x\nf(x)*g(x) = 2x^3",
            2,
            Green,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = x^2 and g(x) = 2x, then f(x)*g(x) = 2x^2",
            "given f(x) = x^2\ngiven g(x) = 2x\nf(x)*g(x) = 2x^2",
            2,
            Red,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = x^2 - 1 and g(x) = x - 1, then f(x)/g(x) = (x^2-1)/(x-1)",
            "given f(x) = x^2 - 1\ngiven g(x) = x - 1\nf(x)/g(x) = (x^2-1)/(x-1)",
            2,
            Green,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = x^2 - 1 and g(x) = x - 1, then f(x)/g(x) = x + 1",
            "given f(x) = x^2 - 1\ngiven g(x) = x - 1\nf(x)/g(x) = x + 1",
            2,
            Yellow,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = 2x + 1 with x >= 0, then f^-1(x) = (x-1)/2",
            "given f(x) = 2x + 1, x >= 0\nf^-1(x) = (x-1)/2",
            1,
            Green,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = 2x + 1 with x >= 0, then f^-1(x) = (x+1)/2",
            "given f(x) = 2x + 1, x >= 0\nf^-1(x) = (x+1)/2",
            1,
            Red,
        ),
        at(
            "Functions, composition and inverses",
            "given f(x) = x^2, then f^-1(x) = x",
            "given f(x) = x^2\nf^-1(x) = x",
            1,
            Grey,
        ),
        // Sequences and series.
        one("Sequences and series", "sum_{n=1}^100 n = 5050", Green),
        one("Sequences and series", "sum_{n=1}^100 n = 5000", Red),
        one("Sequences and series", "sum_{k=1}^n k = n(n+1)/2", Green),
        one("Sequences and series", "sum_{k=1}^n k = n(n-1)/2", Red),
        one("Sequences and series", "sum_{n=0}^inf (1/2)^n = 2", Green),
        one("Sequences and series", "sum_{n=0}^inf (1/2)^n = 3", Red),
        one("Sequences and series", "sequence 1/n converges to 0", Green),
        one("Sequences and series", "sum_{k=1}^10 k = 55", Green),
        one("Sequences and series", "sum_{k=1}^10 k = 54", Red),
        one("Sequences and series", "sum_{k=0}^inf (1/2)^k = 2", Green),
        one("Sequences and series", "sum_{k=0}^inf (1/2)^k = 3", Red),
        one("Sequences and series", "sum_{e=1}^10 e = 55", Grey),
        at(
            "Sequences and series",
            "2, 5, 8, 11, then a_n = 3n - 1",
            "2, 5, 8, 11\na_n = 3n - 1",
            1,
            Green,
        ),
        at(
            "Sequences and series",
            "2, 5, 8, 11, then a_n = 3n",
            "2, 5, 8, 11\na_n = 3n",
            1,
            Red,
        ),
        at(
            "Sequences and series",
            "3, 6, 12, 24, then a_n = 3*2^(n-1)",
            "3, 6, 12, 24\na_n = 3*2^(n-1)",
            1,
            Green,
        ),
        at(
            "Sequences and series",
            "3, 6, 12, 24, then a_n = 3*2^n",
            "3, 6, 12, 24\na_n = 3*2^n",
            1,
            Red,
        ),
        at(
            "Sequences and series",
            "a_1 = 2 and d = 3, then a_n = 3n - 1",
            "a_1 = 2\nd = 3\na_n = 3n - 1",
            2,
            Green,
        ),
        at(
            "Sequences and series",
            "a_1 = 2 and d = 3, then a_n = 3n",
            "a_1 = 2\nd = 3\na_n = 3n",
            2,
            Red,
        ),
        at(
            "Sequences and series",
            "a_1 = 3 and r = 2, then a_n = 3*2^(n-1)",
            "a_1 = 3\nr = 2\na_n = 3*2^(n-1)",
            2,
            Green,
        ),
        at(
            "Sequences and series",
            "a_1 = 3 and r = 2, then a_n = 3*2^n",
            "a_1 = 3\nr = 2\na_n = 3*2^n",
            2,
            Red,
        ),
        at(
            "Sequences and series",
            "given a(n) = 3n - 1, then a_n = 3n - 1",
            "given a(n) = 3n - 1\na_n = 3n - 1",
            1,
            Green,
        ),
        at(
            "Sequences and series",
            "given a(n) = 3n - 1, then a_n = 3n",
            "given a(n) = 3n - 1\na_n = 3n",
            1,
            Red,
        ),
        at(
            "Sequences and series",
            "2, 5, 8, 11, then a_2 = 5",
            "2, 5, 8, 11\na_2 = 5",
            1,
            Green,
        ),
        at(
            "Sequences and series",
            "2, 5, 8, 11, then a_2 = 6",
            "2, 5, 8, 11\na_2 = 6",
            1,
            Red,
        ),
        at(
            "Sequences and series",
            "1, 2, 4, 7, then a_n = n^2 - n + 1",
            "1, 2, 4, 7\na_n = n^2 - n + 1",
            1,
            Grey,
        ),
        // Trigonometry: values, bounded equations, and sum and difference
        // identities written as one line (#148). Writing only the expansion
        // under a bare `sin(x+y)` is not an identity claim, so it stays grey.
        // Domain-only rewrites are yellow (#224): true wherever both sides
        // are defined, with an exact point where one side is undefined;
        // the false twin stays red.
        one("Trigonometry", "sin(pi/6) = 1/2", Green),
        one("Trigonometry", "sin(pi/6) = 1/3", Red),
        one("Trigonometry", "sin(30°) = 1/2", Green),
        one("Trigonometry", "sin(30°) = 1/3", Red),
        one("Trigonometry", "tan(x)cos(x) = sin(x)", Yellow),
        one("Trigonometry", "tan(x)cos(x) = cos(x)", Red),
        twice("Trigonometry", "sin(x)^2 + cos(x)^2 = 1", Green),
        one(
            "Trigonometry",
            "sin(x + y) = sin(x)cos(y) + cos(x)sin(y)",
            Green,
        ),
        one(
            "Trigonometry",
            "sin(x - y) = sin(x)cos(y) + cos(x)sin(y)",
            Red,
        ),
        one(
            "Trigonometry",
            "cos(x + y) = cos(x)cos(y) - sin(x)sin(y)",
            Green,
        ),
        one(
            "Trigonometry",
            "tan(x + y) = (tan(x) + tan(y))/(1 - tan(x)tan(y))",
            Yellow,
        ),
        two(
            "Trigonometry",
            "sin(x+y)",
            "sin(x)cos(y) + cos(x)sin(y)",
            Grey,
        ),
        two(
            "Trigonometry",
            "sin(x+y)",
            "sin(x)cos(y) - cos(x)sin(y)",
            Grey,
        ),
        two(
            "Trigonometry",
            "sin(x) = 1/2 for 0 <= x <= 2pi",
            "x = pi/6 or x = 5pi/6",
            Green,
        ),
        two(
            "Trigonometry",
            "sin(x) = 1/2 for 0 <= x <= 2pi",
            "x = pi/6",
            Grey,
        ),
        two(
            "Trigonometry",
            "sin(x) = 1/2 for 0 <= x <= 2pi",
            "x = pi/6 or x = pi/2",
            Red,
        ),
        two(
            "Trigonometry",
            "sin(theta) = 1/2 for 0 <= theta <= 2pi",
            "theta = pi/6 or theta = 5pi/6",
            Green,
        ),
        two(
            "Trigonometry",
            "sin(theta) = 1/2 for 0 <= theta <= 2pi",
            "theta = pi/6",
            Grey,
        ),
        two(
            "Trigonometry",
            "sin(theta) = 1/2 for 0 <= theta <= 2pi",
            "theta = pi/6 or theta = 7pi/6",
            Red,
        ),
        // One exact given value for one named angle proves the other
        // functions of that angle by exact identities. A wrong magnitude is
        // red; a sign the quadrant decides is grey, never green or red.
        two("Trigonometry", "sin(a)=3/5", "cos(a)=4/5", Grey),
        two("Trigonometry", "sin(a)=3/5", "cos(a)=3/5", Red),
        two("Trigonometry", "sin(a)=3/5", "tan(a)=3/4", Grey),
        two("Trigonometry", "sin(a)=3/5", "cos(a)=-4/5", Grey),
        two("Trigonometry", "sin(a)=3/5", "csc(a)=5/3", Green),
        two("Trigonometry", "sin A = 3/5", "cos(a)=4/5", Grey),
        two("Trigonometry", "sin θ = 3/5", "cos(theta)=4/5", Grey),
        two("Trigonometry", "sin(a)=1/2", "cos(a)=sqrt(3)/2", Grey),
        two("Trigonometry", "sin(a)=1/2", "cos(a)=sqrt(3)/3", Red),
        two("Trigonometry", "sin(a)=1/2", "cos(a)=0.866", Grey),
        // Coordinate geometry.
        twice("Coordinate geometry", "sqrt((4-1)^2 + (6-2)^2) = 5", Green),
        twice("Coordinate geometry", "sqrt((4-1)^2 + (6-2)^2) = 6", Red),
        twice("Coordinate geometry", "sqrt((x2-x1)^2 + (y2-y1)^2)", Green),
        two(
            "Coordinate geometry",
            "sqrt((x2-x1)^2 + (y2-y1)^2)",
            "sqrt((x2-x1)^2 + (y2-y1))",
            Red,
        ),
        one("Coordinate geometry", "distance((1, 2), (4, 6)) = 5", Green),
        one("Coordinate geometry", "distance((1, 2), (4, 6)) = 6", Red),
        twice("Coordinate geometry", "((1+5)/2, (2+6)/2) = (3, 4)", Green),
        one("Coordinate geometry", "((1+5)/2, (2+6)/2) = (3, 5)", Red),
        twice("Coordinate geometry", "(6-2)/(4-1) = 4/3", Green),
        one("Coordinate geometry", "slope((1, 2), (4, 6)) = 4/3", Green),
        one("Coordinate geometry", "slope((1, 2), (4, 6)) = 3/4", Red),
        twice("Coordinate geometry", "(y2-y1)/(x2-x1)", Green),
        two(
            "Coordinate geometry",
            "(y2-y1)/(x2-x1)",
            "(x2-x1)/(y2-y1)",
            Red,
        ),
        two(
            "Coordinate geometry",
            "y - 2 = 3(x - 1)",
            "y = 3x - 1",
            Green,
        ),
        two("Coordinate geometry", "y - 2 = 3(x - 1)", "y = 3x + 1", Red),
        twice("Coordinate geometry", "(x-1)^2 + (y-2)^2 = 9", Green),
        two(
            "Coordinate geometry",
            "(x-1)^2 + (y-2)^2 = 9",
            "x^2 + y^2 - 2x - 4y - 4 = 0",
            Green,
        ),
        two(
            "Coordinate geometry",
            "(x-1)^2 + (y-2)^2 = 9",
            "(x-1)^2 + (y-2)^2 = 16",
            Red,
        ),
        two(
            "Coordinate geometry",
            "(x-1)^2 + (y-2)^2 = 9",
            "(x-2)^2 + (y-2)^2 = 9",
            Red,
        ),
        one(
            "Coordinate geometry",
            "distance((1, 2, 3), (4, 6, 3)) = 5",
            Green,
        ),
        one(
            "Coordinate geometry",
            "distance((1, 2, 3), (4, 6, 3)) = 6",
            Red,
        ),
        one(
            "Coordinate geometry",
            "distance((0, 0, 0), (1, 1, 1)) = sqrt(3)",
            Green,
        ),
        two(
            "Coordinate geometry",
            "(x-1)^2 + (y-2)^2 = 9",
            "x^2 - y^2 = 1",
            Grey,
        ),
        one("Coordinate geometry", "r = 2 + sin(theta)", Grey),
        // Right triangles and Pythagoras. The unknown must be written x.
        twice("Right triangles and Pythagoras", "3^2 + 4^2 = 5^2", Green),
        two(
            "Right triangles and Pythagoras",
            "x^2 + 3^2 = 5^2",
            "x = 4 or x = -4",
            Green,
        ),
        two(
            "Right triangles and Pythagoras",
            "a^2 + 3^2 = 5^2",
            "a = 4 or a = -4",
            Green,
        ),
        two(
            "Right triangles and Pythagoras",
            "a^2 + 3^2 = 5^2",
            "a = 5 or a = -4",
            Red,
        ),
        two(
            "Right triangles and Pythagoras",
            "x^2 + 3^2 = 5^2",
            "x = 4",
            Grey,
        ),
        two(
            "Right triangles and Pythagoras",
            "x^2 + 3^2 = 5^2",
            "x = 6 or x = -6",
            Red,
        ),
        two(
            "Right triangles and Pythagoras",
            "a^2 + 3^2 = 5^2",
            "a = 4",
            Grey,
        ),
        two(
            "Right triangles and Pythagoras",
            "a^2 + 3^2 = 5^2",
            "a = -4",
            Grey,
        ),
        // Area, perimeter and volume.
        one("Area, perimeter and volume", "3 m * 4 m = 12 m^2", Green),
        one("Area, perimeter and volume", "3 m * 4 m = 13 m^2", Red),
        twice("Area, perimeter and volume", "pi*3^2 = 9pi", Green),
        twice("Area, perimeter and volume", "pi*3^2 = 8pi", Red),
        twice("Area, perimeter and volume", "pi*2^2*5 = 20pi", Green),
        twice("Area, perimeter and volume", "pi*2^2*5 = 21pi", Red),
        twice("Area, perimeter and volume", "A = pi*r^2", Grey),
        at(
            "Area, perimeter and volume",
            "A = pi*r^2 → r = 3 → A = 9pi",
            "A = pi*r^2\nr = 3\nA = 9pi",
            2,
            Green,
        ),
        at(
            "Area, perimeter and volume",
            "A = pi*r^2 → r = 3 → A = 18pi",
            "A = pi*r^2\nr = 3\nA = 18pi",
            2,
            Red,
        ),
        at(
            "Area, perimeter and volume",
            "C = 2*pi*r → r = 3 → C = 6pi",
            "C = 2*pi*r\nr = 3\nC = 6pi",
            2,
            Green,
        ),
        at(
            "Area, perimeter and volume",
            "V = l*w*h → l = 2 → w = 3 → h = 4 → V = 24",
            "V = l*w*h\nl = 2\nw = 3\nh = 4\nV = 24",
            4,
            Green,
        ),
        at(
            "Area, perimeter and volume",
            "V = l*w*h → l = 2 → V = 24",
            "V = l*w*h\nl = 2\nV = 24",
            2,
            Grey,
        ),
        at(
            "Area, perimeter and volume",
            "r = 3 m → m = 2 → A = pi*r^2 → A = 36pi",
            "r = 3 m\nm = 2\nA = pi*r^2\nA = 36*pi",
            3,
            Grey,
        ),
        at(
            "Area, perimeter and volume",
            "A = 2x+1 → A = pi*r^2 → r = 3 → A = 9pi",
            "A = 2x+1\nA = pi*r^2\nr = 3\nA = 9*pi",
            3,
            Grey,
        ),
        at(
            "Area, perimeter and volume",
            "A = sqrt(2) → A = pi*r^2 → r = 3 → A = 9pi",
            "A = sqrt(2)\nA = pi*r^2\nr = 3\nA = 9*pi",
            3,
            Grey,
        ),
        at(
            "Area, perimeter and volume",
            "m = 2 → 2 m = 10",
            "m = 2\n2 m = 10",
            1,
            Grey,
        ),
        twice("Area, perimeter and volume", "2*3 + 2*4 = 14", Green),
        // Customary units and temperature: exact conversions, a wrong one,
        // and a cross-dimension claim with no density to go on.
        one("Customary units and temperature", "5 ft = 60 in", Green),
        one("Customary units and temperature", "1 lb = 16 oz", Green),
        one("Customary units and temperature", "1 gal = 128 fl oz", Green),
        one("Customary units and temperature", "1 fl oz = 29.5735295625 mL", Green),
        one("Customary units and temperature", "100 °C = 212 °F", Green),
        one("Customary units and temperature", "32 °F = 0 °C", Green),
        one("Customary units and temperature", "5 ft = 2 m", Red),
        one("Customary units and temperature", "1 kg = 1 L", Grey),
        // Complex numbers: exact rational arithmetic in Q(i), with the
        // imaginary unit only in a coefficient, power, product or division
        // position. Modulus, argument and conjugate are exact for rational
        // parts; a bare variable `i` stays grey.
        twice("Complex numbers", "(1+2i) + (3+4i) = 4+6i", Green),
        two(
            "Complex numbers",
            "(1+2i) + (3+4i) = 4+6i",
            "(1+2i) + (3+4i) = 4+5i",
            Red,
        ),
        twice("Complex numbers", "(3+4i) - (1+2i) = 2+2i", Green),
        two(
            "Complex numbers",
            "(3+4i) - (1+2i) = 2+2i",
            "(3+4i) - (1+2i) = 2+3i",
            Red,
        ),
        twice("Complex numbers", "(1+i)(1-i) = 2", Green),
        twice("Complex numbers", "i^2 = -1", Green),
        twice("Complex numbers", "i^3 = -i", Green),
        two("Complex numbers", "i^3 = -i", "i^3 = i", Red),
        twice("Complex numbers", "(1+2i)(1-2i) = 5", Green),
        twice("Complex numbers", "(1+i)/(1-i) = i", Green),
        two(
            "Complex numbers",
            "(1+i)/(1-i) = i",
            "(1+i)/(1-i) = -i",
            Red,
        ),
        one("Complex numbers", "|1+i| = sqrt(2)", Green),
        one("Complex numbers", "|1+i| = 2", Red),
        one("Complex numbers", "|3+4i| = 5", Green),
        one("Complex numbers", "|3+4i| = 6", Red),
        one("Complex numbers", "arg(1+i) = pi/4", Green),
        one("Complex numbers", "arg(1+i) = pi/3", Red),
        one("Complex numbers", "conj(3+4i) = 3-4i", Green),
        one("Complex numbers", "conj(3+4i) = 3+4i", Red),
        twice("Complex numbers", "i + 1 = 3", Grey),
        // Vectors and matrices: bracket vectors and nested-bracket
        // matrices (add, subtract, scalar multiple, product, determinant,
        // inverse, transpose) are covered.
        twice("Vectors and matrices", "[1, 2] + [3, 4] = [4, 6]", Green),
        two(
            "Vectors and matrices",
            "[1, 2] + [3, 4] = [4, 6]",
            "[1, 2] + [3, 4] = [5, 6]",
            Red,
        ),
        twice("Vectors and matrices", "[1, 2] . [3, 4] = 11", Green),
        twice("Vectors and matrices", "2*[1, 2] = [2, 4]", Green),
        twice(
            "Vectors and matrices",
            "[[1,2],[3,4]] + [[1,1],[1,1]] = [[2,3],[4,5]]",
            Green,
        ),
        two(
            "Vectors and matrices",
            "[[1,2],[3,4]] + [[1,1],[1,1]] = [[2,3],[4,5]]",
            "[[1,2],[3,4]] + [[1,1],[1,1]] = [[3,3],[4,5]]",
            Red,
        ),
        twice(
            "Vectors and matrices",
            "[[1,2],[3,4]] - [[1,1],[1,1]] = [[0,1],[2,3]]",
            Green,
        ),
        two(
            "Vectors and matrices",
            "[[1,2],[3,4]] - [[1,1],[1,1]] = [[0,1],[2,3]]",
            "[[1,2],[3,4]] - [[1,1],[1,1]] = [[0,1],[2,4]]",
            Red,
        ),
        twice(
            "Vectors and matrices",
            "2*[[1,2],[3,4]] = [[2,4],[6,8]]",
            Green,
        ),
        two(
            "Vectors and matrices",
            "2*[[1,2],[3,4]] = [[2,4],[6,8]]",
            "2*[[1,2],[3,4]] = [[2,4],[6,9]]",
            Red,
        ),
        twice(
            "Vectors and matrices",
            "[[1,2],[3,4]] * [[5,6],[7,8]] = [[19,22],[43,50]]",
            Green,
        ),
        two(
            "Vectors and matrices",
            "[[1,2],[3,4]] * [[5,6],[7,8]] = [[19,22],[43,50]]",
            "[[1,2],[3,4]] * [[5,6],[7,8]] = [[19,22],[43,51]]",
            Red,
        ),
        twice(
            "Vectors and matrices",
            "det([[1,2],[3,4]]) = -2",
            Green,
        ),
        two(
            "Vectors and matrices",
            "det([[1,2],[3,4]]) = -2",
            "det([[1,2],[3,4]]) = 2",
            Red,
        ),
        twice(
            "Vectors and matrices",
            "[[1,2],[3,4]]^-1 = [[-2,1],[3/2,-1/2]]",
            Green,
        ),
        two(
            "Vectors and matrices",
            "[[1,2],[3,4]]^-1 = [[-2,1],[3/2,-1/2]]",
            "[[1,2],[3,4]]^-1 = [[-2,1],[3/2,1/2]]",
            Red,
        ),
        twice(
            "Vectors and matrices",
            "[[1,2],[3,4]]^T = [[1,3],[2,4]]",
            Green,
        ),
        two(
            "Vectors and matrices",
            "[[1,2],[3,4]]^T = [[1,3],[2,4]]",
            "[[1,2],[3,4]]^T = [[1,3],[2,5]]",
            Red,
        ),
        twice(
            "Vectors and matrices",
            "[[1,2],[2,4]]^-1 = [[0,0],[0,0]]",
            Grey,
        ),
        twice(
            "Vectors and matrices",
            "[[1,2],[3,4]] + [[1,1]] = [[2,3],[4,5]]",
            Grey,
        ),
        // Probability and statistics.
        at(
            "Probability and statistics",
            "X ~ Binomial(10, 1/2), then E[X] = 5",
            "X ~ Binomial(10, 1/2)\nE[X] = 5",
            1,
            Green,
        ),
        at(
            "Probability and statistics",
            "X ~ Binomial(10, 1/2), then E[X] = 6",
            "X ~ Binomial(10, 1/2)\nE[X] = 6",
            1,
            Red,
        ),
        at(
            "Probability and statistics",
            "X ~ Binomial(10, 1/2), then P(X = 0) = 1/1024",
            "X ~ Binomial(10, 1/2)\nP(X = 0) = 1/1024",
            1,
            Green,
        ),
        at(
            "Probability and statistics",
            "X ~ Binomial(10, 1/2), then P(X <= 0) = 1/1024",
            "X ~ Binomial(10, 1/2)\nP(X <= 0) = 1/1024",
            1,
            Green,
        ),
        at(
            "Probability and statistics",
            "X ~ Bernoulli(1/4), then E[X] = 1/4",
            "X ~ Bernoulli(1/4)\nE[X] = 1/4",
            1,
            Green,
        ),
        one("Probability and statistics", "mean of [1, 2, 3] = 2", Green),
        one("Probability and statistics", "mean of [1, 2, 3] = 3", Red),
        at(
            "Probability and statistics",
            "data = [2, 3, 3, 7, 10], then median = 3",
            "data = [2, 3, 3, 7, 10]\nmedian = 3",
            1,
            Green,
        ),
        at(
            "Probability and statistics",
            "data = [1, 2, 3], then population variance = 2/3",
            "data = [1, 2, 3]\npopulation variance = 2/3",
            1,
            Green,
        ),
        at(
            "Probability and statistics",
            "data = [1, 2, 3], then population variance = 1",
            "data = [1, 2, 3]\npopulation variance = 1",
            1,
            Red,
        ),
        at(
            "Probability and statistics",
            "data = [1, 2, 3], then variance = 2/3",
            "data = [1, 2, 3]\nvariance = 2/3",
            1,
            Grey,
        ),
        // Introductory calculus.
        one("Introductory calculus", "lim_{x->2} (x+1) = 3", Green),
        one("Introductory calculus", "lim_{x->2} (x+1) = 4", Red),
        one("Introductory calculus", "lim_{x->0} sin(x)/x = 1", Green),
        one("Introductory calculus", "d/dx (x^2+1) = 2x", Green),
        one("Introductory calculus", "d/dx (x^2) = 3x", Red),
        one("Introductory calculus", "d/dx (sin(2x)) = 2cos(2x)", Green),
        one("Introductory calculus", "d/dx (sin(2x)) = cos(2x)", Red),
        one("Introductory calculus", "d/dx (ln(x)) = 1/x", Green),
        one("Introductory calculus", "d/dx (ln(x)) = 1/x^2", Red),
        one("Introductory calculus", "int x^2 dx = x^3/3", Green),
        one("Introductory calculus", "int x^2 dx = x^3/2", Red),
        one("Introductory calculus", "int_0^1 x dx = 1/2", Green),
        one("Introductory calculus", "int_0^1 x dx = 1", Red),
        one(
            "Introductory calculus",
            "tangent of x^2 at x = 2 is y = 4x - 4",
            Green,
        ),
        one(
            "Introductory calculus",
            "tangent of x^2 at x = 2 is y = 2x - 4",
            Red,
        ),
        // Conic sections.
        two(
            "Conic sections",
            "x^2/9 + y^2/4 = 1",
            "4x^2 + 9y^2 = 36",
            Green,
        ),
        two(
            "Conic sections",
            "x^2/9 + y^2/4 = 1",
            "4x^2 + 9y^2 = 13",
            Red,
        ),
        two(
            "Conic sections",
            "y = x^2 - 4x + 7",
            "y = (x-2)^2 + 3",
            Green,
        ),
        two(
            "Conic sections",
            "x^2/9 + y^2/4 = 1",
            "centre: (0, 0)",
            Green,
        ),
        two(
            "Conic sections",
            "x^2/9 + y^2/4 = 1",
            "centre: (1, 0)",
            Red,
        ),
        two(
            "Conic sections",
            "x^2/9 + y^2/4 = 1",
            "x^2/9 + xy = 1",
            Grey,
        ),
        // Polar coordinates and parametric elimination.
        two(
            "Polar coordinates and parametric elimination",
            "(r, theta) = (2, pi/3)",
            "(x, y) = (1, sqrt(3))",
            Green,
        ),
        two(
            "Polar coordinates and parametric elimination",
            "(x, y) = (1, sqrt(3))",
            "(r, theta) = (-2, 4pi/3)",
            Green,
        ),
        two(
            "Polar coordinates and parametric elimination",
            "(r, theta) = (2, pi/3)",
            "(x, y) = (1, 3)",
            Red,
        ),
        two(
            "Polar coordinates and parametric elimination",
            "r = 2cos(theta)",
            "x^2 + y^2 = 2x",
            Green,
        ),
        two(
            "Polar coordinates and parametric elimination",
            "r = 2cos(theta)",
            "x^2 + y^2 = 2y",
            Red,
        ),
        two(
            "Polar coordinates and parametric elimination",
            "x = t + 1 and y = t^2",
            "y = (x-1)^2",
            Green,
        ),
        two(
            "Polar coordinates and parametric elimination",
            "x = cos(t) and y = sin(t)",
            "x^2 + y^2 = 1",
            Green,
        ),
        two(
            "Polar coordinates and parametric elimination",
            "x = t^2 and y = t^4",
            "y = x^2",
            Grey,
        ),
        // Triangles by the sine and cosine laws.
        at(
            "Triangles by the sine and cosine laws",
            "given a = 5, b = 8, C = 60 deg, then c^2 = 49",
            "given a = 5, b = 8, C = 60 deg\nc^2 = 49",
            1,
            Green,
        ),
        at(
            "Triangles by the sine and cosine laws",
            "given a = 5, b = 8, C = 60 deg, then c = 7",
            "given a = 5, b = 8, C = 60 deg\nc = 7",
            1,
            Green,
        ),
        at(
            "Triangles by the sine and cosine laws",
            "given a = 5, b = 8, C = 60 deg, then c = 8",
            "given a = 5, b = 8, C = 60 deg\nc = 8",
            1,
            Red,
        ),
        at(
            "Triangles by the sine and cosine laws",
            "given a = 5, b = 8, C = 60 deg, then area = 10sqrt(3)",
            "given a = 5, b = 8, C = 60 deg\narea = 10sqrt(3)",
            1,
            Green,
        ),
        at(
            "Triangles by the sine and cosine laws",
            "given a = 5, b = 5sqrt(3), A = 30 deg, then C = 90 deg",
            "given a = 5, b = 5sqrt(3), A = 30 deg\nC = 90 deg",
            1,
            Grey,
        ),
        // Sign charts and rational functions.
        at(
            "Sign charts and rational functions",
            "x^2 - x - 6 > 0, then signs: (-inf, -2) +, (-2, 3) -, (3, inf) +",
            "x^2 - x - 6 > 0\nsigns: (-inf, -2) +, (-2, 3) -, (3, inf) +",
            1,
            Green,
        ),
        at(
            "Sign charts and rational functions",
            "x^2 - x - 6 > 0, then signs: (-inf, -2) +, (-2, 3) +, (3, inf) +",
            "x^2 - x - 6 > 0\nsigns: (-inf, -2) +, (-2, 3) +, (3, inf) +",
            1,
            Red,
        ),
        at(
            "Sign charts and rational functions",
            "x^2 - x - 6 > 0, then signs: (-inf, -2) +, (3, inf) +",
            "x^2 - x - 6 > 0\nsigns: (-inf, -2) +, (3, inf) +",
            1,
            Grey,
        ),
        at(
            "Sign charts and rational functions",
            "given f(x) = (x^2 - 1)/(x - 1), then hole: (1, 2)",
            "given f(x) = (x^2 - 1)/(x - 1)\nhole: (1, 2)",
            1,
            Green,
        ),
        at(
            "Sign charts and rational functions",
            "given f(x) = (x^2 - 1)/(x - 1), then vertical asymptote: x = 1",
            "given f(x) = (x^2 - 1)/(x - 1)\nvertical asymptote: x = 1",
            1,
            Red,
        ),
    ]
}

#[test]
fn high_school_steps_get_the_recorded_verdicts() {
    let mut mismatches = Vec::new();
    for case in cases() {
        let got = verdict_of(&case.text, case.line);
        if got != case.expect {
            mismatches.push(format!(
                "{}: {} — recorded {:?}, checker says {:?} (box: {:?})",
                case.topic,
                case.step,
                case.expect,
                got,
                case.text.replace('\n', " / ")
            ));
        }
    }
    assert!(
        mismatches.is_empty(),
        "high-school coverage drift:\n{}",
        mismatches.join("\n")
    );
}

/// The doc is generated from the same table: every row must appear in
/// `docs/high-school-coverage.md` with the same verdict, and every topic
/// in the table must have its section there.
#[test]
fn coverage_doc_matches_the_table() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../docs/high-school-coverage.md"
    );
    let doc = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let mut topics: Vec<&str> = Vec::new();
    for case in cases() {
        if !topics.contains(&case.topic) {
            topics.push(case.topic);
            assert!(
                doc.contains(&format!("## {}", case.topic)),
                "doc is missing the section for {}",
                case.topic
            );
        }
        let row = format!(
            "| {} | {} |",
            case.step.replace('|', "\\|"),
            case.expect.word()
        );
        assert!(
            doc.contains(&row),
            "doc row missing or verdict differs: {row}"
        );
    }
    // And the other way: every recorded row is measured by a case, so the
    // doc can never claim a verdict the checker test does not run.
    let all = cases();
    let mut unmeasured = Vec::new();
    for line in doc.lines() {
        let Some(rest) = line.trim().strip_prefix("| ") else { continue };
        let Some((step, verdict)) = rest.rsplit_once(" | ") else { continue };
        let Some(verdict) = verdict.strip_suffix(" |") else { continue };
        if !matches!(verdict, "green" | "red" | "yellow" | "grey") {
            continue;
        }
        let step = step.replace("\\|", "|");
        if !all.iter().any(|c| c.step == step && c.expect.word() == verdict) {
            unmeasured.push(format!("| {step} | {verdict} |"));
        }
    }
    assert!(
        unmeasured.is_empty(),
        "doc rows with no test:\n{}",
        unmeasured.join("\n")
    );
}
