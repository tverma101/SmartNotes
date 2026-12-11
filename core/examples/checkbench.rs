//! Deterministic benchmark for the exact checker.
//!
//! Runs a corpus built from every lane's test inputs (right and planted-wrong
//! steps), plus scoped statistics and probability boxes, discrete-math
//! claims, linear systems,
//! typed-box cases, multi-line derivations, near- and over-budget lines,
//! inverse-trigonometric lines and adversarial lines, and reports per-lane
//! median, p99 and max cold and warm checker time with allocation counts
//! from a counting allocator that lives only in this example.
//!
//! Modes:
//! - (default) benchmark; `cold` is the first call for a line in this
//!   process, `warm` the median of repeats through one persistent cache.
//! - `--dump` print `lane<TAB>prev<TAB>line<TAB>states` per case, for a
//!   checked-in expected-verdict table.
//! - `--check-table <path>` compare verdicts against such a table.

use smartnotes::check::{check, check_with_cache, CheckCache};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

static ALLOCS: AtomicU64 = AtomicU64::new(0);

struct Counting;

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

fn allocs() -> u64 {
    ALLOCS.load(Ordering::Relaxed)
}

/// One corpus case: either a derivation (`lines`, checked with `check`) or
/// a whole typed box (`text`, checked with `words::checks`).
struct Case {
    lane: &'static str,
    lines: Vec<String>,
    text: Option<String>,
}

fn pair(lane: &'static str, prev: &str, line: &str) -> Case {
    Case { lane, lines: vec![prev.to_string(), line.to_string()], text: None }
}

fn single(lane: &'static str, line: &str) -> Case {
    Case { lane, lines: vec![line.to_string()], text: None }
}

fn derivation(lane: &'static str, lines: &[&str]) -> Case {
    Case { lane, lines: lines.iter().map(|s| s.to_string()).collect(), text: None }
}

fn boxed(lane: &'static str, text: &str) -> Case {
    Case { lane, lines: Vec::new(), text: Some(text.to_string()) }
}

fn boxed_owned(lane: &'static str, text: String) -> Case {
    Case { lane, lines: Vec::new(), text: Some(text) }
}

fn corpus() -> Vec<Case> {
    let mut v: Vec<Case> = Vec::new();
    // Algebra equations: equivalent steps and planted mistakes.
    for (a, b) in [
        ("2x+6=14", "2x=8"), ("2x=8", "x=4"), ("x-3=5", "x=8"), ("3x=12", "x=4"),
        ("2(x+1)=10", "2x+2=10"), ("x/2=3", "x=6"), ("-x=5", "x=-5"),
        ("(x+1)/2=4", "x+1=8"), ("5x-3=2x+9", "3x=12"), ("x^2=16", "x=4 or x=-4"),
        ("3(x-2)=x+4", "3x-6=x+4"), ("0.5x=2", "x=4"), ("x^2-1=0", "(x-1)(x+1)=0"),
        ("4x+4=0", "x=-1"), ("x^2-5x+6=0", "(x-2)(x-3)=0"), ("7x-7=21", "x=4"),
        ("2x+6=14", "2x=14"), ("2x=8", "x=5"), ("x^2=9", "x=3"), ("3x=12", "x=3"),
        ("x-3=5", "x=7"), ("2(x+1)=10", "2x+1=10"), ("x/2=3", "x=2"),
        ("-x=5", "x=5"), ("5x-3=2x+9", "3x=13"), ("(x+1)/2=4", "x+1=4"),
        ("x^2-5x+6=0", "x=2"), ("4x+4=0", "x=1"), ("3(x-2)=x+4", "3x-2=x+4"),
        ("x^2=16", "x=4"), ("x^2=2", "x^2=3"), ("sqrt(x)=2", "x=4"),
        ("2^x=8", "x=3"), ("2^x=3", "x=1"), ("sqrt(x+1)=x-1", "x=0"),
    ] {
        v.push(pair("algebra", a, b));
    }
    // Identity rewrites.
    for (a, b) in [
        ("(x+1)(x-1)", "x^2-1"), ("(x+1)^2", "x^2+2x+1"), ("(2x+2)/2", "x+1"),
        ("x+x", "2x"), ("(x-1)^2", "x^2-2x+1"), ("3(x+2)", "3x+6"),
        ("(x+1)(x+2)", "x^2+3x+2"), ("x^2-x", "x(x-1)"),
        ("(x^2-1)/(x-1)", "((x-1)(x+1))/(x-1)"), ("(x+1)(x-1)", "x^2+1"),
        ("(x+1)^2", "x^2+1"), ("(x^2-1)/(x-1)", "x+1"), ("x+x", "3x"),
        ("3(x+2)", "3x+2"), ("(x-1)^2", "x^2-1"), ("(x+1)(x+2)", "x^2+2"),
        ("x^2-x", "x(x+1)"), ("(x^2+2x+1)/(x+1)", "x+1"),
    ] {
        v.push(pair("identity", a, b));
    }
    // Inequalities.
    for (a, b) in [
        ("2x+3<7", "x<2"), ("x-1<=4", "x<=5"), ("-2x<6", "x>-3"), ("2x<4", "x<2"),
        ("x+3>5", "x>2"), ("1 < x <= 3", "1 < x <= 3"), ("3x>=9", "x>=3"),
        ("2x+3<7", "x<3"), ("2x<4", "x<3"), ("-2x<6", "x<3"), ("x-1<=4", "x<5"),
        ("x+3>5", "x>3"), ("3x>=9", "x>3"),
    ] {
        v.push(pair("inequality", a, b));
    }
    // Absolute-value relations.
    for (a, b) in [
        ("|x-1| < 2", "-1 < x < 3"), ("|x| = 2", "x=2 or x=-2"),
        ("|x-1| < 2", "-1 < x < 2"), ("|x| = 2", "x=2"),
    ] {
        v.push(pair("rational_abs", a, b));
    }
    // Exact numeric claims.
    for (a, b) in [
        ("1/2+1/4=3/4", "3/4=0.75"), ("50%=1/2", "1/2=0.5"),
        ("2:3=4:6", "4:6=6:9"), ("12.5%=1/8", "1/8=0.125"),
        ("1/3 + 1/6 = 1/2", "1/2 = 0.5"), ("3:4 = 6:8", "6:8 = 9:12"),
        ("1/2=0.5", "1/2=0.6"), ("1/3≈0.334", "1/3≈0.333"),
        ("2:3=4:6", "4:6=4:7"), ("1/2+1/4=3/4", "3/4=0.5"),
    ] {
        v.push(pair("numeric", a, b));
    }
    // Self-contained lanes: judged alone, right and planted-wrong.
    for line in [
        "lim_{x->1} (x^2-1)/(x-1) = 2", "lim_{x->2} (3x+1) = 7",
        "lim_{x->0} sin(x)/x = 1", "lim_{x->2+} 1/(x-2) = inf",
        "lim_{x->inf} 1/x = 0", "lim_{x->-1} (x^2+3)/(x+2) = 4",
        "lim_{x->1} (x+1) = 2", "lim_{x->2} (x^2+1)/(x-1) = 5",
        "lim_{x->1} (x^2-1)/(x-1) = 3", "lim_{x->2} (3x+1) = 8",
        "lim_{x->0} sin(x)/x = 0", "lim_{x->2} 1/(x-2) = inf",
        "lim_{x->inf} x = 0", "lim_{x->2} 1/(x-2)^2 = inf",
        "lim_{x->2} -1/(x-2)^2 = -inf", "lim_{x->inf} 1/x = DNE",
    ] {
        v.push(single("limit", line));
    }
    // Radical and bounded L'Hopital limits: proven, planted-wrong, grey.
    for line in [
        "lim_{x->1} (sqrt(x)-1)/(x-1) = 1/2", "lim_{x->0} x/(sqrt(x+4)-2) = 4",
        "lim_{x->1} sqrt(x) = 1", "lim_{x->1+} 1/(sqrt(x)-1) = inf",
        "lim_{x->0} (e^x-1)/x = 1", "lim_{x->0} (e^x-1-x)/x^2 = 1/2",
        "lim_{x->0} sin(2x)/x = 2", "lim_{x->0} ln(1+x)/x = 1",
        "lim_{x->1} (sqrt(x)-1)/(x-1) = 1/3", "lim_{x->0} (e^x-1-x)/x^2 = 1",
        "lim_{x->1} sqrt(x^2+1) = 1", "lim_{x->0} sqrt(x) = 0",
        "lim_{x->0} (e^x+1)/x = 0",
    ] {
        v.push(single("limit", line));
    }
    for line in [
        "d/dx (x^2+1) = 2x", "d/dx(x^3) = 3x^2", "d/dx (sin(x)) = cos(x)",
        "d/dx (cos(x)) = -sin(x)", "d/dx ((x^2+1)/(x-1)) = (x^2-2x-1)/(x-1)^2",
        "d/dx (sin(2x)) = 2cos(2x)", "d/dx (x^0) = 0", "d/dx (tan(x)) = sec(x)^2",
        "d/dx ((x^2-1)/(x-1)) = 1", "d/dx (sin(x)^2 + cos(x)^2) = 0",
        "d/dx (x^2) = 3x", "d/dx (sin(2x)) = cos(2x)", "d/dx (cos(x)) = sin(x)",
        "d/dx (1/x) = 1/x^2", "d/dx (x(x+1)) = 2x", "d/dx ((x^2+1)^3) = 6(x^2+1)^2",
    ] {
        v.push(single("derivative", line));
    }
    for line in [
        "d/dx (2^x) = 2^x ln(2)", "d/dx (e^x) = e^x", "d/dx (e^(2x)) = 2e^(2x)",
        "d/dx (ln(x)) = 1/x", "d/dx (log_10(x)) = 1/(x ln(10))",
        "d/dx (6^x) = 6^x ln(6)", "d/dx (3^x) = 3^x ln(3)",
        "d/dx (2^x) = 2^x", "d/dx (ln(x)) = 2/x", "d/dx (e^(2x)) = e^(2x)",
        "d/dx (ln(x)) = 1/x^2", "d/dx (log_2(x)) = 1/x",
    ] {
        v.push(single("exp_log", line));
    }
    for line in [
        "sin(pi/6) = 1/2", "cos(pi/3) = 1/2", "sin(pi/4) = sqrt(2)/2",
        "cos(pi/6) = sqrt(3)/2", "sin(x)^2 + cos(x)^2 = 1",
        "tan(x) = sin(x)/cos(x)", "1 + tan(x)^2 = sec(x)^2",
        "sin(2x) = 2sin(x)cos(x)", "cos(x + pi) = -cos(x)", "sin(pi/6) = 0.5",
        "sin(pi/6) = sqrt(3)/2", "cos(pi/6) = 1/2", "sin(x) = cos(x)",
        "sin(x)^2 + cos(x)^2 = 2", "tan(x) = cos(x)/sin(x)", "sin(x) = 1/2",
        "sin(x)/sin(x) = 1", "1 - cos(x)^2 = sin(x)^2",
    ] {
        v.push(single("trig", line));
    }
    for (a, b) in [
        ("sin(x) = 1/2 for 0 <= x <= 2pi", "x = pi/6 or x = 5pi/6"),
        ("sin(x degrees) = 1/2 for 0° <= x <= 360°", "x = 30° or x = 150°"),
        ("sin(x) = 1/2 for 0 <= x <= 2pi", "x = pi/6"),
        ("sin(x) = 1/2 for 0 <= x <= 2pi", "x = pi/6 or x = 5pi/6 or x = 7pi/6"),
    ] {
        v.push(pair("trig_bounded", a, b));
    }
    for line in [
        "100 cm = 1 m", "1 m^2 = 10000 cm^2", "36 km/h = 10 m/s",
        "1 L = 1000 cm^3", "2 m * 3 m = 6 m^2", "10 m / 2 s = 5 m/s",
        "1000 g = 1 kg", "60 s = 1 min", "100 cm = 2 m", "1 m = 1 s",
        "1 m + 1 s = 2 m", "36 km/h = 36 m/s", "1 L = 100 cm^3",
    ] {
        v.push(single("unit", line));
    }
    for line in [
        "int x^2 dx = x^3/3", "int x^2 dx = x^3/3 + 5", "int 2x dx = x^2",
        "int_0^1 x dx = 1/2", "int_1^0 x dx = -1/2",
        "area under x^2 from 0 to 1 = 1/3", "int sin(x) dx = -cos(x)",
        "int x^2 dx = x^3", "int x dx = x^2", "int_0^1 x dx = 1",
        "int sin(x) dx = cos(x)", "int cos(2x) dx = cos(2x)/2",
    ] {
        v.push(single("integral", line));
    }
    for line in [
        "int_1^inf 1/x^2 dx = 1", "int_1^inf 1/x^2 dx converges",
        "int_1^inf 1/x dx diverges", "int_1^inf 1/x dx converges",
        "int_1^inf 1/x^2 dx = 2", "int_0^1 1/x^2 dx converges",
        "int_0^1 1/x^2 dx diverges",
    ] {
        v.push(single("improper", line));
    }
    for line in [
        "sum_{n=1}^5 n = 15", "sum_{n=1}^3 1/n = 11/6",
        "sum_{n=1}^inf 1/2^n = 1", "sum_{n=1}^inf 1/n^2 converges",
        "sum_{n=1}^inf 1/n^2 converges absolutely", "sequence 1/n converges",
        "sum_{n=1}^5 n = 16", "sum_{n=1}^3 1/n = 2",
        "sum_{n=1}^inf 1/n converges", "sum_{n=1}^inf 2^n converges",
        "sum_{n=1}^inf 1/2^n converges conditionally",
    ] {
        v.push(single("series", line));
    }
    for line in [
        "maclaurin e^x degree 3 = 1 + x + x^2/2 + x^3/6",
        "maclaurin sin(x) degree 3 = x - x^3/6",
        "taylor x^2 at 1 degree 2 = 1 + 2(x-1) + (x-1)^2",
        "maclaurin cos(x) degree 4 = 1 - x^2/2 + x^4/24",
        "power series for ln(1+x) has radius 1",
        "maclaurin e^x degree 3 = 1 + x + x^2/2 + x^3/3",
        "maclaurin cos(x) degree 4 = 1 - x^2/2 + x^4/12",
        "power series for ln(1+x) has radius 2",
    ] {
        v.push(single("taylor", line));
    }
    for line in [
        "tangent of x^2 at x = 3 is y = 6x - 9",
        "tangent of x^2 at x = 0 is y = 0",
        "tangent to x^3 - x at x = 1 is y = 2x - 2",
        "x^2 - 4x + 3 increases on x > 2",
        "x^3 + 3x increases on all real x",
        "x^2 - 4x + 3 has a minimum at x = 2",
        "tangent of x^2 at x = 3 is y = 6x - 8",
        "tangent of 1/x at x = 2 is y = -x/4 + 2",
        "x^2 - 4x + 3 increases on x > 1",
        "x^2 - 4x + 3 has a maximum at x = 2",
    ] {
        v.push(single("application", line));
    }
    // Descriptive statistics: inline claims and box-scoped declarations.
    for line in [
        "mean of [1, 2, 3] = 2", "median of [1, 2, 3] = 2",
        "mean of [2, 3, 3, 7, 10] = 5", "mode of [2, 3, 3, 7, 10] = 3",
        "mean of [1, 2, 3] = 3", "median of [1, 2, 3] = 1",
        "mean of [2, 3, 3, 7, 10] = 4",
    ] {
        v.push(single("stats", line));
    }
    v.push(derivation("stats", &["data = [2, 3, 3, 7, 10]", "mean = 5", "median = 3", "mode = 3"]));
    v.push(derivation("stats", &["data = [2, 3, 3, 7, 10]", "mean = 5", "median = 4", "mode = 2"]));
    v.push(derivation("stats", &["mean = 5"]));
    // Probability claims are typed-box work: the model lines live in the box.
    v.push(boxed(
        "probability",
        "X ~ Binomial(10, 1/2)\nE[X] = np\nVar(X) = 5/2\nP(X = 2) = 45/1024\nP(X = 2) = 1/2\nP(X >= 1) = 1 - P(X = 0)",
    ));
    v.push(boxed(
        "probability",
        "X ~ Bernoulli(1/2)\nE[X] = 1/2\nVar(X) = 1/4\nP(X = 1) = 1/2\nP(X = 1) = 1/3",
    ));
    v.push(boxed("probability", "E[X] = 5"));
    v.push(boxed(
        "probability",
        "X ~ Binomial(10, 1/2)\nX ~ Binomial(10, 1/3)\nE[X] = 5",
    ));
    // Discrete-math claims: line-pure lanes alone, scoped set claims with
    // their box definitions, and typed-box twins.
    for line in [
        "(p ∧ q) ↔ (q ∧ p)", "17 ≡ 5 (mod 6)", "C(5,2) = 10", "5! = 120",
        "3n^2+2n+1 ∈ O(n^2)", "¬(p ∧ q) ↔ (¬p ∧ ¬q)", "17 ≡ 4 (mod 6)",
        "C(5,2) = 12", "n^3 ∈ O(n^2)", "2^n ∈ O(n^5)",
    ] {
        v.push(single("discrete", line));
    }
    v.push(derivation("discrete", &["U = {1,2,3}", "{1}' = {2,3}"]));
    v.push(derivation("discrete", &["{1}' = {2,3}"]));
    v.push(derivation("discrete", &["A = {1,2}", "A ∪ {3} = {1,2,3}"]));
    v.push(derivation("discrete", &["U = {1,2,3}", "U = {1,2}", "{1}' = {2,3}"]));
    v.push(boxed("discrete", "U = {1,2,3}\n{1}' = {2,3}\n{1}' = {2}"));
    v.push(boxed("discrete", "2x+6=14\nC(5,2) = 10\n2x=8"));
    v.push(boxed("discrete", "2x+6=14\nU = {1,2,3}\n2x=8"));
    // Small linear systems as steps.
    for (a, b) in [
        ("x+y=3 and x-y=1", "x=2 and y=1"), ("x+y=3", "y=3-x"),
        ("x+y=3", "2x+2y=6"), ("x+y+z=6 and x-y=0 and z=2", "x=2 and y=2 and z=2"),
        ("x+y=3 and x-y=1", "x=2 and y=2"), ("x+y=3", "x=2 and y=1"),
        ("x+y=3", "x=3"), ("x+y=3 and x+y=4", "x=2 and y=1"),
    ] {
        v.push(pair("system", a, b));
    }
    // Inverse-trigonometric and mixed calculus lines.
    for line in [
        "d/dx (atan(x)) = 1/(1+x^2)", "d/dx (atan(2x)) = 2/(1+4x^2)",
        "d/dx (asin(x)) = 1/sqrt(1-x^2)", "d/dx (acos(x)) = -1/sqrt(1-x^2)",
        "d/dx (asin(2x)) = 2/sqrt(1-4x^2)",
        "d/dx (x*atan(x)) = atan(x) + x/(1+x^2)",
        "d/dx (x*sin(x)) = sin(x) + x*cos(x)", "d/dx (sqrt(x)) = 1/(2sqrt(x))",
        "d/dx (atan(x)) = 1/(1+x)", "d/dx (x*sin(x)) = cos(x)",
        "d/dx (asin(x)) = 1/sqrt(x^2-1)",
    ] {
        v.push(single("inverse_trig", line));
    }
    // Multi-line derivations: carried errors and recovery past two lines.
    v.push(derivation("derivation", &["2x+6=14", "2x=8", "x=4", "x=4"]));
    v.push(derivation("derivation", &["2x+6=14", "2x=14", "2x=15", "2x=8", "x=4"]));
    v.push(derivation(
        "derivation",
        &["x+9=10", "x=1", "x=1", "x=1", "x=1", "x=1", "x=1", "x=1", "x=1", "x=2"],
    ));
    v.push(derivation(
        "derivation",
        &["1/2+1/4=3/4", "3/4=0.75", "0.75=75%", "75%=3/4", "3/4=0.75", "0.75=0.5"],
    ));
    v.push(derivation(
        "derivation",
        &["2x+6=14", "2x=8", "the working below", "x=4", "x=4"],
    ));
    // Typed boxes through the words lane.
    v.push(boxed("words", "2x+6=14\n2x=8\nx=5"));
    v.push(boxed("words", "2x+6=14\n2x=8\nthe working below\nx=4"));
    v.push(boxed("words", "given f(x) = x^2 + 1\nf(2) = 5\nf(2) = 6"));
    v.push(boxed("words", "data = [2, 3, 3, 7, 10]\nmean = 5\nmedian = 4"));
    v.push(boxed("words", "lim_{x->1} (x+1) = 2\n2x+6=14\n2x=8"));
    // Lines near and over the byte budget. The over-budget rows are the one
    // intentional difference from an uncapped checker: grey Overflow there.
    let limit_long = format!("lim_{{x->1}} (x{}) = 1201", "+1".repeat(1200));
    v.push(single("budget", &limit_long));
    let algebra_long = format!("x{}=x+1500", "+1".repeat(1500));
    v.push(pair("budget", "2x+6=14", &algebra_long));
    v.push(derivation("budget", &["2x+6=14", algebra_long.as_str(), "x+1500=x+1500"]));
    v.push(boxed_owned(
        "budget",
        format!("2x+6=14\n{algebra_long}\nx+1500=x+1500"),
    ));
    let near = format!("x{}=x+13000000", "+10000".repeat(1300));
    assert!(near.len() <= 8192, "near-budget line grew: {}", near.len());
    v.push(pair("budget", &near, "x+13000000=x+13000000"));
    let over = format!("x{}=x+15000000", "+10000".repeat(1500));
    assert!(over.len() > 8192, "over-budget line shrank: {}", over.len());
    v.push(pair("budget", &over, "x+15000000=x+15000000"));
    v.push(single(
        "budget",
        &format!("lim_{{x->1}} (x{}) = 1800001", "+1000".repeat(1800)),
    ));
    v.push(boxed_owned("budget", format!("2x+6=14\n{over}\n2x=8")));
    generated(&mut v);
    adversarial(&mut v);
    v
}

/// Coefficient families: the same lanes at many small sizes, right and wrong.
fn generated(v: &mut Vec<Case>) {
    for k in 2..22i64 {
        v.push(pair("algebra", &format!("{k}x={}", k * 3), "x=3"));
        v.push(pair("algebra", &format!("{k}x={}", k * 3), "x=4"));
        v.push(pair("algebra", &format!("x+{k}={}", k + 5), "x=5"));
        v.push(pair("identity", &format!("(x+{k})(x-{k})"), &format!("x^2-{}", k * k)));
    }
    for n in 2..14i64 {
        v.push(single("derivative", &format!("d/dx (x^{n}) = {}x^{}", n, n - 1)));
        v.push(single("derivative", &format!("d/dx (x^{n}) = {}x^{}", n + 1, n - 1)));
        v.push(single("integral", &format!("int x^{n} dx = x^{}/{}", n + 1, n + 1)));
    }
    for (num, den) in [(1, 2), (1, 3), (2, 3), (1, 4), (3, 4), (1, 6), (5, 6), (2, 5)] {
        v.push(pair("numeric", &format!("{num}/{den} = {num}/{den}"), &format!("{num}/{den} = {num}/{den}")));
        v.push(single("limit", &format!("lim_{{x->1}} (x^{num}+{den})/(x+{den}) = {}", 1 + den)));
    }
    for line in [
        "sin(pi/3) = sqrt(3)/2", "cos(pi/4) = sqrt(2)/2", "tan(pi/4) = 1",
        "sin(pi/2) = 1", "cos(pi) = -1", "sin(0) = 0", "tan(pi/6) = sqrt(3)/3",
        "sec(pi/3) = 2", "csc(pi/6) = 2", "cot(pi/4) = 1",
        "sin(pi/3) = 1/2", "cos(pi/4) = 1/2", "tan(pi/4) = 0",
        "sin(2pi) = 1", "cos(2pi) = 0",
    ] {
        v.push(single("trig", line));
    }
}

fn adversarial(v: &mut Vec<Case>) {
    // Long flat sums: one numeric claim and one algebra equation.
    let ones = vec!["1"; 200].join("+");
    v.push(pair("adversarial", &format!("{ones} = 200"), "200 = 200"));
    let xs = vec!["x"; 150].join("+");
    v.push(pair("adversarial", &format!("{xs} = 150x"), "150x = 150x"));
    // Deep nesting just under the parser depth cap.
    let deep = format!("{}x+1{}", "(".repeat(60), ")".repeat(60));
    v.push(pair("adversarial", &deep, "x+1"));
    let deep2 = format!("{}x+1{}", "(".repeat(63), ")".repeat(63));
    v.push(pair("adversarial", &deep2, "x+2"));
    // Big exponents at the degree cap.
    v.push(pair("adversarial", "(x+1)^8*(x+1)^8", "(x+1)^16"));
    v.push(pair("adversarial", "(x+1)^16", "(x+1)^16+1"));
    v.push(single("adversarial", "d/dx ((x+1)^12) = 12(x+1)^11"));
    // Big rationals near the i128 edge.
    let big = "123456789012345678901234567890/98765432109876543210987654321";
    v.push(pair(
        "adversarial",
        &format!("{big} + 1/98765432109876543210987654321 = 123456789012345678901234567891/98765432109876543210987654321"),
        "1 = 1",
    ));
    v.push(pair("adversarial", &format!("{big} = {big}"), &format!("{big} = {big}")));
    // Bounded finite sums: the largest allowed range, and a harmonic that
    // overflows exact denominators.
    v.push(single("adversarial", "sum_{n=1}^10000 n = 50005000"));
    v.push(single("adversarial", "sum_{n=1}^100 1/n = 0"));
    v.push(single("adversarial", "sum_{n=1}^1000 1/n^2 = 0"));
    // A wide trig solution set.
    v.push(pair(
        "adversarial",
        "sin(x) = 1/2 for 0 <= x <= 40pi",
        "x = pi/6 or x = 5pi/6 or x = 13pi/6",
    ));
    // Long claimed sides in self-contained lanes.
    v.push(single(
        "adversarial",
        "maclaurin e^x degree 12 = 1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 + x^7/5040 + x^8/40320 + x^9/362880 + x^10/3628800 + x^11/39916800 + x^12/479001600",
    ));
}

/// A 60-line worked solution: every step follows from the premise.
fn page() -> String {
    let mut lines = vec!["x+1=5".to_string()];
    for i in 1..60 {
        lines.push(format!("x+{i}={}", i + 4));
    }
    lines.join("\n")
}

fn edited_page() -> String {
    let mut lines: Vec<String> = page().lines().map(str::to_string).collect();
    lines[30] = "x+30=999".to_string();
    lines.join("\n")
}

fn verdict(c: &Case) -> String {
    if let Some(text) = &c.text {
        return format!("{:?}", smartnotes::words::checks(text));
    }
    let refs: Vec<&str> = c.lines.iter().map(String::as_str).collect();
    format!("{:?}", check(&refs).lines)
}

/// The two input columns of a verdict-table row. A typed box puts its whole
/// text in the line column; a derivation puts its first line in the prev
/// column and the rest, joined by newlines, in the line column.
fn display(c: &Case) -> (String, String) {
    if let Some(text) = &c.text {
        return ("-".to_string(), text.clone());
    }
    if c.lines.len() <= 1 {
        ("-".to_string(), c.lines.first().cloned().unwrap_or_default())
    } else {
        (c.lines[0].clone(), c.lines[1..].join("\n"))
    }
}

fn esc(s: &str) -> String {
    s.replace('\t', " ").replace('\n', "\\n")
}

fn row(c: &Case) -> String {
    let (prev, line) = display(c);
    format!("{}\t{}\t{}\t{}", c.lane, esc(&prev), esc(&line), verdict(c))
}

fn head_line(c: &Case) -> String {
    if let Some(text) = &c.text {
        text.lines().next().unwrap_or_default().to_string()
    } else {
        c.lines.last().cloned().unwrap_or_default()
    }
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    if v.is_empty() {
        0.0
    } else if v.len() % 2 == 1 {
        v[v.len() / 2]
    } else {
        (v[v.len() / 2 - 1] + v[v.len() / 2]) / 2.0
    }
}

fn percentile(v: &[f64], p: f64) -> f64 {
    if v.is_empty() {
        return 0.0;
    }
    let mut s: Vec<f64> = v.to_vec();
    s.sort_by(f64::total_cmp);
    let i = ((p * s.len() as f64).ceil() as usize).saturating_sub(1).min(s.len() - 1);
    s[i]
}

struct Row {
    lane: &'static str,
    line: String,
    cold_us: f64,
    warm_us: f64,
    cold_allocs: f64,
    warm_allocs: f64,
}

fn refs(c: &Case) -> Vec<&str> {
    c.lines.iter().map(String::as_str).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cases = corpus();
    assert!(cases.len() >= 300, "corpus shrank: {}", cases.len());
    if args.iter().any(|a| a == "--dump") {
        for c in &cases {
            println!("{}", row(c));
        }
        return;
    }
    if let Some(at) = args.iter().position(|a| a == "--check-table") {
        let path = &args[at + 1];
        let table = std::fs::read_to_string(path).expect("read verdict table");
        let mut bad = 0;
        for (i, c) in cases.iter().enumerate() {
            let want = row(c);
            let got = table.lines().nth(i).unwrap_or("<missing>");
            if got != want {
                bad += 1;
                if bad <= 5 {
                    println!("MISMATCH case {i} lane {}\n  want: {want}\n  got:  {got}", c.lane);
                }
            }
        }
        println!("verdict table: {} cases, {bad} mismatches", cases.len());
        std::process::exit(if bad == 0 { 0 } else { 1 });
    }
    bench(&cases);
}

fn bench(cases: &[Case]) {
    const REPS: usize = 15;
    // One persistent cache across the whole run: `cold` is a first uncached
    // call per case, `warm` repeats through the cache, as renders do.
    let mut cache = CheckCache::new();
    let mut rows: Vec<Row> = Vec::with_capacity(cases.len());
    for c in cases {
        let (cold_us, cold_allocs, warm_us, warm_allocs) = if let Some(text) = &c.text {
            let a0 = allocs();
            let t = Instant::now();
            smartnotes::words::checks(text);
            let cold_us = t.elapsed().as_secs_f64() * 1e6;
            let cold_allocs = (allocs() - a0) as f64;
            let mut times = Vec::with_capacity(REPS - 1);
            let a1 = allocs();
            for _ in 0..REPS - 1 {
                let t = Instant::now();
                smartnotes::words::checks(text);
                times.push(t.elapsed().as_secs_f64() * 1e6);
            }
            let warm_allocs = (allocs() - a1) as f64 / (REPS - 1) as f64;
            (cold_us, cold_allocs, median(times), warm_allocs)
        } else {
            let refs = refs(c);
            let a0 = allocs();
            let t = Instant::now();
            check(&refs);
            let cold_us = t.elapsed().as_secs_f64() * 1e6;
            let cold_allocs = (allocs() - a0) as f64;
            let mut times = Vec::with_capacity(REPS - 1);
            let a1 = allocs();
            for _ in 0..REPS - 1 {
                let t = Instant::now();
                check_with_cache(&refs, &mut cache);
                times.push(t.elapsed().as_secs_f64() * 1e6);
            }
            let warm_allocs = (allocs() - a1) as f64 / (REPS - 1) as f64;
            (cold_us, cold_allocs, median(times), warm_allocs)
        };
        rows.push(Row {
            lane: c.lane,
            line: head_line(c),
            cold_us,
            warm_us,
            cold_allocs,
            warm_allocs,
        });
    }
    let total_cold: f64 = rows.iter().map(|r| r.cold_us).sum();
    let total_warm: f64 = rows.iter().map(|r| r.warm_us).sum();
    let total_alloc: f64 = rows.iter().map(|r| r.cold_allocs).sum();
    println!("cases: {}  reps: {REPS} (1 cold + {} warm)", cases.len(), REPS - 1);
    println!(
        "total: cold {:.3} ms, warm {:.3} ms, {} allocs/case-set cold",
        total_cold / 1e3,
        total_warm / 1e3,
        total_alloc as u64
    );
    let mut lanes: Vec<&'static str> = rows.iter().map(|r| r.lane).collect();
    lanes.sort();
    lanes.dedup();
    println!("lane            n   cold med    cold p99    cold max   warm med   cold allocs/case");
    for lane in &lanes {
        let cold: Vec<f64> = rows.iter().filter(|r| r.lane == *lane).map(|r| r.cold_us).collect();
        let warm: Vec<f64> = rows.iter().filter(|r| r.lane == *lane).map(|r| r.warm_us).collect();
        let al: Vec<f64> = rows.iter().filter(|r| r.lane == *lane).map(|r| r.cold_allocs).collect();
        println!(
            "{lane:<15} {:>3} {:>9.2} {:>10.2} {:>10.2} {:>9.2} {:>12.0}",
            cold.len(),
            median(cold.clone()),
            percentile(&cold, 0.99),
            cold.iter().copied().fold(0.0, f64::max),
            median(warm),
            median(al),
        );
    }
    let mut slow: Vec<&Row> = rows.iter().collect();
    slow.sort_by(|a, b| b.cold_us.total_cmp(&a.cold_us));
    println!("\nslowest 20 by cold time (us):");
    for r in slow.iter().take(20) {
        println!("{:>10.1} cold {:>9.1} warm {:>8.0} cold allocs {:>7.0} warm allocs {:<15} {}", r.cold_us, r.warm_us, r.cold_allocs, r.warm_allocs, r.lane, r.line);
    }
    // Full-page recheck through the typed-box path, and after a one-line edit.
    let text = page();
    let t = Instant::now();
    smartnotes::words::checks(&text);
    let cold_page = t.elapsed().as_secs_f64() * 1e3;
    let mut warm = Vec::new();
    for _ in 0..REPS {
        let t = Instant::now();
        smartnotes::words::checks(&text);
        warm.push(t.elapsed().as_secs_f64() * 1e3);
    }
    let edited = edited_page();
    let t = Instant::now();
    smartnotes::words::checks(&edited);
    let cold_edit = t.elapsed().as_secs_f64() * 1e3;
    let mut warm_edit = Vec::new();
    for _ in 0..REPS {
        let t = Instant::now();
        smartnotes::words::checks(&edited);
        warm_edit.push(t.elapsed().as_secs_f64() * 1e3);
    }
    println!(
        "\n60-line page via words::checks: cold {cold_page:.3} ms, warm {:.3} ms; after 1-line edit: cold {cold_edit:.3} ms, warm {:.3} ms",
        median(warm),
        median(warm_edit)
    );
}
