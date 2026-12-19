//! An opt-in mutation sweep over the public checker, hint and typed-box
//! entry points. It is `#[ignore]`d, so it is not part of the suite's
//! contract: run it with
//! `cargo test -p smartnotes --test fuzz_sweep -- --ignored --nocapture`.
//! `SWEEP_ROUNDS=N` shortens the run; the default is 100,000 (a full
//! million is about five minutes).

use smartnotes::math::check_step;
use smartnotes::words::checks;

const CORPUS: &[&str] = &[
    "2x + 6 = 14",
    "x^2 - 5x + 6 = 0",
    "x^2 + 3^2 = 5^2",
    "2/3 + 1/6 = 5/6",
    "sqrt(50) = 5sqrt(2)",
    "8^(1/3) = 2",
    "log_10(100) = 2",
    "sin(pi/6) = 1/2",
    "tan(x)cos(x) = sin(x)",
    "sin(2x) = 2 sin(x) cos(x)",
    "sin(x) = 1/2 for 0 <= x <= 2pi",
    "|x - 1| <= 2",
    "1/x > 0",
    "lim_{x->2} (x+1) = 3",
    "d/dx (sin(2x)) = 2cos(2x)",
    "int_0^1 x dx = 1/2",
    "int x^2 dx = x^3/3",
    "int_0^inf e^(-x) dx = 1",
    "by parts int x e^x dx = x e^x - int e^x dx",
    "(x^3 - 1)/(x - 1) = x^2 + x + 1",
    "sum_{n=1}^10 n = 55",
    "sum_{n=0}^inf 1/2^n = 2",
    "x + y = 5 and x - y = 1",
    "[[1,2],[3,4]] + [[1,1]] = [[2,3],[4,5]]",
    "[[1,2],[3,4]] * [[5,6],[7,8]] = [[19,22],[43,50]]",
    "distance((1, 2), (4, 6)) = 5",
    "(1+2i) + (3+4i) = 4+6i",
    "[1, 2] + [3, 4] = [4, 6]",
    "X ~ Binomial(10, 1/2)",
    "mean of [1, 2, 3] = 2",
    "25% of 80 = 20",
    "increase 80 by 25% = 100",
    "2:3 = x:6",
    "5 ft = 60 in",
    "100 °C = 212 °F",
    "given f(x) = x^2, then f(3) = 9",
    "A = pi*r^2",
    "data = [1, 2, 3]",
];

const ALPHABET: &[char] = &[
    '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '+', '-', '*', '/', '=', '^', '(', ')', '[',
    ']', '{', '}', 'x', 'y', 'n', 'a', 'b', 'i', 'e', ' ', '.', ',', ':', ';', '<', '>', '|', '!',
    'π', 'θ', '°', '±', '√', '→', '_', '\\',
];

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn mutate(rng: &mut Rng, base: &str) -> String {
    let mut chars: Vec<char> = base.chars().collect();
    for _ in 0..1 + rng.below(4) {
        match rng.below(4) {
            0 if !chars.is_empty() => {
                let at = rng.below(chars.len());
                chars.remove(at);
            }
            1 => {
                let at = rng.below(chars.len() + 1);
                chars.insert(at, ALPHABET[rng.below(ALPHABET.len())]);
            }
            2 if !chars.is_empty() => {
                let at = rng.below(chars.len());
                chars[at] = ALPHABET[rng.below(ALPHABET.len())];
            }
            _ if chars.len() > 1 => {
                let at = rng.below(chars.len() - 1);
                chars.swap(at, at + 1);
            }
            _ => {}
        }
    }
    chars.into_iter().collect()
}

/// Opt-in: `cargo test -p smartnotes --test fuzz_sweep -- --ignored`.
#[test]
#[ignore]
fn mutations_keep_checker_invariants() {
    let mut rng = Rng(0x5eed_cafe_f00d_1234);
    let rounds = std::env::var("SWEEP_ROUNDS")
        .ok()
        .and_then(|r| r.parse().ok())
        .unwrap_or(100_000u32);
    for round in 0..rounds {
        let previous = CORPUS[rng.below(CORPUS.len())];
        let base = CORPUS[rng.below(CORPUS.len())];
        let current = mutate(&mut rng, base);
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = check_step(previous, &current);
            let _ = smartnotes::hint::hint(previous, &current);
            if round % 5 == 0 {
                let box_text = format!("{previous}\n{current}");
                let _ = checks(&box_text);
                if let Some(fixed) = smartnotes::math::proved_correction(&current) {
                    // The generator only returns a proved line, so this pins
                    // that gate: it fails if the filter is ever removed.
                    assert!(
                        matches!(check_step(&fixed, &fixed), smartnotes::math::Step::Right),
                        "unproved correction {current:?} -> {fixed:?}"
                    );
                    // Pins the construction: a correction keeps the whole
                    // left side. (It is built from that prefix, so it can
                    // only fail if that construction changes.)
                    let left = |s: &str| s.split('=').next().unwrap_or("").trim().to_string();
                    assert_eq!(
                        left(&fixed),
                        left(&current),
                        "left side changed: {current:?} -> {fixed:?}"
                    );
                }
            }
        }));
        if let Err(payload) = outcome {
            eprintln!("sweep failed at round {round}: previous={previous:?} base={base:?} current={current:?}");
            std::panic::resume_unwind(payload);
        }
    }
}
