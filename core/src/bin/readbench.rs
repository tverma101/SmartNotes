//! Runs the generated-fixture reader benchmark.
//! `cargo run -p smartnotes --bin readbench -- OUT.json`
use smartnotes::bench;
use std::fs::File;

fn main() {
    let Some(out) = std::env::args().nth(1) else {
        eprintln!("usage: readbench OUT.json");
        eprintln!("write the report outside the repository");
        std::process::exit(2);
    };
    let samples = bench::generated();
    let mut reader = bench::perfect(&samples);
    let report = bench::run(&samples, &mut reader, "fixture-perfect");
    let file = File::create(&out).unwrap_or_else(|e| {
        eprintln!("cannot write {out}: {e}");
        std::process::exit(1);
    });
    serde_json::to_writer_pretty(file, &report).unwrap_or_else(|e| {
        eprintln!("cannot write {out}: {e}");
        std::process::exit(1);
    });
    println!("{out}");
    println!(
        "{} samples, {} exact, {} rejected, {} symbol errors",
        report.scores.samples, report.scores.exact, report.scores.rejected, report.scores.symbol_errors
    );
}
