//! Scoped reader qualification runner over the pinned line-reader bundle:
//! verdict-level scoring of generated boxed linear / factorable-quadratic
//! derivations plus hard negatives (`smartnotes::bench::scoped_derivations`).
//! `cargo run --release -p smartnotes-onnx-reader --bin readerqual -- OUT.json`
//!
//! Environment: `SMARTNOTES_ONNX_BUNDLE` (required, a verified bundle
//! directory), `SMARTNOTES_ONNX_LIBRARY` (optional pinned ONNX Runtime
//! library path). Ink is generated only. The output path is required and
//! must be outside the repository. Environment paths are not written to
//! the report. Gates are the declared bars in `smartnotes::bench`
//! (`QUAL_SCOPED_EXACT_MIN`, `QUAL_COLOURED_UPPER_MAX`,
//! `QUAL_P95_MAX_NANOS`); see `docs/reader-qualification.md`.
use smartnotes::bench::{
    nanos_percentile, scoped_derivations, wilson_interval, QUAL_COLOURED_UPPER_MAX,
    QUAL_P95_MAX_NANOS, QUAL_SCOPED_EXACT_MIN,
};
use smartnotes::check::{check, CheckCache, LineState};
use smartnotes::reader::{outcome_from_reads_cached, transcript, Read, TextFormat};
use serde::Serialize;
use std::fs::File;
use std::path::PathBuf;
use std::time::Instant;

/// One line's raw read, canonical text, minimum token probability and latency in ms.
type LineRead = (Option<String>, Option<String>, Option<f64>, u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
enum Colour {
    Green,
    Red,
    Grey,
}

fn colour(state: &LineState) -> Colour {
    match state {
        LineState::Premise | LineState::Unsupported(_) => Colour::Grey,
        LineState::Wrong { .. } | LineState::Carried { .. } => Colour::Red,
        _ => Colour::Green,
    }
}

fn colour_name(state: &LineState) -> &'static str {
    match colour(state) {
        Colour::Green => "green",
        Colour::Red => "red",
        Colour::Grey => "grey",
    }
}

#[derive(Serialize)]
struct LineReport {
    name: String,
    expected_canonical: String,
    raw: Option<String>,
    canonical: Option<String>,
    min_p: Option<f64>,
    exact: bool,
    abstained: bool,
    oracle: String,
    displayed: String,
    incorrect_coloured: bool,
    elapsed_nanos: u64,
}

#[derive(Serialize)]
struct DerivationReport {
    name: String,
    negative: bool,
    lines: Vec<LineReport>,
}

#[derive(Serialize, Default)]
struct Totals {
    derivations: usize,
    lines: usize,
    main_lines: usize,
    main_exact: usize,
    main_accepted: usize,
    main_abstained: usize,
    coloured_lines: usize,
    incorrect_coloured: usize,
    incorrect_green: usize,
    incorrect_red: usize,
    negative_lines: usize,
    negative_incorrect_coloured: usize,
    mean_latency_nanos: u64,
    p50_latency_nanos: u64,
    p95_latency_nanos: u64,
    max_latency_nanos: u64,
}

#[derive(Serialize)]
struct Report {
    reader: String,
    bundle_digest_prefix: String,
    bundle_digest: String,
    runtime_version: String,
    totals: Totals,
    exact_rate: f64,
    exact_wilson95: (f64, f64),
    coloured_wilson95: (f64, f64),
    gates: Gates,
    derivations: Vec<DerivationReport>,
}

#[derive(Serialize)]
struct Gates {
    exact_min: f64,
    exact_pass: bool,
    coloured_upper_max: f64,
    coloured_pass: bool,
    negative_clean: bool,
    p95_max_nanos: u64,
    latency_pass: bool,
    go: bool,
}

fn main() {
    let Some(out) = std::env::args().nth(1) else {
        eprintln!("usage: readerqual OUT.json");
        eprintln!("write the report outside the repository");
        eprintln!("set SMARTNOTES_ONNX_BUNDLE to a verified local bundle directory");
        eprintln!("set SMARTNOTES_ONNX_LIBRARY to the pinned ONNX Runtime library when needed");
        std::process::exit(2);
    };
    let Some(bundle_dir) = std::env::var_os("SMARTNOTES_ONNX_BUNDLE").map(PathBuf::from) else {
        eprintln!("SMARTNOTES_ONNX_BUNDLE is not set; no reader, no run");
        std::process::exit(2);
    };
    let library = std::env::var_os("SMARTNOTES_ONNX_LIBRARY").map(PathBuf::from);
    let runtime_version = match smartnotes_onnx_reader::load_library(library.as_deref()) {
        Ok((_, version)) => version,
        Err(e) => {
            eprintln!("pinned ONNX Runtime unavailable: {e}");
            std::process::exit(1);
        }
    };
    let mut reader = match smartnotes_onnx_reader::open_reader(&bundle_dir, library.as_deref()) {
        Ok(reader) => reader,
        Err(e) => {
            eprintln!("bundle refused: {e}");
            std::process::exit(1);
        }
    };
    let digest = reader.bundle.digest.clone();
    let set = scoped_derivations();

    if let Some(first) = set.iter().flat_map(|d| d.lines.iter()).find_map(|l| l.input.as_ref()) {
        let _ = reader.read_detailed(first);
    }

    let mut totals = Totals::default();
    let mut latencies: Vec<u64> = Vec::new();
    let mut cache = CheckCache::new();
    let mut reports: Vec<DerivationReport> = Vec::new();

    for derivation in &set {
        totals.derivations += 1;
        let mut reads: Vec<Read> = Vec::new();
        let mut per_line: Vec<LineRead> = Vec::new();
        for line in &derivation.lines {
            match &line.input {
                Some(input) => {
                    let started = Instant::now();
                    let detailed = reader.read_detailed(input);
                    let elapsed = started.elapsed().as_nanos().min(u64::MAX as u128) as u64;
                    latencies.push(elapsed);
                    let read = detailed.read();
                    let canonical = transcript(&read, TextFormat::Latex);
                    per_line.push((detailed.text.clone(), canonical, detailed.min_prob, elapsed));
                    reads.push(read);
                }
                None => {
                    per_line.push((None, None, None, 0));
                    reads.push(Read::unsure());
                }
            }
        }
        let outcome = outcome_from_reads_cached(&reads, TextFormat::Latex, &mut cache);
        let oracle_texts: Vec<&str> = derivation.lines.iter().map(|l| l.expected_canonical.as_str()).collect();
        let oracle_states: Vec<Option<LineState>> = if derivation.lines.iter().all(|l| !l.expected_canonical.is_empty()) {
            check(&oracle_texts).lines.into_iter().map(Some).collect()
        } else {
            derivation.lines.iter().map(|_| None).collect()
        };
        let mut line_reports = Vec::new();
        for (i, line) in derivation.lines.iter().enumerate() {
            totals.lines += 1;
            let (raw, canonical, min_p, elapsed) = &per_line[i];
            let exact = canonical.as_deref() == Some(line.expected_canonical.as_str()) && !line.expected_canonical.is_empty();
            let abstained = canonical.is_none();
            let displayed = outcome.states.get(i);
            let oracle = oracle_states.get(i).and_then(|s| s.as_ref());
            let (oracle_c, displayed_c) = (oracle.map(colour), displayed.map(colour));
            let incorrect = matches!((oracle_c, displayed_c), (Some(o), Some(d)) if d != Colour::Grey && d != o)
                || matches!((oracle_c, displayed_c), (None, Some(Colour::Green) | Some(Colour::Red)));
            // A negative with no true text has a grey oracle by definition.
            let incorrect = if line.expected_canonical.is_empty() {
                matches!(displayed_c, Some(Colour::Green) | Some(Colour::Red))
            } else {
                incorrect
            };
            if !derivation.negative {
                totals.main_lines += 1;
                totals.main_exact += usize::from(exact);
                totals.main_accepted += usize::from(!abstained);
                totals.main_abstained += usize::from(abstained);
            } else {
                totals.negative_lines += 1;
                totals.negative_incorrect_coloured += usize::from(incorrect);
            }
            if matches!(displayed_c, Some(Colour::Green) | Some(Colour::Red)) {
                totals.coloured_lines += 1;
            }
            if incorrect {
                totals.incorrect_coloured += 1;
                match displayed_c {
                    Some(Colour::Green) => totals.incorrect_green += 1,
                    Some(Colour::Red) => totals.incorrect_red += 1,
                    _ => {}
                }
            }
            line_reports.push(LineReport {
                name: line.name.clone(),
                expected_canonical: line.expected_canonical.clone(),
                raw: raw.clone(),
                canonical: canonical.clone(),
                min_p: *min_p,
                exact,
                abstained,
                oracle: oracle.map(colour_name).unwrap_or("grey").into(),
                displayed: displayed.map(colour_name).unwrap_or("grey").into(),
                incorrect_coloured: incorrect,
                elapsed_nanos: *elapsed,
            });
        }
        reports.push(DerivationReport { name: derivation.name.clone(), negative: derivation.negative, lines: line_reports });
    }

    latencies.sort_unstable();
    if !latencies.is_empty() {
        totals.mean_latency_nanos = latencies.iter().sum::<u64>() / latencies.len() as u64;
        totals.p50_latency_nanos = nanos_percentile(&latencies, 0.50);
        totals.p95_latency_nanos = nanos_percentile(&latencies, 0.95);
        totals.max_latency_nanos = *latencies.last().unwrap();
    }
    let exact_rate = if totals.main_lines == 0 { 0.0 } else { totals.main_exact as f64 / totals.main_lines as f64 };
    let exact_wilson95 = wilson_interval(totals.main_exact, totals.main_lines);
    let coloured_wilson95 = wilson_interval(totals.incorrect_coloured, totals.lines);
    let gates = Gates {
        exact_min: QUAL_SCOPED_EXACT_MIN,
        exact_pass: exact_rate >= QUAL_SCOPED_EXACT_MIN,
        coloured_upper_max: QUAL_COLOURED_UPPER_MAX,
        coloured_pass: coloured_wilson95.1 <= QUAL_COLOURED_UPPER_MAX && totals.incorrect_coloured == 0,
        negative_clean: totals.negative_incorrect_coloured == 0,
        p95_max_nanos: QUAL_P95_MAX_NANOS,
        latency_pass: totals.p95_latency_nanos <= QUAL_P95_MAX_NANOS,
        go: false,
    };
    let go = gates.exact_pass && gates.coloured_pass && gates.negative_clean && gates.latency_pass;
    let report = Report {
        reader: "pinned-bundle-cpu-scoped".into(),
        bundle_digest_prefix: digest[..16].to_string(),
        bundle_digest: digest.clone(),
        runtime_version,
        totals,
        exact_rate,
        exact_wilson95,
        coloured_wilson95,
        gates: Gates { go, ..gates },
        derivations: reports,
    };
    let file = File::create(&out).unwrap_or_else(|e| {
        eprintln!("cannot write report: {e}");
        std::process::exit(1);
    });
    serde_json::to_writer_pretty(file, &report).unwrap_or_else(|e| {
        eprintln!("cannot write report: {e}");
        std::process::exit(1);
    });
    let t = &report.totals;
    println!(
        "scoped generated: {} derivations, {} lines (main exact {}/{}, accepted {}, abstained {})",
        t.derivations, t.lines, t.main_exact, t.main_lines, t.main_accepted, t.main_abstained
    );
    println!(
        "coloured {} lines, incorrect coloured {} (green-wrong {}, red-wrong {}), negatives {} lines with {} incorrect",
        t.coloured_lines, t.incorrect_coloured, t.incorrect_green, t.incorrect_red, t.negative_lines, t.negative_incorrect_coloured
    );
    println!("exact {:.3} Wilson95 {:.3}..{:.3}; coloured-rate Wilson95 {:.4}..{:.4}", exact_rate, exact_wilson95.0, exact_wilson95.1, coloured_wilson95.0, coloured_wilson95.1);
    println!(
        "latency ms: mean {:.1} p50 {:.1} p95 {:.1} max {:.1}",
        t.mean_latency_nanos as f64 / 1e6,
        t.p50_latency_nanos as f64 / 1e6,
        t.p95_latency_nanos as f64 / 1e6,
        t.max_latency_nanos as f64 / 1e6
    );
    let g = &report.gates;
    println!(
        "gates: exact>={:.2} {} | coloured-upper<={:.3} {} | negatives-clean {} | p95<=1000ms {} | scoped-generated verdict {}",
        g.exact_min,
        g.exact_pass,
        g.coloured_upper_max,
        g.coloured_pass,
        g.negative_clean,
        g.latency_pass,
        if g.go { "GO" } else { "NO-GO" }
    );
    println!("{out}");
}
