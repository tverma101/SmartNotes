//! Calc I qualification runner over the pinned line-reader bundle.
//! `cargo run --release -p smartnotes-onnx-reader --bin calcqual -- OUT.json [NEATEN]`
//!
//! `NEATEN` (0 to 3, default 0) neatens every generated stroke first, as the
//! pen does when it lifts, to show what neatening does to the reads.
//!
//! Environment: `SMARTNOTES_ONNX_BUNDLE` (required, a verified bundle
//! directory), `SMARTNOTES_ONNX_LIBRARY` (optional pinned ONNX Runtime
//! library path), `SMARTNOTES_ONNX_THREADS` (optional, default 2).
//! Ink is generated only (see `smartnotes::bench::calc_i`). The output path is
//! required. Write the report outside the repository. Environment paths are
//! not written to the report.
use smartnotes::bench::{calc_i_neatened, score_calc, CalcObs};
use smartnotes::check::{check, LineState};
use smartnotes::reader::{transcript, TextFormat};
use std::fs::File;
use std::path::PathBuf;
use std::time::Instant;

fn state_label(state: &LineState) -> &'static str {
    match state {
        LineState::Premise => "premise",
        LineState::Proven => "proven",
        LineState::Wrong { .. } => "wrong",
        LineState::Carried { .. } => "carried",
        LineState::Recovered => "recovered",
        LineState::Limit { .. } => "limit",
        LineState::Derivative { .. } => "derivative",
        LineState::Trig { .. } => "trig",
        LineState::TrigDomainOnly { .. } => "trig-domain-only",
        LineState::ImplicitDomainOnly { .. } => "implicit-domain-only",
        LineState::Unit => "unit",
        LineState::Application => "application",
        LineState::Integral { .. } => "integral",
        LineState::Definite => "definite",
        LineState::Improper { .. } => "improper",
        LineState::Area => "area",
        LineState::Series { .. } => "series",
        LineState::Given => "given",
        LineState::Discrete => "discrete",
        LineState::Probability => "probability",
        LineState::Stats => "stats",
        LineState::LongDivision => "long division",
        LineState::Unsupported(_) => "unsupported",
    }
}

fn main() {
    let Some(out) = std::env::args().nth(1) else {
        eprintln!("usage: calcqual OUT.json [NEATEN]");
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
    let digest_prefix = reader.bundle.digest[..16].to_string();
    let neaten = match std::env::args().nth(2).map(|a| a.parse::<u8>()) {
        None => 0,
        Some(Ok(k)) if (k as usize) < smartnotes::neaten::NAMES.len() => k,
        Some(_) => {
            eprintln!("NEATEN is a level from 0 to {}", smartnotes::neaten::NAMES.len() - 1);
            std::process::exit(2);
        }
    };
    let cases = calc_i_neatened(neaten);

    // One untimed warm-up line so session/JIT costs stay out of the timings.
    if let Some(first) = cases.iter().find_map(|c| c.input.as_ref()) {
        let _ = reader.read_detailed(first);
    }

    let mut obs = Vec::new();
    for case in &cases {
        let Some(input) = &case.input else { continue };
        let started = Instant::now();
        let detailed = reader.read_detailed(input);
        let elapsed = started.elapsed().as_nanos().min(u64::MAX as u128) as u64;
        let canonical = transcript(&detailed.read(), TextFormat::Latex);
        let why = match detailed.why {
            Some(w) => Some(format!("{w:?}")),
            None if canonical.is_none() => Some("CanonicalRefused".into()),
            None => None,
        };
        let checker_state = canonical.as_deref().map(|text| {
            state_label(&check(&[text]).lines[0]).to_string()
        });
        eprintln!(
            "{} -> raw={:?} canonical={:?} min_p={:?} why={:?} checker={:?} ms={:.1}",
            case.name,
            detailed.text,
            canonical,
            detailed.min_prob,
            why,
            checker_state,
            elapsed as f64 / 1e6
        );
        obs.push(CalcObs {
            name: case.name.into(),
            raw: detailed.text.clone(),
            canonical,
            why,
            min_p: detailed.min_prob,
            elapsed_nanos: elapsed,
            checker_state,
        });
    }

    let mut report = score_calc("pinned-bundle-cpu", &cases, &obs);
    report.bundle_digest_prefix = Some(digest_prefix);
    report.runtime_version = Some(runtime_version);
    let file = File::create(&out).unwrap_or_else(|e| {
        eprintln!("cannot write report: {e}");
        std::process::exit(1);
    });
    serde_json::to_writer_pretty(file, &report).unwrap_or_else(|e| {
        eprintln!("cannot write report: {e}");
        std::process::exit(1);
    });
    let s = &report.scores;
    println!(
        "{} cases ({} ink, {} cannot-render), canonical exact {}/{}, raw exact {}, accepted {}, abstained {}, confident wrong {} (hard-negative {} of {})",
        s.total, s.ink, s.cannot, s.canonical_exact, s.ink, s.raw_exact, s.accepted, s.abstained, s.confident_wrong,
        s.hard_negative_confident_wrong, s.hard_negative_total
    );
    println!("coverage {:.3}, symbol errors {}, checker agree {} disagree {}", s.canonical_coverage, s.symbol_errors, s.checker_agree, s.checker_disagree);
    println!("abstain reasons: {:?}", s.abstain_reasons);
    println!(
        "latency ms: mean {:.1} p50 {:.1} p95 {:.1} max {:.1}",
        s.mean_latency_nanos as f64 / 1e6,
        s.p50_latency_nanos as f64 / 1e6,
        s.p95_latency_nanos as f64 / 1e6,
        s.max_latency_nanos as f64 / 1e6
    );
    let g = &report.gates;
    println!(
        "gates: coverage>={:.2} {} | hard-negative-clean {} | p95<=1000ms {} | verdict {}",
        g.coverage_min,
        g.coverage_pass,
        g.hard_negative_pass,
        g.latency_pass,
        if g.go { "GO" } else { "NO-GO" }
    );
    if neaten > 0 {
        println!("strokes neatened: {}", smartnotes::neaten::NAMES[neaten as usize]);
    }
    println!("{out}");
}
