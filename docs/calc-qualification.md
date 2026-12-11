# Calc I reader qualification (synthetic diagnostic)

Status: **NO-GO** for Calc I coverage on generated ink. The pinned reader
reads short linear algebra and plain trig lines, abstains on most limits,
derivatives and integrals, and confidently misreads stacked fractions at
the start of a line. Desktop CPU latency passes its bar; that is not
tablet evidence.

This is a diagnostic over generated ink only. It is not an accuracy claim
about real handwriting, and it proves nothing about licensing: the bundle
was verified against the compiled-in SHA-256 pins only, and no license
conclusion is drawn here.

## Method

- Cases: `bench::calc_i()` in `core/src/bench.rs` — 29 manually authored
  cases (26 ink lines, 3 tagged cannot-render), each with the LaTeX a
  reader should emit, its canonical checker spelling, and a mathematical
  oracle decided case by case (identity true/false with a witness,
  claim true/false, equation solution, arithmetic, no-verdict, or
  true-but-no-lane). Fourteen cases form hard-negative pairs (power
  `3` vs `-1`, `5-3` vs `5+3`, sin vs cos, limit `=7` vs `=8`,
  derivative `2x` vs `x`, integral `1/2` vs `1`).
- Ink: the made-up pen in `core/src/hand.rs` only. Linear cases are one
  `hand::write` string whose characters all have glyphs. Built cases add
  raised/lowered scripts, stacked fractions, and simple drawn symbols
  (integral, root, infinity, arrow) as bounded polylines. One builder
  adjustment: the pen floats i/j dots well above the stem, so the builder
  lowers the dot onto the stem top or the app grouping splits the line;
  app grouping itself is unchanged.
- Cannot-render cases carry no ink and are never faked: partial
  derivative, product, and double integral have no hand glyph (the pi
  glyph is a different symbol from the product sign) and no checker lane.
- Scoring: `bench::score_calc()` counts raw-exact, canonical-exact
  (after the reader's declared LaTeX translation), abstentions by
  reason, confident-wrong (accepted but not exact) overall and on hard
  negatives, symbol edits, per-category results, and latency
  mean/p50/p95/max. The runner also runs the exact checker on each
  accepted canonical text and records agreement with the manual oracle;
  agreement counts only where the canonical text was exact.
- Reader: the pinned v2.1 bundle (digest prefix `3200bce7230ae56e`,
  legacy shape without a calibration file, so the compiled confidence
  bound applies) on ONNX Runtime 1.23.1, CPU, release build, default
  intra-op threads (2), one untimed warm-up line. Bundle and runtime
  were supplied through local environment paths and are not recorded
  here. Two back-to-back runs produced identical per-case transcripts
  and scores; only latency moved.

## Gates (declared before the run)

Chosen in `core/src/bench.rs` for this diagnostic, not product claims:

| gate | bar | this run | pass |
|---|---|---|---|
| canonical coverage on ink cases | at least 0.80 | 7/26 = 0.269 | no |
| hard-negative confident-wrong | 0 | 1 of 14 | no |
| CPU p95 latency per line | at most 1000 ms | 114 ms and 431 ms (two runs) | yes |

## Results

Canonical exact 7/26, raw exact 6/26, accepted 9/26, abstained 17/26
(all `LowConfidence`), confident-wrong 2/26, symbol errors 2.

| category | ink | canonical exact | accepted | confident wrong |
|---|---:|---:|---:|---:|
| algebra | 7 | 4 | 5 | 1 |
| precalc | 4 | 1 | 1 | 0 |
| trig | 4 | 2 | 2 | 0 |
| limits | 4 | 0 | 0 | 0 |
| derivatives | 4 | 0 | 1 | 1 |
| integrals | 3 | 0 | 0 | 0 |

By render kind: linear 5/10 exact, built 2/16 exact, cannot 0/3 by
design. Exact lines: `x^3=8`, `x^-1=2` (built superscripts), `5-3=2`,
`5+3=2`, `exp(x)=1`, `sin(x)=0`, `cos(x)=1` (canonical forms).

Checker agreement among exact reads: 2 agree, 5 disagree. Every
disagreement is checker design, not an oracle error: a lone equation or
bare arithmetic line is context (`Premise`) or unsupported standalone,
never auto-proven. The manual oracles for claim and identity cases were
verified against the checker lanes separately in unit tests
(`calc_manual_oracles_match_checker_where_a_lane_judges`), where every
true claim is proven and every false claim is judged wrong on its
expected canonical text. In this run no claim-lane case was read
exactly, so the lanes never received one.

## Failure taxonomy

- **Confident-wrong stacked fractions (blocker).** Both lines that open
  with a stacked fraction read a spurious leading minus:
  `alg-frac-stack` accepted as `-(x+1)/(2)=4` and `der-poly` as
  `-((d)/(dx)) (x^(2))=2x`. The checker greyed both here, but as a
  later derivation step a confident wrong transcript like the first
  could draw a false verdict on correct work. One of the two is a
  hard-negative case.
- **Limits abstain (blocker).** No limit line was accepted. The drawn
  arrow is read as `\rightarrow`, and `lim-inf` even reads the drawn
  infinity as `\infty`, but minimum probabilities sit far below the
  bound (0.36–0.55). `lim-frac` loses the fraction entirely and reads a
  linear string.
- **Derivatives and integrals abstain (blocker).** `der-sin`,
  `int-definite`, `int-definite-wrong` and `int-antideriv` read as
  garbage at 0.17–0.29 and safely abstain. The drawn integral sign reads
  as `i` with prime-like bounds, and the drawn root in `pre-sqrt` reads
  as `::\dot{x}`. These polylines are far cruder than hand-drawn
  symbols, so symbol fidelity of the synthetic ink and recognizer gaps
  cannot be separated here; real handwriting may differ in either
  direction.
- **Near-bound correct abstentions.** Four abstentions carry essentially
  correct text just under the raw 0.90 bound: `alg-frac-slash`
  (`x/2=3`, 0.895), `pre-log2` (0.886), `der-prime` (0.883), and
  `trig-ident-false` (0.881, but reads the final `1` as `j`, so the
  abstention is protective). `pre-ln` and `alg-square` also read
  correctly at 0.82 and 0.79. Note `alg-frac-slash` and `alg-square`
  would still miss canonical-exact if accepted: they read slash and
  unbraced-power spellings (`x/2=3`, `x^2=9`) against the expected
  fraction and braced forms.
- **Safe hard negatives.** Every wrong twin except `der-poly` either
  abstained or was read exactly as written (for example `5+3=2` and
  `x^-1=2`), so twins are not being merged; the failure mode is
  abstention, plus the two leading-minus fraction reads above.

## Blockers, in order

1. Coverage: limits, derivatives and integrals are at 0/11 canonical
   exact. No Calc I qualification is possible until stacked fractions,
   limit subscripts, derivative operators and integral layouts are read
   confidently — on ink closer to real handwriting than this pen.
2. Confident-wrong leading minus on line-initial stacked fractions.
   Any fix must first prove this pattern gone, because it passes the
   confidence gate.
3. Synthetic-symbol fidelity: drawn integral/root shapes are not
   recognized at all. A licensed real-handwriting set (recorded beside
   its samples, weights kept out of Git) is needed to tell ink limits
   from recognizer limits.
4. Not measured: tablet latency and the Android runtime path. Desktop
   CPU p95 (114–431 ms across two runs under different load) says
   nothing about the target tablet.

Revisit when a new bundle or ink set, run through this same runner,
clears all three gates — in particular zero hard-negative
confident-wrong reads — and when a device lane is authorized for
tablet latency.

## Leading-minus guard (follow-up, not re-measured)

After this diagnostic, the ONNX reader gained a refuse-only layout guard
for blocker 2 (`core/src/reader_onnx.rs`, `Why::UnsupportedLeadingMinus`).
It fires only when every part of the conflict is present: an otherwise
accepted transcript opens with `-\frac`, and the line ink has a wide flat
fraction bar as its leftmost stroke — no stroke materially left of the
bar and none entirely left of it — with tall ink overlapping the bar
above and below and only a small bar overhang past that stacked ink. A
genuine leading minus is a separate stroke left of the bar and cannot
satisfy this; inconclusive geometry (no strokes, a bar that is not
line-initial, stacked ink missing on either side) leaves the decode
untouched. The guard never edits the transcript or the probabilities and
runs only after the confidence gate has accepted the line, so its worst
failure is a grey line, never a changed verdict.

Unit tests replay the two diagnostic transcripts over the exact
diagnostic ink (`alg-frac-stack`, `der-poly`) through a scripted session
and refuse both, keep an authentic separate-stroke minus before a stacked
fraction sure, and preserve one-sided controls (minus without fraction,
fraction without minus) plus inconclusive geometries. The pinned bundle
was not present in the workspace that made this change, so the runner
above was not re-run with the guard; on unchanged transcripts the two
lines would move from confident-wrong to abstentions
(`UnsupportedLeadingMinus`), leaving coverage and the overall NO-GO
verdict unchanged. Re-run the runner where the bundle lives to confirm.

## Reproduce

Set `SMARTNOTES_ONNX_BUNDLE` to a verified local bundle directory and
`SMARTNOTES_ONNX_LIBRARY` to the pinned ONNX Runtime 1.23.1 library when
the loader cannot find it, then:

```sh
cargo run --release -p smartnotes-onnx-reader --bin calcqual -- /tmp/calcqual-report.json
```

Write the report outside the repository. The JSON report carries
per-case raw and canonical text, reasons, probabilities, checker
states, and latencies; the stdout summary prints the aggregates and
the gate verdict. No network, credentials, device, or training data
are involved.
