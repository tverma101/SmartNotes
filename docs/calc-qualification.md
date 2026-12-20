# Calc I reader qualification (synthetic diagnostic)

Status: **NO-GO** for Calc I coverage on generated ink. The pinned reader
reads some short algebra and trig lines and abstains on most calculus
cases. A raster fault that broke sparse long strokes (fraction bars,
drawn integral and root signs, arrows) is now fixed, which restored
several built cases, but limits and integrals still abstain below the
confidence bound. The latency figures are for desktop CPU.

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
  (integral, root, infinity, arrow) as bounded polylines. Two builder
  adjustments, both disclosed here: the pen floats i/j dots well above
  the stem, so the builder lowers the dot onto the stem top (app
  grouping now tolerates a floating dot on its own; see below, but the
  diagnostic ink is unchanged); and the drawn integral stand-in
  originally ran from upper right to lower right through a left bulge
  only, which is a parenthesis curve, not an integral, so it now sweeps
  left, inflects, bulges right low, and ends with a left hook as a
  hand-drawn integral does. That second adjustment landed after the
  product fix below and is reported as its own stage.
- Cannot-render cases carry no ink and are never faked: partial
  derivative, product, and double integral have no hand glyph (the pi
  glyph is a different symbol from the product sign) and no checker lane.
- Scoring: `bench::score_calc()` counts raw-exact, canonical-exact
  (after the reader's declared LaTeX translation; readers have no space
  token, so a read that differs from the expected text only in spaces,
  such as `xdx` for `x dx`, counts as exact when the checker gives both
  spellings the same state, and a space the checker reads as meaning,
  such as the one around a joining `or`, keeps them apart), abstentions by
  reason, confident-wrong (accepted but not exact) overall and on hard
  negatives, symbol edits, per-category results, and latency
  mean/p50/p95/max. The runner also runs the exact checker on each
  accepted canonical text and records agreement with the manual oracle;
  agreement counts only where the canonical text was exact.
- Reader: the then-pinned v2.1 bundle (digest prefix `3200bce7230ae56e`;
  the app now pins `67e3920a0fa4fa4c`, not measured here;
  legacy shape without a calibration file, so the compiled confidence
  bound applies) on ONNX Runtime 1.23.1, CPU, release build, default
  intra-op threads (2), one untimed warm-up line. Bundle and runtime
  were supplied through local environment paths and are not recorded
  here. Two back-to-back runs at each stage produced identical per-case
  transcripts and decisions; only latency moved. No weights were
  changed and no confidence bound was loosened for any stage.

## Gates (declared before the run)

Chosen in `core/src/bench.rs` for this diagnostic, not product claims:

| gate | bar | this run | pass |
|---|---|---|---|
| canonical coverage on ink cases | at least 0.80 | 10/26 = 0.385 | no |
| hard-negative confident-wrong | 0 | 0 of 14 | yes |
| CPU p95 latency per line | at most 1000 ms | 82.1 ms and 59.1 ms (two runs) | yes |

## Results

Canonical exact 10/26, raw exact 10/26, accepted 10/26, abstained 16/26
(all `LowConfidence`), confident-wrong 0/26, symbol errors 0.

| category | ink | canonical exact | accepted | confident wrong |
|---|---:|---:|---:|---:|
| algebra | 7 | 5 | 5 | 0 |
| precalc | 4 | 2 | 2 | 0 |
| trig | 4 | 2 | 2 | 0 |
| limits | 4 | 0 | 0 | 0 |
| derivatives | 4 | 1 | 1 | 0 |
| integrals | 3 | 0 | 0 | 0 |

By render kind: linear 5/10 exact, built 5/16 exact, cannot 0/3 by
design. Exact lines: `x^3=8`, `x^-1=2` (built superscripts),
`(x+1)/(2)=4` (stacked fraction), `5-3=2`, `5+3=2`, `sqrt(x)=3`,
`exp(x)=1`, `sin(x)=0`, `cos(x)=1`, and the derivative
`((d)/(dx)) (x^(2))=2x` (canonical forms).

Checker agreement among exact reads: 5 agree, 5 disagree. Every
disagreement is checker design, not an oracle error: a lone equation or
bare arithmetic line is context (`Premise`) or unsupported standalone,
never auto-proven. The manual oracles for claim and identity cases were
verified against the checker lanes separately in unit tests
(`calc_manual_oracles_match_checker_where_a_lane_judges`), where every
true claim is proven and every false claim is judged wrong on its
expected canonical text. The one derivative claim read exactly was
judged by its lane in this run.

## Stages (what changed, in order)

| stage | canonical exact | confident wrong | abstained |
|---|---:|---:|---|
| baseline (leading-minus guard only) | 7/26 | 0/26 | 19 (17 low-confidence, 2 guard) |
| + sparse-stroke raster fix | 10/26 | 1/26 | 15 (all low-confidence) |
| + integral glyph realism (diagnostic only) | 10/26 | 0/26 | 16 (all low-confidence) |

At the middle stage the single confident-wrong was `int-definite`,
accepted at high confidence without the thin-space token (`xdx` where
the canonical form separates the integrand from `dx`); the checker
still judged it in its definite lane, but the diagnostic counts any
accepted non-exact text as wrong. The final stage's integral glyph
moved that case just under the bound (minimum probability 0.89), so
it abstains there; no threshold changed. Limits, derivatives and
integrals together went from 0/11 exact at baseline to 1/11 at both
later stages (the derivative above).

## Sparse-stroke raster fix (product)

The grouped-line rasterizer (`core/src/line_input.rs`) drew each
stroke segment by scanning only the pixel box around the segment's
(min-x, min-y) corner. Dense pen strokes (many sampled points) hid the
fault, but a sparse long segment — a fraction bar sampled as two
points, a fast stroke, a drawn integral or root polyline — rendered
as disconnected endpoint discs. On this diagnostic every stacked
fraction bar vanished that way, which is also what produced the
spurious leading minus the guard below refuses: the bar's left disc
sat alone at line start, reading as a minus sign. The scan box now
covers both endpoints inflated by the stroke radius, and the input
format version advanced with the raster change. Unit tests pin a
two-point bar and a two-point diagonal as continuous ink.

App grouping gained the companion tolerance in the same pass
(`core/src/lines.rs`): a dot-sized stroke that overlaps a taller stem
in x now stays with that stem across a float of up to 0.45 times the
stem height, so a hand-dotted i or j is not orphaned into its own
speck line. The diagnostic already lowered its dots, so this change
does not move the numbers above; it is covered by grouping unit tests
instead, including a distant dot that must not pull two lines
together.

Two preprocessing variants were A/B-tested on this set and reverted.
Filling the tensor padding with paper white instead of the compiled
padding value gave 11/26 exact but 3 confident-wrong (2 hard
negatives), so the compiled padding stays. A one-pass fit-to-box
resize in place of the current short-side-then-thumbnail two-pass
gave the same 10/26 with the same single confident-wrong and a worse
limit read, so the two-pass stays. The bundle declares only its
512x256 tensor shape; neither variant earned a contract change on
26 synthetic lines.

## Native-resolution raster (product)

The grouped-line rasterizer now draws at the reader's own 512x256
(input format 3, 8-pixel pad, near-constant 2-pixel pen) instead of
160x64 upscaled afterwards by preprocessing. On a 509-sample held-out
subset of a public real-handwriting set, exact reads through
`line_input::build` rose from 23% to 63%, matching a direct
full-resolution draw of the same strokes. On this synthetic set,
canonical exact rose from 10/26 to 12/26 and abstentions fell from
16 to 12, but two integral lines now pass the confidence bound with
non-canonical transcripts (one of them a hard negative), where the
old raster abstained on both. Pen radius sweeps from 1.0 to 3.0 px
left the real-handwriting accuracy essentially flat and did not
change those two reads; the confidence bound and layout guards are
unchanged, so closing that gap is reader-side work, not a raster
change.

## Failure taxonomy

- **Limits abstain on correct text (blocker).** With bars restored,
  three of four limit lines now decode to exactly the expected raw
  LaTeX (`lim-poly` at 0.76, `lim-frac` at 0.80, `lim-inf` at 0.64
  minimum probability) but stay below the 0.90 bound. `lim-poly-wrong`
  garbles the parenthesised body as braces (0.52). The input sizes
  are small — a wide line's subscript glyphs are a dozen pixels in
  the tensor — but the abstention itself is the reader working as
  configured. Closing this gap needs a reader-side improvement or
  ink closer to real handwriting, not a looser bound.
- **Integrals abstain (blocker).** The definite cases now decode to
  the integral with its bounds and fraction (missing only the
  thin-space token) at 0.89 and 0.83 and abstain. The boundless
  antiderivative still confuses the drawn integral with the integrand
  (reads a leading `5` and braces) at 0.56 and abstains. The drawn
  sign is solid ink now, but it is still a polyline stand-in.
- **Derivatives mostly abstain.** `der-poly` reads exactly at 0.96.
  Its wrong twin abstains at 0.60 reading the power unbraced;
  `der-sin` reads the operator correctly but ends in braces (0.52);
  `der-prime` reads correctly at 0.88, just under the bound.
- **Safe hard negatives.** Every wrong twin abstained or was read
  exactly as written (for example `5+3=2` and `x^-1=2`), so twins are
  not being merged; the failure mode is abstention, plus the one
  middle-stage spacing-token acceptance noted above.
- **Near-bound correct abstentions.** `alg-frac-slash` (0.89) and
  `pre-log2` (0.89) read essentially correct text just under the raw
  0.90 bound, and `alg-square` (0.69), `pre-ln` (0.83) read correct
  text further under it. Note `alg-frac-slash` would still have missed
  canonical-exact if accepted: it reads a slash spelling (`x/2=3`)
  against the expected fraction form. That case now expects `x/2=3`,
  the slash its ink draws (see "Scoring contract" below).

## Scoring contract

The figures above were scored under the first contract. Three fixes
since then stop a right read from counting as a misread; none of them
changes a gate bar or the confidence bound:

- `alg-frac-slash` draws `x/2=3` with a slash, so it now expects
  `x/2=3`, not the stacked-fraction spelling `\frac{x}{2}=3`.
- A read that differs only in spaces is exact when the checker gives
  both spellings the same state (see Method). Under the first contract
  `int_0^1 xdx=1` counted as a confident-wrong read of a hard negative
  even though the checker judged it exactly as it judges `int_0^1 x dx=1`.
- Translation now spells a raised prime (`f^{\prime}(x)`) as `f'(x)`,
  which is how `der-prime` expects it. It was `f^(')(x)` before.

Re-scored on 2026-12-15 with the same cases, the pinned v2.1 bundle is
still **NO-GO** on coverage. Its `int_0^1 xdx=1` read of the hard
negative now counts as exact. Its one remaining confident-wrong read is
a real misread: the integral sign read as `5`. Two retrained
candidates had failed only on these spellings, and both now pass every
gate: 25/26 and 26/26 exact, with 0 confident-wrong reads on the 14
hard negatives. That result covers generated ink only. On real
handwriting, the 26/26 candidate accepts more misreads than the 25/26
one, so this result alone does not adopt either.

## Blockers, in order

1. Coverage: 10/26 exact against a 0.80 bar. Limits are 0/4 exact
   and integrals 0/3 exact, mostly on text that now decodes correctly
   but below the confidence bound. No Calc I qualification is possible
   until limit subscripts, derivative operators and integral layouts
   are read confidently — on ink closer to real handwriting than this
   pen.
2. Synthetic-symbol fidelity: the drawn integral in the boundless
   case is still not recognised as an integral. A licensed
   real-handwriting set (recorded beside its samples, weights kept out
   of Git) is needed to tell ink limits from recognizer limits.
3. Not measured: tablet latency and the Android runtime path. Desktop
   CPU p95 (59–82 ms across the two final runs) says nothing about
   the target tablet.

Revisit when a new bundle or ink set, run through this same runner,
clears all three gates — in particular zero hard-negative
confident-wrong reads — and when a device lane is authorized for
tablet latency.

## Leading-minus guard

The ONNX reader carries a refuse-only layout guard (blocker 2 in the
earlier revision of this diagnostic; `core/src/reader_onnx.rs`,
`Why::UnsupportedLeadingMinus`) for a transcript that opens with a
minus before a stacked fraction while the ink's leftmost stroke is
the fraction bar itself. It fires only when every part of the
conflict is present, runs only after the confidence gate has
accepted the line, and never edits the transcript, so its worst
failure is a grey line.

With bars rendering as bars, both diagnostic lines that once
triggered it now decode correctly with no minus at all
(`alg-frac-stack` at 0.97, `der-poly` at 0.96), and no case on this
set abstains through the guard. It stays as cheap insurance for real
ink where a bar end could still merge into a minus-like stroke.
Unit tests replay the two diagnostic transcripts over the exact
diagnostic ink, plus a genuine separate minus stroke, a minus
without a fraction, a fraction without a minus, and inconclusive
geometry.

## Agreeing readings (runner-up alternatives)

The greedy decode now records, at every step, the runner-up token and its
probability. From contested positions the reader builds a small bounded
set of plausible alternative transcripts (at most four per line): forced
runner-up continuations that re-decode the suffix after one contested
token (seed runner-up at least 0.04, at most three seeds), plus
single-token substitutions where the runner-up reached 0.03. A sure read
carries these to core, which shows a line right or wrong only when the
main reading and every alternative get the same checker verdict; a
contested line stays grey. The main greedy read, its confidence gate and
this qualification's per-case results are unchanged by construction, and
re-running this diagnostic after the change gave the same 10/26 canonical
exact and 0 confident wrong, case for case.

Measured locally on a public held-out real-handwriting test set (7,644
samples, full-resolution input, formatting-only differences removed),
over sure reads that reached the checker (2,023 reads, of which 228 were
misreads): the true label was among a misread line's alternatives for
39 of 228 misreads (17.1%, so those lines would go grey instead of
showing the main read's verdict), and 335 of 1,795 correct sure reads
(18.7%) gained at least one alternative — the worst-case share that
could lose a verdict to disagreement. Stricter floors catch fewer
misreads; looser floors gain alternatives on far more correct reads.

## Reproduce

Set `SMARTNOTES_ONNX_BUNDLE` to a verified local bundle directory and
`SMARTNOTES_ONNX_LIBRARY` to the pinned ONNX Runtime 1.23.1 library when
the loader cannot find it, then:

```sh
cargo run --release -p smartnotes-onnx-reader --bin calcqual -- /tmp/calcqual-report.json [NEATEN]
```

Pass an optional `NEATEN` level (`0` to `3`, default `0`) to neaten each
generated stroke before reading, matching the Writing setting ("Neaten
handwriting", Medium by default). Write the report outside the repository. The JSON report carries
per-case raw and canonical text, reasons, probabilities, checker
states, and latencies; the stdout summary prints the aggregates and
the gate verdict. No network, credentials, device, or training data
are involved.

## Re-run on current main (2026-12-12, issue #51)

Re-measured with the same runner and the pinned v2.1 bundle
(`docs/reader-qualification.md` records the bundle manifest, the
owner ruling on it, and the scoped real-ink results):

| Metric | Result | Gate |
| --- | --- | --- |
| Canonical exact | 12/26 = 46.2% (Wilson 95% 28.8–64.5%) | at least 0.80: fail |
| Accepted | 14/26 | reported |
| Confident-wrong | 2 (one wrong twin, one hard negative) | 0: fail |
| Hard negatives exact | 2/3 (scribble read confidently) | 3/3: fail |
| Latency (desktop CPU) | mean 34.5 ms, p50 34.8 ms, p95 66.2 ms, max 89.7 ms | p95 at most 1000 ms: pass |

Verdict unchanged: **NO-GO** for Calc I standalone claims. The numbers
above supersede the stage table's final row for current main only; the
historical stages stand as recorded.
