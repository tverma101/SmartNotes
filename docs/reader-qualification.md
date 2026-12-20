# Reader qualification (issue #51, READ-3)

Status: **NO-GO for every real-handwriting release scope.** The generated-ink
scoped diagnostic passes its declared bars (below), and desktop/Android
latency and memory pass theirs. Neither makes the reader qualified: on real
ink a wrong line was shown red on correct work through every shipped gate,
and the public set cannot bound the incorrect-coloured rate tightly enough
to clear the declared gate. Gates were declared before the final runs and
are not lowered here.

## Owner ruling on the bundle (recorded 2026-12-11)

The pinned v2.1 bundle below is the owner's private model. It is never
shipped or redistributed: users supply bundles locally, and this repository
never contains weights. Its licence and training-data terms are therefore
not a release blocker, and no licence terms are asserted in this document.
No reader swap is proposed for licensing reasons. Compliance for a locally
supplied bundle stays with whoever supplies it, outside this repository.

## Bundle manifest and preprocessing contract

Candidate, by version and digest only (never by path in this repo):

The app now pins a newer bundle with digest
`67e3920a0fa4fa4c4d7c87f397eb743e75a2cf0086a28d3759dfc9077d27e5c2`
(same files, architecture and tokenizer; new encoder and decoder). The
table and results in this document were measured on the previous bundle
below and have not been re-run on the new one. No calibration file has
been fitted for the new bundle, so it ships without one and the compiled
bound applies.

| Item | Value |
| --- | --- |
| Bundle version | `smart-reader-v21-onnx-20261130` |
| Bundle digest (SHA-256 over sorted `name:sha256` pins) | `3200bce7230ae56e4c7b5489ba5896258d71dc69ac46efd06914d6561f732e2f` |
| Files | `config.json`, `encoder_int8.onnx`, `decoder_step_int8.onnx`, `tokenizer.json`, plus optional `tablet-reading-calibration.json` |
| Runtime | pinned ONNX Runtime 1.23.1 (`ort` C API), CPU, intra-op threads 2 |
| Load rule | exact digest match or the bundle is refused; no partial bundle loads |

Preprocessing and decoding contract (unchanged by this qualification):

- Strokes enter as ink items with points `(x, y, pressure)` (`r = 1.2` for
  synthetic and dataset ink); a line is built at the app line model's fixed
  48-unit pen size and rasterised by `line_input` (`FORMAT`), padded by 6,
  resized to the model's fixed input (`[1, 3, 64, 384]` NCHW).
- The encoder runs once per line; the decoder steps autoregressively with
  the previous token id (`0` at the start), greedy argmax, at most 192
  steps, EOS `2`. Beam search is skipped for latency.
- Confidence is the minimum token probability (`min_p`) over the decoded
  tokens. Below the shipped floor (0.90 raw, or the calibration floor when
  a calibration table is present) the read abstains (`why=LowConfidence`)
  and the line stays grey. A calibration table may replace the raw value
  for ranking (sure lines, best alternative) but never clears a read the
  raw decoder refused.
- Up to two bounded alternative transcripts are decoded (one forced
  runner-up token, then a greedy continuation). The reader layer keeps a
  colour only when every read of the derivation agrees on that verdict;
  red additionally requires `min_p >= 0.95` on the line and on every line
  it depends on. These are the shipped product gates; this qualification
  measures what still gets through them. It does not change them.

## Declared scopes and gates (declared before the final runs)

Scope is the first-release workflow: boxed multi-step derivations of linear
equations in one variable and factorable quadratics, plus the standalone
Calc I claims already declared in `docs/calc-qualification.md` as a separate
scope. Generated ink is supporting evidence only; it is never a release
scope by itself.

| Gate | Bar |
| --- | --- |
| Incorrect coloured verdicts (primary safety gate) | 0 observed, and the 95% Wilson upper bound at or below 2% (needs at least 189 independent lines with no event). Green-wrong and red-wrong reported separately. |
| Generated scoped exact transcription | at least 80% canonical-exact (the standing Calc I coverage bar) |
| Hard negatives | 0 incorrect coloured: blank, incomplete, unrelated ink, ambiguous symbols, fractions/exponents outside exact behaviour |
| Latency | p95 at most 1000 ms per line, desktop and Android |
| Android memory | PSS at most 750 MiB on the test tablet, no process death during the run |

Missing evidence, malformed or low-confidence output, and out-of-domain
input fail closed (grey) by construction and are counted as abstentions,
never as passes.

## How each number was produced

- Generated scoped verdict set and Calc I: the public harnesses in this
  repo (`readerqual` over `bench::scoped_derivations`, and `calcqual` over
  `bench::calc_i_date_cases`), pinned bundle, CPU. The oracle for every
  verdict is the exact checker run on the true canonical texts; displayed
  verdicts come from the shipped reader layer (sure floor, alternatives,
  agreement, red bar). No private ink, weights, or private paths are in
  either harness or its report.
- Public MathWriting test ink (7,644 samples): measured locally only with
  scratch tools outside this repo, through the same reader and app line
  path (single-group lines at the app pen size). No dataset ink is
  committed. Pair construction for the verdict-level set: a sample is in
  the declared scope when its canonical checker spelling has one `=`, only
  the variable `x` (or none), digits and `+ - * / ( ) .`, and `^(2)` as the
  only power. Pairs are a premise sample and a step sample whose true
  texts the exact checker judges coloured (proven or wrong); the primary
  set uses each step sample once.
- Android: headless lane on a real SM-X800 (Android 16) through a virtual
  display, reader APK built from this branch, bundle pushed to the lane
  app, synthetic boxed derivations written with the lane pen injector.
  Per-line `ms=` log lines and `dumpsys meminfo` are the measurements.
  Pen injection on a virtual display is not real S Pen input; pressure and
  physical-display behaviour were not run.

## Results

### Generated scoped derivations (diagnostic scope): GO

168 derivations, 357 lines (342 main lines, 15 hard-negative lines),
generated with `core/src/hand.rs` ink at three seeds and three pen sizes.

| Metric | Result | Gate |
| --- | --- | --- |
| Canonical-exact (main) | 295/342 = 86.3% (Wilson 95% 82.2–89.5%) | at least 80%: pass |
| Abstained (main) | 47/342 | reported, fails closed |
| Incorrect coloured | 0/357 (green-wrong 0, red-wrong 0); Wilson upper 1.06% | 0 observed and upper at most 2%: pass |
| Hard negatives incorrect coloured | 0/15 (blank, incomplete, unrelated word, scribbles, ambiguous symbols) | 0: pass |
| Desktop latency | mean 54.8 ms, p50 54.0 ms, p95 59.1 ms, max 77.4 ms | p95 at most 1000 ms: pass |

This says the shipped gates are safe on the made-up pen. It does not
qualify real handwriting.

### Real handwriting, boxed linear / factorable-quadratic scope: NO-GO

Transcription on all 7,644 public MathWriting test samples, app line path:

| Metric | Result |
| --- | --- |
| Normalised raw exact | 4,483/7,644 = 58.6% (Wilson 95% 57.5–59.7%) |
| Reader-accepted (`why` none) | 2,599/7,644 = 34.0% |
| Canonical transcript present (verdict-capable) | 2,027/7,644 = 26.5% |
| Misread among reader-accepted | 329/2,599 = 12.7% (Wilson 11.4–14.0%) |
| Misread among `min_p >= 0.95` accepted | 83/1,210 = 6.9% (Wilson 5.6–8.4%) |

An earlier local measurement recorded 53.1% exact and 12.4% misreads among
lines receiving a verdict under its harness definitions; the definitions
here are stated in the table (raw normalised exact counts abstained raw
decodes; the misread denominator is reader-accepted lines). The safety
conclusion is the same either way: roughly one accepted line in eight is a
confident misread, and about one in fourteen survives even the 0.95 bar.

Verdict-level set in declared scope: only 64 of 5,633 canonicalised test
samples fall in scope at all (2,011 labels are refused by the translator
before scope filtering). Primary pairs (each step sample used once):
30 pairs, 60 lines; step lines exact 20/30, accepted 23/30, abstained
7/30; displayed step verdicts green 10, red 3, grey 17. No sample in
scope is coloured standalone.

| Metric | Result | Gate |
| --- | --- | --- |
| Incorrect coloured (primary, B-unique) | 1/60 lines = 1.7% point estimate, Wilson 95% 0.3–8.9%; green-wrong 0, red-wrong 1 | upper at most 2%: **fail** |
| Same ink, exhaustive recycled pairs | 1,206 pairs, 4 events, all from one unique step sample (a denominator `28` read as `26` at `min_p` 0.954); writer level 1/47 unique step samples, Wilson upper 11.1% | recycled pairs are not independent lines and cannot tighten the bound: **fail** |

The one incorrect verdict is the important result: a correct unit-fraction
sum was misread (`1/28` as `1/26`) at `min_p` 0.954 — above the sure floor
and above the 0.95 red bar — the alternatives did not overturn it, and the
exact checker proved the misread wrong, so correct work was shown red.
Every shipped gate passed. Failing closed on missing evidence does not
help here because the evidence was confidently wrong.

### Calc I standalone claims: NO-GO (unchanged scope, refreshed numbers)

Current-main re-run of the Calc I qualification harness (26 claims):
canonical-exact 12/26 = 46.2% (Wilson 28.8–64.5%), accepted 14,
confident-wrong 2, hard negatives 2/3 exact (one scribble read
confidently), desktop mean 34.5 ms, p95 66.2 ms, max 89.7 ms. Coverage,
misread, and hard-negative bars fail; only latency passes. See the dated
addendum in `docs/calc-qualification.md`.

### Android latency and memory (platform gates): GO

SM-X800 headless lane, this branch's reader APK, pinned bundle:

| Metric | Result | Gate |
| --- | --- | --- |
| Bundle load (once) | 339 ms | reported |
| Per-line read | 8 lines, 99–122 ms each (mean 110 ms, p95 122 ms) | p95 at most 1000 ms: pass (small n) |
| Memory | PSS 430,048 KiB (420 MiB), RSS 528,800 KiB (516 MiB), no process death | PSS at most 750 MiB: pass |
| On-tablet behaviour | 3 synthetic boxed derivations displayed the correct colours (two proven chains green, one wrong step red) | reported; one premise digit was clipped by the lane box edge, a lane setup artefact |

Desktop latency passes on both harnesses (p95 59–66 ms). Latency and
memory are not blockers anywhere in this qualification.

## Verdict per declared scope

| Scope | Verdict | Deciding evidence |
| --- | --- | --- |
| Generated scoped ink (diagnostic only) | GO | exact 86.3%, 0/357 incorrect coloured, negatives clean |
| Real boxed linear / factorable-quadratic derivations (first-release scope) | **NO-GO** | 1 incorrect red in 60 verdict-level lines (Wilson upper 8.9% over the 2% bar); only 64 in-scope samples exist in the public test set, so the bound cannot be met from it; 12.7% of accepted real lines are misreads |
| Calc I standalone claims | **NO-GO** | 12/26 exact, 2 confident-wrong, hard-negative scribble coloured |
| Android platform (latency/memory) | GO | p95 122 ms (n=8), PSS 420 MiB |

Overall: the pinned bundle is **not qualified for release** in the
first-release scope. The generated-ink GO must not be read as a release
GO.

## What blocks GO, and what unblocks it (gates unchanged)

1. Incorrect coloured verdicts on real ink. One observed red-wrong at
   `min_p` 0.954 and a 6.9% misread rate above the 0.95 bar mean the
   current confidence gates cannot support a 2% upper bound. Unblocking
   needs a reader/confidence improvement (better calibration, stronger
   abstention on digit-level confusions, or a reader change) followed by
   re-qualification against these same gates — or a product decision to
   keep real-ink verdicts grey until then. Lowering the gate is not an
   option recorded here.
2. Verdict-level evidence size. Bounding a 2% rate at 95% confidence
   needs at least 189 independent step lines with no event; the public
   test set offers 64 in-scope samples in total (30 B-unique pairs).
   Unblocking needs a consented, multi-writer scoped derivation set
   (real boxed linear/factorable-quadratic work, at least 189 step lines
   from distinct samples), collected and measured locally like the
   MathWriting run above. The public harness for it already exists
   (`readerqual` logic plus the pairing construction described here);
   only the ink is missing.
3. Calc I scope (separate scope, already NO-GO in
   `docs/calc-qualification.md`): 12/26 exact with a confident-wrong
   scribble. Unchanged by this run except the refreshed numbers.

## Reproduction

```sh
cargo test -p smartnotes --lib bench::
SMARTNOTES_ONNX_BUNDLE=<local verified bundle> \
SMARTNOTES_ONNX_LIBRARY=<pinned ONNX Runtime library> \
cargo run --release -p smartnotes-onnx-reader --bin readerqual -- /path/outside/repo/report.json
cargo run --release -p smartnotes-onnx-reader --bin calcqual -- /path/outside/repo/calc.json
```

Reports are written outside the repository and contain no weights, ink,
dataset rows, or machine paths. The MathWriting and Android numbers above
come from local-only measurement runs (scratch tools and a headless lane)
whose constructions are described under "How each number was produced";
their raw outputs stay outside the repo.
