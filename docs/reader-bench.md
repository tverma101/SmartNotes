# Reader benchmark

`readbench` measures a handwriting reader before one is integrated with the
app. It runs on generated ink only, never on real notes, and does not download,
train or promote a model.

```sh
cargo run -p smartnotes --bin readbench -- /tmp/smartnotes-readbench.json
```

The output path is required so results land outside the repository. The first
run uses `fixture-perfect`, a deterministic reader that returns each fixture's
known transcript. It proves the scoring and rejection accounting; it is not an
accuracy claim about any real recognizer.

## Fixtures

`bench::generated()` writes six short lines with the made-up pen in
`core/src/hand.rs`:

| name | transcript |
|---|---|
| add-six | `2x+6=14` |
| divide-three | `3x=9` |
| parentheses | `2(x+1)=8` |
| square | `x²=4` |
| minus | `5−3=2` |
| plain-sum | `7+2=9` |

Each fixture is one grouped line converted by `line_input::build`, the same
input a reader receives in the app. The generator is deterministic: the same
text and seed produce the same ink. No external samples are committed. READ-2
may add publicly licensed samples from an out-of-Git cache, with source and
license recorded beside them.

## Report

The JSON report contains per-sample results and aggregates:

- `exact_accuracy` — exactly accepted transcripts divided by all samples.
- `rejected` — samples with no usable transcript.
- `calibration` — confident correct, confident wrong, unsure, and malformed
  counts, kept separate from exact accuracy.
- `symbol_errors` — character edits for accepted transcripts. Rejected lines
  do not contribute a fake zero edit distance.
- `mean_latency_nanos` — measured per run. Latency varies; scoring does not.
- `peak_memory_bytes` — `null` when the platform has no portable measurement.

An unsure or malformed line is never counted as exact. The harness does not
decide that a transcript is mathematically correct; that remains the exact
checker's job.

Benchmark scoring counts a reader's main read only, so the aggregates above
are unchanged by alternatives. In the app a sure read may also carry
plausible alternative transcripts, and a line is marked only when the main
reading and every alternative get the same checker verdict; see the
agreement check in [checking.md](checking.md).

For the pinned bundle over generated Calc I ink (fractions, trig, limits,
derivatives, integrals, with manually authored oracles and a pass bar),
see [calc-qualification.md](calc-qualification.md).
