# Reader evaluation: two offline candidates

Status: **stop for now**. Neither candidate can be integrated into the
fail-closed `LineReader` path without a new confidence mechanism, and the
Android latency/runtime path is not established for either.

This was a screening pass, not an accuracy claim about real handwriting.

## Method

- Six generated fixtures from `bench::generated()` (`add-six`,
  `divide-three`, `parentheses`, `square`, `minus`, `plain-sum`), each a fixed
  512×256 black-on-white line.
- Each candidate ran locally on an Apple-silicon Mac, CPU only, in a temporary
  Python 3.12 environment outside the repository. Model files stayed in
  out-of-Git caches and were not committed.
- One setup attempt per candidate, both inside the 60-minute cap. No training,
  fine-tuning, device lane, cloud account or network call during inference.
- Raw exact means the candidate's string matched the fixture transcript
  byte-for-byte. Mapped exact applies only syntax normalization: Unicode
  minus/hyphen equivalence, `²` ↔ `^2`, and `x^{2}` → `x^2`. No mathematical
  correction was applied.

## Candidates

| | PP-FormulaNet_plus-S | Falcon-OCR ONNX int8 |
|---|---|---|
| Source | [PaddleOCR model card](https://huggingface.co/PaddlePaddle/PP-FormulaNet_plus-S) | [ONNX export](https://huggingface.co/lemonteaa/falcon-ocr-onnx-int8), base [Falcon-OCR](https://huggingface.co/tiiuae/Falcon-OCR) |
| License | Apache-2.0 | Apache-2.0 (derived export; upstream Apache-2.0) |
| Model size | 251 MiB on disk (248 MB card) | 338 MiB on disk (five files; ~355 MB card) |
| Runtime tested | PaddlePaddle 3.3.1 + PaddleOCR 3.8.0, Python | onnxruntime 1.32.0, numpy, Pillow, Python |
| Android feasibility | Not shown. Python/Paddle inference only in this pass; Paddle Lite / JNI path unverified. | ONNX Runtime has an Android package; Rust would need an ONNX Runtime binding or JNI. |
| Rust/FFI risk | High: no Rust binding; C++/JNI adapter and model conversion required. | Medium: standard ONNX graphs, but a new native runtime dependency and tokenizer loop are required. |
| Confidence/rejection | None exposed; text only. | None exposed; argmax text only. |
| Raw exact | 4/6 | 4/6 |
| Mapped exact | 6/6 | 6/6 |
| Warm latency, this Mac | 0.26–0.51 s/line (mean 0.32 s) | 4.15–6.96 s/line (mean 5.26 s) |
| Maintenance | Active PaddleOCR project; Paddle runtime coupling. | Small community export; pure ONNX reference script is simple to audit. |

## Exact outputs

PP-FormulaNet_plus-S:

| fixture | expected | output | raw | mapped |
|---|---|---|---|---|
| add-six | `2x+6=14` | `2x+6=14` | yes | yes |
| divide-three | `3x=9` | `3x=9` | yes | yes |
| parentheses | `2(x+1)=8` | `2(x+1)=8` | yes | yes |
| square | `x²=4` | `x^{2}=4` | no | yes |
| minus | `5−3=2` | `5-3=2` | no | yes |
| plain-sum | `7+2=9` | `7+2=9` | yes | yes |

Falcon-OCR ONNX int8:

| fixture | expected | output | raw | mapped |
|---|---|---|---|---|
| add-six | `2x+6=14` | `2x+6=14` | yes | yes |
| divide-three | `3x=9` | `3x=9` | yes | yes |
| parentheses | `2(x+1)=8` | `2(x+1)=8` | yes | yes |
| square | `x²=4` | `x^2 = 4` | no | yes |
| minus | `5−3=2` | `5-3=2` | no | yes |
| plain-sum | `7+2=9` | `7+2=9` | yes | yes |

Both candidates returned text for all six lines; neither rejected or labelled
an unsure line. Their 6/6 mapped result therefore measures only easy generated
fixtures and says nothing about calibration, real handwriting, or a rejection
rate. No accuracy percentage beyond these counts is claimed.

## Setup record

- Falcon: installed Python 3.12, onnxruntime, numpy and Pillow; downloaded the
  five ONNX/vocab/template files (338 MiB) and ran the reference inference
  script. One line took 11.5 s including model load; warm lines took 4.15–6.96 s.
- PP-FormulaNet: installed Python 3.12, PaddlePaddle 3.3.1 and PaddleOCR 3.8.0;
  two missing runtime dependencies (`tokenizers`, `ftfy`) were installed after
  clear import errors. The 251 MiB model cache was created outside the
  repository. Warm lines took 0.26–0.51 s.
- Both attempts completed well inside the 60-minute cap. No candidate was
  blocked by setup cost.

## Decision

Do not integrate either candidate now:

- **Fail-closed contract:** both return only argmax text. A reader that cannot
  say “unsure” cannot be wired to the checker without inventing confidence.
  Adding a calibrated wrapper is a new design slice, not a drop-in.
- **On-device latency:** Falcon is far too slow on desktop CPU, and PP's tested
  runtime has no established Android packaging. Desktop numbers are not tablet
  proof for either.
- **Evidence limits:** the six generated lines are too easy to separate the
  candidates; a 6/6 mapped result is a harness check, not recognition quality.

Revisit only when one of these is true:

1. A candidate exposes calibrated per-line confidence and an offline Android
   runtime path, with a measured p95 latency budget on a real tablet.
2. A device lane is authorized to measure these same two candidates on the
   target hardware with a public, licensed fixture set.

Next small slices if revisited, in order:

- A device-latency and FFI spike for one candidate, sized to one line and one
  generated fixture.
- A confidence/calibration probe on public licensed handwriting data, keeping
  weights and results out of Git.
- A rejection policy that maps candidate confidence to the existing
  `Read::unsure` / `Read::unreadable` contract before any checker wiring.
