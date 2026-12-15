# Backend

Each note is saved to its own file in the app's private folder after you stop
writing. For handwritten math in a question box, checking has three parts.

1. **Reading.** With a compatible reader configured, the model reads settled
   lines locally and supplies a transcript and confidence.
2. **Checking.** The exact checker in `core` judges supported transcripts and
   attaches exact evidence when it proves a step wrong. Uncertain and
   unsupported lines stay grey.
3. **Hints.** The local feedback shows the checker evidence. With an optional
   provider, the writer can explicitly request an online explanation.

The rules for what may be marked, and who decides, are in
[checking.md](checking.md).

## Reader wiring (experimental)

The desktop shell can hand settled handwriting to a local reader program
you supply. It is off unless you opt in, and it exists only on Unix.

The ordinary Android build has no reader and no claim is made for one. A
test-only `reader-fixture` feature builds the same shell transport around a
deterministic worker over generated ink; it is not a model, is not in the
ordinary APK, and exists so the Android transport can be exercised without one.

### The bundled line reader (experimental, opt-in)

One pinned offline handwriting-to-LaTeX line-reader bundle — INT8 encoder
plus step decoder, 512x256 input, 710-token vocabulary — can run in-process
through ONNX Runtime 1.23.1, loaded dynamically. Supply the model files
locally. `core` verifies the bundle manifest
against compiled-in SHA-256 digests, and anything else means no reader, so
lines stay grey. A transcript marks a line only when greedy decoding reaches
end-of-sequence, every emitted token (the stop token included) clears the
confidence bound, and no unknown or special token was emitted; unsure stays
grey, and the exact checker alone decides right or wrong. The confidence
bound is the bundle's calibration threshold when a calibration file for
this exact bundle digest is supplied, otherwise a compiled-in bound. A
carried calibration file must additionally match its own compiled-in
digest pin and be listed in the bundle manifest at that digest, and no
file-supplied threshold can lower the gate below the compiled bound. A
runtime-reported output tensor is copied only after its element type,
shape and element count match exactly what the reader asked for; any
mismatch fails closed to grey. A failed bundle load retries on later
batches with bounded backoff (immediately when the configured bundle
changes), and new ink cancels a stale decode between steps.

For the desktop build, set the local paths below and run the desktop binary
with the opt-in feature.

```sh
cargo run --release --locked -p smartnotes-desktop --features onnx-reader --bin desktop
```

- `SMARTNOTES_ONNX_BUNDLE`: directory holding the bundle files.
- `SMARTNOTES_ONNX_LIBRARY`: path to the ONNX Runtime 1.23.1 shared library.
- `SMARTNOTES_ONNX_CALIBRATION`: optional calibration file for this bundle
  (its digest must match the compiled-in calibration pin).
- `SMARTNOTES_ONNX_THREADS`: optional intra-op thread count (default 2,
  clamped 1 to 8).

Android opt-in: `SMARTNOTES_ONNX_READER=1 ./android/build.sh` downloads the
pinned ONNX Runtime 1.23.1 AAR (SHA-256 checked, cached outside the repo),
packages its `libonnxruntime.so`, and builds with the non-default
`onnx-reader` feature; the ordinary build is unchanged. Push a bundle with
`android/push-reader.sh <bundle-dir> [package]` into the app's external
files `reader/` folder. On launch the app hands both folders to core,
which stages the import beside the installed bundle, verifies the staged
copy against the pinned digests and manifest, and only then swaps it
into internal storage, so a partial, corrupt or foreign import is refused
whole and the last working bundle stays installed; completing or fixing
the push and relaunching still imports it, and notes beside the bundle
are never touched. Provisioning is serialized in core, so overlapping
launches queue instead of sharing staging paths. An offered path that
resolves onto the installed, staging or set-aside bundle (by symlink,
`..` or nesting) is refused before anything is touched, and bundle
files past their byte caps are refused before and during staging and
loading, so an oversized push cannot exhaust storage or memory. If
recovery cannot finish validating a set-aside bundle, that bundle is
preserved untouched for the next launch rather than swept. Sessions
load lazily on the first read. With no
working bundle installed, an absent or refused import keeps every line
grey and says so on the AI page. Sessions are created once and reused, inference runs off
the UI thread, and an idle app still draws nothing.

Android packed reader: `SMARTNOTES_READER_BUNDLE=<bundle-dir>
./android/build.sh` does the same build with the bundle inside the APK
(`assets/reader/`, about 28 MB more), so a fresh install reads handwriting
with nothing to push. On launch the app unpacks it to a staging folder
unless the installed bundle already has the same manifest, and core verifies
and installs it like any other offer; a pushed bundle still comes first. It
is for a copy on your own tablet: a Play bundle refuses the option, and so
does a build with a download address. Where nothing can be downloaded,
Settings → SmartNotes AI turns reading off and on and has no delete row.

What the reader read is logged only by test builds: a debuggable one, or one
with its own `SMARTNOTES_APP_ID`.

Android opt-in download: a build with `SMARTNOTES_READER_URL=<base>` baked
in (and the `onnx-reader` feature) offers **Download reader** in Settings →
SmartNotes AI. Tapping it downloads the bundle files from `<base>` on a
background thread (https only; redirects refused) into staging, and core
then verifies every file against the same pinned digests and manifest
before swapping it in, so a partial or corrupt download changes nothing
and a working reader stays installed. The downloaded reader can be turned
off or deleted from the same page, and downloaded again later. A plain
`http://127.0.0.1` base is accepted only when the build also sets
`SMARTNOTES_READER_ALLOW_LOOPBACK_HTTP=1`, which release bundles refuse;
that combination exists for lane builds against a local server. Ink never
leaves the device either way; the download only fetches the bundle.

Opt in with these environment variables:

- `SMARTNOTES_READER_COMMAND`: an absolute path to an executable file. It
  runs as an ordinary child process with your privileges, so point it only
  at a program you trust completely.
- `SMARTNOTES_READER_SCRIPT`: optional. An absolute path to one script
  file, passed as a single argument to the command.
- `SMARTNOTES_READER_FORMAT`: optional. `plain` (the default) declares a
  reader's text as already in checker notation; `latex` declares recognized
  math notation whose spacing between digits is only formatting. The
  declared vocabulary translates exactly to the typed spelling its checker
  lane reads: `\frac`/`\dfrac` and `\sqrt` (with a bracketed index spelled
  `sqrt[n](...)`), braced and one-token unbraced exponents and subscripts
  (a following digit refuses the line), `\int` bounds as `int_lo^hi`,
  `\lim` subscripts as `lim_{x->a}` including a one-sided `^+`/`^-`,
  `\sum` scripts as `sum_{n=a}^{b}`, `\frac{d}{dx}` as the derivative
  operator, `\sin`/`\cos`/`\tan`/`\sec`/`\csc`/`\cot` (a power before the
  argument belongs to the function, and `^{-1}` on the first three is the
  inverse name), `\ln`, `\log_{b}` as `log_(b)`, `\exp`, `\infty` as
  `inf`, `\pi` and other Greek letters spelled out, relations
  (`\cdot`/`\times`, `\div`, `\le`/`\leq`, `\ge`/`\geq`, `\ne`/`\neq`,
  `\approx`, `\to`), `\left`/`\right` brackets including `[...]`,
  absolute value bars and `\lvert`/`\rvert`, degree signs (`^\circ`,
  `\degree`), primes (`'`, `\prime`, and raised `^{\prime}` as `'`),
  spacing (`\,`, `\;`, `\!`, `\quad`) as one space, word-only
  `\mathrm`/`\operatorname`/`\text` wrappers spelled as their bare
  contents (a wrapper holding only `or` or `and` gets spaces around it,
  since a reader cannot write them; checker syntax inside a wrapper
  refuses), and `\begin{array}` rows with `&` as one space and `\\`
  spelled `;`. Commands with no checker lane yet (`\prod`, `\binom`,
  `\partial`, `\iint`, Greek variables) keep that
  honest spelling, which the checker refuses, so those lines stay grey.
  `\pm` becomes `±`, which the checker judges on both signed readings,
  and `\sqrt[3]{8}` spells `sqrt[3](8)`, the exact cube root of a perfect
  power (the same verdict as `8^(1/3)`). A plain mixed number such as
  `2 1/2` keeps its spacing and reads as `5/2`; a letter before a
  fraction is not a whole part. Anything ambiguous refuses the whole line
  instead: a bare function argument the next token would extend
  (`\sin x^2`, `\sin 2x`), digits run together where LaTeX binds one
  token, an integer written against a braced `\frac` (that form cannot be
  told from a product; a script after a fraction instead groups the whole
  fraction, and `\frac{\sin(x)}{x}` spells `sin(x)/x`), an unknown
  command, a stray or unbalanced brace, an unbalanced `array`
  environment, a third script after `\int`/`\sum` bounds, a wrapper
  holding checker syntax, a line over 4096 bytes, nesting over 64
  groups deep, or a command without an explicit argument. The line
  then stays grey. The transport declares the format
  once and `core` translates every line in the batch with it; a reply row
  carries no notation of its own, so shells cannot read the same transcript
  differently. Any other value disables the reader.

No weights are in this repo. The reader is your own local program and model;
this pilot only wires it to generated and handwritten lines so its output
can be checked. Passing the smoke test is not a qualification of any model.

The protocol is one line of JSON each way over the child's stdin and
stdout. A request is `{"image_paths": ["...", ...]}` followed by a newline,
naming up to 32 temporary binary PGM images, one per grouped line of
editable ink in a settled question. A reply is one line,
`{"status": "ok", "results": [...]}`, with one row per image. A row counts
as read only when it has
`{"status": "ok", "text": "...", "symbol_confidence_available": true, "uncertain_spans": []}`.
Anything else, a failure, a timeout or an oversized frame leaves the line
grey. A row may also carry `"alternatives": ["...", ...]`, plausible
alternative transcripts in the same declared format; core keeps at most
four and shows a verdict only when the main reading and every alternative
agree in the checker (see the checking contract). A malformed
`alternatives` field — not an array of short, single-line strings — fails
the whole row closed. A row may also carry `"min_prob"`, a number between
0 and 1 giving the read's minimum token probability: core demands a
declared strength at or above its red threshold before a wrong line may
show red, so a row without it can prove green but never red. A malformed
`min_prob` fails the whole row closed. A reader returns text and confidence, never a verdict: only a
confident transcript reaches the exact checker in `core`. SmartNotes makes
no network requests for this feature, but it does not sandbox the child.
Use only a trusted program that runs entirely offline.

## Desktop PDF files (experimental)

On macOS and Linux the desktop shell can open a local PDF and save an
annotated worksheet as a PDF. Page rendering is local: it uses Poppler's
`pdfinfo` and `pdftoppm`, which must be on `PATH`. Linux CI installs
`poppler-utils`; macOS users can install Poppler with their package manager.
Linux also needs a running `xdg-desktop-portal` backend for the native file
dialog.
There is no network request, and no PDF is copied into the notes folder
beyond the rendered page images. Windows PDF open is not supported or
tested.

Opening a PDF from the library creates a worksheet; opening it from an
existing note appends the rendered pages. Pages are rendered at the shared
1504 x 2000 page size, in source order, before core applies them. The
render keeps each page's own aspect: it is scaled by one factor to fit
and centred, never stretched, whatever the source page size. A
cancelled picker, unreadable or protected PDF, partial render, failed copy
or source over 1,000 pages leaves the note unchanged and reports why.

When a worksheet comes in with its questions boxed, each question is
also laid out with blank working room under its print (the "Room to
work" setting, on by default). A page picture is split only in
horizontal bands of blank paper between questions, never through print
and never rescaling pixels; later bands flow onto new pages in source
order. A page whose questions sit in columns, or with no safe split,
keeps its page picture as it was. The same space can be opened by hand
under one question with the stepper's "Add room" button, the handle under
the box, or a vertical two-finger spread across the bottom edge of a
printed question in the page view. The spread previews the new edge.
Spread far enough and release to open the room and move the print and ink
below in one undo step. Writing just below a box can grow it into blank space
without covering another question's print.

In the page view, a vertical spread across a checked handwritten step opens
its local feedback. A second spread on a proven-wrong step with a configured
provider opens the consent card or shows an already approved explanation.
Pinching inward folds back one level. The online request still requires a
separate tap on Send.

`Save as PDF` uses the native save dialog and copies the shared exporter's
PDF. Share, print and save-page-as-picture remain Android-only and are not
shown on desktop.

The headless desktop tests generate a two-page PDF with the shared exporter
and drive rendering, import, undo, save, reopen and atomic copy without a
window. They do not open the native dialogs; a desktop run is still needed
to check dialog presentation on a target. CI builds and runs the headless
path with Poppler installed.

The ignored desktop smoke test drives generated ink through a configured
reader. Run it with your own local reader selected, for example:

```
SMARTNOTES_READER_COMMAND=/absolute/path/to/reader \
  cargo test -p smartnotes-desktop --bin desktop configured_model_checks_generated_ink -- --ignored
```

Set `SMARTNOTES_READER_SCRIPT` as well when your command takes a script
argument. Without the variables above, the smoke test stays ignored and
the desktop app simply never marks handwritten lines.

## Online explanations (opt-in, bring your own key)

The AI settings page can point SmartNotes at an OpenAI-compatible
`/v1/chat/completions` provider: an address, a model name, and an API key
the writer supplies. Recognition, checking and every verdict stay offline;
nothing is ever sent until the writer taps **Explain online** on a step the
exact checker has already proved wrong and confirms a consent card naming
the full destination address (scheme, host, port and path) and the model,
and showing exactly the text that will be sent: the
checked previous step, the wrong step, the exact witness and the lane.
Ink, images, note names, ids and other notes are never included. The
model's reply is shown labelled as the model's own words, apart from the
exact witness, and can never set or change a verdict. A late reply is
dropped when the note, step, transcript or provider settings changed,
and applying new provider settings takes any shown explanation down
with them rather than leaving the old provider's words on screen.

Core (`core/src/explainer.rs`) validates the address (HTTPS anywhere,
plain HTTP only to a loopback host; no credentials, fragments or queries),
builds the bounded request, and parses the reply with byte and character
caps. Core gains no HTTP or TLS dependency: the desktop shell carries the
one small client (`ureq` with rustls, reused for the worker's life rather
than rebuilt per call), and Android uses the platform connection pool.
Explained steps are cached in memory by their text, the checker's verdict
evidence and the checker version, so asking again costs no call; the cache
dies with the app and never reaches a note file. The shell performs the call off the UI thread through the same kind
of sink as the reader and adds the key itself; core never holds it. The
working rules are the predecessor lesson kept small: an 8-second budget,
one retry on 408/429/5xx with a bounded `Retry-After`, no redirects, and
every failure (no key, offline, timeout, refusal, rate limit, malformed or
oversize reply) shown as a short message with local feedback untouched.

Where things live:

- Desktop: the key comes from `SMARTNOTES_EXPLAIN_KEY` or the macOS login
  keychain (generic password, service "SmartNotes explainer"); elsewhere
  only the environment variable stores a key, and saving one from the page
  then reports that it could not be kept securely. The address and model
  sit in a settings file beside the notes folder, never inside it, so a
  backup of the notes carries neither.
- Android: the call is made with `HttpsURLConnection` on a worker thread.
  The key is encrypted with an AES-GCM key held in the Android Keystore;
  the ciphertext sits in app-private preferences, automatic backups are
  off, and cleartext is permitted only to loopback hosts. Missing or
  unreadable settings simply turn online explanations off.

Changing the provider origin removes the saved key, so a key is never
silently sent to a new destination; replacing or removing it is done from
the same AI page, and removing it also forgets every cached explanation,
drops any reply still in flight, and stops a queued request before it
is sent. One exception is stated plainly: a
key supplied through the environment (`SMARTNOTES_EXPLAIN_KEY` on
desktop) is never saved or removed by the AI page, follows whatever
provider address is configured, and is shown there as "from environment".
Saving settings never sends note content or calls the
model, and a save is only reported as saved once its settings write has
persisted. The Android Keystore path still needs its device pass: save, load,
replace, remove, unreadable settings and provider failures on a real
device (see the issue this shipped with).
