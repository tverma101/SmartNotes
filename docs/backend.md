# Backend plan

Saving is built: one file per note in the app's private folder, written a
moment after you stop. The rest isn't yet. In this order:

1. **Reading.** Our own handwriting model runs on the tablet, one line at a
   time, when the pen pauses. Nothing leaves the device.
2. **Checking.** Compare each line with the one above using exact fractions,
   never decimals. Start with linear and polynomial equations in one variable,
   then inequalities and rational expressions. A wrong line comes with a value
   of *x* that proves it.
3. **Hints.** Try small repairs to a wrong line, such as flipping a sign. If
   one makes it right, that's where the hint points.

The rules for what may be marked, and who decides, are in
[checking.md](checking.md).

It will be Rust, inside `core`. If the app can't read or prove
a line, the line stays grey. It never guesses.

## Desktop reader pilot (experimental, Unix only)

The desktop shell can hand settled handwriting to a local reader program
you supply. It is off unless you opt in, and it exists only on Unix. There
is no reader on Android and no claim is made for one.

Opt in with these environment variables:

- `SMARTNOTES_READER_COMMAND`: an absolute path to an executable file. It
  runs as an ordinary child process with your privileges, so point it only
  at a program you trust completely.
- `SMARTNOTES_READER_SCRIPT`: optional. An absolute path to one script
  file, passed as a single argument to the command.
- `SMARTNOTES_READER_FORMAT`: optional. `plain` (the default) reads a
  reader's text as written; `latex` only joins ASCII spacing between math
  digits and bridges simple braced integer exponents. Any other value
  disables the reader.

No weights are bundled. The reader is your own local program and model;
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
grey. A reader returns text and confidence, never a verdict: only a
confident transcript reaches the exact checker in `core`. SmartNotes makes
no network requests for this feature, but it does not sandbox the child.
Use only a trusted program that runs entirely offline.

The ignored desktop smoke test drives generated ink through a configured
reader. Run it with your own local reader selected, for example:

```
SMARTNOTES_READER_COMMAND=/absolute/path/to/reader \
  cargo test -p smartnotes-desktop --bin desktop configured_model_checks_generated_ink -- --ignored
```

Set `SMARTNOTES_READER_SCRIPT` as well when your command takes a script
argument. Without the variables above, the smoke test stays ignored and
the desktop app simply never marks handwritten lines.
