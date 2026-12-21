# Working on SmartNotes

- This repo is public. Never commit anyone's real handwriting, notes, names or
  emails, or any model weights, keys or APKs. Demo ink comes from `core/src/hand.rs`.
- Written from scratch. Copy nothing from Samsung Notes or other closed apps.
- The app lives in `core`. `android` and `desktop` only pass in pointers, keys,
  files and a surface; keep behaviour out of them.
- Never show a line as right or wrong without a checker's answer. Unsure is grey.
- An idle app draws nothing: `App::wake` must return `None` once things settle.
- In the app's own controls, green and red mean right and wrong, and yellow
  means true only where both sides are defined. Pens can be any colour.
- Never lose a note. A file that won't open is set aside, not overwritten.
- Test behaviour in `core/tests/app.rs`. To see a change, run
  `cargo run --release -- out/` and look at the pictures.
- Tablet test builds use `SMARTNOTES_APP_ID=com.tverma101.smartnotes.laneN`
  (never the production id). `android/build.sh` automatically labels them
  `SmartNotes Dev L<N>` (requiring `Dev` in any custom lane label) and swaps in
  the blue `DEV` icon from `android/dev-res/`. Keep device kits, serials, APKs
  and screenshots outside the repo, and never touch the real app or display 0.

## Pull requests

- One behaviour per PR. Aim for under 400 changed lines outside `core/tests/`.
  The `PR size` check warns past 400. Past 1,000, split it, or say in the
  PR's Size section why it can't be split.
- Split big work into steps that each pass CI alone, branch each from main,
  and merge them in the order the tracker issue gives. If two steps edit the
  same file, merge one before building the next on top of it.
- A review fix that would push a PR past the limit goes in a new PR. Review is
  one full pass and one follow-up, then it stops.
- Label each PR `needs-device-test` if it changes what is drawn, pen or touch
  input, the reader, the Android or desktop shell, or exported files, and
  `no-device-test` otherwise. A `needs-device-test` PR lists its steps under
  Device test and stays a draft until the owner has tried them. Only the
  owner takes it out of draft.
- Keep the open-PR tracker issue (#312) current: each PR, its labels, what it waits
  on and its merge order. If main already does what an old draft does, say so
  there so the owner can close it.
