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
