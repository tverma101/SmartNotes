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
- Tablet test builds use a non-production `SMARTNOTES_APP_ID`, never the
  production id. `android/build.sh` then puts `Dev` in the app's label and
  uses the blue `DEV` icon from `android/dev-res/`. Keep device details, APKs
  and screenshots outside the repo, and never touch the real app.
- Local agent rules may live in `AGENTS.local.md`, which is not committed.
  Read it first if it exists.

## Pull requests

- Fill every section of `.github/pull_request_template.md`, following its
  comments, and open the PR as a draft.
- One behaviour per PR. The `PR size` check labels each PR by changed lines
  outside tests, the way T3 Code does: `size:XS` under 10, `size:S` under 30,
  `size:M` under 100, `size:L` under 500, `size:XL` under 1,000 and
  `size:XXL` past that. Aim for `size:L` or smaller. Split a `size:XXL` PR, or
  say in the PR why it can't be split.
- Split big work into steps that each pass CI alone, branch each from main,
  and merge them in the order the tracker issue gives. If two steps edit the
  same file, merge one before building the next on top of it.
- A review fix that would push a PR past `size:L` goes in a new PR. Review is
  one full pass and one follow-up, then it stops.
- Label each PR `needs-device-test` if it changes what is drawn, pen or touch
  input, the reader, the Android or desktop shell, or exported files, and
  `no-device-test` otherwise. A `needs-device-test` PR lists its steps under
  "Tablet test" and stays a draft until the owner has tried them. Only the
  owner takes it out of draft.
- Keep the open-PR tracker issue (#312) current: each PR, its labels, what it waits
  on and its merge order. If main already does what an old draft does, say so
  there so the owner can close it.
