Fixes #

## What changed

One behavior, in a sentence or two.

## Checks

List each command and its result. Mark anything you did not run as `NOT RUN`.

- `cargo test --workspace` —
- `cargo clippy --workspace --all-targets -- -D warnings` —
- `git diff --check` —
- Visual check (`cargo run --release -- out/`) — only when pixels change

## Size

Changed lines outside `core/tests/` (the `PR size` check reports this):

Over 1,000? Say why it can't be split:

## Device test

- [ ] `no-device-test`: nothing drawn, touched, read or exported changes.
- [ ] `needs-device-test`: steps for the owner to try on the tablet:
  1.

Owner only: [ ] Tried on the tablet, and it works.

## Proof

What shows this works? Link the focused test that now passes, or the screen or
CI run that proves it. Do not paste whole logs or claim a check you did not
run. Screenshots are optional evidence, not a routine requirement.

## Assumptions and limits

Anything the reviewer should know, including behavior left unsupported or grey.

## Checklist

- [ ] One linked issue and one behavior.
- [ ] Under 400 changed lines outside tests, or Size says why not.
- [ ] Labeled `needs-device-test` or `no-device-test`, and added to the tracker issue.
- [ ] The checks above were actually run; unrun checks say `NOT RUN`.
- [ ] Visual check done when pixels changed.
- [ ] No unrelated refactor, formatting, or dependency change.
- [ ] No real notes, handwriting, names, emails, keys, weights, APKs, or new service dependency.

## Review

Review looks for correctness, privacy, scope, and missing proof. It is one
complete pass plus at most one focused follow-up on those points, then it
stops. Taste-only rewrites and open-ended review loops are out of scope.
