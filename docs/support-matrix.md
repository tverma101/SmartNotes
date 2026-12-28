# Support matrix

Final REL-2 walkthrough for issue #70. This supersedes the initial audit at
`816ceb9` (PR #195). Since that audit, #56, #65, #66, #67, #68, #69 and #71
have closed, the opt-in reader download (#54, PR #216) has landed, and the
bulk-IME graph failure (#194) has been fixed (PR #212). #57 (REL-1) is
still open, so final acceptance for #70 is not claimed.

Audit identity (same for every row unless the row says otherwise):

- Revision: `5c33e13` (origin/main) plus this PR's About/README/backend
  wording changes. The app reports version 0.2.0 (Settings → About).
- Date: 2026-12-12 (UTC).
- Android: a headless test build on an Android 16 (SDK 36) tablet. The
  test app id had never been installed, so the ordinary build (8.5 MB APK)
  was a true first install. The reader build (27 MB) and the loopback
  reader-download build were then installed over the same data with
  `adb install -r`. A second test install was also launched once after an
  upgrade install to check note preservation (row 2).
- The reader bundle was exercised two ways: pushed with
  `android/push-reader.sh`, and fetched through the new opt-in download from
  a loopback HTTP server on the test computer (`SMARTNOTES_READER_URL` with
  `SMARTNOTES_READER_ALLOW_LOOPBACK_HTTP=1`, test build only, via
  `adb reverse`; the reverse was removed afterwards).
- Desktop: headless `cargo` runs on the test computer; no desktop window was
  opened and no one's screen was touched.
- All notes, PDFs and ink used here are synthetic (generated multipage
  text, raster-scan and 40-page PDFs, plus the seeded demo ink from
  `core/src/hand.rs`). Screenshots and logs are kept outside the repo,
  never in Git.

Status means what the item is: `ships`, `demo-only`, or `missing by design`.
Result means what this audit observed: `pass`, `fail`, or `not run`.
A `not run` result is not a pass. In particular, a headless test build cannot
prove real S Pen behaviour, camera worksheet capture, native share or
print completion, the physical display, or handwriting accuracy on real
ink. Results below are this audit's only; an item passed at `816ceb9` but
not re-run here is `not run`.

| # | Item | Status | Platform | Evidence (artifact · shots/logs) | Result | Notes |
|---|------|--------|----------|----------------------------------|--------|-------|
| 1 | Clean install seeds the demo library | ships | Android test build | first install of ordinary APK · `02-clean-launch.png` | pass | 7 seeded notes on first launch. |
| 2 | Upgrade install (`adb install -r`) preserves notes | ships | Android test builds | ordinary → reader → download installs · `01-launch.png`, `92-library-reader.png` | pass | One test install kept its 10 pre-existing notes; the other kept all 11 through three build swaps. |
| 3 | Create a blank note from the library | ships | Android test build | `03-plus-tapped.png`, `04-blank-note.png` | pass | New note opens empty with the tool tray. |
| 4 | Draw pen ink with injected stylus | ships | Android test build | `05-pen-ink.png` | pass | `2x+3=7` renders on the page. |
| 5 | Undo and redo per stroke | ships | Android test build | `06-undo.png`, `07-redo.png` | pass | Tray undo removes strokes; redo restores them. |
| 6 | Highlighter stroke | ships | Android test build | `08-highlighter.png` | pass | Translucent stroke drawn. |
| 7 | Eraser, Whole mode | ships | Android test build | `10-eraser-whole.png` | pass | Only the touched highlighted stroke is removed. |
| 8 | Eraser, Part mode | ships | Android test build | `11-eraser-part-tool.png` | not run | Part mode was selected; its rub-out effect was not exercised. |
| 9 | Shape tidy on lift (held circle) | ships | Android test build | — | not run | Not exercised under injected input. |
| 10 | Lasso circle-select | ships | Android test build | — | not run | The select tray was seen; a closed-loop selection was not completed. |
| 11 | Picture selection controls | ships | Android test build | `79-picture-inserted.png` | pass | A selected picture shows cut/copy/paste/delete controls. |
| 12 | Snap to grid | ships | Android test build | — | not run | Toggle exists; snapping not verified. |
| 13 | Typed text boxes | ships | Android test build | `14-textbox-typed.png`, `15-textbox-done.png` | pass | Typed words render in a text box and persist on reopen. |
| 14 | Equation typed as one bulk IME insert | ships | Android test build | `18-graph-bulk-typed.png`, `19-graph-drawn.png` | pass | The #194 failure is fixed (PR #212): the graph box shows no suggestion strip, the bulk insert lands as `y = x^2-4` exactly, and Graph it draws the parabola. |
| 15 | Graph drawn from a typed equation | ships | Android test build | `20-reopen-note.png` | pass | `y = x^2-4` parabola with labelled axes is on the reopened page. |
| 16 | Sketch a graph and let it tidy (Android) | ships | Android test build | — | not run | The attempt landed while the text tool was active; no tidy is claimed. The render path is covered by row 59. |
| 17 | Check a drawn graph by dragging its equation (Android) | ships | Android test build | — | not run | Gesture listed in About shortcuts; not exercised on Android. Covered as a render by row 59. |
| 18 | Add a page | ships | Android test build | `74-page-added.png`, `75-page-overview.png` | pass | A blank page is appended to the note. |
| 19 | Reorder pages with Move up | ships | Android test build | — | not run | Not exercised. |
| 20 | Reorder pages by dragging thumbnails | ships | Android test build | — | not run | Not exercised. |
| 21 | Folders: create a folder and filter by folder | ships | Android test build | `65-folder-created.png`, `66-math-filter.png` | pass | New folder appears in the drawer; filtering narrows the library. |
| 22 | Search note titles and typed words | ships | Android test build | `24-search-deriv.png` | pass | `deriv` finds a title match, the synthetic note's typed words, and a demo checklist. |
| 23 | Note menu: rename, favourite, tags, move | ships | Android test build | `54-note-longpress.png` | not run | Menu entries were seen. Lock (row 29) and Delete (row 24) from the same menu were exercised; rename/favourite/tags/move were not. |
| 24 | Move a note to trash and restore it | ships | Android test build | `69-trash.png`, `70-trash-menu.png`, `71-restored.png` | pass | Note leaves the library, appears in Trash, then returns; counts track each step. |
| 25 | Delete forever from trash | ships | Android test build | `70-trash-menu.png` | not run | Menu item seen; not used. |
| 26 | Insert a picture from the picker | ships | Android test build | `77-picture-picker.png`, `78-picture-search.png`, `79-picture-inserted.png` | pass | Synthetic PNG is found via picker search and placed selectable on the page (inserted into a demo note in the test build, then undone). |
| 27 | Camera photo or scan a worksheet page | ships | Android test build | `16-insert-menu.png` | not run | Camera/Photo entries are present in the insert menu; capture cannot be proven on a headless test build. |
| 28 | Record sound on a page | ships | Android test build | `16-insert-menu.png` | not run | Sound recording entry seen; no recording was made (microphone prompt was not exercised this audit). |
| 29 | Set a PIN, lock a note, wrong then correct PIN | ships | Android test build | `52-pin-set.png`, `56-unlock-prompt.png`, `57-pin-wrong.png`, `58-pin-correct.png` | pass | Wrong PIN is refused in the same field; correct PIN reopens the note with ink, typed text and graph intact. |
| 30 | Forgot-PIN reset via device lock | ships | Android test build | — | not run | Requires the device credential flow; not exercised. |
| 31 | Locked notes are not scrambled | missing by design | Android test build | `49-lock-settings.png`, `56-unlock-prompt.png` | pass | Lock settings say files are not scrambled; the locked cover hides the thumbnail. Matches the README. |
| 32 | Backup everything (zip) | ships | Android test build | `61-backup-done.png`; zip pulled to the computer and listed | pass | 31 files including worksheet page assets, note bins and `library.json`. |
| 33 | Restore a backup without doubling notes | ships | Android test build | `63-restored.png` | pass | Library stays at 11 notes after restoring the just-made backup. |
| 34 | Import a multipage text PDF via the in-app picker | ships | Android test build | `28-pdf-imported.png` | pass | Synthetic 4-page text PDF opens as a worksheet note with 11 question chips. |
| 35 | Open a PDF from another app (VIEW intent) | ships | Android test build | — | not run | A shell-issued content URI cannot grant read access headlessly. The in-app picker path (row 34) is proven; the cross-app path needs a real sharing app. |
| 36 | Worksheet question chips move between pages | ships | Android test build | `30-chip1-tap.png`, `31-marked-done.png` | pass | Tapping a chip lands on that question's panel on the right page. |
| 37 | Mark a question done (persists) | ships | Android test build | `31-marked-done.png` | pass | Chip shows the done tick. |
| 38 | Annotate a worksheet question without a reader | ships | Android test build | `29-worksheet-annotated.png`, `31-marked-done.png` | pass | Ink lands in the question box; with no reader the panel keeps Format/Clean copy grey instead of inventing a verdict. |
| 39 | Add room under a question | ships | Android test build | `38-add-room.png` | not run | The Add room button was exercised on a full box and refused honestly ("Another question is in the way there"). A successful add was not completed this audit. |
| 40 | Resize a question card by dragging its handle (Android) | ships | Android test build | — | not run | Not exercised under injected gestures this audit. |
| 41 | Cramped two-column page import (Android) | ships | Android test build | — | not run | The cramped page was inside the imported text PDF but not isolated on Android. The cramped render path is covered by row 59. |
| 42 | Import a scan/image PDF and annotate it | ships | Android test build | `41-scan-imported.png`, `42-scan-annotated.png` | pass | Synthetic 3-page image PDF opens with question chips; ink annotates the scanned page. |
| 43 | Interrupted import (app killed mid-open) | ships | Android test build | `47-after-interrupt2.png` | pass | The 40-page import was killed with `am force-stop` on the test package immediately after the tap. No partial note was left behind and relaunch is clean. (An earlier attempt whose kill landed after commit left a complete duplicate note, never a partial one.) |
| 44 | Export PDF, rendered in an independent viewer | ships | Android test build + desktop | `final70-export.pdf` (5 pages) rendered with Poppler (`pdfinfo`, `pdftoppm`) | pass | Reopens outside the app. Printed text and student ink stay separate; the app's card-overlay chips are not printed. |
| 45 | Export file name is saved exactly as typed | ships | Android test build | `35-export-name.png`, `36-export-done.png`; pulled file listing | pass | `final70-export.pdf` was saved under exactly that name. The leading-`a` artefact recorded in the initial audit was not reproduced. |
| 46 | Share the exported PDF | ships | Android test build | `84-share-chooser.png` | not run | The system share chooser appeared on the virtual display with the PDF. No share was completed, so the native dialog path is not proven. |
| 47 | Print the exported PDF | ships | Android test build | `85-print-preview.png` | not run | Print preview rendered the pages cleanly. No print job was submitted; the native path is not proven. |
| 48 | Offline behaviour without a model | ships | Android test build | `29-worksheet-annotated.png`, `31-marked-done.png` | pass | Ordinary build: no reader, lines stay grey, Format/Clean copy stay disabled, no false colours. |
| 49 | Provisions the pushed reader bundle | ships | Android reader | `93-demo-equations.png` | pass | After `push-reader`, checking works with no network. |
| 50 | Opt-in reader download from a build-baked URL | ships | Android reader (loopback test build) | `107-download-tap.png`, `108-after-download-demo.png`; loopback server log (HEAD then GET for every bundle file, optional calibration 404 skipped) | pass | After deleting the pushed reader in-app, **Download reader** fetched the bundle from the loopback server, the state returned to Ready, and checking worked. This proves the loopback test path only; the production https URL was not exercised. |
| 51 | Delete reader, then download again | ships | Android reader | `105-delete-reader.png`, `106-reader-deleted.png` | pass | Delete confirms, turns reading Off, and offers Download reader again. The delete log line reads "reader files deleted". |
| 52 | Demo-ink checking colours (green, red, grey) | demo-only | Android reader | `93-demo-equations.png`, `108-after-download-demo.png` | pass | On the seeded Equations note: green on the correct chain, red on the wrong expansion, grey on the unchecked starting line. Synthetic demo ink (`core/src/hand.rs`); proves the marking path, not accuracy on real ink. |
| 53 | Editing a checked line clears its stale verdict | ships | Android reader | `94-edited-line.png`, `95-demo-restored.png` | pass | Adding a new line to a green box turns that part grey and the chip loses its green; undo restores the checked state. No stale green survives an edit. |
| 54 | Uncertain worksheet lines stay grey (reader on) | ships | Android reader | `98-worksheet-q1-panel.png` | pass | Injected-glyph ink gets "Only the starting line"; Format and Clean copy stay disabled and no colour verdict is invented. |
| 55 | Format / Clean copy on a checked worksheet | ships | Android reader | `98-worksheet-q1-panel.png` | not run | Buttons correctly stay disabled on an unchecked question; no checked worksheet was formatted/clean-copied this audit. |
| 56 | Handwriting accuracy on real ink | ships | Android test build | — | not run | Needs real handwriting; injected glyphs cannot prove it. This is #57's territory and remains open. |
| 57 | `cargo test --workspace --locked` | ships | Desktop headless | test run log | pass | 888 passed, 0 failed, 3 ignored. |
| 58 | `cargo clippy --workspace --all-targets --locked -- -D warnings` | ships | Desktop headless | clippy run (exit 0) | pass | Clean. |
| 59 | Headless snapshot renders | ships | Desktop headless | `cargo run --release -- out/` (109 screens; `equations.png`, `graph-checked.png`, `cramped-after.png` inspected) | pass | Equations colour states, graph-checked (only the off part red), and cramped before/after renders are correct. Screenshots stay in scratch state, not in Git; first-run collateral in tracked `out/` was restored, and only `out/about.png` was regenerated for this PR's About line. |
| 60 | Interactive desktop window flows (including desktop PDF dialogs) | ships | Desktop | — | not run | Would steal the owner's focus; recorded not run per the brief. A passing snapshot does not verify native dialogs. |
| 61 | Cloud sync / multi-device | missing by design | both | Settings → About (`110-about.png`) | pass | Verified absent by design: About states notes stay on this tablet. |
| 62 | Online explainer AI with the user's own key | ships | Android test build | `104-ai-scroll3.png` | not run | Provider address, Model and API key all read "Not set". No key was configured, so no explainer call was made. |
| 63 | "Play the demo" explainer demo | demo-only | Android test build | `111-play-demo.png` | pass | The button opens the seeded Equations demo note. |
| 64 | Blue-and-orange marks option | ships | Android test build | `102-ai-scroll1.png` | pass | The alternative to green/red exists and is labelled easier to tell apart. Under the default setting the demo used green/red (row 52). |
| 65 | Real S Pen pressure and tilt | ships | Android test build | — | not run | Injected events carry no real stylus pressure/tilt; the physical pen is out of headless reach. |
| 66 | Physical display rendering | ships | Android test build | — | not run | All Android evidence is from the test build's virtual display. |

## Label agreement

README and in-app labels were checked against this evidence. Three fixes
land with this PR, each verified on device or in the rendered output:

- About said "Nothing is sent anywhere", which stopped being exact once
  the opt-in reader download (row 50) and the opt-in explainer (row 62)
  existed. It now reads "Your notes and ink stay on this tablet. Nothing is
  sent unless you ask." — matching the privacy policy: the explainer sends
  only the steps' text after a consent card, and row 50's download only
  fetches the bundle; ink never leaves either way.
- The README reader setup paragraph now mentions the in-app
  Settings → SmartNotes AI download alongside the local-bundle setup.
- `docs/backend.md` gained a short opt-in-download paragraph (baked-in
  URL, https-only, test-build-only loopback exception, digest/manifest
  verification before swap, delete/download-again) matching row 50.

Every other claim tested was confirmed: notes stay on this tablet,
locked files are not scrambled, unsure lines stay grey, and Format/Clean
copy stay disabled until a line is actually checked.

## Regressions

None filed by this audit. The one failure from the initial audit (#194,
an IME suggestion committed into the typed graph equation) is fixed and
verified closed at row 14. The initial audit's other wording note (a
leading `a` on the exported file name) was not reproduced (row 45).

Counts: 66 items — 41 pass, 0 fail, 25 not run.

Final acceptance for #70 remains blocked on #57 (still open) and on the
not-run items above, above all: camera worksheet capture, real S Pen
pressure/tilt and physical-display rendering, native share/print
completion, handwriting accuracy on real ink, the production https
reader-download URL, and interactive desktop windows.

