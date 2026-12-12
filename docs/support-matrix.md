# Support matrix

Initial Android + desktop audit for issue #70 (REL-2). This is the starting
inventory only: final acceptance still depends on issues #56, #57 and #68,
which were open when this audit ran (#65, #66, #67, #69 and #71 were closed).

Audit identity (same for every row unless the row says otherwise):

- Revision: `816ceb9` on branch `t3/rel-2-android-desktop-audit`; the app
  itself reports version 0.2.0 (Settings → About).
- Date: 2026-12-12 (UTC).
- Android: headless lane 2 virtual display on a Samsung SM-X800 running
  Android 16 (SDK 36). Ordinary build: fresh install under its own app id
  `com.tverma101.smartnotes.lane2` (7.5 MB APK). Reader build: 26 MB APK
  installed over the same data, plus the pushed `smart-reader-v21` bundle.
- Desktop: headless `cargo` runs on the audit Mac; no desktop window was
  opened and the owner's screen was not touched.
- All notes, PDFs and ink used here are synthetic. Screenshots and logs are
  kept in the lane scratch state (`lanes/state/audit70/`), never in Git.

Status means what the item is: `ships`, `demo-only`, or `missing by design`.
Result means what this audit observed: `pass`, `fail`, or `not run`.
A `not run` result is not a pass. In particular, a headless lane cannot
prove real S Pen behaviour, camera worksheet capture, native share or print
dialogs, the physical display, or handwriting accuracy on real ink.

| # | Item | Status | Platform | Evidence (artifact · shots/logs) | Result | Notes |
|---|------|--------|----------|----------------------------------|--------|-------|
| 1 | Clean install seeds the demo library | ships | Android lane | ordinary APK fresh install · `02-fresh-library.png` | pass | Demo notes present on first launch. |
| 2 | Create a blank note from the library | ships | Android lane | `04-note-open.png` | pass | New note opens empty with the tool tray. |
| 3 | Draw pen ink with injected stylus | ships | Android lane | `05-ink-drawn.png`, `07-ink-undo-redo.png` | pass | Stroke renders on the page. |
| 4 | Undo and redo per stroke | ships | Android lane | `06-ink-undone.png` | pass | One undo removes the stroke; redo restores it. |
| 5 | Highlighter stroke | ships | Android reader | `76-highlighter.png` | pass | Translucent stroke drawn. |
| 6 | Eraser, Whole mode | ships | Android lane | `28-eraser-whole.png` | pass | Stroke removed. |
| 7 | Eraser, Part mode | ships | Android lane | — | not run | Mode exists in the tray; not exercised. |
| 8 | Shape tidy on lift (held circle) | ships | Android lane | `29-shapes.png` | not run | A circle was drawn; the hold-still tidy did not trigger under injected input, so no tidy result is claimed. |
| 9 | Lasso tray and picture selection controls | ships | Android lane | `09-lasso.png`, `26-picture-selected.png` | pass | Tools activate; a selected picture shows move/scale/rotate controls. |
| 10 | Snap to grid | ships | Android lane | — | not run | Toggle is present; snapping was not verified. |
| 11 | Typed text boxes | ships | Android lane | `27-textbox.png` | pass | Typed words render in a text box. |
| 12 | Equation typed as one bulk IME insert | ships | Android lane | `11-graph-ime-attempt.png` | fail | Box read `y = No y=x^2-4`: an IME suggestion was committed into the equation and no graph was drawn. Filed as #194; may be an artefact of injected bulk input. |
| 13 | Graph drawn from a typed equation | ships | Android lane | `12-graph-inserted.png` | pass | Same equation typed with discrete keys drew the graph. The `^` glyph in injected text is a harness artefact (superscript charm), not app behaviour. |
| 14 | Sketch a graph and let it tidy | ships | Android lane | `14-graph-sketched.png` | pass | Hand-drawn curve became a clean graph box. |
| 15 | Check a drawn graph by dragging its equation | ships | Android lane | — | not run | The About shortcuts list the gesture; it was not exercised. |
| 16 | Add a page; reorder with the page menu (Move up) | ships | Android lane | `17-add-page.png`, `19-moved-up.png` | pass | Overview shows the new page; Move up swaps page order. |
| 17 | Reorder pages by dragging thumbnails | ships | Android lane | — | not run | Thumbnails are present in the overview; drag reorder was not observed. |
| 18 | Folders: filter by folder and create a folder | ships | Android lane | `21-folder-filter.png`, `23-folder-created.png` | pass | Math filter narrows the library; new folder appears. |
| 19 | Search note titles and typed words | ships | Android lane | `24-search.png` | pass | `deriv` found both a title match and typed text inside a note. |
| 20 | Note menu: rename, favourite, tags, move | ships | Android lane | `33-note-menu.png` | not run | Menu entries were seen. Lock and move-to-trash were exercised (rows in this table); rename, favourite, tags and move were not. |
| 21 | Move a note to trash and restore it | ships | Android lane | `34-trashed.png`, `35-restored.png` | pass | Note leaves the library, then returns from Trash; counts track each step. |
| 22 | Delete forever from trash | ships | Android lane | — | not run | Menu item seen; not used. |
| 23 | Insert a picture from the picker | ships | Android lane | `26-picture-selected.png` | pass | Synthetic PNG placed on the page and selectable. |
| 24 | Camera photo or scan a worksheet page | ships | Android lane | — | not run | Camera capture cannot be proven on a headless lane. |
| 25 | Record sound on a page | ships | Android lane | `59-sound-permission.png` | not run | Microphone permission prompt appeared and was declined; no recording was made. |
| 26 | Set a PIN, lock a note, wrong then correct PIN | ships | Android lane | `38-pin-set.png`, `40-pin-wrong.png`, `41-pin-correct.png` | pass | Wrong PIN is refused in the same field; correct PIN reopens the note. |
| 27 | Forgot-PIN reset via device lock | ships | Android lane | — | not run | Requires the device credential flow; not exercised. |
| 28 | Locked notes are not scrambled | missing by design | Android lane | `37-lock-menu.png` | pass | The lock menu states plainly that files are not scrambled, matching the README. |
| 29 | Backup everything (zip) | ships | Android lane | device Downloads zip, inspected on the Mac | pass | 148 entries including worksheet page assets, ink and settings. |
| 30 | Restore a backup without doubling notes | ships | Android lane | `43-backup-restored.png` | pass | Library count after restore equals the count before; markers intact. |
| 31 | Import a multipage text PDF via the in-app picker | ships | Android lane | `44-pdf-imported.png` | pass | Synthetic 4-page text PDF opens as a worksheet note. |
| 32 | Open a PDF from another app (VIEW intent) | ships | Android lane | logcat `SecurityException` (UID 2000) | not run | A shell-issued content URI cannot grant read access headlessly. The in-app picker path (row 31) is proven; the cross-app path needs a real sharing app. |
| 33 | Worksheet question chips move between pages | ships | Android lane | `45-worksheet-q2.png` | pass | Q1/Q2 chips and the page-jump arrows land on the right pages. |
| 34 | Mark a question done (persists) | ships | Android lane | `46-marked-done.png` | pass | Chip shows done and keeps the state. |
| 35 | Annotate a worksheet question without a reader | ships | Android lane | `47-worksheet-annotated.png` | pass | Ink lands in the question box; the app says checking is unavailable and keeps Format/Clean copy grey instead of inventing a verdict. |
| 36 | Add room under a question | ships | Android lane | `48-add-room.png`, export render | pass | Adds a blank working page, present in the exported PDF. |
| 37 | Resize a question card by dragging its handle (Android) | ships | Android lane | — | not run | Pinch zoomed the page instead of moving a handle under injected gestures; card drag-resize is proven only instance-side at this revision. |
| 38 | Cramped two-column page import | ships | Android lane | `50-cramped-imported.png` | pass | Side-by-side questions were merged into one wide card by the horizontal cuts. The spanning-box behaviour belongs to #65; recorded here as observed, not solved. |
| 39 | Import a scan/image PDF and annotate it | ships | Android lane | `52-scan-annotated.png` | pass | Synthetic 3-page image PDF opens; ink annotates the scanned page. |
| 40 | Interrupted import (app killed mid-open) | ships | Android lane | `53-big-importing.png`, `54-big-after-kill.png` | pass | The 40-page import was killed with `am force-stop` on the lane package only. No partial note was left behind; re-importing completed cleanly. |
| 41 | Export PDF, rendered in an independent viewer | ships | Android lane + Mac | `aaudit70-export.pdf` rendered with Poppler (`pdfinfo`, `pdftoppm`) | pass | 5 pages reopen outside the app. Printed text and student ink stay separate; the app's own card-overlay chips are not printed. |
| 42 | Share the exported PDF | ships | Android lane | `56-share-chooser.png` | not run | The system share chooser appeared on the virtual display. No share was completed, so the native dialog path is not proven. |
| 43 | Print the exported PDF | ships | Android lane | `57-print-preview.png` | not run | Print preview rendered all 5 pages. No print job was submitted; the native path is not proven. |
| 44 | Offline behaviour without a model | ships | Android lane | `47-worksheet-annotated.png` | pass | Without a reader the app degrades honestly: grey, unavailable notice, no false colours. |
| 45 | Provisions the pushed reader bundle | ships | Android reader | `75-reader-installed.png` | pass | After `push-reader`, checking works with no network. |
| 46 | Demo-ink checking colours (green, red, grey) | demo-only | Android reader | `71b-reader-demo-after.png` | pass | On the seeded Equations note: green tick on the correct expansion, red cross on the wrong one, grey on the unchecked line. The ink here is the synthetic demo hand (`core/src/hand.rs`), so this proves the marking path, not accuracy on real ink. |
| 47 | Editing a checked line clears its stale verdict | ships | Android reader | `72-edited-grey.png` | pass | A new line starts grey ("Not checked yet"); editing a green line returns it to grey. No stale green survives an edit. |
| 48 | Uncertain worksheet lines stay grey (reader on) | ships | Android reader | `78-worksheet-q1-annotated.png` | pass | Injected-glyph ink on Q1 gets "Only starting line" / "Some lines stay grey", never a colour verdict; Format and Clean copy stay disabled. |
| 49 | Format / Clean copy on a checked worksheet | ships | Android reader | — | not run | Buttons appear on checked works but were not run on a worksheet in this audit. |
| 50 | Handwriting accuracy on real ink | ships | Android lane | — | not run | Needs real handwriting; injected glyphs cannot prove it. |
| 51 | `cargo test --workspace --locked` | ships | Desktop headless | test run log | pass | 787 passed, 0 failed, 3 ignored. |
| 52 | `cargo clippy --workspace --all-targets --locked -- -D warnings` | ships | Desktop headless | clippy run (exit 0) | pass | Clean. |
| 53 | Headless snapshot renders | ships | Desktop headless | `cargo run --release -- out/` (105 screens) | pass | Equations colour states, worksheet and cramped before/after renders inspected. Screenshots stay in scratch state, not in Git. |
| 54 | Interactive desktop window flows | ships | Desktop | — | not run | Would steal the owner's focus; recorded not run per the brief. |
| 55 | Cloud sync / multi-device | missing by design | both | README; Settings → About | pass | Verified absent by design: About states notes stay on this tablet. |
| 56 | Online explainer AI with the user's own key | ships | Android lane | `79b-ai-scroll.png` | not run | Settings require a compatible reader plus a user key. No key was configured, so no explainer call was made. |
| 57 | "Play the demo" explainer demo | demo-only | Android lane | `79b-ai-scroll.png` | not run | Entry seen in SmartNotes AI settings; not played. |
| 58 | Blue-and-orange marks option | ships | Android lane | `79b-ai-scroll.png` | pass | The alternative to green/red exists and is labelled as easier to tell apart. Under the default setting the reader demo used green/red (row 46). |
| 59 | Real S Pen pressure and tilt | ships | Android lane | — | not run | Injected events carry no real stylus pressure/tilt; the physical pen is out of headless reach. |
| 60 | Physical display rendering | ships | Android lane | — | not run | All Android evidence is from the lane's virtual display. |

## Label agreement

README and in-app labels were checked against this evidence. No edits were
needed: every claim tested was either confirmed (for example "notes stay on
this tablet", locked files not being scrambled, grey for unsure) or explicitly
not run. Two wording notes for the owners, neither contradicted by observed
behaviour: About says "Nothing is sent anywhere", which is exact in the
default no-key state (the explainer in row 56 is opt-in with a user key), and
Save as PDF dropped the typed file name's first character into a leading `a`
(`aaudit70-export.pdf`) while still saving correctly.

## Regressions filed

- #194 — an IME suggestion can be committed into the typed graph equation
  (row 12). Observed once under injected bulk input; needs confirmation with
  a physical keyboard. Not fixed here: this audit is read-only.

Counts: see the audit summary comment on #70. Final acceptance for #70
remains blocked on #56, #57 and #68.

