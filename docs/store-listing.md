# Google Play store listing

Draft text and answers for the SmartNotes listing in Play Console. The
release steps, permission justifications and Data safety answers are in
[play-release.md](play-release.md). The privacy policy is
[privacy.md](privacy.md).

Every claim below matches what the app does today. In particular,
handwriting checking needs the optional reader download and is labelled
experimental, as it is in the app. Re-check this page against
[high-school-coverage.md](high-school-coverage.md) and
[support-matrix.md](support-matrix.md) before each release that changes
either.

## Main store listing

**App name** (30 characters at most)

> SmartNotes: Notes & Math Check

**Short description** (80 characters at most)

> Handwritten notes for tablets that check math steps. Unsure lines stay grey.

**Full description** (4000 characters at most)

> SmartNotes is a fast notes app for Android tablets and styluses, made for
> students working through high-school math.
>
> CHECK YOUR WORKING, STEP BY STEP
> Write a problem in a question box and work it line by line. SmartNotes
> checks each step exactly, from the line before it, instead of guessing.
> A right step turns green. A wrong step turns red and shows a value where
> it fails, so you can see why. Anything the checker can't prove stays grey:
> it never marks a step right or wrong without proof.
>
> Typed steps are checked out of the box. Checking handwriting needs the
> optional handwriting reader, a free download in Settings. The reader is
> experimental: when it isn't sure what you wrote, the line stays grey.
>
> What it checks: arithmetic and fractions, linear and quadratic equations,
> inequalities, polynomials and rational expressions, exponents and
> logarithms, trigonometric values, identities and equations, sequences and
> series, probability and statistics, and introductory calculus (limits,
> derivatives and integrals). Some topics are only partly covered so far.
>
> WORKSHEETS
> Open a PDF, share one from another app, or photograph a page. Box the
> questions, add room to work, and mark them done. Share or print the
> worksheet as a clean PDF.
>
> GRAPHS
> Type y = x^2 - 4 and see it beside your work. Drag, zoom and tap to read
> points. Sketch a graph by hand and it straightens itself. Drop a typed
> equation onto your sketch and only the part that's off turns red.
>
> A NOTEBOOK THAT KEEPS UP
> - Ball pen, fountain pen, brush and pencil in five widths and 18 colours
> - Highlighter, a stroke or partial eraser, and tidy shapes
> - Circle anything to move, resize, recolour or copy it
> - Text boxes, pictures, PDFs and voice recordings
> - Ten kinds of paper in five colours
> - Folders, tags, favourites, search and a trash that gives notes back
> - Screen PIN (not encryption), light and dark themes, and unencrypted ZIP backups
>
> PRIVATE BY DESIGN
> Your notes stay on your tablet. No account, no ads, no tracking. Checking
> runs offline. If you choose to set up an explanation provider, nothing is
> sent until you see exactly what will go and confirm it.

**App category:** Education. **Tags:** Education, Productivity
(or the closest tags Play offers).

**Contact details:** the developer email and website the owner enters in
Play Console. Website: <https://github.com/tverma101/SmartNotes>.

**Privacy policy URL:**
<https://github.com/tverma101/SmartNotes/blob/main/docs/privacy.md>

## Graphics

The graphics are made outside the repo: screenshots must not be committed
here (see CLAUDE.md), and only synthetic demo ink may appear in them.

| Asset | Play requirement | Source |
| --- | --- | --- |
| App icon | 512 × 512 PNG, 32-bit | The adaptive icon in `android/res/drawable/mark.xml` on white |
| Feature graphic | 1024 × 500 PNG or JPEG, no alpha | The mark and the app name on white |
| Tablet screenshots | 4 to 8, 16:9 or 9:16, each side from 1080 to 7680 px | Synthetic notes on a test tablet |

Suggested screenshots, in order:

1. A question box with a checked linear derivation: green steps, one red
   step with its counterexample.
2. A worksheet PDF with boxed questions and working room.
3. `y = x^2 - 4` graphed beside handwritten work.
4. The library with folders and the pen tray.
5. A grey line beside green ones, captioned "Unsure stays grey".
6. Settings, showing the optional reader download.

## App content answers (draft)

| Question | Draft answer |
| --- | --- |
| Privacy policy | The URL above |
| Ads | No ads |
| App access | All functionality is available without special access. No login |
| Content rating (IARC) | Reference app, education. No violence, sexual content, profanity, drugs, gambling or user-to-user communication. Users cannot share content with other users inside the app. Expected rating: Everyone / PEGI 3 |
| Target audience | 13 to 15, 16 to 17, and 18 and over. Not under 13, so the Families policy does not apply |
| News app | No |
| Data safety | See [play-release.md](play-release.md#data-safety--draft-answers-for-play-console) |
| Government app | No |
| Financial features | None |
| Health | None |

Under-13 users are excluded because the optional explanation feature sends
text to an AI provider the user configures. That is fine for teenagers who
consent on the card, but it does not meet the Families policy's
requirements for children's apps.

## Before submitting

- [ ] Version code raised in `android/version.txt`; bundle built with
      `SMARTNOTES_BUNDLE=1` and the upload key (see play-release.md).
- [ ] `SMARTNOTES_READER_URL` set to the https address that hosts the
      reader bundle, and that address serves the pinned files.
- [ ] Bundle tested with `bundletool` on a tablet: a clean install, typed
      checking, the reader download and delete, then a reopen.
- [ ] Listing text re-read against the current coverage table.
- [ ] Data safety and the privacy policy still match the code: no new
      network use.
