# SmartNotes

A fast handwritten notes app for Android tablets.

![Browsing notes, then writing, drawing, moving, typing and graphing](docs/media/demo.gif)

## What it does

| | |
|---|---|
| Worksheets | Open a PDF, share one from another app, or photograph a page. Box the questions and add working room where the page has a safe blank cut. The library shows how many you've marked done |
| Check handwritten math | Enable an experimental offline reader to check supported work in a question box, or loose on a plain page with no box drawn. Uncertain lines stay grey |
| Answer sums as you write | With “Answer sums as I write” on, a confident handwritten sum ending in “=” shows its answer in grey beside the ink |
| Steps and answers on the page | Spread two fingers on a line and the next steps unfold under it, one at a time, each with its reason. Tap a line and drag it down to see the right answer and what to do. Both work offline, and only steps the checker proved are shown |
| Format checked work | Show recognized math in typeset form and export a clean copy of a question |
| Write | Ball pen, fountain pen, brush and pencil, in five widths and 18 colours. A checked line can level itself as you write (Settings → Writing) |
| Highlight | Freehand or ruler-straight |
| Erase | Whole strokes, or just the part you rub |
| Draw shapes | Draw one roughly and it comes out tidy, or pick one and drag |
| Sketch graphs | Rough axes and curves straighten themselves when you lift the pen. One tap undoes it |
| Graph equations | Type `y = x^2 - 4` and see it beside your work. Drag, zoom, tap to read points |
| Check a graph | Drop a typed equation on one you drew. Only the part that's off turns red |
| Select | Circle anything to move, resize, recolour, copy or paste it |
| Type | Text boxes in four sizes, plain or bold. A line of maths, such as `int_0^2 x^2 dx =`, is set like a textbook once you put the box down |
| Add | Pictures, photos from the camera, PDFs to write on, and sound recordings |
| Pages | Ten kinds of paper in five colours. Add, copy, reorder, delete |
| Organize | Folders, tags, favorites, search, and a trash that gives notes back |
| Share | Save, share or print a note as a PDF (a worksheet goes out clean, without its boxes), or save a page as a picture |
| Lock | Keep notes behind a PIN. Forgot it? Your tablet's own lock resets it |
| Back up | All your notes in one file, and back again without doubling up |
| Progress | Checked lines are counted by topic on this tablet only, weakest first |
| Settings | Light, dark or match the tablet, what the pen's button does, steadier lines, paper for new notes, and more |

Notes save on the device. Handwriting recognition and checking run offline. With an
explanation provider enabled, you can choose to send the relevant checked steps
and the exact counterexample for an explanation. Ink and page images stay on the device.

Your pens stand in a tray at the foot of the page, with the one in use pulled
up and its sizes and colours beside it. They slide away while you write and
come back when you stop. Box your questions and tap a number to work on one at a time.

If an import finds no questions, use the Question tool to draw a box. Write the
starting equation or claim inside the box so the checker can use it. Imported
print stays visible as a reference. A question's **Clean copy** exports recognized
handwriting. Use the whole note's **PDF** action to include typed text.

On a plain page the same reader also checks handwriting loose, with no box
drawn, while **Check math as you write** is on (Settings → SmartNotes AI, on by
default; it does nothing without a reader). Lines are grouped into questions by
the gaps between them, and only a line the checker has decided (right, wrong, or
true only where both sides are defined) gets a mark beside it — words, doodles and unreadable ink show nothing, and
loose verdicts never count in the worksheet totals, the question menu or
exports. Drawing a box over loose writing hands it to the box. Loose checking
never runs on an imported page. A written question number at the start of a
line (“1.”, “2)”) is set aside before checking where the transcript separates
it reliably; where it cannot be, the line stays grey.

## Not yet

- **Searching handwriting.** Search finds note names and typed words.
- Syncing between devices.

## Gestures

| | |
|---|---|
| Move around | One finger to scroll, two to zoom |
| Add worksheet room | On the page view, put one finger above a question's bottom edge and one below it. Spread vertically and release |
| See the steps | Spread two fingers on a line, handwritten or typed, or on a question such as `dy/dx =`. A little shows the next step, all the way shows every step to the answer. Between two right lines it shows the work you skipped. Pinch to fold them away. A trackpad works too |
| See the answer | Tap a line, then drag it down. A wrong line shows how it should read, a right one shows what you did and where it ends up. Let go early to put it back |
| Check a line | Tap it to see why it is right, wrong or unsure |
| Undo, redo | Two-finger tap, three-finger tap |
| Erase quickly | Hold the pen's button (or choose what it does in Settings) |
| Straighten a line | Hold the pen still at the end of it |
| Check a graph you drew | Hold a typed equation, then drag it onto the graph |
| A note's menu | Hold the note |
| Paste | Hold a finger on the page |
| All of a tool's settings | Tap the tool again |

## Build it

You need Rust, Java, and the Android SDK with an NDK. The app runs on
Android 11 and up.

```sh
rustup target add aarch64-linux-android
./android/build.sh        # makes android/build/SmartNotes.apk
```

On a computer:

```sh
cargo run --release --bin desktop
```

Desktop PDF open and save need a native file dialog; opening also needs
Poppler's `pdfinfo` and `pdftoppm` on `PATH`. See [the backend notes](docs/backend.md).

Handwritten lines stay grey until a compatible reader is configured. On
Android you can download the reader once from Settings → SmartNotes AI
(then reading stays on the device), or follow the experimental setup for a
local bundle and runtime.
[Offline reader setup](docs/backend.md#reader-wiring-experimental)

## How it's made

Rust, drawn on the GPU with [wgpu](https://wgpu.rs). One shader draws every
box, letter and pen stroke. Nothing redraws unless something changes.

| | |
|---|---|
| `core/` | The whole app. Needs no window, so tests drive it directly. |
| `android/` | A little Java for the screen, pen, keyboard and files |
| `desktop/` | A desktop window, for working on the app |

```sh
cargo test                        # behaviour; not --release, which relinks every test
cargo run --release -- out/       # pictures of each screen, no window
cargo run --release --example load  # speed on a very full page
```

Copyright 2026 tverma101. Licensed under the [Apache License, Version 2.0](LICENSE).
The [Geist](https://vercel.com/font) typeface is under the
[Open Font License](assets/fonts/OFL.txt), and so are
[KaTeX's maths fonts](https://katex.org), under
[their copy of it](assets/fonts/KaTeX-OFL.txt).
