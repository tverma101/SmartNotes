# SmartNotes

A fast handwritten notes app for Android tablets.

![Browsing notes, then writing, drawing, moving, typing and graphing](docs/media/demo.gif)

## What it does

| | |
|---|---|
| Worksheets | Open a PDF, share one from another app, or photograph a page. Each printed question gets its own box, and boxes never move the print. The library shows how many you've marked done |
| Write | Ball pen, fountain pen, brush and pencil, in five widths and 18 colours |
| Highlight | Freehand or ruler-straight |
| Erase | Whole strokes, or just the part you rub |
| Draw shapes | Draw one roughly and it comes out tidy, or pick one and drag |
| Sketch graphs | Rough axes and curves straighten themselves when you lift the pen. One tap undoes it |
| Graph equations | Type `y = x^2 - 4` and see it beside your work. Drag, zoom, tap to read points |
| Check a graph | Drop a typed equation on one you drew. Only the part that's off turns red |
| Select | Circle anything to move, resize, recolour, copy or paste it |
| Type | Text boxes in four sizes, plain or bold |
| Add | Pictures, photos from the camera, PDFs to write on, and sound recordings |
| Pages | Ten kinds of paper in five colours. Add, copy, reorder, delete |
| Organize | Folders, tags, favorites, search, and a trash that gives notes back |
| Share | Save, share or print a note as a PDF (a worksheet goes out clean, without its boxes), or save a page as a picture |
| Lock | Keep notes behind a PIN. Forgot it? Your tablet's own lock resets it |
| Back up | All your notes in one file, and back again without doubling up |
| Settings | Light, dark or match the tablet, what the pen's button does, steadier lines, paper for new notes, and more |

Notes save themselves on the tablet. Nothing is sent anywhere.

Your pens stand in a tray at the foot of the page, with the one in use pulled
up and its sizes and colours beside it. They slide away while you write and
come back when you stop. Box your questions and tap a number to work on one at a time.

## Not yet

- **Checking written math.** You can box a question, but its marks in the sample note
  are a scripted demo. The app can't read handwriting, so your own lines stay
  grey. Only graphs get checked. [The plan](docs/backend.md).
- **Searching handwriting.** Search finds note names and typed words.
- Syncing between devices.

## Gestures

| | |
|---|---|
| Move around | One finger to scroll, two to zoom |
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

## How it's made

Rust, drawn on the GPU with [wgpu](https://wgpu.rs). One shader draws every
box, letter and pen stroke. Nothing redraws unless something changes.

| | |
|---|---|
| `core/` | The whole app. Needs no window, so tests drive it directly. |
| `android/` | A little Java for the screen, pen, keyboard and files |
| `desktop/` | A desktop window, for working on the app |

```sh
cargo test                        # behaviour
cargo run --release -- out/       # pictures of each screen, no window
cargo run --release --example load  # speed on a very full page
```

Copyright 2026 tverma101. Licensed under the [Apache License, Version 2.0](LICENSE).
The [Geist](https://vercel.com/font) typeface is under the
[Open Font License](assets/fonts/OFL.txt).
