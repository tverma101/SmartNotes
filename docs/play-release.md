# Google Play release

How SmartNotes gets from this repo to a signed Android App Bundle on
Google Play, why the manifest asks for what it asks for, and a draft of the
Play Data safety answers based on what the code actually does.

## What Play required (December 2026)

- An **Android App Bundle** (`.aab`, not an APK) for new apps and updates.
- **targetSdk 36 (Android 16)** or higher for new apps and updates since
  31 August 2026. SmartNotes targets 36; `minSdk` stays 30 (Android 11) —
  nothing the app needs is newer, and older tablets keep working.
- **16 KB page-size support**: apps targeting API 35+ with native code must
  ship 16 KB-aligned libraries for 16 KB page-size devices.
- Signing with an **upload key** your own keystore holds; Play re-signs
  with the app signing key (Play App Signing).

Only `arm64-v8a` is packaged. Play requires 64-bit support, and arm64 is
what current Android tablets and phones run; 32-bit and x86 devices are
intentionally excluded.

## Building

The ordinary APK build is unchanged (debug-signed, for installing beside
yourself on a tablet):

```sh
sh android/build.sh                     # android/build/SmartNotes.apk
```

The release bundle — the store build includes the ONNX reader runtime:

```sh
SMARTNOTES_BUNDLE=1 \
SMARTNOTES_ONNX_READER=1 \
SMARTNOTES_RELEASE_KEYSTORE=/path/outside/the/repo/upload.keystore \
SMARTNOTES_RELEASE_KEY_ALIAS=upload \
SMARTNOTES_RELEASE_KEYSTORE_PASSWORD_FILE=/path/outside/the/repo/ks-password.txt \
  sh android/build.sh                   # android/build/SmartNotes.aab
```

`SMARTNOTES_APP_ID`, `SMARTNOTES_READER_FIXTURE`, `SMARTNOTES_NO_INTERNET`
and `SMARTNOTES_DEBUGGABLE` keep their existing meanings in both paths.

Set `SMARTNOTES_READER_URL=https://...` to the address where the reader
bundle is hosted. Without it, the Play build offers no reader download, and
handwritten lines stay grey while typed lines are still checked. A bundle
build refuses a URL that is not https and refuses
`SMARTNOTES_READER_ALLOW_LOOPBACK_HTTP=1`, which is for test builds only,
and `SMARTNOTES_READER_BUNDLE`, which packs the weights into a private APK.

Environment for a bundle build:

| Variable | Meaning |
|---|---|
| `SMARTNOTES_BUNDLE=1` | Build the `.aab` instead of the APK |
| `SMARTNOTES_RELEASE_KEYSTORE` | Upload keystore path, **outside the repo** |
| `SMARTNOTES_RELEASE_KEY_ALIAS` | Key alias inside it |
| `SMARTNOTES_RELEASE_KEYSTORE_PASSWORD` or `..._PASSWORD_FILE` | Keystore password (file: first line) |
| `SMARTNOTES_RELEASE_KEY_PASSWORD` or `..._PASSWORD_FILE` | Key password; defaults to the keystore password |
| `SMARTNOTES_RELEASE_KEYSTORE_TYPE` | Keystore type (default `PKCS12`) |
| `SMARTNOTES_CACHE` | Download cache (default `~/Library/Caches/smartnotes-build`) |

Rules the build enforces, before the long Rust compile:

- A bundle build without a keystore path, alias or password fails.
- The **debug keystore is refused** — by file name (`debug.keystore`),
  by the default `~/.android/debug.keystore` path, and by the
  `androiddebugkey` alias. A release bundle must never carry the debug key.
- A keystore or password file **inside the repo** is refused.
- No key, password, `.aab` or `.apk` ever enters Git (`.gitignore` covers
  `*.aab`, `*.apk`, `*.keystore`, `android/build/`).

How the bundle is made (no Gradle, same as the APK): cargo builds the Rust
library with `-z max-page-size=16384`, `javac`+`d8` make the dex, `aapt2
compile` + `aapt2 link --proto-format` make the base module, and the
pinned **bundletool 1.18.3** (`bundletool-all-1.18.3.jar`, SHA-256
`a099cfa1…e29`, downloaded from the google/bundletool GitHub release into
the cache above, verified before use exactly like the ONNX Runtime AAR)
wraps it with `build-bundle`. `jarsigner` then signs with the upload key
and the result is verified with `jarsigner -verify`. The signing step passes
passwords through process-local environment variables rather than command-line
arguments, so routine process listings do not expose them. This is not isolation
from other processes running as the same user.

Before bundling, the build checks that **every `.so` is 16 KB aligned**
(every `LOAD` segment: alignment ≥ 16384 and congruent offset/address,
via the NDK's `llvm-readelf`) and fails otherwise. That covers both
`libsmartnotes.so` and, in the store build, `libonnxruntime.so`.

### Testing a bundle locally

Make a universal APK from the bundle and install it on a tablet (use a
test app id via `SMARTNOTES_APP_ID` so it never collides with your own
install):

```sh
java -jar bundletool-all-1.18.3.jar build-apks \
  --bundle=SmartNotes.aab --output=app.apks --mode=universal \
  --ks=/path/upload.keystore --ks-key-alias=upload \
  --ks-pass=file:/path/outside/the/repo/ks-password.txt \
  --key-pass=file:/path/outside/the/repo/key-password.txt
unzip -o app.apks universal.apk
adb install -r universal.apk
```

### Uploading (owner, in Play Console)

1. Create the app in Play Console (package `com.tverma101.smartnotes`),
   enroll in Play App Signing.
2. Upload `android/build/SmartNotes.aab`, signed with your **upload key**.
   Play re-signs with the app signing key it holds; if you lose the upload
   key, Play support can reset it after identity checks — losing the app
   signing key itself is not recoverable, which is why Play holds it.
3. Fill the store listing ([store-listing.md](store-listing.md)) and the Data safety
   section (draft below). The privacy policy URL is
   <https://github.com/tverma101/SmartNotes/blob/main/docs/privacy.md>.
4. Roll out (closed/internal track first).

Keep the upload keystore and its passwords outside this public repo, in a
password manager or equivalent, with a backup. Anyone holding them can
publish updates as you.

## Versioning

`android/version.txt` is the only source of truth — one line,
`<versionName> <versionCode>` (currently `0.2.0 2`):

- Every upload: `versionCode` goes **up by 1**. Never reuse a code, never
  go back; Play rejects duplicates and downgrades.
- `versionName` follows semver (`0.2.0`, `0.3.0`, …).
- `build.sh` stamps both into the manifest copy it links, so the
  attributes in `android/AndroidManifest.xml` are placeholders only.
- `build.sh` also refuses a changed `versionCode` that does not exceed
  the committed one, so a typo'd downgrade fails the build instead of
  Play Console.

## Targeting Android 16 (API 36) on tablets

The three behaviour changes that matter for a tablet app, and how each is
handled. Verified 12 December 2026 on an Android 16 tablet, driven headlessly:
a universal APK generated from the signed `.aab`, installed under a test
app id.

**Large screens: orientation, resizability, aspect ratio.**
For apps targeting API 36, Android 16 ignores orientation/resizability/
aspect-ratio restrictions on displays with smallest width ≥ 600dp — the
app fills the window and is not pillarboxed. SmartNotes declares no
`screenOrientation`, no `resizeableActivity="false"` and no aspect-ratio
limits (it declares `resizeableActivity="true"` and handles
`orientation|screenSize|…` config changes without recreation, because the
page is drawn to the surface it is given). No opt-out property is used:
the app is ready for the unrestricted behaviour. On the test display (824dp
smallest width in both geometries) the window bounds equalled the full
display in landscape (1400×876) and in a portrait resize (876×1400), and
a note created and checked in landscape was intact, tick and all, after
the resize and relaunch. A live rotation of one running display was not
exercised (the test display is fixed-size); the portrait-geometry
relaunch covers the same window/config-change path.

**Edge-to-edge.**
The API 35 opt-out (`windowOptOutEdgeToEdgeEnforcement`) is disabled for
targetSdk 36: the app must draw edge-to-edge and inset its own content.
The shell already does: `setDecorFitsSystemWindows(false)`, transparent
system bars with appearance matched to the theme, and a window-insets
listener that pads the frame by the status-bar/cutout and tappable-element
insets, so the page and dock clear the bars while the background runs
under them (visible in the test screenshots as the clock over the app).

**Predictive back.**
For targetSdk 36 on Android 16, predictive system animations are on by
default and `onBackPressed` is no longer called. The manifest opts in
with `android:enableOnBackInvokedCallback="true"` and `Main` registers an
`OnBackInvokedCallback` (Android 13+) that applies the same rule as the
old override: Rust takes the back (`Pad.back()` — commit text, close a
page, leave for home), or the task steps aside (`moveTaskToBack`). The
`onBackPressed` override remains for pre-13 devices. On the test display, Back
while typing committed the text and dismissed the keyboard (stayed in
the note); a second Back returned to the library with the note saved.
The gesture animation itself is the system's; the callback only decides.

## Permissions and hardware features

Every permission in `android/AndroidManifest.xml`, and what uses it:

| Declaration | Used by | Why |
|---|---|---|
| `RECORD_AUDIO` | `Sound.java` — `MediaRecorder` with `AudioSource.MIC`, MPEG-4/AAC | Voice clips the writer records onto a note. Runtime permission is asked at record time, only when they press record; declining just records nothing. Clips are files (`clip-<id>.m4a`) in the app's private files dir, played back in-app, and **never transmitted anywhere**. |
| `INTERNET` | `ExplainerHttp.java`: one bounded HTTPS `POST`. `ReaderDownload.java`: HTTPS `GET`s of the reader bundle | The optional online explainer and the opt-in reader download (below). Nothing else in the app uses the network: no analytics, no ads, no crash reporting, no accounts. |
| `USE_BIOMETRIC` | `Main.owner()` — the system's `BiometricPrompt`, fingerprint or screen lock | Choosing a new PIN after forgetting the old one. A normal permission: Android grants it at install without asking. The app only learns that the unlock worked, never a fingerprint or the tablet's own PIN. |
| `microphone` feature, `required=false` | — | Tablets without a microphone can still install and use everything except recording. |
| `camera.any` feature, `required=false`, plus an `IMAGE_CAPTURE` `<queries>` entry | `Main.camera()` delegates to the device's camera app | Scanning a worksheet photo goes through the user's own camera app via intent; SmartNotes asks for no `CAMERA` permission and never touches the camera itself. |
| `vulkan.version` 1.3, `required=true` | the wgpu renderer in `core` | The page renderer needs Vulkan 1.3; Play filters out devices without it rather than the app failing at startup. |

No storage permission: notes live in app-private storage, and imports/
exports/backups go through the system file picker (SAF) the writer
drives. `allowBackup="false"`: Android cloud backup is off — notes travel
only in the backup file the writer explicitly exports, and the encrypted
explainer key never travels at all.

## The network, precisely

There are two network uses, and both happen only when the writer asks.

**The optional explainer.**
`ExplainerHttp` sends **one** bounded POST per explanation the writer
asks for, to the provider base URL and model **they entered themselves**,
with the API key they stored (kept in the Android Keystore, never in a
plain file). Before anything is sent, a consent card shows the exact
destination and payload (the step being explained and its context); the
writer can cancel, which sends nothing. Redirects are not followed, the
reply is size- and time-capped, and `network_security.xml` requires HTTPS
everywhere except a loopback proxy on the same device.

**The opt-in reader download (#54).** The store binary ships without the
handwriting reader. When the writer chooses to download it in Settings,
`ReaderDownload` fetches the bundle files over HTTPS from the address baked
in at build time (`SMARTNOTES_READER_URL`). Before installing, it checks
every file against the pins in core, and it installs atomically, so a
corrupted or interrupted download changes nothing. Nothing about the writer
or their notes is sent: these are plain downloads. As with any request, the
host sees the device's IP address. Deleting the reader in Settings removes
the files.

## Data safety — draft answers for Play Console

Drafted 12 December 2026 from a code audit of this tree. The short
version: **notes, recordings and keys stay on the device.** Nothing is
collected by the developer — there is no server, no account system, no
analytics or advertising SDK. The single exception is user-directed: an
explained step is sent to the provider the user configured (above). The
opt-in reader download sends no user data.

| Play question | Draft answer |
|---|---|
| Does the app collect or share user data? | **Shared, only at the user's explicit request**: when the writer asks to explain a step online, the step's text and context are sent to the provider address they configured. The developer collects nothing. |
| Personal info (name, email, address, IDs) | **Not collected.** No account, no sign-in, no name or email anywhere in the code. |
| Audio files | Recordings are made on-device at the writer's request (with the runtime microphone permission), stored on-device, played back on-device. **Not collected, not shared.** |
| Photos / videos | Only via the user's camera app for worksheet scans; the resulting image is processed on-device. **Not collected, not shared.** |
| Files and docs / user content (notes) | Stored on-device. Shared only as in row 1 (explained step), and only in a backup/export file the writer themselves writes somewhere via the file picker. |
| App activity, web browsing | **Not collected.** No analytics, no browsing history access. |
| App info and performance (crash logs, diagnostics) | **Not collected.** No crash-reporting or telemetry SDK. |
| Device or other IDs | **Not collected.** No advertising ID, no analytics ID. |
| Data encrypted in transit | **Yes**: the explainer call and the reader download both use HTTPS (`network_security.xml` requires it; the only exception is loopback on the same device). |
| Can users request deletion? | Yes, on-device: notes, clips and the explainer key are deletable/unsettable in the app. For data a provider received via an explanation, deletion follows that provider's policy — the consent card names the destination before sending. There is no account and nothing held by the developer to delete. |
| Independent security review | No. |
| Committed to Play Families policy | n/a (not a families app) |

Reviewers, and the owner before submitting, should re-check row 1 whenever
a network call is added or changed.

## Verification record (12 December 2026)

- `cargo test --workspace --locked` and
  `cargo clippy --workspace --all-targets --locked -- -D warnings` pass.
- Bundle build refuses: missing keystore/alias/password, the debug
  keystore (path and alias), and keystore/password files inside the repo.
- The 16 KB check passes on `libsmartnotes.so` + `libonnxruntime.so` in
  the store build and fails on a deliberately 4 KB-aligned library.
- Signed `.aab` → bundletool universal APK → installed on an Android 16
  tablet, driven headlessly, under a test app id: created a note,
  typed `2x+6=14` then `2x=8` with the text tool, checker marked the
  second line with a green tick; Back committed the text, second Back
  returned to the library (predictive-back callback path); portrait
  resize (824dp) filled the display with no letterboxing and the note
  persisted; idle logs show `wake=None` with no further frames.
- Not exercised: real S Pen pressure/latency, the physical display, a
  live in-place rotation (fixed-size test display; portrait geometry
  used instead), and any Play Console upload (owner-only).
