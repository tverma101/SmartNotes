# SmartNotes privacy policy

Effective 12 December 2026.

SmartNotes is a handwritten notes app for Android tablets. This policy
covers the SmartNotes app published on Google Play. It describes what the
app does with your data, based on the app's own source code, which is
public in this repository.

## In short

- Your notes, drawings, recordings, pictures and PDFs stay on your tablet.
- There is no account and no sign-in. The developer runs no server that
  receives your notes.
- The app has no ads, no analytics, no crash reporting and no tracking.
- The app uses the internet only for two optional things, and only when you
  ask: explaining a step with an AI provider you choose, and downloading
  the handwriting reader.

## What stays on your tablet

Everything you make in SmartNotes is stored in the app's private storage on
your tablet: notes, ink, typed text, graphs, pages, folders and tags,
pictures, imported PDFs, voice recordings and settings. Checking math,
including reading handwriting with the optional reader, runs on the tablet.

Android's automatic cloud backup is turned off for SmartNotes. Your notes
leave the tablet only when you send them yourself: when you save, share or
print a PDF or picture, or export a backup file to a place you choose.

The optional note PIN hides content inside the app; it is a screen lock,
not encryption. SmartNotes does not encrypt individual note files or ZIP
backups with that PIN. A backup includes locked notes, their pictures
and recordings, and the PIN verifier. Someone who has the backup can
read the contents without opening them in SmartNotes. Keep exported
backups in a trusted, private location.

## Permissions

- **Microphone:** used only to record a sound clip when you press record.
  The recording is saved on the tablet and never uploaded.
- **Internet:** used only for the two optional features below.
- **Biometrics:** used only when you forget your PIN. Android asks for your
  fingerprint or screen lock and tells SmartNotes only that it worked.

SmartNotes does not ask for the camera permission. When you take a photo of
a worksheet, Android's camera app takes it and hands the picture to
SmartNotes, which processes it on the tablet. SmartNotes asks for no storage
permission. Files come in and go out through Android's file picker, which
you control.

## Optional: explaining a step online

You can choose to set up an explanation provider. You enter the provider's
address, the model and your own API key. The key is kept encrypted in
Android's Keystore and is never included in backups.

When you ask for an explanation, SmartNotes first shows a consent card
with the exact destination and the exact text it will send: the steps
being explained and the checker's counterexample. Nothing is sent unless
you confirm. Your handwriting ink and page images are never sent. What the
provider does with the text is governed by that provider's own privacy
policy. You can remove the key at any time in Settings.

## Optional: downloading the handwriting reader

The app on Google Play does not include the handwriting reader. If you
choose to download it in Settings, SmartNotes downloads the reader's files
over HTTPS. Before installing them, the app checks them against fixed
fingerprints built into the app. The download sends no information about
you or your notes. As with any download, the server that hosts the files
can see your device's IP address. You can delete the reader in Settings.

## Children

SmartNotes is meant for students aged 13 and over. It collects no personal
information from anyone, of any age.

## Deleting your data

Because your data is on your tablet, you control it. You can delete notes
in the app (deleted notes go to the trash first, then are removed when you
empty it), delete the reader and remove the explanation key in Settings. Uninstalling
SmartNotes removes everything it stored on the tablet. The developer holds
none of your data, so there is nothing to request from the developer.

## Changes

If SmartNotes ever changes what it sends off the tablet, this policy will
be updated before that version is released, and the effective date above
will change. The history of this file is public in this repository.

## Contact

Questions about privacy: open an issue at
<https://github.com/tverma101/SmartNotes/issues>, or use the developer
contact shown on the app's Google Play page.
