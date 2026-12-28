#!/bin/sh
# Pushes the pinned line reader bundle into an app's external files dir, from
# where the app copies and verifies it on next launch.
# Usage: android/push-reader.sh <bundle-dir> [package]
# ADB_SERIAL selects a device. SMARTNOTES_ONNX_CALIBRATION optionally names
# a calibration file to push alongside the bundle files.
set -eu
BUNDLE="${1:?usage: push-reader.sh <bundle-dir> [package]}"
PKG="${2:-com.tverma101.smartnotes}"
ADB="${ADB:-adb}"
if [ -n "${ADB_SERIAL:-}" ]; then ADB="$ADB -s $ADB_SERIAL"; fi
DEST="/sdcard/Android/data/$PKG/files/reader"
$ADB shell mkdir -p "$DEST"
for f in config.json encoder_int8.onnx decoder_step_int8.onnx tokenizer.json MANIFEST.json; do
    if [ ! -f "$BUNDLE/$f" ]; then echo "missing $BUNDLE/$f" >&2; exit 1; fi
    $ADB push "$BUNDLE/$f" "$DEST/$f"
done
CAL="${SMARTNOTES_ONNX_CALIBRATION:-}"
if [ -z "$CAL" ] && [ -f "$BUNDLE/tablet-reading-calibration.json" ]; then
    CAL="$BUNDLE/tablet-reading-calibration.json"
fi
if [ -n "$CAL" ]; then
    $ADB push "$CAL" "$DEST/tablet-reading-calibration.json"
fi
# Pushed files are owned by the shell user; the app runs as its own uid
# and needs read access to provision them.
$ADB shell chmod -R a+rX "$DEST"
echo "bundle pushed to $DEST (package $PKG); relaunch the app to provision it"
