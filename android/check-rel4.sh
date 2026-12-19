#!/bin/sh
# Guides the REL-4 tablet checks (issue #258): pinch help, typeset answers
# and the question panel. Saves one screenshot per step under OUT so each
# check has an artifact to compare.
#
# Usage: android/check-rel4.sh <out-dir>
# ADB_SERIAL selects a device. PKG selects the app package.
#
# adb can inject taps and keys, but not a two-finger pinch, so the pinch is
# a prompted manual step; everything around it is captured automatically.
set -eu
OUT="${1:?usage: check-rel4.sh <out-dir>}"
PKG="${PKG:-com.tverma101.smartnotes}"
ADB="${ADB:-adb}"
if [ -n "${ADB_SERIAL:-}" ]; then ADB="$ADB -s $ADB_SERIAL"; fi
mkdir -p "$OUT"

say() { printf '\n== %s\n' "$1"; }
shot() { $ADB exec-out screencap -p > "$OUT/$1.png"; echo "saved $OUT/$1.png"; }
pause() { printf '   %s\n   press Enter when done: ' "$1"; read -r _; }

say "device"
$ADB get-state
$ADB shell getprop ro.product.model | tr -d '\r'
$ADB shell wm size | tr -d '\r'

say "app"
$ADB shell pm list packages "$PKG" | grep -q "$PKG" || {
    echo "$PKG is not installed on this device" >&2
    exit 1
}
$ADB shell am force-stop "$PKG"
$ADB shell am start -n "$PKG/.Main" >/dev/null
sleep 3
shot 0-launch

say "1. question panel"
echo "   Open a note that has question boxes, then tap the sparkle button."
pause "the helper panel is open"
shot 1-panel
echo "   Check: every question row is listed once with its state;"
echo "   the panel fits the screen; no row is clipped; the toggle shows."

say "2. typeset answers"
echo "   Turn on 'Work out typed sums', write a sum in a question, and check it."
pause "the answer is shown typeset (not ink) and the verdict mark is beside it"
shot 2-typeset
echo "   Check: the answer is typeset, the check mark matches the verdict,"
echo "   and nothing overlaps the toolbar or runs off the right edge."

say "3. pinch help"
echo "   adb cannot pinch. Pinch out with two fingers on a checked answer"
echo "   (help text opens), read it, then pinch in again (it closes)."
pause "the help text opened and closed by pinch"
shot 3-pinch
echo "   Check: the help text opens on pinch out, closes on pinch in,"
echo "   stays inside the screen, and does not cover the line it explains."

say "4. ignore and return"
echo "   Reopen the help, tap Ignore, then close the panel."
pause "back on the note"
shot 4-return
echo "   Check: the ignored hint stays closed, the note is unchanged,"
echo "   and no stray panel or toast is left."

say "done"
echo "Screenshots are in $OUT; compare each against its checklist above."
