#!/bin/sh
# Builds android/build/SmartNotes.apk. No Gradle: cargo, javac, and the SDK's own tools.
set -eu
cd "$(dirname "$0")"
SDK="${ANDROID_HOME:-$HOME/Library/Android/sdk}"
newest() { ls -d "$1"/* | sort -V | tail -1; }
TOOLS=$(newest "$SDK/build-tools")
NDK="${ANDROID_NDK_HOME:-$(newest "$SDK/ndk")}"
JAR="$(newest "$SDK/platforms")/android.jar"
BIN="$(newest "$NDK/toolchains/llvm/prebuilt")/bin"
KEY="${KEYSTORE:-$HOME/.android/debug.keystore}"
OUT=build

mkdir -p "$OUT/classes" "$OUT/apk/lib/arm64-v8a"
export CARGO_TARGET_AARCH64_LINUX_ANDROID_LINKER="$BIN/aarch64-linux-android30-clang"
export CARGO_TARGET_AARCH64_LINUX_ANDROID_RUSTFLAGS="-C link-arg=-Wl,-z,max-page-size=16384"
cargo build --release --locked --target aarch64-linux-android -p smartnotes-android
cp ../target/aarch64-linux-android/release/libsmartnotes.so "$OUT/apk/lib/arm64-v8a/"

javac -nowarn --release 11 -classpath "$JAR" -d "$OUT/classes" java/com/tverma101/smartnotes/*.java
"$TOOLS/d8" --release --min-api 30 --lib "$JAR" --output "$OUT/apk" "$OUT"/classes/com/tverma101/smartnotes/*.class
"$TOOLS/aapt2" compile --dir res -o "$OUT/res.zip"
"$TOOLS/aapt2" link -I "$JAR" --manifest AndroidManifest.xml --min-sdk-version 30 --target-sdk-version 35 -o "$OUT/raw.apk" "$OUT/res.zip"
(cd "$OUT/apk" && zip -q0 ../raw.apk classes.dex lib/arm64-v8a/libsmartnotes.so)
"$TOOLS/zipalign" -f -P 16 4 "$OUT/raw.apk" "$OUT/aligned.apk"

if [ ! -f "$KEY" ]; then
    mkdir -p "$(dirname "$KEY")"
    keytool -genkeypair -keystore "$KEY" -storepass android -keypass android -alias androiddebugkey -keyalg RSA -validity 10000 -dname "CN=Android Debug"
fi
"$TOOLS/apksigner" sign --ks "$KEY" --ks-pass pass:android --out "$OUT/SmartNotes.apk" "$OUT/aligned.apk"
ls -lh "$OUT/SmartNotes.apk"
