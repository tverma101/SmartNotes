#!/bin/sh
# Builds android/build/SmartNotes.apk. No Gradle: cargo, javac, and the SDK's own tools.
# SMARTNOTES_ONNX_READER=1 additionally downloads the pinned ONNX Runtime
# 1.23.1 Android archive (cached outside the repo), verifies its SHA-256,
# packages libonnxruntime.so, and enables the onnx-reader feature.
# SMARTNOTES_APP_ID=<id> builds under a different application id (for
# testing beside an installed production app); the ordinary id is unchanged.
# SMARTNOTES_READER_FIXTURE=1 builds the test-only deterministic reader
# fixture (no model, no ONNX runtime) for lane verification of the Android
# transport. It never ships in the ordinary APK.
# SMARTNOTES_NO_INTERNET=1 strips the INTERNET permission from the built
# manifest copy only (the source manifest is unchanged), so a lane build
# cannot use the network at all. Off by default; the ordinary build keeps
# the permission its explainer needs.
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
FEATURES=""

mkdir -p "$OUT/classes" "$OUT/apk/lib/arm64-v8a"
export CARGO_TARGET_AARCH64_LINUX_ANDROID_LINKER="$BIN/aarch64-linux-android30-clang"
export CARGO_TARGET_AARCH64_LINUX_ANDROID_RUSTFLAGS="-C link-arg=-Wl,-z,max-page-size=16384"
if [ "${SMARTNOTES_ONNX_READER:-}" = "1" ]; then
    CACHE="${SMARTNOTES_CACHE:-$HOME/Library/Caches/smartnotes-build}"
    AAR="$CACHE/onnxruntime-android-1.23.1.aar"
    AAR_URL="https://repo1.maven.org/maven2/com/microsoft/onnxruntime/onnxruntime-android/1.23.1/onnxruntime-android-1.23.1.aar"
    AAR_SHA="61938573eb9dcf9a22e0b838e4d5cb546ba4880735b3fbd7c881e95b12ec1a27"
    SO_SHA="629d677b15742620b008fdeafafcf825e6635de5e650f2728b98cc7c659fbbe5"
    check_sha() {
        actual=$(shasum -a 256 "$2" | awk '{print $1}')
        if [ "$actual" != "$1" ]; then
            echo "SHA-256 mismatch for $2: got $actual" >&2
            exit 1
        fi
    }
    mkdir -p "$CACHE"
    # Verify before the archive enters the cache: download to a temp
    # file, check its SHA-256, then move it in atomically. A corrupt
    # download can therefore never poison the cache. A cached archive
    # is re-verified before every use below.
    if [ ! -f "$AAR" ]; then
        curl -fL -o "$AAR.tmp" "$AAR_URL"
        check_sha "$AAR_SHA" "$AAR.tmp"
        mv "$AAR.tmp" "$AAR"
    fi
    check_sha "$AAR_SHA" "$AAR"
    unzip -p "$AAR" jni/arm64-v8a/libonnxruntime.so > "$OUT/apk/lib/arm64-v8a/libonnxruntime.so.tmp"
    check_sha "$SO_SHA" "$OUT/apk/lib/arm64-v8a/libonnxruntime.so.tmp"
    mv "$OUT/apk/lib/arm64-v8a/libonnxruntime.so.tmp" "$OUT/apk/lib/arm64-v8a/libonnxruntime.so"
    FEATURES="--features onnx-reader"
fi
if [ "${SMARTNOTES_READER_FIXTURE:-}" = "1" ]; then
    if [ "${SMARTNOTES_ONNX_READER:-}" = "1" ]; then
        echo "SMARTNOTES_READER_FIXTURE and SMARTNOTES_ONNX_READER cannot both be 1" >&2
        exit 1
    fi
    FEATURES="--features reader-fixture"
fi

# shellcheck disable=SC2086
cargo build --release --locked --target aarch64-linux-android -p smartnotes-android $FEATURES
cp ../target/aarch64-linux-android/release/libsmartnotes.so "$OUT/apk/lib/arm64-v8a/"

javac -nowarn --release 11 -classpath "$JAR" -d "$OUT/classes" java/com/tverma101/smartnotes/*.java
"$TOOLS/d8" --release --min-api 30 --lib "$JAR" --output "$OUT/apk" "$OUT"/classes/com/tverma101/smartnotes/*.class
"$TOOLS/aapt2" compile --dir res -o "$OUT/res.zip"
MANIFEST=AndroidManifest.xml
if [ -n "${SMARTNOTES_APP_ID:-}" ]; then
    MANIFEST="$OUT/AndroidManifest.xml"
    sed -e "s/package=\"com.tverma101.smartnotes\"/package=\"$SMARTNOTES_APP_ID\"/" \
        -e "s/android:name=\".Main\"/android:name=\"com.tverma101.smartnotes.Main\"/" \
        -e "s/android:name=\".Out\"/android:name=\"com.tverma101.smartnotes.Out\"/" \
        -e "s/android:authorities=\"com.tverma101.smartnotes.out\"/android:authorities=\"$SMARTNOTES_APP_ID.out\"/" \
        AndroidManifest.xml > "$MANIFEST"
fi
if [ "${SMARTNOTES_ONNX_READER:-}" = "1" ]; then
    # Provisioning dlopens libonnxruntime.so from nativeLibraryDir, so the
    # opt-in build must ask Android to extract its libraries at install.
    if [ "$MANIFEST" = AndroidManifest.xml ]; then
        MANIFEST="$OUT/AndroidManifest.xml"
        cp AndroidManifest.xml "$MANIFEST"
    fi
    sed -e "s/android:extractNativeLibs=\"false\"/android:extractNativeLibs=\"true\"/" \
        "$MANIFEST" > "$MANIFEST.tmp"
    mv "$MANIFEST.tmp" "$MANIFEST"
fi
if [ "${SMARTNOTES_NO_INTERNET:-}" = "1" ]; then
    # Offline lane builds only: drop the permission from the manifest copy
    # aapt2 links, never from the source manifest. Without the permission
    # Android gives the app no network access at all.
    if [ "$MANIFEST" = AndroidManifest.xml ]; then
        MANIFEST="$OUT/AndroidManifest.xml"
        cp AndroidManifest.xml "$MANIFEST"
    fi
    sed -e "/android.permission.INTERNET/d" \
        "$MANIFEST" > "$MANIFEST.tmp"
    mv "$MANIFEST.tmp" "$MANIFEST"
fi
if [ "${SMARTNOTES_DEBUGGABLE:-}" = "1" ]; then
    # Lane/test builds only: android:debuggable so `run-as` can inspect the
    # app-private explainer store on a device. An ordinary build never sets
    # this, so production manifests stay non-debuggable.
    if [ "$MANIFEST" = AndroidManifest.xml ]; then
        MANIFEST="$OUT/AndroidManifest.xml"
        cp AndroidManifest.xml "$MANIFEST"
    fi
    sed -e "s/<application /<application android:debuggable=\"true\" /" \
        "$MANIFEST" > "$MANIFEST.tmp"
    mv "$MANIFEST.tmp" "$MANIFEST"
fi
"$TOOLS/aapt2" link -I "$JAR" --manifest "$MANIFEST" --min-sdk-version 30 --target-sdk-version 35 -o "$OUT/raw.apk" "$OUT/res.zip"
# Package the runtime only on an exact opt-in. Testing "is set" here
# would ship a stale libonnxruntime.so from an earlier opt-in build in
# an ordinary (=0 or unset) build that has no reader to load it.
ONNX_SO=""
if [ "${SMARTNOTES_ONNX_READER:-}" = "1" ]; then ONNX_SO="lib/arm64-v8a/libonnxruntime.so"; fi
(cd "$OUT/apk" && zip -q0 ../raw.apk classes.dex lib/arm64-v8a/libsmartnotes.so $ONNX_SO)
"$TOOLS/zipalign" -f -P 16 4 "$OUT/raw.apk" "$OUT/aligned.apk"

if [ ! -f "$KEY" ]; then
    mkdir -p "$(dirname "$KEY")"
    keytool -genkeypair -keystore "$KEY" -storepass android -keypass android -alias androiddebugkey -keyalg RSA -validity 10000 -dname "CN=Android Debug"
fi
"$TOOLS/apksigner" sign --ks "$KEY" --ks-pass pass:android --out "$OUT/SmartNotes.apk" "$OUT/aligned.apk"
ls -lh "$OUT/SmartNotes.apk"
