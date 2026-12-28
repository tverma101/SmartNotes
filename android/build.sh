#!/bin/sh
# Builds android/build/SmartNotes.apk. No Gradle: cargo, javac, and the SDK's own tools.
# SMARTNOTES_ONNX_READER=1 additionally downloads the pinned ONNX Runtime
# 1.23.1 Android archive (cached outside the repo), verifies its SHA-256,
# packages libonnxruntime.so, and enables the onnx-reader feature.
# SMARTNOTES_APP_ID=<id> builds under a different application id (for
# testing beside an installed production app); the ordinary id is unchanged.
# Non-production app ids automatically use the blue DEV launcher icon from
# android/dev-res and a label containing "Dev" so test installs cannot be
# confused with the main app. Override the name with SMARTNOTES_APP_LABEL=<label>
# (test ids must still contain "Dev").
# SMARTNOTES_DEV_ICON=1 forces the dev icon even on the ordinary app id.
# SMARTNOTES_READER_FIXTURE=1 builds the test-only deterministic reader
# fixture (no model, no ONNX runtime) for test-build verification of the Android
# transport. It never ships in the ordinary APK.
# SMARTNOTES_READER_URL=<base> bakes the opt-in reader download address
# into this build (a generated ReaderUrl class; nothing is committed).
# The app downloads the bundle from there only when the writer opts in
# from Settings, and verifies it against core's pins before installing.
# SMARTNOTES_READER_BUNDLE=<folder> packs the exported reader bundle in
# that folder into the APK (assets/reader/), so handwriting is read as
# soon as the app is installed. It implies SMARTNOTES_ONNX_READER=1. For a
# copy on your own tablet only: the weights stay out of the repo, and a
# release bundle or a build with a download address refuses it.
# SMARTNOTES_READER_ALLOW_LOOPBACK_HTTP=1 additionally allows a plain
# http://127.0.0.1 address, for test builds against a local server only.
# A release build must never set it: production downloads are https.
# SMARTNOTES_NO_INTERNET=1 strips the INTERNET permission from the built
# manifest copy only (the source manifest is unchanged), so a test build
# cannot use the network at all. Off by default; the ordinary build keeps
# the permission its explainer needs.
# SMARTNOTES_BUNDLE=1 builds a Google Play release bundle
# (android/build/SmartNotes.aab) instead of the APK: aapt2 proto-format
# linking plus the pinned, SHA-256-verified bundletool, signed with the
# upload keystore named by SMARTNOTES_RELEASE_KEYSTORE (alias
# SMARTNOTES_RELEASE_KEY_ALIAS; passwords from
# SMARTNOTES_RELEASE_KEYSTORE_PASSWORD / _FILE and
# SMARTNOTES_RELEASE_KEY_PASSWORD / _FILE, files outside the repo).
# The debug keystore is refused. See docs/play-release.md.
# versionName/versionCode come from android/version.txt alone; the
# manifest copy linked here is stamped from it on every build.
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
# Play has required new apps and updates to target Android 16 (API 36)
# since 31 August 2026. minSdk stays 30 (Android 11): nothing the app
# needs is newer, and older tablets keep working. See docs/play-release.md.
MIN_SDK=30
TARGET_SDK=36

# One source of truth for versionName + versionCode: android/version.txt
# ("<versionName> <versionCode>"). The linked manifest copy below is
# stamped from it, so the source manifest's attributes are placeholders.
# A changed versionCode must exceed the one committed at HEAD: uploads
# only ever go up, and a code must never be reused.
# shellcheck disable=SC2046 # intentional: split the one version line into fields
set -- $(grep -v '^#' version.txt)
VERSION_NAME="${1:-}"
VERSION_CODE="${2:-}"
case "$VERSION_NAME" in
    ''|*[!0-9A-Za-z.-]*|.*|-*) echo "bad versionName in android/version.txt: '$VERSION_NAME'" >&2; exit 1 ;;
esac
case "$VERSION_CODE" in
    ''|*[!0-9]*) echo "bad versionCode in android/version.txt: '$VERSION_CODE'" >&2; exit 1 ;;
esac
HEAD_CODE=$(git -C .. show HEAD:android/version.txt 2>/dev/null | grep -v '^#' | awk '$2 != "" {print $2}')
if [ -n "$HEAD_CODE" ] && [ "$VERSION_CODE" != "$HEAD_CODE" ] && [ "$VERSION_CODE" -le "$HEAD_CODE" ] 2>/dev/null; then
    echo "versionCode $VERSION_CODE does not exceed the committed $HEAD_CODE; versionCodes only go up" >&2
    exit 1
fi

check_sha() {
    if command -v sha256sum >/dev/null 2>&1; then
        actual=$(sha256sum "$2" | awk '{print $1}')
    elif command -v shasum >/dev/null 2>&1; then
        actual=$(shasum -a 256 "$2" | awk '{print $1}')
    else
        echo "no SHA-256 tool found (need sha256sum or shasum)" >&2
        exit 1
    fi
    if [ -z "$actual" ] || [ "$actual" != "$1" ]; then
        echo "SHA-256 mismatch for $2: got ${actual:-nothing}" >&2
        exit 1
    fi
}

APP_ID="${SMARTNOTES_APP_ID:-com.tverma101.smartnotes}"
case "$APP_ID" in
    ''|*[!0-9A-Za-z._]*) echo "bad SMARTNOTES_APP_ID: '$APP_ID'" >&2; exit 1 ;;
esac
IS_DEV=0
if [ "$APP_ID" != "com.tverma101.smartnotes" ] || [ "${SMARTNOTES_DEV_ICON:-}" = "1" ]; then
    IS_DEV=1
fi
APP_LABEL="${SMARTNOTES_APP_LABEL:-}"
if [ -z "$APP_LABEL" ] && [ "$IS_DEV" = "1" ]; then
    # A test id whose last part ends in a number keeps that number in its label.
    ID_TAIL="${APP_ID##*.}"
    ID_NUM="${ID_TAIL##*[!0-9]}"
    if [ -n "$ID_NUM" ] && [ "$ID_NUM" != "$ID_TAIL" ]; then
        APP_LABEL="SmartNotes Dev L$ID_NUM"
    else
        APP_LABEL="SmartNotes Dev"
    fi
fi
if [ -n "$APP_LABEL" ]; then
    case "$APP_LABEL" in
        *\"*|*\&*|*\<*|*\>*|*\\*|*/*)
            echo "SMARTNOTES_APP_LABEL contains an unsupported character: '$APP_LABEL'" >&2
            exit 1 ;;
    esac
fi
if [ "$APP_ID" != "com.tverma101.smartnotes" ]; then
    case "$APP_LABEL" in
        *[Dd][Ee][Vv]*) ;;
        *)
            echo "refusing test build without 'Dev' in app label: '$APP_LABEL'" >&2
            exit 1 ;;
    esac
fi

# The packed reader bundle, checked before the long cargo build. Core
# verifies every file against its pins again before installing it.
READER_BUNDLE="${SMARTNOTES_READER_BUNDLE:-}"
if [ -n "$READER_BUNDLE" ]; then
    if [ "${SMARTNOTES_BUNDLE:-}" = "1" ]; then
        echo "refusing SMARTNOTES_READER_BUNDLE in a release bundle: the weights are for your own tablet only" >&2
        exit 1
    fi
    if [ -n "${SMARTNOTES_READER_URL:-}" ]; then
        echo "SMARTNOTES_READER_BUNDLE and SMARTNOTES_READER_URL cannot both be set" >&2
        exit 1
    fi
    for f in config.json encoder_int8.onnx decoder_step_int8.onnx tokenizer.json MANIFEST.json; do
        if [ ! -f "$READER_BUNDLE/$f" ]; then
            echo "SMARTNOTES_READER_BUNDLE has no $f: $READER_BUNDLE" >&2
            exit 1
        fi
    done
    SMARTNOTES_ONNX_READER=1
fi

# Every LOAD segment of every .so under $1 must be at least 16 KB
# aligned (segment alignment >= 16384 and p_vaddr == p_offset modulo
# the alignment): Play requires 16 KB page-size support for apps
# targeting API 35+, and a bundle carrying an unaligned library is
# rejected. Fails the build on the first offender.
check_16kb() {
    find "$1" -name '*.so' | while read -r so; do
        "$BIN/llvm-readelf" -lW "$so" | awk '$1 == "LOAD" { print $2, $3, $NF }' \
        | while read -r off vaddr align; do
            a=$((align))
            if [ "$a" -lt 16384 ] || [ $((off % a)) -ne $((vaddr % a)) ]; then
                echo "not 16 KB aligned: $so (LOAD align $align)" >&2
                exit 1
            fi
        done || exit 1
    done
}

# Release-bundle signing setup, validated before the long cargo build
# so a misconfigured or debug-key-signed release fails fast. Passwords
# come from the environment or a password file's first line; both the
# keystore and any password file must live outside this repo.
RELEASE_KS=""
RELEASE_KS_PASS=""
RELEASE_KEY_PASS=""
RELEASE_ALIAS=""
if [ "${SMARTNOTES_BUNDLE:-}" = "1" ]; then
    if [ "$IS_DEV" = "1" ]; then
        echo "refusing release bundle with dev app id or dev icon" >&2
        exit 1
    fi
    # A Play bundle downloads the reader over https only.
    if [ "${SMARTNOTES_READER_ALLOW_LOOPBACK_HTTP:-}" = "1" ]; then
        echo "refusing SMARTNOTES_READER_ALLOW_LOOPBACK_HTTP=1 in a release bundle" >&2
        exit 1
    fi
    case "${SMARTNOTES_READER_URL:-}" in
        ""|https://*) ;;
        *) echo "SMARTNOTES_READER_URL must be https:// in a release bundle" >&2; exit 1 ;;
    esac
    RELEASE_KS="${SMARTNOTES_RELEASE_KEYSTORE:-}"
    RELEASE_ALIAS="${SMARTNOTES_RELEASE_KEY_ALIAS:-}"
    if [ -z "$RELEASE_KS" ] || [ -z "$RELEASE_ALIAS" ]; then
        echo "SMARTNOTES_BUNDLE=1 needs SMARTNOTES_RELEASE_KEYSTORE=<upload keystore> and SMARTNOTES_RELEASE_KEY_ALIAS=<alias>" >&2
        exit 1
    fi
    if [ ! -f "$RELEASE_KS" ]; then
        echo "release keystore not found: $RELEASE_KS" >&2
        exit 1
    fi
    REPO_DIR=$(cd .. && pwd -P)
    KS_ABS=$(cd "$(dirname "$RELEASE_KS")" && pwd -P)/$(basename "$RELEASE_KS")
    case "$KS_ABS" in
        "$REPO_DIR"/*)
            echo "refusing a keystore inside the repo: $KS_ABS" >&2
            exit 1 ;;
    esac
    case "$(basename "$RELEASE_KS")" in
        debug.keystore)
            echo "refusing the debug keystore for a release bundle: $RELEASE_KS" >&2
            exit 1 ;;
    esac
    if [ "$KS_ABS" = "$HOME/.android/debug.keystore" ] || [ "$RELEASE_ALIAS" = "androiddebugkey" ]; then
        echo "refusing the debug key for a release bundle" >&2
        exit 1
    fi
    read_password() {
        # $1 = env value, $2 = file path; prints the password (file's first line wins).
        if [ -n "$2" ]; then
            if [ ! -f "$2" ]; then echo "password file not found: $2" >&2; exit 1; fi
            PW_ABS=$(cd "$(dirname "$2")" && pwd -P)/$(basename "$2")
            case "$PW_ABS" in
                "$REPO_DIR"/*) echo "refusing a password file inside the repo: $PW_ABS" >&2; exit 1 ;;
            esac
            head -1 "$2" | tr -d '\r'
        else
            printf '%s' "$1"
        fi
    }
    RELEASE_KS_PASS=$(read_password "${SMARTNOTES_RELEASE_KEYSTORE_PASSWORD:-}" "${SMARTNOTES_RELEASE_KEYSTORE_PASSWORD_FILE:-}")
    RELEASE_KEY_PASS=$(read_password "${SMARTNOTES_RELEASE_KEY_PASSWORD:-}" "${SMARTNOTES_RELEASE_KEY_PASSWORD_FILE:-}")
    if [ -z "$RELEASE_KEY_PASS" ]; then RELEASE_KEY_PASS="$RELEASE_KS_PASS"; fi
    if [ -z "$RELEASE_KS_PASS" ]; then
        echo "set SMARTNOTES_RELEASE_KEYSTORE_PASSWORD or SMARTNOTES_RELEASE_KEYSTORE_PASSWORD_FILE" >&2
        exit 1
    fi
fi

# Never dex stale class files from an earlier source tree.
rm -rf "$OUT/classes"
mkdir -p "$OUT/classes" "$OUT/apk/lib/arm64-v8a"
export CARGO_TARGET_AARCH64_LINUX_ANDROID_LINKER="$BIN/aarch64-linux-android30-clang"
export CARGO_TARGET_AARCH64_LINUX_ANDROID_RUSTFLAGS="-C link-arg=-Wl,-z,max-page-size=16384"
if [ "${SMARTNOTES_ONNX_READER:-}" = "1" ]; then
    CACHE="${SMARTNOTES_CACHE:-$HOME/Library/Caches/smartnotes-build}"
    AAR="$CACHE/onnxruntime-android-1.23.1.aar"
    AAR_URL="https://repo1.maven.org/maven2/com/microsoft/onnxruntime/onnxruntime-android/1.23.1/onnxruntime-android-1.23.1.aar"
    AAR_SHA="61938573eb9dcf9a22e0b838e4d5cb546ba4880735b3fbd7c881e95b12ec1a27"
    SO_SHA="629d677b15742620b008fdeafafcf825e6635de5e650f2728b98cc7c659fbbe5"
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

if [ "${SMARTNOTES_BUNDLE:-}" = "1" ]; then
    CARGO_PROFILE_ARGS="--profile dist"
    CARGO_PROFILE_DIR="dist"
else
    CARGO_PROFILE_ARGS="--release"
    CARGO_PROFILE_DIR="release"
fi

# shellcheck disable=SC2086
TARGET_DIR=$(../scripts/cargo-fast --print-target)
../scripts/cargo-fast build $CARGO_PROFILE_ARGS --locked --target aarch64-linux-android -p smartnotes-android $FEATURES
cp "$TARGET_DIR/aarch64-linux-android/$CARGO_PROFILE_DIR/libsmartnotes.so" "$OUT/apk/lib/arm64-v8a/"

READER_URL="${SMARTNOTES_READER_URL:-}"
case "$READER_URL" in
    *\"*|*\\*|*" "*) echo "SMARTNOTES_READER_URL contains a character that cannot be baked in" >&2; exit 1 ;;
esac
ALLOW_LOOPBACK=false
if [ "${SMARTNOTES_READER_ALLOW_LOOPBACK_HTTP:-}" = "1" ]; then ALLOW_LOOPBACK=true; fi
REGEN="$OUT/src/com/tverma101/smartnotes"
mkdir -p "$REGEN"
{
    printf 'package com.tverma101.smartnotes;\n\n'
    printf '/** Generated by build.sh from the build environment. Never committed. */\n'
    printf 'final class ReaderUrl {\n'
    printf '    static final String BASE_URL = "%s";\n' "$READER_URL"
    printf '    static final boolean ALLOW_LOOPBACK_HTTP = %s;\n' "$ALLOW_LOOPBACK"
    printf '}\n'
} > "$REGEN/ReaderUrl.java"

javac -nowarn --release 11 -classpath "$JAR" -d "$OUT/classes" java/com/tverma101/smartnotes/*.java "$REGEN/ReaderUrl.java"
"$TOOLS/d8" --release --min-api 30 --lib "$JAR" --output "$OUT/apk" "$OUT"/classes/com/tverma101/smartnotes/*.class
if [ "$IS_DEV" = "1" ]; then
    # Dev/test builds overlay android/dev-res onto a temp copy so the source
    # res/ directory and the production APK icon remain untouched.
    rm -rf "$OUT/res-dev"
    cp -R res "$OUT/res-dev"
    cp -R dev-res/. "$OUT/res-dev/"
    "$TOOLS/aapt2" compile --dir "$OUT/res-dev" -o "$OUT/res.zip"
else
    "$TOOLS/aapt2" compile --dir res -o "$OUT/res.zip"
fi
# The linked manifest is always a copy: versionName/versionCode are
# stamped from android/version.txt, and the opt-in rewrites below only
# ever touch the copy, never the source.
MANIFEST="$OUT/AndroidManifest.xml"
sed -e "s/android:versionCode=\"[0-9]*\"/android:versionCode=\"$VERSION_CODE\"/" \
    -e "s/android:versionName=\"[^\"]*\"/android:versionName=\"$VERSION_NAME\"/" \
    AndroidManifest.xml > "$MANIFEST"
if [ "$APP_ID" != "com.tverma101.smartnotes" ]; then
    sed -e "s/package=\"com.tverma101.smartnotes\"/package=\"$APP_ID\"/" \
        -e "s/android:name=\".Main\"/android:name=\"com.tverma101.smartnotes.Main\"/" \
        -e "s/android:name=\".Out\"/android:name=\"com.tverma101.smartnotes.Out\"/" \
        -e "s/android:authorities=\"com.tverma101.smartnotes.out\"/android:authorities=\"$APP_ID.out\"/" \
        "$MANIFEST" > "$MANIFEST.tmp"
    mv "$MANIFEST.tmp" "$MANIFEST"
fi
if [ -n "$APP_LABEL" ]; then
    sed -e "s/android:label=\"SmartNotes\"/android:label=\"$APP_LABEL\"/" \
        "$MANIFEST" > "$MANIFEST.tmp"
    mv "$MANIFEST.tmp" "$MANIFEST"
fi
if [ "${SMARTNOTES_ONNX_READER:-}" = "1" ]; then
    # Provisioning dlopens libonnxruntime.so from nativeLibraryDir, so the
    # opt-in build must ask Android to extract its libraries at install.
    sed -e "s/android:extractNativeLibs=\"false\"/android:extractNativeLibs=\"true\"/" \
        "$MANIFEST" > "$MANIFEST.tmp"
    mv "$MANIFEST.tmp" "$MANIFEST"
fi
if [ "${SMARTNOTES_NO_INTERNET:-}" = "1" ]; then
    # Offline test builds only: drop the permission from the manifest copy
    # aapt2 links, never from the source manifest. Without the permission
    # Android gives the app no network access at all.
    sed -e "/android.permission.INTERNET/d" \
        "$MANIFEST" > "$MANIFEST.tmp"
    mv "$MANIFEST.tmp" "$MANIFEST"
fi
if [ "${SMARTNOTES_DEBUGGABLE:-}" = "1" ]; then
    # Test builds only: android:debuggable so `run-as` can inspect the
    # app-private explainer store on a device. An ordinary build never sets
    # this, so production manifests stay non-debuggable.
    sed -e "s/<application /<application android:debuggable=\"true\" /" \
        "$MANIFEST" > "$MANIFEST.tmp"
    mv "$MANIFEST.tmp" "$MANIFEST"
fi
# Package the runtime only on an exact opt-in. Testing "is set" here
# would ship a stale libonnxruntime.so from an earlier opt-in build in
# an ordinary (=0 or unset) build that has no reader to load it.
ONNX_SO=""
if [ "${SMARTNOTES_ONNX_READER:-}" = "1" ]; then ONNX_SO="lib/arm64-v8a/libonnxruntime.so"; fi

if [ "${SMARTNOTES_BUNDLE:-}" = "1" ]; then
    # Release bundle: proto-format linking makes a base module zip;
    # dex and libraries join it, pinned bundletool wraps the module
    # into the .aab, and jarsigner signs it with the upload key.
    # Play re-signs with the app signing key; ours is only the upload key.
    "$TOOLS/aapt2" link --proto-format -I "$JAR" --manifest "$MANIFEST" --min-sdk-version "$MIN_SDK" --target-sdk-version "$TARGET_SDK" -o "$OUT/rawproto.zip" "$OUT/res.zip"
    # bundletool's module layout wants the manifest under manifest/,
    # where aapt2's proto link puts it at the zip root.
    rm -rf "$OUT/module"
    mkdir -p "$OUT/module/manifest"
    unzip -q -o "$OUT/rawproto.zip" -d "$OUT/module"
    mv "$OUT/module/AndroidManifest.xml" "$OUT/module/manifest/AndroidManifest.xml"
    mkdir -p "$OUT/module/dex"
    cp "$OUT/apk/classes.dex" "$OUT/module/dex/classes.dex"
    rm -f "$OUT/base.zip"
    (cd "$OUT/module" && zip -q0 ../base.zip -r .)
    (cd "$OUT/apk" && zip -q0 ../base.zip lib/arm64-v8a/libsmartnotes.so $ONNX_SO)
    check_16kb "$OUT/apk/lib"
    BT_VERSION="1.18.3"
    BT_SHA="a099cfa1543f55593bc2ed16a70a7c67fe54b1747bb7301f37fdfd6d91028e29"
    BT_CACHE="${SMARTNOTES_CACHE:-$HOME/Library/Caches/smartnotes-build}"
    BUNDLETOOL="$BT_CACHE/bundletool-all-$BT_VERSION.jar"
    mkdir -p "$BT_CACHE"
    if [ ! -f "$BUNDLETOOL" ]; then
        curl -fL -o "$BUNDLETOOL.tmp" "https://github.com/google/bundletool/releases/download/$BT_VERSION/bundletool-all-$BT_VERSION.jar"
        check_sha "$BT_SHA" "$BUNDLETOOL.tmp"
        mv "$BUNDLETOOL.tmp" "$BUNDLETOOL"
    fi
    check_sha "$BT_SHA" "$BUNDLETOOL"
    java -jar "$BUNDLETOOL" build-bundle --modules="$OUT/base.zip" --output="$OUT/SmartNotes.unsigned.aab"
    jarsigner -keystore "$RELEASE_KS" -storetype "${SMARTNOTES_RELEASE_KEYSTORE_TYPE:-PKCS12}" \
        -storepass "$RELEASE_KS_PASS" -keypass "$RELEASE_KEY_PASS" \
        "$OUT/SmartNotes.unsigned.aab" "$RELEASE_ALIAS"
    mv "$OUT/SmartNotes.unsigned.aab" "$OUT/SmartNotes.aab"
    jarsigner -verify "$OUT/SmartNotes.aab" >/dev/null
    ls -lh "$OUT/SmartNotes.aab"
else
    "$TOOLS/aapt2" link -I "$JAR" --manifest "$MANIFEST" --min-sdk-version "$MIN_SDK" --target-sdk-version "$TARGET_SDK" -o "$OUT/raw.apk" "$OUT/res.zip"
    check_16kb "$OUT/apk/lib"
    (cd "$OUT/apk" && zip -q0 ../raw.apk classes.dex lib/arm64-v8a/libsmartnotes.so $ONNX_SO)
    # Fresh every time, so no build ever packs an earlier one's weights.
    rm -rf "$OUT/packed"
    if [ -n "$READER_BUNDLE" ]; then
        mkdir -p "$OUT/packed/assets/reader"
        for f in config.json encoder_int8.onnx decoder_step_int8.onnx tokenizer.json MANIFEST.json tablet-reading-calibration.json; do
            if [ -f "$READER_BUNDLE/$f" ]; then cp "$READER_BUNDLE/$f" "$OUT/packed/assets/reader/"; fi
        done
        (cd "$OUT/packed" && zip -q0r ../raw.apk assets)
        rm -rf "$OUT/packed"
    fi
    "$TOOLS/zipalign" -f -P 16 4 "$OUT/raw.apk" "$OUT/aligned.apk"

    if [ ! -f "$KEY" ]; then
        mkdir -p "$(dirname "$KEY")"
        keytool -genkeypair -keystore "$KEY" -storepass android -keypass android -alias androiddebugkey -keyalg RSA -validity 10000 -dname "CN=Android Debug"
    fi
    "$TOOLS/apksigner" sign --ks "$KEY" --ks-pass pass:android --out "$OUT/SmartNotes.apk" "$OUT/aligned.apk"
    ls -lh "$OUT/SmartNotes.apk"
fi
