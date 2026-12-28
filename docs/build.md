# Build profiles and speed

The repository owns the Cargo profiles and the fast command. No home-directory configuration is required.

## Profiles

| Profile | Used for | Main settings |
|---|---|---|
| `dev` | Tests and normal development | File:line debug info, dependency debug info off, hot image/text packages at `opt-level = 2` |
| `release` | Local snapshots, desktop, benches, Android APK | `opt-level = 2`, LTO off, incremental on, strip, panic abort |
| `dist` | Play bundle and distribution | `opt-level = 3`, fat LTO, one codegen unit, incremental off |

`release` keeps local rebuilds fast. `dist` is the only profile for a shipping bundle. The Android script uses `release` for an APK and `dist` when `SMARTNOTES_BUNDLE=1` is set. The APK is built with the debug key; it is not a cargo `dev` build.

## Commands

```sh
./scripts/cargo-fast test --workspace --locked
./scripts/cargo-fast run --release --bin desktop
./scripts/cargo-fast run --release -- out/
./android/build.sh
SMARTNOTES_BUNDLE=1 ./android/build.sh
```

`./scripts/cargo-fast` is the one entry point. It owns these defaults:

- Target directory: `$HOME/.cache/smartnotes/target`. Set `SMARTNOTES_TARGET_DIR` or `CARGO_TARGET_DIR` to change it. Build two worktrees one at a time when they share a target.
- Target directory under CI: when `CI` is set, the target directory defaults to `<repo>/target` instead of the cache directory, so CI caching sees it.
- Cargo jobs: the smaller of available cores and `2` on machines with ≤8 GiB RAM, `4` on machines with ≤16 GiB RAM (`8` otherwise). Set `CARGO_BUILD_JOBS` to change it.
- Compiler cache: leaves explicit Cargo wrapper settings alone (including empty values), checks the global Cargo config and the actual working directory's `.cargo/config` (or `.toml`) and ancestors, and skips auto-injection for `--config` or any wrapper mention in these files. Otherwise uses `sccache` when installed. Set `SMARTNOTES_NO_SCCACHE=1` to skip auto-enabling `sccache`.
- Incremental builds: when a wrapper is active and `CARGO_INCREMENTAL` is unset, CI and release or `dist` builds export `CARGO_INCREMENTAL=0` so cache hits work, while local dev builds keep their profile default. Set `SMARTNOTES_INCREMENTAL=0` or `1` to override the default regardless of wrapper; an explicit `CARGO_INCREMENTAL` takes priority.

`android/build.sh` asks the wrapper for the target path, so `CARGO_TARGET_DIR` works for Android too. It clears `android/build/classes` before `javac` so stale classes are never dexed, verifies the exact native libraries selected for both APK and bundle against 16 KB page alignment (including refusing unreadable or missing LOAD headers), and accepts either `sha256sum` or `shasum` for pinned downloads. A second Android build in the same worktree refuses the output lock; if a terminated build leaves `android/build/.build-lock`, remove that empty directory only after confirming no build is running. Run `./scripts/test-build-tools` for the synthetic helper checks without an Android SDK or signing keys.

The timing table below does not use these normal defaults. Its rows use the isolated command recipe in “Reproduce the cold rows.”

## Measured timings

The cold rows came from an empty target. Every row used a `HOME` with no user Cargo configuration, a separate `CARGO_HOME` with only registry symlinks, and `SMARTNOTES_NO_SCCACHE=1`. Times are the `real` value from `/usr/bin/time -p`.

| Step | Target state | Time |
|---|---|---:|
| Release build | empty target (cold) | 35.53 s |
| Release build | same target after first release build, no source change | 0.22 s |
| Release build | same target after first release build, one source file changed | 1.40 s |
| Android debug-signed APK | empty target (cold) | 33.92 s |
| Android debug-signed APK | same target after first APK build, no source change | 1.85 s |
| `SMARTNOTES_BUNDLE=1` AAB | empty target (cold) | 103.74 s |
| `SMARTNOTES_BUNDLE=1` AAB | same target after first dist build, no source change | 3.29 s |

“Empty target (cold)” means the target directory did not exist when the command began. A warm row uses the target left by the first build of that profile, with no source change. The one-file row uses that target after one source file changes; it is neither cold nor unchanged. The warm rows are one measured run each.

The cold release row uses the 35.53 s run in `release-cold.log` (`real 35.53`). An earlier campaign run measured 56.47 s; that earlier result is not used in this table.

No sccache timing is included in the table. The wrapper's optional cache is not used for these rows.

The timing rows above were measured on an earlier revision. Repeat the commands below to measure the current tree. The full workspace test suite also runs in the same isolated, no-`sccache` setup; use the isolated command at the end of this section to repeat it.

A fresh clone starts cold. After the first build, no-op builds are sub-second and a one-file rebuild is a few seconds. Keep the shared target between clones and worktrees.

The first build also needs the registry, so a fresh clone must have network access or a pre-populated Cargo registry.

### Reproduce the cold rows

Run these commands from the repository root. The empty `HOME` prevents the shell from reading the machine's Cargo configuration. The symlinks give Cargo the already-downloaded registry while `CARGO_NET_OFFLINE=true` keeps the measurement offline. `RUSTUP_HOME` still points at the installed toolchain.

```sh
REAL_HOME="$HOME"
COLD_HOME="$(mktemp -d)"
COLD_CARGO="$(mktemp -d)"
COLD_TARGET="$(mktemp -d)/target"
ln -s "$REAL_HOME/.cargo/registry" "$COLD_CARGO/registry"
ln -s "$REAL_HOME/.cargo/git" "$COLD_CARGO/git"

# Test key for the AAB step. This is a throwaway self-signed key.
TEST_KEYSTORE="$(mktemp -d)/test.keystore"
keytool -genkeypair -keystore "$TEST_KEYSTORE" -storetype PKCS12 \
  -storepass changeit -keypass changeit -alias upload -keyalg RSA \
  -validity 10000 -dname "CN=Test Build"
test -f "$TEST_KEYSTORE"

# 1. Release, empty target
/usr/bin/time -p env HOME="$COLD_HOME" USERPROFILE="$COLD_HOME" \
  CARGO_HOME="$COLD_CARGO" RUSTUP_HOME="$REAL_HOME/.rustup" \
  CARGO_NET_OFFLINE=true SMARTNOTES_NO_SCCACHE=1 \
  SMARTNOTES_TARGET_DIR="$COLD_TARGET" \
  ./scripts/cargo-fast build --release --locked -p smartnotes --bin snapshot

# 2. Release, same target, no source change: repeat command 1.

# 3. Release, same target, one source file changed
touch core/src/app.rs
# Repeat command 1.

# 4. APK, empty target
rm -rf "$COLD_TARGET"
/usr/bin/time -p env HOME="$COLD_HOME" USERPROFILE="$COLD_HOME" \
  CARGO_HOME="$COLD_CARGO" RUSTUP_HOME="$REAL_HOME/.rustup" \
  CARGO_NET_OFFLINE=true SMARTNOTES_NO_SCCACHE=1 \
  ANDROID_HOME="$REAL_HOME/Library/Android/sdk" \
  KEYSTORE="$REAL_HOME/.android/debug.keystore" \
  SMARTNOTES_CACHE="$REAL_HOME/Library/Caches/smartnotes-build" \
  SMARTNOTES_TARGET_DIR="$COLD_TARGET" \
  ./android/build.sh

# 5. APK, same target, no source change: repeat command 4 without the rm.

# 6. AAB, empty target
rm -rf "$COLD_TARGET"
/usr/bin/time -p env HOME="$COLD_HOME" USERPROFILE="$COLD_HOME" \
  CARGO_HOME="$COLD_CARGO" RUSTUP_HOME="$REAL_HOME/.rustup" \
  CARGO_NET_OFFLINE=true SMARTNOTES_NO_SCCACHE=1 \
  ANDROID_HOME="$REAL_HOME/Library/Android/sdk" \
  KEYSTORE="$REAL_HOME/.android/debug.keystore" \
  SMARTNOTES_CACHE="$REAL_HOME/Library/Caches/smartnotes-build" \
  SMARTNOTES_BUNDLE=1 \
  SMARTNOTES_RELEASE_KEYSTORE="$TEST_KEYSTORE" \
  SMARTNOTES_RELEASE_KEY_ALIAS=upload \
  SMARTNOTES_RELEASE_KEYSTORE_PASSWORD=changeit \
  SMARTNOTES_RELEASE_KEY_PASSWORD=changeit \
  SMARTNOTES_TARGET_DIR="$COLD_TARGET" \
  ./android/build.sh

# 7. AAB, same target, no source change: repeat command 6 without the rm.
```

`TEST_KEYSTORE` is a throwaway self-signed key for this test only. It is not a Play upload key.

The AAB cold row uses `aab-final-run.log`; the AAB warm row uses `aab-warm.log`. All timing logs are in `/tmp/sn-build-doc-logs/`.

For the full test suite, use the same isolated environment with a separate target:

```sh
env HOME="$COLD_HOME" USERPROFILE="$COLD_HOME" \
  CARGO_HOME="$COLD_CARGO" RUSTUP_HOME="$REAL_HOME/.rustup" \
  CARGO_NET_OFFLINE=true SMARTNOTES_NO_SCCACHE=1 \
  SMARTNOTES_TARGET_DIR="$(mktemp -d)/target" \
  ./scripts/cargo-fast test --workspace --locked
```

## Dev APKs

Builds with a non-production `SMARTNOTES_APP_ID` automatically stay visually
distinct from the real SmartNotes app:

- The launcher label gets `Dev` in its name. Override it with
  `SMARTNOTES_APP_LABEL`; test ids reject labels that omit `Dev`.
- The launcher icon swaps to the blue `DEV` variant under `android/dev-res/`
  (overlaid onto a build-time copy so `android/res/` and production builds stay
  unchanged). Pass `SMARTNOTES_DEV_ICON=1` to preview it on the ordinary id.

## One owner

If `~/.cargo/config.toml` has `profile` settings, remove those blocks. The repository's `Cargo.toml` is the only profile owner; the wrapper supplies only the cache, target and job settings.

Android release-bundle signing is documented in [play-release.md](play-release.md).
