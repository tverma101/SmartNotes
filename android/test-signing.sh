#!/bin/sh
# A real JDK signing round-trip with disposable, non-production credentials.
set -eu
. "$(dirname "$0")/signing.sh"
DIR=$(mktemp -d)
trap 'rm -rf "$DIR"' EXIT HUP INT TERM
STORE_PASS=synthetic-store-secret
KEY_PASS=synthetic-key-secret
export STORE_PASS KEY_PASS
keytool -genkeypair -alias test-upload -keyalg RSA -keysize 2048 -validity 1 \
    -dname 'CN=Signing regression' -keystore "$DIR/test.jks" -storetype JKS \
    -storepass:env STORE_PASS -keypass:env KEY_PASS >/dev/null 2>&1
printf 'synthetic bundle content\n' > "$DIR/content.txt"
jar cf "$DIR/synthetic.jar" -C "$DIR" content.txt

# Inspect the exact invocation used by build.sh, then delegate to the real
# signer. This would catch a regression even if the signature still verified.
jarsigner() {
    for arg do
        case "$arg" in
            "$STORE_PASS"|"$KEY_PASS")
                echo "signing password appeared in process arguments" >&2
                return 1 ;;
        esac
    done
    command jarsigner "$@"
}
sign_bundle "$DIR/test.jks" JKS "$DIR/synthetic.jar" test-upload "$STORE_PASS" "$KEY_PASS"
command jarsigner -verify "$DIR/synthetic.jar" | grep -q 'jar verified'
