#!/bin/sh
# Sourced by build.sh. The last two parameters are shell-function arguments,
# not process arguments. Keep their values off the jarsigner command line.
sign_bundle() {
    SMARTNOTES_SIGNING_STORE_PASS="$5" SMARTNOTES_SIGNING_KEY_PASS="$6" \
        jarsigner -keystore "$1" -storetype "$2" \
            -storepass:env SMARTNOTES_SIGNING_STORE_PASS \
            -keypass:env SMARTNOTES_SIGNING_KEY_PASS "$3" "$4"
}
