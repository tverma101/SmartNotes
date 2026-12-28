# Helpers sourced by build.sh and exercised without any real build/key.

# Each invocation writes to the same local Android output tree.
acquire_build_lock() {
    mkdir -p "$1"
    build_lock="$1/.build-lock"
    if ! mkdir "$build_lock" 2>/dev/null; then
        echo "Android build output is locked: $build_lock (remove only after confirming no build is running)" >&2
        return 1
    fi
    trap 'rmdir "$build_lock"' 0
    trap 'exit 129' HUP
    trap 'exit 130' INT
    trap 'exit 143' TERM
}

# Every LOAD segment in every requested .so must be at least 16 KB aligned
# and its address and file offset must be congruent modulo the alignment.
# Refuse unreadable/invalid ELF headers and missing LOAD records as well.
check_16kb() {
    [ "$#" -gt 0 ] || return 1
    for so in "$@"; do
        if ! headers=$("$BIN/llvm-readelf" -lW "$so"); then
            echo "could not read ELF program headers: $so" >&2
            return 1
        fi
        if ! loads=$(printf '%s\n' "$headers" | awk '
            $1 == "LOAD" {
                if (NF < 8 || $2 !~ /^0[xX][0-9a-fA-F]+$/ ||
                    $3 !~ /^0[xX][0-9a-fA-F]+$/ || $NF !~ /^0[xX][0-9a-fA-F]+$/ ||
                    length($2) > 18 || length($3) > 18 || length($NF) > 18) bad=1
                print $2, $3, $NF
                n++
            }
            END { if (!n || bad) exit 1 }
        '); then
            echo "missing or malformed ELF LOAD segment: $so" >&2
            return 1
        fi
        while read -r off vaddr align; do
            a=$((align))
            if [ "$a" -lt 16384 ] || [ $((a & (a - 1))) -ne 0 ] ||
                [ $((off & (a - 1))) -ne $((vaddr & (a - 1))) ]; then
                echo "not 16 KB aligned: $so (LOAD align $align)" >&2
                return 1
            fi
        done <<EOF
$loads
EOF
    done
}
