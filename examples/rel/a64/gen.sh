#!/usr/bin/env bash
# Regenerates the clang 15 AArch64 assembly of examples/rel/a64/{fiat,tflm} (the trial of
# docs/specification/equivalence.md and tests a64-fiat.sh / a64-tflm.sh):
#
#   examples/rel/a64/gen.sh FIAT_DIR
#
# FIAT_DIR holds Fiat-Crypto's curve25519_64.h (e.g. ring 0.17's third_party/fiat); w25519.c
# includes it, and fast25519.c includes it as curve25519_64.c (as in examples/rel/fiat).
# Levels: -O0 -O1 -O2 -O3 -Os, -O2 -mcpu=cortex-a53 (a53), -O3 -mcpu=neoverse-n1 (n1); general
# registers only (the vector code is examples/rel/a64/neon's), no frame pointer, no unwind tables.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
fiat=${1:?FIAT_DIR}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$fiat/curve25519_64.h" "$tmp/"
cp "$fiat/curve25519_64.h" "$tmp/curve25519_64.c"
levels=("O0:-O0" "O1:-O1" "O2:-O2" "O3:-O3" "Os:-Os" "a53:-O2 -mcpu=cortex-a53" "n1:-O3 -mcpu=neoverse-n1")
cc() { # DIR SRC TAG FLAGS
    # shellcheck disable=SC2086
    clang --target=aarch64-unknown-elf -DNDEBUG $4 -mgeneral-regs-only -fomit-frame-pointer \
        -fno-asynchronous-unwind-tables -I "$tmp" -S "$here/$1/$2.c" -o "$here/$1/$2_$3.s"
}
for s in w25519 fast25519 sh13 mul; do
    for v in "${levels[@]}"; do cc fiat $s "${v%%:*}" "${v#*:}"; done
done
for s in bad1 bad2; do cc fiat $s O2 -O2; done
for s in rdpot requant fix16_mul; do
    for v in "${levels[@]}"; do cc tflm $s "${v%%:*}" "${v#*:}"; done
done
for s in rdpot_bad requant_bad fix16_bad; do cc tflm $s O2 -O2; done
# -O1, -O3, -Os outputs identical to -O2's (but for the file name) are dropped
same() { cmp -s <(grep -v '^\s*\.file' "$1") <(grep -v '^\s*\.file' "$2"); }
for f in "$here"/fiat/*_O2.s "$here"/tflm/*_O2.s; do
    for t in O1 O3 Os; do
        g=${f%_O2.s}_$t.s
        if [ -f "$g" ] && same "$f" "$g"; then rm "$g"; echo "dropped $(basename "$g") (= -O2)"; fi
    done
done
