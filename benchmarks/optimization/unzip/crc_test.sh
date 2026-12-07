#!/usr/bin/env bash
# Differential test of a replacement crc32 (assembly) against the compiled one, under qemu.
# Usage: crc_test.sh ASM [VARIANT]   (VARIANT generic|v2, default generic; needs build.sh VARIANT)
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
WORK=${WORK:-$HOME/.cache/nocompiler-unzip}
ASM=${1:?usage: crc_test.sh ASM [VARIANT]}
B=$WORK/build-${2:-generic}
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
# The FLAGS line 2 is the exact compile command of the build.
read -r -a CC < <(sed -n 2p "$B/FLAGS")
"${CC[@]}" -Dcrc32=crc32_c -c "$WORK/src/unzip60/crc32.c" -o "$OUT/crc32_c.o"
"${CC[@]}" -c "$ASM" -o "$OUT/asm.o"
"${CC[@]}" -c "$HERE/crc_test.c" -o "$OUT/t.o"
"${CC[0]}" --target=aarch64-linux-gnu --sysroot="$WORK/sysroot" -fuse-ld=lld \
  -B"$WORK/sysroot/usr/lib/gcc-cross/aarch64-linux-gnu/12" -L"$WORK/sysroot/usr/lib/gcc-cross/aarch64-linux-gnu/12" \
  -Wl,--dynamic-linker=/lib/ld-linux-aarch64.so.1 -o "$OUT/t" "$OUT/t.o" "$OUT/crc32_c.o" "$OUT/asm.o"
qemu-aarch64-static -L "$WORK/sysroot/usr/aarch64-linux-gnu" "$OUT/t"
