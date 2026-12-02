#!/usr/bin/env bash
# Build the AArch64 musl trial functions from pinned musl 1.2.5 source with pinned flags
# (the AArch64 counterpart of scripts/musl-trial/build.sh).
# Usage: build.sh [OUT]   (default OUT=/tmp/musl-trial-a64-build; MUSL_SRC = musl-1.2.5 tree)
# Writes OUT/<name>.o, OUT/<name>.dis, OUT/<name>.text, OUT/<name>.err on compile failure.
# Never commit OUT. musl's own src/string/aarch64/*.S are not used: the trial checks the C.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
MUSL=${MUSL_SRC:-/tmp/musl/musl-1.2.5}
OUT=${1:-/tmp/musl-trial-a64-build}
CC=${CC:-clang}
mkdir -p "$OUT/include/bits" "$OUT/internal"

"$CC" --version | head -1 | grep -q 'clang version 15.0.7' || { echo "need clang 15.0.7" >&2; exit 1; }
tree_digest() { (cd "$MUSL" && find COPYRIGHT include arch/aarch64 arch/generic src tools/mkalltypes.sed -type f | LC_ALL=C sort | xargs sha256sum | sha256sum | cut -d' ' -f1); }
[ "$(tree_digest)" = "$(cat "$HERE/musl-tree.sha256")" ] || { echo "musl source differs from pin" >&2; exit 1; }

sed -f "$MUSL/tools/mkalltypes.sed" "$MUSL/arch/aarch64/bits/alltypes.h.in" "$MUSL/include/alltypes.h.in" > "$OUT/include/bits/alltypes.h"
{ cat "$MUSL/arch/aarch64/bits/syscall.h.in"; sed -n -e 's/__NR_/SYS_/p' < "$MUSL/arch/aarch64/bits/syscall.h.in"; } > "$OUT/include/bits/syscall.h"
echo '#define VERSION "1.2.5"' > "$OUT/internal/version.h"

# -mgeneral-regs-only: no FP/SIMD, as the RISC-V trial's rv64im has no F/D/V (A-11 is open).
ARCHF="--target=aarch64-linux-musl -mgeneral-regs-only -fno-pic -fno-jump-tables"
CFLAGS="-O2 -std=c99 -nostdinc -ffreestanding -fno-builtin -frounding-math -fno-strict-aliasing \
 -fno-stack-protector -fomit-frame-pointer -fno-unwind-tables -fno-asynchronous-unwind-tables \
 -ffunction-sections -fdata-sections -w -D_XOPEN_SOURCE=700"
INC="-I$MUSL/arch/aarch64 -I$MUSL/arch/generic -I$OUT/internal -I$MUSL/src/include -I$MUSL/src/internal -I$OUT/include -I$MUSL/include"
echo "$CC $ARCHF $CFLAGS -c" > "$OUT/FLAGS"

grep -v '^#' "$HERE/functions.txt" | while read -r name src sym extra; do
  [ -n "$name" ] || continue
  rm -f "$OUT/$name".{o,dis,text,err}
  if ! $CC $ARCHF $CFLAGS $extra $INC -c -o "$OUT/$name.o" "$MUSL/src/$src" 2> "$OUT/$name.err"; then
    echo "$name: COMPILE FAILED (see $OUT/$name.err)"; continue
  fi
  rm -f "$OUT/$name.err"
  llvm-objdump -d -r "$OUT/$name.o" > "$OUT/$name.dis"
  llvm-objcopy -O binary --only-section=".text.$sym" "$OUT/$name.o" "$OUT/$name.text"
  echo "$name: $(stat -c %s "$OUT/$name.text") bytes, sha256 $(sha256sum < "$OUT/$name.text" | cut -c1-16)"
done
