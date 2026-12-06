#!/bin/sh
# Build the CMSIS-DSP / CMSIS-NN evaluation ELFs for Cortex-M4 and Cortex-M7
# across -O1, -O2, and -Os (clang/lld 15, soft-float, freestanding).
set -eu
DIR="$(cd "$(dirname "$0")" && pwd)"
OUT="${1:-/tmp/nc-thumb-eval}"
mkdir -p "$OUT"
for cpu in cortex-m4 cortex-m7; do
  for opt in O1 O2 Os; do
    clang --target=thumbv7em-none-eabi -mcpu="$cpu" -mthumb -mfloat-abi=soft -"$opt" \
      -ffreestanding -fno-builtin -nostdlib -fuse-ld=lld \
      -Wl,-T,"$DIR/link.ld" -Wl,--build-id=none \
      -o "$OUT/cmsis-$cpu-$opt.elf" "$DIR/cmsis_kernels.c"
  done
done
ls -lh "$OUT"/cmsis-*.elf
