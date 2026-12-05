#!/bin/sh
# Rebuild the Cortex-M4 and Cortex-M7 fixture ELFs (clang/lld 15, soft-float, no libc).
# The committed ELFs and SHA256SUMS are what the Lean tests bind; rerun only to audit.
set -eu
cd "$(dirname "$0")"
for cpu in cortex-m4 cortex-m7; do
  clang --target=thumbv7em-none-eabi -mcpu=$cpu -mthumb -mfloat-abi=soft -O2 \
    -ffreestanding -fno-builtin -nostdlib -fuse-ld=lld -Wl,-T,link.ld -Wl,--build-id=none \
    -o kernels-$cpu.elf kernels.c
done
sha256sum kernels-cortex-m4.elf kernels-cortex-m7.elf > SHA256SUMS
