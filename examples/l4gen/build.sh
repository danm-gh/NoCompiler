#!/usr/bin/env bash
# caller.elf, caller2.elf: static RV64 ET_EXEC for `nocompiler equiv verify caller.elf:inc3 CAND.s` (docs/specification/replacement.md).
set -euo pipefail
cd -- "$(dirname -- "$0")"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
clang --target=riscv64-unknown-elf -march=rv64im -mabi=lp64 -mno-relax -c caller.s -o "$scratch/caller.o"
ld.lld --build-id=none -z max-page-size=4096 -T ../deploy/layout.ld -e _start "$scratch/caller.o" -o caller.elf
# caller2.elf: two replaced functions in one file (nocompiler equiv verify caller2.elf:F,G …).
clang --target=riscv64-unknown-elf -march=rv64im -mabi=lp64 -mno-relax -c caller2.s -o "$scratch/caller2.o"
ld.lld --build-id=none -z max-page-size=4096 -T ../deploy/layout.ld -e _start "$scratch/caller2.o" -o caller2.elf
# caller2_a64.elf: static AArch64 ET_EXEC with two replaced functions (nocompiler equiv verify caller2_a64.elf:inc3,mul5 …).
clang --target=aarch64-unknown-elf -c caller2_a64.s -o "$scratch/caller2_a64.o"
ld.lld --build-id=none -z max-page-size=4096 -T ../deploy/layout.ld -e _start "$scratch/caller2_a64.o" -o caller2_a64.elf
# caller_oop.elf / caller_oop_a64.elf: static ET_EXEC with dead `.text` helper for out-of-place replacement.
clang --target=riscv64-unknown-elf -march=rv64im -mabi=lp64 -mno-relax -c caller_oop.s -o "$scratch/caller_oop.o"
ld.lld --build-id=none -z max-page-size=4096 -T ../deploy/layout.ld -e _start "$scratch/caller_oop.o" -o caller_oop.elf
clang --target=aarch64-unknown-elf -c caller_oop_a64.s -o "$scratch/caller_oop_a64.o"
ld.lld --build-id=none -z max-page-size=4096 -T ../deploy/layout.ld -e _start "$scratch/caller_oop_a64.o" -o caller_oop_a64.elf
