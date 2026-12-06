#!/usr/bin/env bash
# caller.elf, caller2.elf: static RV64 ET_EXEC for `nocompiler-rel l4` (docs/rel/replacement.md §18).
set -euo pipefail
cd -- "$(dirname -- "$0")"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
clang --target=riscv64-unknown-elf -march=rv64im -mabi=lp64 -mno-relax -c caller.s -o "$scratch/caller.o"
ld.lld --build-id=none -z max-page-size=4096 -T ../deploy/layout.ld -e _start "$scratch/caller.o" -o caller.elf
# caller2.elf: two replaced functions in one file (nocompiler-rel l4-multi).
clang --target=riscv64-unknown-elf -march=rv64im -mabi=lp64 -mno-relax -c caller2.s -o "$scratch/caller2.o"
ld.lld --build-id=none -z max-page-size=4096 -T ../deploy/layout.ld -e _start "$scratch/caller2.o" -o caller2.elf
