#!/usr/bin/env bash
# caller.elf: a static RV64 ET_EXEC for `nocompiler-rel l4` (docs/rel/replacement.md §18).
set -euo pipefail
cd -- "$(dirname -- "$0")"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
clang --target=riscv64-unknown-elf -march=rv64im -mabi=lp64 -mno-relax -c caller.s -o "$scratch/caller.o"
ld.lld --build-id=none -z max-page-size=4096 -T ../deploy/layout.ld -e _start "$scratch/caller.o" -o caller.elf
