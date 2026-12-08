#!/usr/bin/env bash
# Linked ELF pairs for `nocompiler equiv verify` at level 2 (crates/nocompiler-rel/src/deploy.rs):
# RV64 ET_EXEC (add3_*.s here; the Linux loader model applies) and dynamically linked AArch64 PIEs
# (ET_DYN + PT_INTERP + PT_DYNAMIC: the relocation assumption stays a hypothesis), from the typed
# examples in examples/rel. Symbols are kept (FILE.elf:FUNCTION); the *-stripped.elf copy needs
# FILE.elf:START:END. The rv64-inplace_* files (inplace_*.s) are in-place replacements for
# `verify --in-place`: add3 in a 16-byte slot, followed by unchanged code and data; _rodata, _code
# and _entry change the data, the other code, or the entry outside the slot; a64-inplace_* (a64_inplace_*.s) are the AArch64 ET_EXEC versions. Hashes in
# SHA256SUMS.
set -euo pipefail
cd -- "$(dirname -- "$0")"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
for f in add3_l add3_r add3_wrong add3_shift; do
    clang --target=riscv64-unknown-elf -march=rv64im_zba_zbb -mabi=lp64 -mno-relax \
        -c "$f.s" -o "$scratch/$f.o"
    ld.lld --build-id=none -z max-page-size=4096 -T layout.ld -e add3 "$scratch/$f.o" -o "rv64-$f.elf"
done
for f in inplace_l inplace_r inplace_rodata inplace_code; do
    clang --target=riscv64-unknown-elf -march=rv64im_zba_zbb -mabi=lp64 -mno-relax \
        -c "$f.s" -o "$scratch/$f.o"
    ld.lld --build-id=none -z max-page-size=4096 -T layout.ld -e add3 "$scratch/$f.o" -o "rv64-$f.elf"
done
ld.lld --build-id=none -z max-page-size=4096 -T layout.ld -e twice "$scratch/inplace_r.o" \
    -o rv64-inplace_entry.elf
for f in inplace_l inplace_r inplace_rodata; do
    clang --target=aarch64-unknown-elf -march=armv8.2-a -c "a64_$f.s" -o "$scratch/a64_$f.o"
    ld.lld --build-id=none -z max-page-size=4096 -T layout.ld -e add3 "$scratch/a64_$f.o" -o "a64-$f.elf"
done
# the L4 example (lean/RelTests/L4Main.lean): examples/rel/replace_main_{l,r}.s at the L3 addresses
for f in l r; do
    clang --target=riscv64-unknown-elf -march=rv64im_zba_zbb -mabi=lp64 -mno-relax \
        -c "../rel/replace_main_$f.s" -o "$scratch/main_$f.o"
    ld.lld --build-id=none -z max-page-size=4096 -T layout-main.ld -e main "$scratch/main_$f.o" \
        -o "rv64-main_$f.elf"
done
# The AArch64 L4 pair checks a typed replacement from separately loaded Linux ELFs.
for f in l r; do
    clang --target=aarch64-linux-gnu -c "../rel/a64/replace_main_$f.s" -o "$scratch/a64_main_$f.o"
    ld.lld -m aarch64elf -z max-page-size=4096 --no-relax -T layout-main-a64.ld -e main \
        "$scratch/a64_main_$f.o" -o "a64-main_$f.elf"
done
for f in sum sum_idx sum_wrong; do
    clang --target=aarch64-unknown-elf -march=armv8.2-a -c "../rel/a64/$f.s" -o "$scratch/$f.o"
    ld.lld --build-id=none -z max-page-size=4096 -pie --hash-style=gnu \
        --dynamic-linker /lib/ld-linux-aarch64.so.1 -e sum "$scratch/$f.o" -o "a64-pie-$f.elf"
done
ld.lld --build-id=none -z max-page-size=4096 -pie --hash-style=gnu \
    --dynamic-linker /lib/ld-linux-aarch64.so.1 -e sum --strip-all "$scratch/sum_idx.o" \
    -o a64-pie-sum_idx-stripped.elf
sha256sum -- *.elf > SHA256SUMS
