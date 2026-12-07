#!/usr/bin/env bash
# Fixtures of the ISA-free ELF image layer (NoCompiler/Deployment/Image.lean, RelTests/ElfImage.lean):
# a dynamically linked AArch64 PIE (ET_DYN + PT_INTERP + PT_DYNAMIC), the relocatable object it is
# linked from (ET_REL, rejected), and 32-bit Thumb-2 executables (ELF32, ET_EXEC).
set -euo pipefail
cd -- "$(dirname -- "$0")"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
# ET_REL, named .rel (the repository ignores *.o)
clang --target=aarch64-linux-gnu -c sum-aarch64.S -o aarch64-sum.rel
ld.lld --build-id=none -z max-page-size=4096 -pie --hash-style=gnu \
    --dynamic-linker /lib/ld-linux-aarch64.so.1 --strip-all aarch64-sum.rel -o aarch64-pie.elf
clang --target=thumbv7em-none-eabi -mcpu=cortex-m4 -c thumb-leaf.S -o "$scratch/thumb.o"
ld.lld --build-id=none -z max-page-size=4096 -Ttext=0x8000000 --strip-all "$scratch/thumb.o" -o thumb-leaf.elf
# symbols kept (def_binary by symbol, RelTests/DefBinary.lean); -N: no page padding (608 bytes)
clang --target=thumbv7em-none-eabi -mcpu=cortex-m4 -c thumb-sym.S -o "$scratch/thumb-sym.o"
ld.lld --build-id=none -N --no-rosegment -e add2 -Ttext=0x8000000 "$scratch/thumb-sym.o" -o thumb-sym.elf
for variant in reset init replacement; do
    flags=()
    if [[ "$variant" != reset ]]; then
        flags=(-DINITIALIZE)
    fi
    if [[ "$variant" == replacement ]]; then
        flags+=(-DREPLACEMENT)
    fi
    clang --target=thumbv7em-none-eabi -mcpu=cortex-m4 "${flags[@]}" -c thumb-reset.S -o "$scratch/thumb-reset.o"
    ld.lld --build-id=none -z max-page-size=4 -T thumb-reset.ld --strip-all \
        "$scratch/thumb-reset.o" -o "thumb-$variant.elf"
done
