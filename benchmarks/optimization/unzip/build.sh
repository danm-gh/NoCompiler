#!/usr/bin/env bash
# Cross-build Info-ZIP unzip 6.0 (Debian 6.0-28 defines, without bzip2) for AArch64 Linux.
# Usage: build.sh VARIANT [OUT]
#   VARIANT  generic  : clang -O2 (armv8-a, as a distribution build)
#            v2       : clang -O3 -mcpu=neoverse-v2 (Graviton4)
#   OUT      default WORK/build-VARIANT; writes OUT/unzip (dynamic glibc, non-PIE so that
#            profile.py can map PCs to symbols),
#            OUT/crc32.o, OUT/crc32.s and OUT/FLAGS.
# CRC32_ASM=FILE.s links FILE.s's crc32 in place of the compiled one (the C crc32 is
# weakened and stays as dead code; relink only, not the proof-bound in-place patch).
# Needs fetch.sh first. CC defaults to ~/.local/opt/llvm23/clang-23 if present, else clang.
set -euo pipefail
WORK=${WORK:-$HOME/.cache/nocompiler-unzip}
VARIANT=${1:?usage: build.sh generic|v2 [OUT]}
OUT=${2:-$WORK/build-$VARIANT}
SRC=$WORK/src/unzip60
SYSROOT=$WORK/sysroot/usr/aarch64-linux-gnu
GCCLIB=$WORK/sysroot/usr/lib/gcc-cross/aarch64-linux-gnu/12
if [ -z "${CC:-}" ]; then
  if [ -x "$HOME/.local/opt/llvm23/clang-23" ]; then CC=$HOME/.local/opt/llvm23/clang-23; else CC=clang; fi
fi
case $VARIANT in
  generic) OPT="-O2" ;;
  v2) OPT="-O3 -mcpu=neoverse-v2" ;;
  *) echo "unknown variant $VARIANT" >&2; exit 1 ;;
esac
DEFINES="-DACORN_FTYPE_NFS -DWILD_STOP_AT_DIR -DLARGE_FILE_SUPPORT -DUNICODE_SUPPORT \
 -DUNICODE_WCHAR -DUTF8_MAYBE_NATIVE -DNO_LCHMOD -DDATE_FORMAT=DF_YMD -DIZ_HAVE_UXUIDGID \
 -DNOMEMCPY -DNO_WORKING_ISPRINT -DUNIX"
# The local LLVM 23 install ships only stddef.h/stdint.h as builtin headers; take the rest
# (limits.h, stdarg.h, ...) from the system clang resource directory.
INC="-nostdinc"
for d in "$(dirname "$CC")/clang/23/include" "$(clang -print-resource-dir)/include"; do
  [ -d "$d" ] && INC="$INC -isystem $d"
done
TARGET="--target=aarch64-linux-gnu --sysroot=$SYSROOT $INC -isystem $SYSROOT/include"
CFLAGS="$OPT -w -fno-strict-aliasing -I$SRC $DEFINES"
mkdir -p "$OUT"
"$CC" --version | head -1 > "$OUT/FLAGS"
echo "$CC $TARGET $CFLAGS" >> "$OUT/FLAGS"
OBJS=""
for f in unzip crc32 crypt envargs explode extract fileio globals inflate list match \
         process ttyio ubz2err unreduce unshrink zipinfo unix/unix; do
  o=$OUT/$(basename $f).o
  "$CC" $TARGET $CFLAGS -c "$SRC/$f.c" -o "$o"
  OBJS="$OBJS $o"
done
"$CC" $TARGET $CFLAGS -S "$SRC/crc32.c" -o "$OUT/crc32.s"
if [ -n "${CRC32_ASM:-}" ]; then
  llvm-objcopy --weaken-symbol=crc32 "$OUT/crc32.o"
  "$CC" $TARGET -c "$CRC32_ASM" -o "$OUT/crc32_asm.o"
  OBJS="$OBJS $OUT/crc32_asm.o"
  echo "CRC32_ASM=$CRC32_ASM" >> "$OUT/FLAGS"
fi
"$CC" --target=aarch64-linux-gnu --sysroot="$WORK/sysroot" -fuse-ld=lld -B"$GCCLIB" -L"$GCCLIB" -L"$SYSROOT/lib" \
  -no-pie -Wl,--dynamic-linker=/lib/ld-linux-aarch64.so.1 -o "$OUT/unzip" $OBJS
echo "$OUT/unzip"
