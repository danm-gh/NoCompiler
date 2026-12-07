#!/usr/bin/env bash
# Fetch Info-ZIP unzip 6.0 (Debian 6.0-28 source + patches) and a Debian bookworm
# AArch64 glibc sysroot, for cross-building on an x86_64 host. About 8 MB.
# Usage: fetch.sh    WORK (default ~/.cache/nocompiler-unzip) receives:
#   WORK/src/unzip60   patched source tree     WORK/sysroot   AArch64 sysroot
# Never commit WORK. PIN=1 rewrites fetch.sha256 (only when bumping versions).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
WORK=${WORK:-$HOME/.cache/nocompiler-unzip}
mkdir -p "$WORK/dl"
cd "$WORK/dl"
pool=https://deb.debian.org/debian/pool/main
FILES=(
  u/unzip/unzip_6.0.orig.tar.gz
  u/unzip/unzip_6.0-28.debian.tar.xz
  c/cross-toolchain-base/libc6-arm64-cross_2.36-8cross1_all.deb
  c/cross-toolchain-base/libc6-dev-arm64-cross_2.36-8cross1_all.deb
  c/cross-toolchain-base/linux-libc-dev-arm64-cross_6.1.4-1cross1_all.deb
  g/gcc-12-cross/libgcc-12-dev-arm64-cross_12.2.0-14cross1_all.deb
  g/gcc-12-cross/libgcc-s1-arm64-cross_12.2.0-14cross1_all.deb
)
for f in "${FILES[@]}"; do [ -s "$(basename "$f")" ] || curl -fsSL "$pool/$f" -o "$(basename "$f")"; done
if [ -n "${PIN:-}" ]; then sha256sum "${FILES[@]##*/}" > "$HERE/fetch.sha256"; fi
sha256sum --quiet -c "$HERE/fetch.sha256"

rm -rf "$WORK/sysroot" "$WORK/src"
mkdir -p "$WORK/sysroot" "$WORK/src"
for deb in *.deb; do ar p "$deb" data.tar.xz | tar -xJ -C "$WORK/sysroot"; done
tar -xzf unzip_6.0.orig.tar.gz -C "$WORK/src"
tar -xJf unzip_6.0-28.debian.tar.xz -C "$WORK/src/unzip60"
(cd "$WORK/src/unzip60" && grep -v '^#' debian/patches/series | while read -r p _; do
  [ -n "$p" ] && git apply -p1 "debian/patches/$p"; done)
echo "source: $WORK/src/unzip60"
echo "sysroot: $WORK/sysroot/usr/aarch64-linux-gnu"
