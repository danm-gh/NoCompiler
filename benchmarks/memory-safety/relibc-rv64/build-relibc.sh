#!/usr/bin/env bash
# Build the pinned relibc for riscv64gc-unknown-redox and derive the archive the proofs use.
# Usage: build-relibc.sh WORK
# Writes WORK/relibc (source), WORK/abi-4.a and WORK/objects/<member>.o. Never commit WORK.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
WORK=${1:?usage: build-relibc.sh WORK}
REPO=${RELIBC_REPO:-https://github.com/redox-os/relibc}
REV=bae93cff6667bd74c25ff875c3e5aee815acf613
TOOLCHAIN=nightly-2026-05-24
TARGET=riscv64gc-unknown-redox
mkdir -p "$WORK"
WORK=$(cd "$WORK" && pwd)

[ -d "$WORK/relibc/.git" ] || git clone --quiet "$REPO" "$WORK/relibc"
git -C "$WORK/relibc" checkout --quiet "$REV"
git -C "$WORK/relibc" submodule update --init --recursive --quiet
rustup toolchain install "$TOOLCHAIN" --profile minimal --component rust-src >/dev/null

# Release profile, no compressed instructions: the typed checker decodes 4-byte RV64 only.
# clang builds relibc's one C file (src/c/stdlib.c); that member is dropped below.
(cd "$WORK/relibc" &&
	CC_riscv64gc_unknown_redox=clang CFLAGS_riscv64gc_unknown_redox=--target=riscv64-unknown-redox \
		RUSTFLAGS="-C target-feature=-c,-zca" cargo "+$TOOLCHAIN" build --release \
		--target "$TARGET" -Z build-std=core,alloc,compiler_builtins)

# abi-4.a: the Rust members of librelibc.a (double-float ABI, no RVC), sorted by name. The
# single C fallback member (soft-float, RVC flags) is dropped.
rm -rf "$WORK/objects" "$WORK/abi-4.a"
mkdir -p "$WORK/objects"
(cd "$WORK/objects" && llvm-ar x "$WORK/relibc/target/$TARGET/release/librelibc.a" &&
	for m in *; do case $m in *.rcgu.o) ;; *) rm "$m" ;; esac; done &&
	llvm-ar rcs "$WORK/abi-4.a" $(ls | LC_ALL=C sort))

(cd "$WORK" && grep ' abi-4.a$' "$HERE/ELF-SHA256SUMS" | sha256sum -c -)
