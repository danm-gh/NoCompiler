#!/usr/bin/env bash
# Copy the two linked ELFs the Lean proof binds (Unzip/Elf.lean) into lean/elf/ (not committed):
# the original generic build and the in-place patched one (build.sh, patch.py).
set -euo pipefail
WORK=${WORK:-$HOME/.cache/nocompiler-unzip}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$here/elf"
cp "$WORK/build-generic/unzip" "$here/elf/unzip.orig"
cp "$WORK/patched-generic/unzip" "$here/elf/unzip.patched"
sha256sum "$here/elf/unzip.orig" "$here/elf/unzip.patched"
