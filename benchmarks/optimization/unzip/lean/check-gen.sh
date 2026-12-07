#!/usr/bin/env bash
# H-bind (the words of `.text` are the files'), checked by tools instead of the kernel (a few
# seconds; the kernel check is the opt-in Lake target `UnzipBind`, ~30 min):
#  1. the two ELF files and the generated word files have the pinned sha256 (gen/pins.sha256);
#  2. regenerating with gen/ctx.py gives the same files as in Unzip/Prog and UnzipBind;
#  3. every word is what llvm-objdump (an independent extractor) shows in .text.
# Run after elf.sh; `--pin` rewrites the pins (after a deliberate change of the files).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
pins=gen/pins.sha256
if [[ "${1:-}" == --pin ]]; then
  sha256sum elf/unzip.orig elf/unzip.patched $(ls Unzip/Prog/W*.lean | sort -V) > "$pins"
  echo "pinned $(wc -l < "$pins") files"; exit 0
fi
sha256sum --quiet -c "$pins"
echo "1. sha256: ELF files and $(grep -c 'W[0-9]*.lean' "$pins") word files as pinned"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/Unzip/Prog"
python3 gen/ctx.py elf/unzip.orig elf/unzip.patched "$tmp/Unzip/Prog" 2>/dev/null
for f in "$tmp"/Unzip/Prog/*.lean "$tmp"/UnzipBind/*.lean; do
  rel=${f#"$tmp"/}
  cmp -s "$f" "$rel" || { echo "differs from a fresh generation: $rel"; exit 1; }
done
echo "2. regeneration: $(ls "$tmp"/Unzip/Prog/*.lean "$tmp"/UnzipBind/*.lean | wc -l) files identical"
python3 gen/check_words.py elf/unzip.orig elf/unzip.patched Unzip/Prog | sed 's/^/3. /'
