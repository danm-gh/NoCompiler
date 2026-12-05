#!/usr/bin/env bash
# Link the proof images listed in functions.tsv from WORK/abi-4.a and check their SHA-256.
# Usage: images.sh WORK        (after build-relibc.sh WORK)
# Writes WORK/images/<kind>-<symbol>.elf. No linker relaxation, so code words are final.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
WORK=$(cd "${1:?usage: images.sh WORK}" && pwd)
LD=(ld.lld --no-relax --no-demangle --gc-sections)
mkdir -p "$WORK/images"
cd "$WORK"

# symbol -> defining member, for every defined global of the archive.
llvm-nm -A --defined-only abi-4.a 2>/dev/null |
	awk '$3 ~ /^[TWDRBVG]$/ { split($1, p, ":"); print $4, p[2] }' >images/owners.txt
owner() { awk -v s="$1" '$1 == s { print $2; exit }' images/owners.txt; }

# Members defining SYM and, transitively, every symbol they leave undefined; linked in name order.
slice() {
	local sym=$1 out=$2 objs missing u o
	objs=$(owner "$sym")
	while :; do
		objs=$(printf '%s\n' $objs | LC_ALL=C sort -u)
		missing=$("${LD[@]}" -u "$sym" -e "$sym" -o "$out" $(printf 'objects/%s ' $objs) 2>&1 |
			sed -n 's/.*undefined.*symbol: //p' | sort -u) || true
		[ -z "$missing" ] && return 0
		for u in $missing; do
			o=$(owner "$u")
			[ -n "$o" ] || { echo "images: no member defines $u" >&2; return 1; }
			objs="$objs $o"
		done
	done
}

grep -v '^#' "$HERE/functions.tsv" | cut -f5 | grep -v '^-$' | sort -u | while IFS=: read -r kind sym; do
	out=images/$kind-$sym.elf
	case $kind in
	archive) "${LD[@]}" -u "$sym" -e "$sym" -o "$out" abi-4.a ;;
	slice) slice "$sym" "$out" ;;
	text)
		llvm-objcopy --only-section=".text.$sym" "objects/$(owner "$sym")" "images/$sym.text.o"
		"${LD[@]}" -u "$sym" -e "$sym" -o "$out" "images/$sym.text.o"
		;;
	esac
done
grep ' images/' "$HERE/ELF-SHA256SUMS" | sha256sum -c -
