#!/usr/bin/env bash
# Check and prove the proved/proved-extra rows of functions.tsv against the images from images.sh.
# Usage: prove.sh WORK [ROW...]        (default: every proved or proved-extra row)
# Each distinct (image, sources) pair runs once:
#   nocompiler-typed link --image IMG --export-lean WORK/proofs/ROW.lean --prove SOURCES...
# A row passes only if the log names `prog_meets` with exactly propext, Classical.choice and
# Quot.sound (no sorryAx, no other axiom). Open rows with sources get a Rust check only.
# Lean runs under NC_LEAN (default `nc-lean -t 3600 --`, an 8G memory cap) one job at a time.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
WORK=$(cd "${1:?usage: prove.sh WORK [ROW...]}" && pwd)
shift
TYPED=${TYPED:-$ROOT/target/release/nocompiler-typed}
LEAN_DIR=${LEAN_DIR:-$ROOT/lean}
if [ -z "${NC_LEAN+x}" ]; then
	command -v nc-lean >/dev/null || { echo "prove: set NC_LEAN to a memory-capped runner" >&2; exit 2; }
	NC_LEAN="nc-lean -t 3600 --"
fi
[ -x "$TYPED" ] || (cd "$ROOT" && cargo build --release -p nocompiler-typed)
mkdir -p "$WORK/proofs"
OK='prove: .*prog_meets (axioms: propext, Classical.choice, Quot.sound)$'

declare -A done=()
fail=0
while IFS=$'\t' read -r row sym bytes result image sources note; do
	[ "$#" -eq 0 ] || printf '%s\n' "$@" | grep -qx "$row" || continue
	files=()
	IFS=, read -ra rel <<<"$sources"
	for f in "${rel[@]}"; do [ "$f" = - ] || files+=("$HERE/$f"); done
	case $result in
	proved | proved-extra)
		key="$image $sources"
		if [ -n "${done[$key]:-}" ]; then
			echo "$row: $result (same proof as ${done[$key]})"
			continue
		fi
		done[$key]=$row
		log=$WORK/proofs/$row.log
		$NC_LEAN "$TYPED" link --image "$WORK/images/${image/:/-}.elf" \
			--export-lean "$WORK/proofs/$row.lean" --prove --lean-dir "$LEAN_DIR" \
			"${files[@]}" >"$log" 2>&1 || true
		if grep -q "$OK" "$log"; then
			echo "$row: $result ($(grep -o 'prog_meets (axioms: .*)' "$log"))"
		else
			echo "$row: FAILED, see $log"
			fail=1
		fi
		;;
	open)
		[ "${#files[@]}" -gt 0 ] || { echo "$row: open (no annotated source)"; continue; }
		echo "$row: open, Rust checker: $("$TYPED" check "${files[@]}" 2>&1 | head -1 | cut -c1-160)"
		;;
	*) echo "$row: $result" ;;
	esac
done < <(grep -v '^#' "$HERE/functions.tsv")
exit $fail
