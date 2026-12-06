#!/usr/bin/env bash
# Size of the per-ISA and shared soundness proofs, for docs/implementation/layered-soundness.md.
# Lines and top-level theorems per group, and theorem names (last component) that occur in
# the proofs of more than one ISA (a proxy for duplicated lemmas).
set -euo pipefail
cd "$(dirname "$0")/../../lean"

groups=(
  "rv64-typed:NoCompiler/Typed/Sound"
  "a64-typed:NoCompiler/A64/Sound NoCompiler/A64/Adequacy.lean"
  "armv7em-typed:NoCompiler/Armv7em/Sound NoCompiler/Armv7em/Adequacy.lean"
  "rv64-rel:NoCompiler/Rel"
  "a64-rel:NoCompiler/A64/Rel"
  "armv7em-rel:NoCompiler/Armv7em/Rel"
  "shared:NoCompiler/Core isa/shared NoCompiler/Shared NoCompiler/Generic NoCompiler/Rel/Gen"
)

files() { for p in $1; do [ -e "$p" ] && find "$p" -name '*.lean'; done | sort -u; }
thms() { grep -hoE '^(private |protected )?(theorem|lemma) [^ ]+' "$@" 2>/dev/null |
  awk '{print $NF}' | sed 's/.*\.//' | sort -u; }

printf '%-15s %7s %7s\n' group lines theorems
for g in "${groups[@]}"; do
  name=${g%%:*}; paths=${g#*:}
  # rv64-rel excludes the shared Gen checker
  fs=$(files "$paths" | { if [ "$name" = rv64-rel ]; then grep -v '/Gen/'; else cat; fi; })
  [ -z "$fs" ] && { printf '%-15s %7d %7d\n' "$name" 0 0; continue; }
  lines=$(cat $fs | wc -l)
  n=$(grep -cE '^(private |protected )?(theorem|lemma) ' $fs | awk -F: '{s+=$NF} END {print s}')
  printf '%-15s %7d %7d\n' "$name" "$lines" "$n"
done

tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
for isa in rv64 a64 armv7em; do
  fs=""
  for g in "${groups[@]}"; do
    case ${g%%:*} in "$isa"-*) fs="$fs $(files "${g#*:}" | grep -v '/Gen/' || true)";; esac
  done
  thms $fs > "$tmp/$isa"
done
dup=$(sort "$tmp"/rv64 "$tmp"/a64 "$tmp"/armv7em | uniq -d | wc -l)
echo "theorem names in the proofs of 2+ ISAs: $dup"
