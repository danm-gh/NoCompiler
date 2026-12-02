#!/usr/bin/env bash
# Turn `llvm-objdump -d -r` output of one AArch64 function into an assembler file that
# re-assembles to the same bytes. Branch targets become labels `.Lo<offset>`; a branch with
# R_AARCH64_CALL26/JUMP26 is written as `bl sym`/`b sym`; adrp/add/ldr/str with
# R_AARCH64_ADR_PREL_PG_HI21 / *_ABS_LO12_NC are written with `sym` / `:lo12:sym`. Every line
# carries `// <offset>: <encoding>` so the text is tied to the binary. Annotations are added by
# hand as `#:` lines afterwards (annotate.sh).
# A reference to a local data section (`.rodata.X`, `.data.X`, `.bss.X`, as clang writes statics)
# is written through a label `X` (dots made `_`) defined in a copy of that section after the
# function, with the object's bytes, so the checker sees a data symbol and the relocation stays
# section+0.
# Usage: skeleton.sh NAME.dis SYMBOL NAME.o > NAME.s
set -euo pipefail
[ $# -eq 3 ] || { echo "usage: $0 NAME.dis SYMBOL NAME.o" >&2; exit 2; }
dis=$1 sym=$2 obj=$3
datafile=$(mktemp)
trap 'rm -f "$datafile"' EXIT
gawk -v sym="$sym" -v datafile="$datafile" '
function hex(s) { return strtonum("0x" s) }
function trim(s) { sub(/^[ \t]+/, "", s); sub(/[ \t]+$/, "", s); return s }
function target(ops,   m) { return match(ops, /0x([0-9a-f]+) </, m) ? hex(m[1]) : -1 }
function sym_of(s,   m, lab) {
  if (!match(s, /^\.(rodata|data|bss)\.([A-Za-z0-9_.]+)$/, m)) return s
  lab = m[2]; gsub(/\./, "_", lab)
  if (!(s in data)) { data[s] = lab; order[++ndata] = s }
  return lab
}
/^Disassembly of section/ { insec = ($0 == "Disassembly of section .text." sym ":"); infn = 0; next }
!insec { next }
/^[0-9a-f]+ <[^ >]+>:/ { infn = 1; next }
!infn { next }
match($0, /^[ \t]+([0-9a-f]+):[ \t]+([0-9a-f]{8})[ \t]+([^ \t]+)[ \t]*(.*)$/, m) {
  ni++; off[ni] = hex(m[1]); enc[ni] = m[2]; mn[ni] = m[3]; ops[ni] = trim(m[4]); next
}
match($0, /^[ \t]+([0-9a-f]+):[ \t]+(R_AARCH64_[A-Za-z0-9_]+)[ \t]+([^ \t]+)/, m) {
  o = hex(m[1]); rk[o] = m[2]; rs[o] = m[3]; next
}
END {
  for (i = 1; i <= ni; i++) if (!(off[i] in rk)) { t = target(ops[i]); if (t >= 0) tg[t] = 1 }
  printf "\t.section .text.%s,\"ax\",@progbits\n\t.globl %s\n\t.p2align 2\n\t.type %s,@function\n%s:\n", sym, sym, sym, sym
  for (i = 1; i <= ni; i++) {
    o = off[i]
    if (o in tg) printf ".Lo%x:\n", o
    if (o in rk) {
      k = rk[o]; s = sym_of(rs[o])
      if (k == "R_AARCH64_CALL26" || k == "R_AARCH64_JUMP26") text = mn[i] "\t" s
      else if (k == "R_AARCH64_ADR_PREL_PG_HI21") { split(ops[i], a, ","); text = mn[i] "\t" a[1] ", " s }
      else if (k == "R_AARCH64_ADD_ABS_LO12_NC") {
        n = split(ops[i], a, ","); for (j = 1; j <= n; j++) a[j] = trim(a[j])
        text = mn[i] "\t" a[1] ", " a[2] ", :lo12:" s
      } else if (k ~ /^R_AARCH64_LDST[0-9]+_ABS_LO12_NC$/)
        text = gensub(/\[([A-Za-z0-9_]+)(, #[0-9]+)?\]/, "[\\1, :lo12:" s "]", "g", mn[i] "\t" ops[i])
      else { printf "%#x: unhandled relocation %s\n", o, k > "/dev/stderr"; exit 1 }
    } else {
      t = target(ops[i]); op = ops[i]
      if (t >= 0) op = gensub(/0x[0-9a-f]+ <[^>]*>/, sprintf(".Lo%x", t), "g", op)
      text = (op != "") ? mn[i] "\t" op : mn[i]
    }
    printf "\t%-40s// %x: %s\n", text, o, enc[i]
  }
  printf "\t.size %s, .-%s\n", sym, sym
  for (d = 1; d <= ndata; d++) print order[d], data[order[d]] > datafile
}
' "$dis"
# the copies of the data sections the function refers to
while read -r sec lab; do
  info=$(llvm-readelf -S --wide "$obj" | sed 's/\[ /[/' | awk -v s="$sec" '$2 == s { print $3, $6, $NF }')
  [ -n "$info" ] || { echo "$sec: no such section in $obj" >&2; exit 1; }
  read -r ty size align <<< "$info"
  size=$((16#$size))
  if [[ $sec == .rodata* ]]; then flags='"a",@progbits'
  elif [ "$ty" = NOBITS ]; then flags='"aw",@nobits'
  else flags='"aw",@progbits'; fi
  p=0; a=$(( align > 1 ? align : 1 )); while [ $((a >> (p + 1))) -gt 0 ]; do p=$((p + 1)); done
  printf '\t.section %s,%s\n\t.p2align %d\n\t.type %s,@object\n%s:\n' "$sec" "$flags" "$p" "$lab" "$lab"
  if [ "$ty" = NOBITS ]; then
    printf '\t.zero %d\n' "$size"
  else
    llvm-objcopy -O binary --only-section="$sec" "$obj" - | od -An -v -tu1 | tr -s ' \n' ' ' |
      awk '{ for (i = 1; i <= NF; i++) { line = line (c ? ", " : "\t.byte ") $i; if (++c == 16) { print line; line = ""; c = 0 } } }
           END { if (c) print line }'
  fi
  printf '\t.size %s, %d\n' "$lab" "$size"
done < "$datafile"
