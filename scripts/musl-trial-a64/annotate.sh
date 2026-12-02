#!/usr/bin/env bash
# Insert `#:` annotation lines into a skeleton (the shell counterpart of
# scripts/musl-trial/annotate.py, which the RISC-V trial uses). Spec file format (plain text):
#     [header]            lines put before the first line of the skeleton (signatures, declarations)
#     [at <label>]        lines put right after that label, each indented by a tab
# Lines before the first [at] are the header; blank lines are dropped. A label of the spec that
# the skeleton does not have is an error.
# Usage: annotate.sh SKELETON.s SPEC > ANNOTATED.s  (keeps the instructions untouched).
set -euo pipefail
[ $# -eq 2 ] || { echo "usage: $0 SKELETON.s SPEC" >&2; exit 2; }
awk '
NR == FNR {
  if ($0 ~ /^\[header\][ \t]*$/) { cur = "header"; n[cur] = 0; next }
  if ($0 ~ /^\[at [^ \t\]]+\][ \t]*$/) {
    cur = $0; sub(/^\[at /, "", cur); sub(/\][ \t]*$/, "", cur)
    n[cur] = 0; pending[cur] = 1; next
  }
  if (cur == "") { cur = "header"; n[cur] = 0 }
  if ($0 ~ /[^ \t]/) blk[cur, ++n[cur]] = $0
  next
}
!started { for (i = 1; i <= n["header"]; i++) print blk["header", i]; started = 1 }
{
  print
  if ($0 ~ /^(\.L[A-Za-z0-9_]+|[A-Za-z0-9_]+):[ \t]*$/) {
    l = $0; sub(/:[ \t]*$/, "", l)
    if (l in pending) { for (i = 1; i <= n[l]; i++) print "\t" blk[l, i]; delete pending[l] }
  }
}
END {
  if (!started) for (i = 1; i <= n["header"]; i++) print blk["header", i]
  miss = ""
  for (l in pending) miss = miss " " l
  if (miss != "") { print "labels not found:" miss > "/dev/stderr"; exit 1 }
}
' "$2" "$1"
