#!/usr/bin/env bash
# Check that every annotated file tests/typed/corpus/musl-a64/<name>.s is the compiled code:
#  0. the file is exactly skeleton + annotations (ann/<name>.ann, through ../musl-trial/annotate.py),
#  1. it assembles to the fresh object's .text.<sym> bytes,
#  2. with the same relocations (offset, type, symbol).
# Usage: verify.sh [OUT]   (with no file argument: also checks every skeleton reassembles)
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../.." && pwd)
OUT=${1:-/tmp/musl-trial-a64-build}
DIR="$ROOT/tests/typed/corpus/musl-a64"
"$HERE/build.sh" "$OUT" > "$OUT.buildlog"
"$HERE/skeletons.sh" "$OUT"
relocs() { llvm-objdump -r "$1" | awk -v s="[.text.$2]:" '/^RELOCATION RECORDS/{on=($4==s)} on && /R_AARCH64/{print $1,$2,$3}'; }
fail=0; n=0
while read -r name src sym extra; do
  [[ -z "$name" || "$name" == \#* ]] && continue
  [ -s "$OUT/$name.text" ] || continue
  f="$OUT/$name.skel.s"
  if [ -f "$DIR/$name.s" ]; then
    f="$DIR/$name.s"; n=$((n+1))
    python3 "$ROOT/scripts/musl-trial/annotate.py" "$OUT/$name.skel.s" "$DIR/ann/$name.ann" | cmp -s - "$f" \
      || { echo "$name: .s IS NOT skeleton + ann (run annotate.py)"; fail=1; continue; }
  fi
  clang --target=aarch64-linux-musl -c "$f" -o "$OUT/$name.re.o"
  llvm-objcopy -O binary --only-section=".text.$sym" "$OUT/$name.re.o" "$OUT/$name.re.text"
  cmp -s "$OUT/$name.re.text" "$OUT/$name.text" || { echo "$name: BYTES DIFFER"; fail=1; continue; }
  [ "$(relocs "$OUT/$name.re.o" "$sym")" = "$(relocs "$OUT/$name.o" "$sym")" ] || { echo "$name: RELOCATIONS DIFFER"; fail=1; continue; }
  # 3. the static data the file copies (.rodata.X/.data.X/.bss.X) has the object's bytes and size
  for sec in $(llvm-readelf -S --wide "$OUT/$name.re.o" | grep -oE '\.(rodata|data|bss)\.[A-Za-z0-9_.]+' | sort -u); do
    a=$(llvm-readelf -S --wide "$OUT/$name.re.o" | awk -v s="$sec" '{for(i=1;i<=NF;i++) if ($i==s) print $(i+1), $(i+4)}')
    b=$(llvm-readelf -S --wide "$OUT/$name.o" | awk -v s="$sec" '{for(i=1;i<=NF;i++) if ($i==s) print $(i+1), $(i+4)}')
    [ "$a" = "$b" ] && cmp -s <(llvm-objcopy -O binary --only-section="$sec" "$OUT/$name.re.o" -) \
      <(llvm-objcopy -O binary --only-section="$sec" "$OUT/$name.o" -) || { echo "$name: DATA $sec DIFFERS"; fail=1; }
  done
done < "$HERE/functions.txt"
echo "$n annotated files checked"; exit $fail
