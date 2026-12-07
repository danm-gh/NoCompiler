#!/usr/bin/env bash
# Correctness check of an AArch64 unzip binary under qemu-aarch64 on the test archives.
# Usage: check.sh UNZIP [INPUTS]   (INPUTS default WORK/inputs, made by mkinputs.py)
# For each archive: `unzip -tq` must pass and `unzip -p` must equal Python zipfile's bytes.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
WORK=${WORK:-$HOME/.cache/nocompiler-unzip}
UNZIP=${1:?usage: check.sh UNZIP [INPUTS]}
IN=${2:-$WORK/inputs}
QEMU=${QEMU:-qemu-aarch64-static}
[ -d "$IN" ] || python3 -I "$HERE/mkinputs.py" "$IN" > /dev/null
run() { "$QEMU" -L "$WORK/sysroot/usr/aarch64-linux-gnu" "$UNZIP" "$@"; }
fail=0
for z in "$IN"/*.zip; do
  want=$(python3 -I -c 'import sys,zipfile,hashlib
h=hashlib.sha256(); z=zipfile.ZipFile(sys.argv[1])
[h.update(z.read(i)) for i in z.infolist()]; print(h.hexdigest())' "$z")
  got=$(run -p "$z" | sha256sum | cut -d' ' -f1)
  if run -tq "$z" > /dev/null && [ "$got" = "$want" ]; then echo "ok   $(basename "$z")"
  else echo "FAIL $(basename "$z")"; fail=1; fi
done
exit $fail
