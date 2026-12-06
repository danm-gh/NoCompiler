#!/usr/bin/env bash
# B-13: proves that nocompiler's AArch64 machine without its extension layer (NoCompiler.A64.HwStepUp,
# fetchMem) is upstream's
# Arm64.Step for a program without hooks, against the pinned upstream checkout.
# Usage: scripts/arm64/upstream-step/check.sh [UPSTREAM_CHECKOUT]
# Without an argument it clones the pinned commit (as check-vendor.sh). Needs lake (v4.35.0).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../../.." && pwd)
REPO=https://github.com/google-deepmind/code-verification.git
COMMIT=$(sed -n 's/^COMMIT=//p' "$ROOT/scripts/arm64/check-vendor.sh")
up=${1:-}
if [[ -z "$up" ]]; then
  up=$(mktemp -d); trap 'rm -rf "$up"' EXIT
  git -C "$up" init -q; git -C "$up" remote add origin "$REPO"
  git -C "$up" fetch -q --depth 1 origin "$COMMIT"; git -C "$up" checkout -q FETCH_HEAD
fi
pkg="$up/arm64-semantics/Arm64"
defs=$(sed -n '/^-- BEGIN upstream-step/,/^-- END upstream-step/p' "$ROOT/lean/NoCompiler/ISA/AArch64/Adequacy.lean" |
  sed '1d;$d' | sed 's/\bWord\b/BitVec 64/g')
[ -n "$defs" ] || { echo "no definitions between the markers" >&2; exit 2; }
out="$pkg/NocompilerStepCheck.lean"
printf '%s\n' "$defs" > "$out.defs"
awk -v defs="$out.defs" '$0 == "-- DEFINITIONS" { while ((getline l < defs) > 0) print l; next } { print }' \
  "$HERE/StepCheck.lean" > "$out"
rm -f "$out.defs"
cd "$pkg"
lake build Arm64.Trusted.ISA.Semantics >/dev/null
lake env lean NocompilerStepCheck.lean
echo "upstream-step: NoCompiler.A64.HwStepUp = Arm64.Step (no hooks) at $COMMIT"
