#!/usr/bin/env bash
# Checks that lean/isa/aarch64/Arm64 holds google-deepmind/code-verification's AArch64 ISA files unmodified,
# at the commit pinned below. Usage:
#   scripts/arm64/check-vendor.sh [UPSTREAM_CHECKOUT]
# Without an argument it clones the pinned commit into a temporary directory (needs git and
# network). Exit status 0 when every file is byte-identical.
set -euo pipefail

REPO=https://github.com/google-deepmind/code-verification.git
COMMIT=8c8d371f1962ac73435c8eb148678991f5c3470d
FILES=(Syntax Decode Memory State Float Eval)

root=$(cd "$(dirname "$0")/../.." && pwd)
up=${1:-}
if [[ -z "$up" ]]; then
  up=$(mktemp -d)
  trap 'rm -rf "$up"' EXIT
  git -C "$up" init -q
  git -C "$up" remote add origin "$REPO"
  git -C "$up" fetch -q --depth 1 origin "$COMMIT"
  git -C "$up" checkout -q FETCH_HEAD
else
  have=$(git -C "$up" rev-parse HEAD)
  if [[ "$have" != "$COMMIT" ]]; then
    echo "note: $up is at $have, not the pinned $COMMIT" >&2
  fi
fi

bad=0
for f in "${FILES[@]}"; do
  ours="$root/lean/isa/aarch64/Arm64/Trusted/ISA/$f.lean"
  theirs="$up/arm64-semantics/Arm64/Trusted/ISA/$f.lean"
  if ! cmp -s "$ours" "$theirs"; then
    echo "DIFFERS: lean/isa/aarch64/Arm64/Trusted/ISA/$f.lean" >&2
    bad=1
  fi
done
if ! cmp -s "$root/lean/isa/aarch64/Arm64/LICENSE" "$up/arm64-semantics/LICENSE"; then
  echo "DIFFERS: lean/isa/aarch64/Arm64/LICENSE" >&2
  bad=1
fi
if [[ $bad -eq 0 ]]; then
  echo "lean/isa/aarch64/Arm64: ${#FILES[@]} files identical to upstream $COMMIT"
fi
exit $bad
