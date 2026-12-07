#!/bin/bash
# Hand the `lean` job's build (lean/.lake/build) to the jobs that need it (ci.yaml).
#
#   scripts/ci/lean-build-artifact.sh pack   DIR   write DIR/lean-build.tar
#   scripts/ci/lean-build-artifact.sh unpack DIR   extract DIR/lean-build.tar over lean/.lake/build
#
# A tar, not the directory itself: upload-artifact drops file modes, and lake would take a
# non-executable bin/ or .so for an up-to-date one. Unpacking over a restored cache replaces
# every file the `lean` job built; lake's content-hash traces decide what is still current.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
case "${1:-}" in
  pack) mkdir -p "$2"; tar -cf "$2/lean-build.tar" -C lean/.lake build ;;
  unpack) mkdir -p lean/.lake; tar -xf "$2/lean-build.tar" -C lean/.lake; rm -f "$2/lean-build.tar" ;;
  *) sed -n '2,8p' "$0"; exit 2 ;;
esac
