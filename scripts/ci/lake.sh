#!/bin/bash
# `lake` with bounded parallelism and memory, for CI (ci.yaml). Usage: scripts/ci/lake.sh ARGS...
# from lean/, as `lake ARGS...`.
#
# A 16 GB GitHub runner that runs out of memory is killed as a whole (exit 143, no log of
# what used it), and with it every step that would have saved the build. Here a build that
# outgrows LAKE_MEMCAP (default 13G) is stopped by its own cgroup, so the step fails with
# the compiler's error and the runner survives. LEAN_NUM_THREADS (default 3 of the runner's
# 4 cores) bounds the worker threads of lake and of each `lean` it starts.
#
# Without passwordless sudo or systemd (a developer machine), runs plain `lake`; locally use
# scripts/ci/local.sh, which caps memory its own way.
set -euo pipefail
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
cap=${LAKE_MEMCAP:-13G}
lake=$(command -v lake)
scope=(sudo -n systemd-run --scope --quiet -p MemoryMax="$cap" --uid="$(id -u)" --gid="$(id -g)")
# Probed first: where the scope cannot be made, lake still runs, uncapped, with a warning.
if [ -n "${GITHUB_ACTIONS:-}" ] && command -v systemd-run >/dev/null && "${scope[@]}" true 2>/dev/null; then
  exec "${scope[@]}" env PATH="$PATH" HOME="$HOME" LEAN_NUM_THREADS="$LEAN_NUM_THREADS" "$lake" "$@"
fi
[ -z "${GITHUB_ACTIONS:-}" ] || echo "::warning::scripts/ci/lake.sh: no memory cgroup; lake runs uncapped"
exec "$lake" "$@"
