#!/bin/bash
# `lake` with bounded parallelism and memory, for CI (ci.yaml). Usage: scripts/ci/lake.sh ARGS...
# from lean/, as `lake ARGS...`.
#
# A 16 GB GitHub runner that runs out of memory is killed as a whole (exit 143, no log of what
# used it), and with it every step that would have saved the build. Here lake and the `lean`
# processes it starts run in a cgroup scope capped at LAKE_MEMCAP (default 13G of the 16G; the
# rest is for the runner agent and the OS). OOMPolicy=continue: when one `lean` outgrows the cap
# the kernel kills that process only, and lake reports the module it was building and fails. (The
# default, OOMPolicy=stop, terminates the whole scope: a bare "Terminated", exit 143, no module.)
#
# LEAN_NUM_THREADS (default 2) bounds the worker threads of lake, so how many `lean` processes it
# runs at once, and of each `lean`: about 6.5G per module before the cap. Raise it once the peak
# RSS table below shows room.
#
# On CI, the peak RSS of every `lean` process is sampled (every 2 s) and the 25 largest modules
# are printed when lake ends, success or not, and written to $RUNNER_TEMP/lean-peak-rss.txt.
#
# Without passwordless sudo or systemd (a developer machine), runs plain `lake`; locally use
# scripts/ci/local.sh, which caps memory its own way.
set -euo pipefail
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
cap=${LAKE_MEMCAP:-13G}
lake=$(command -v lake)
if [ -z "${GITHUB_ACTIONS:-}" ]; then
  exec "$lake" "$@"
fi

scope=(sudo -n systemd-run --scope --quiet -p MemoryMax="$cap" -p OOMPolicy=continue
  --uid="$(id -u)" --gid="$(id -g)")
# Probed first: where the scope cannot be made, lake still runs, uncapped, with a warning.
if command -v systemd-run >/dev/null && "${scope[@]}" true 2>/dev/null; then
  cmd=("${scope[@]}" env PATH="$PATH" HOME="$HOME" LEAN_NUM_THREADS="$LEAN_NUM_THREADS" "$lake" "$@")
else
  echo "::warning::scripts/ci/lake.sh: no memory cgroup; lake runs uncapped"
  cmd=("$lake" "$@")
fi

# Sampler: one line "RSS_KB MODULE_FILE" per running `lean` per tick. ps -C matches the
# executable name exactly, so lake itself is not counted.
samples=$(mktemp)
(
  while :; do
    ps -C lean -o rss=,args= 2>/dev/null | awk '{ for (i = 2; i <= NF; i++) if ($i ~ /\.lean$/) { print $1, $i; break } }'
    sleep 2
  done >> "$samples"
) &
sampler=$!

rc=0
"${cmd[@]}" || rc=$?

kill "$sampler" 2>/dev/null || true
wait "$sampler" 2>/dev/null || true
report=${RUNNER_TEMP:-/tmp}/lean-peak-rss.txt
awk '{ if ($1 > peak[$2]) peak[$2] = $1 } END { for (m in peak) printf "%8.2f GB  %s\n", peak[m] / 1048576, m }' "$samples" |
  sort -rn > "$report"
rm -f "$samples"
echo "::group::Peak RSS of lean processes (sampled every 2 s; largest 25; all in $report)"
head -25 "$report"
echo "::endgroup::"
exit "$rc"
