#!/bin/bash
# Run the Rust-to-ELF and C-to-ELF verification regressions.
#
#   scripts/ci/typed-regressions.sh [-j N] [-s I/M] [-o DIR] [SCRIPT...]
#
# -j N   run N scripts at once (default 4). Each script writes to its own `mktemp -d`
#        directory, so they are independent; Lean proofs use several GB each, so keep
#        N within the memory available.
# -s I/M run shard I of M: the scripts are split into M sets of about equal time,
#        using the durations in scripts/ci/typed-regression-seconds.txt (60 s if absent).
# -o DIR write each script's log and `summary.txt` to DIR (default: a new temp dir).
# SCRIPT run only these scripts (default: rust-toy/check*.sh, c-toy/check-*.sh and
#        scripts/compile/check*.sh; c-toy/check.sh is the qemu trial and runs by hand).
#
# Exits with 1 when any script fails. Build the release binaries and the Lean library
# first, as in examples/rust-typed/README.md.
set -uo pipefail
cd "$(git rev-parse --show-toplevel)"
jobs=4
out=""
shard=""
while getopts "j:s:o:" option; do
    case $option in
        j) jobs=$OPTARG ;;
        s) shard=$OPTARG ;;
        o) out=$OPTARG ;;
        *) echo "usage: $0 [-j N] [-s I/M] [-o DIR] [SCRIPT...]" >&2; exit 2 ;;
    esac
done
shift $((OPTIND - 1))
[ -n "$out" ] || out=$(mktemp -d)
mkdir -p "$out"
if [ $# -eq 0 ]; then
    set -- benchmarks/memory-safety/rust-toy/check*.sh benchmarks/memory-safety/c-toy/check-*.sh scripts/compile/check*.sh
fi
if [ -n "$shard" ]; then
    # Longest first, each to the shard with the least time so far.
    mapfile -t selected < <(python3 - "$shard" scripts/ci/typed-regression-seconds.txt "$@" <<'PY'
import sys
index, count = map(int, sys.argv[1].split("/"))
known = dict(line.split() for line in open(sys.argv[2]) if line.strip())
scripts = sorted(sys.argv[3:], key=lambda s: (-float(known.get(s, 60)), s))
load = [0.0] * count
for script in scripts:
    target = load.index(min(load))
    load[target] += float(known.get(script, 60))
    if target == index - 1:
        print(script)
PY
    )
    set -- "${selected[@]}"
fi

run_one() {
    local script=$1 out=$2
    local name started status
    name=$(basename "$(dirname "$script")")-$(basename "$script" .sh)
    started=$(date +%s)
    if bash "$script" > "$out/$name.log" 2>&1; then status=PASS; else status="FAIL($?)"; fi
    echo "$name $status $(( $(date +%s) - started ))s"
}
export -f run_one

printf '%s\n' "$@" | xargs -P "$jobs" -I{} bash -c 'run_one "$1" "$2"' _ {} "$out" \
    | tee "$out/unsorted.txt"
sort "$out/unsorted.txt" > "$out/summary.txt" && rm "$out/unsorted.txt"
failed=$(grep -c " FAIL" "$out/summary.txt")
echo "$(wc -l < "$out/summary.txt") scripts, $failed failed; logs in $out"
[ "$failed" -eq 0 ]
