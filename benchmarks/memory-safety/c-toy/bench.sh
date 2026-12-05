#!/bin/bash
# The C benchmark: every function that must be rejected is rejected.
set -euo pipefail
cd "$(dirname "$0")/../../.."
artifacts=$(mktemp -d)
python3 benchmarks/memory-safety/c-toy/measure.py --artifacts "$artifacts/c-bench"
