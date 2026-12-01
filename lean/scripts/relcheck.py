#!/usr/bin/env python3
"""Prove two RISC-V functions equivalent (docs/typed/relational.md).

    lean/scripts/relcheck.py LEFT.s[:fn] RIGHT.s[:fn] [--outs a0,a1] [--zone N] [--prove] ...

A thin wrapper: the work is done by `nocompiler-rel prove` (crates/nocompiler-rel/src/prove.rs),
which takes the same flags and prints the same JSON verdict. It assembles and links both sides,
picks the checker (the shared-graph checkers, `--bv`, or the general path checker with
inferred or given certificates), writes the Lean modules and runs Lean under the memory cap.

REL_PYTHON=1 runs the former Python implementation (relcheck_legacy.py) instead, for comparison.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))


def main():
    if os.environ.get("REL_PYTHON"):
        sys.path.insert(0, HERE)
        import relcheck_legacy
        return relcheck_legacy.main()
    rel = os.environ.get("NOCOMPILER_REL", os.path.join(ROOT, "target", "release", "nocompiler-rel"))
    if not os.path.exists(rel):
        sys.exit(f"{rel} is missing: cargo build --release -p nocompiler-rel -p nocompiler-typed")
    os.execv(rel, [rel, "prove", *sys.argv[1:]])


if __name__ == "__main__":
    sys.exit(main())
