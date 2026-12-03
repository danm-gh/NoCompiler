#!/usr/bin/env python3
"""Replay a generated NoCompiler .certs.lean file in separate Lean processes."""

import argparse
import re
import subprocess
import time
from pathlib import Path


MARKER = re.compile(r"^-- nocompiler-certificate: (record|part|final)\n", re.MULTILINE)
LEAN_DIR = Path(__file__).resolve().parents[1]


def split_certificate(text):
    pieces = MARKER.split(text)
    if len(pieces) == 1:
        raise ValueError("no certificate chunks; regenerate the file with safe check --prove --certs")
    record = [pieces[0]]
    # Imports do not bring `open` directives into the importing source file.
    opens = "\n".join(line for line in pieces[0].splitlines() if line.startswith("open "))
    parts, final = [], []
    for kind, body in zip(pieces[1::2], pieces[2::2]):
        {"record": record, "part": parts, "final": final}[kind].append(body)
    if not parts or not final:
        raise ValueError("incomplete certificate chunks")
    modules = {"ProofRecord": "".join(record)}
    for index, part in enumerate(parts):
        modules[f"ProofPart{index}"] = f"import ProofRecord\n{opens}\n{part}"
    imports = "\n".join(f"import {name}" for name in modules)
    modules["ProofReplay"] = f"{imports}\n{opens}\n{''.join(final)}"
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path, help="new directory for source modules and .oleans")
    parser.add_argument("--lean-dir", type=Path, default=LEAN_DIR)
    parser.add_argument("--emit-only", action="store_true", help="write modules without running Lean")
    args = parser.parse_args()
    try:
        modules = split_certificate(args.certificate.read_text())
        output = args.output.resolve()
        output.mkdir()
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    for name, body in modules.items():
        (output / f"{name}.lean").write_text(body)
    if args.emit_only:
        return

    # Have Lake supply the project's import path, then add the fresh module directory.
    run = 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"'
    for name in modules:
        print(f"Checking {name}", flush=True)
        started = time.perf_counter()
        try:
            subprocess.run(
                ["lake", "env", "sh", "-c", run, "lean", str(output), "-j2",
                 "--root", str(output), "-o", str(output / f"{name}.olean"),
                 str(output / f"{name}.lean")],
                cwd=args.lean_dir,
                check=True,
            )
        finally:
            print(f"{name}: {time.perf_counter() - started:.3f} s", flush=True)


if __name__ == "__main__":
    main()
