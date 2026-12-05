#!/usr/bin/env python3
"""Report modeled cycles for the TFLite Micro showcase's RV64 kernels."""

import argparse
import itertools
import re
import subprocess
from pathlib import Path

EXAMPLES = Path(__file__).resolve().parents[3] / "examples" / "rel" / "tflm"
REQUANT = "MultiplyByQuantizedMultiplier"
RD_POT = "rounding_divide_by_pot"
ASSEMBLY = {
    REQUANT: ("requant_O3.s", "requant_sched.s", "requant_branchless.s", "requant_branchless_x60.s"),
    RD_POT: ("rdpot_O3.s", "rdpot_widened.s", "rdpot_rotate.s"),
}
CORES = ("sifive-u74", "sifive-p670", "spacemit-x60", "xiangshan-nanhu")
CYCLES = re.compile(r"^Total Cycles:\s+(\d+)", re.MULTILINE)


def read_body(path, function):
    lines = path.read_text().splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith(function + ":"))
    instructions, labels = [], {}
    for line in lines[start + 1:]:
        line = line.split("#", 1)[0].strip()
        if line.startswith(".size") or line.startswith(".Lfunc_end"):
            break
        if line.endswith(":"):
            labels[line[:-1]] = len(instructions)
        elif line and not line.startswith("."):
            instructions.append(line)
    return instructions, labels


def trace(instructions, labels, *, shift_positive, product_negative, saturated):
    branch_taken = {
        "bgtz": shift_positive,
        "bgez": not product_negative,
        "bltz": product_negative,
        "beqz": saturated,
        "bnez": not saturated,
        "j": True,
    }
    trace_instructions = []
    pc = 0
    while pc < len(instructions):
        if len(trace_instructions) >= len(instructions):
            raise ValueError("expected an acyclic function")
        line = instructions[pc]
        trace_instructions.append(line)
        opcode = line.split()[0]
        if opcode == "ret":
            return trace_instructions
        if opcode in branch_taken and branch_taken[opcode]:
            pc = labels[line.split()[-1]]
        else:
            pc += 1
    raise ValueError("expected a return")


def measure(mca, instructions, core):
    # The branch predictor is outside llvm-mca's model. A local placeholder label
    # keeps branch operands defined when the executed path is replayed linearly.
    body = "\n".join(re.sub(r"\.L\w+", ".Ltarget", line) for line in instructions)
    result = subprocess.run(
        [mca, "-mtriple=riscv64", f"-mcpu={core}", "-mattr=+m,+zba,+zbb", "-iterations=100"],
        input=body + "\n.Ltarget:\n", text=True, check=True, capture_output=True,
    )
    match = CYCLES.search(result.stdout)
    if match is None:
        raise ValueError(result.stderr or result.stdout)
    return f"{int(match[1]) / 100:.2f}"


def print_row(mca, name, instructions):
    cycles = [measure(mca, instructions, core) for core in CORES]
    print("\t".join([name, str(len(instructions)), *cycles]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--llvm-mca", default="llvm-mca", help="path to LLVM 23.1.6 llvm-mca")
    args = parser.parse_args()
    print("\t".join(["Build and path", "Instructions", *CORES]))
    for function, files in ASSEMBLY.items():
        for filename in files:
            path = EXAMPLES / filename
            instructions, labels = read_body(path, function)
            if not labels:
                print_row(args.llvm_mca, path.stem, instructions)
                continue
            for positive, negative, saturated in itertools.product((False, True), repeat=3):
                if negative and saturated:
                    continue
                executed = trace(
                    instructions, labels, shift_positive=positive, product_negative=negative,
                    saturated=saturated,
                )
                shift_name = "shift>0" if positive else "shift<=0"
                case = "saturated" if saturated else ("p<0" if negative else "p>=0")
                print_row(args.llvm_mca, f"{path.stem} {shift_name} {case}", executed)


if __name__ == "__main__":
    main()
