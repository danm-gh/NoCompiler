#!/usr/bin/env python3
"""Generate Unzip/Fetch.lean: the instruction at each pc of the region, both images.

Usage: python3 -I fetch.py DECODED.txt OUT.lean
DECODED.txt is the output of `lake env lean gen/Decode.lean` (word k of crc32 as `k: some (...)`,
codeL, a `----` line, codeR). Each lemma is proved by `rfl`: the kernel decodes the word, so a
wrong entry fails to build.
"""
import re
import sys

BASE = 0x21cb0c
RANGES = {"L": range(9, 71), "R": range(9, 27)}


def main():
    dec, out = sys.argv[1:]
    side, D = "L", {"L": {}, "R": {}}
    for line in open(dec):
        line = line.rstrip("\n")
        if line.startswith("----"):
            side = "R"
            continue
        m = re.match(r"^(\d+): some \((.*)\)$", line)
        if m:
            D[side][int(m.group(1))] = m.group(2)
    lines = ["import Unzip.Code", "",
             "/-! Which instruction is at each pc of the region (generated from `Unzip.Code`; each by `rfl`,",
             "    the kernel decoding the word). `iL k`/`iR k`: word `k` of crc32 in the original / the patched image. -/",
             "namespace NoCompiler.Unzip.Code", "open NoCompiler", ""]
    for side, rng in RANGES.items():
        for k in rng:
            pc = BASE + 4 * k
            lines.append(f"theorem i{side}{k} : A64.instrAt code{side} {pc:#x}#64 = some ({D[side][k]}) := by rfl")
        lines.append("")
    lines.append("end NoCompiler.Unzip.Code")
    open(out, "w").write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
