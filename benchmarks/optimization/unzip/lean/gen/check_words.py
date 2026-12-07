#!/usr/bin/env python3
"""H-bind, checked by an independent extractor: every word of the generated W*.lean is what
llvm-objdump disassembles at that address in .text of the two ELFs, and the segments (S*.lean)
cover main..end of .text without gaps.

usage: check_words.py ORIG PATCHED PROGDIR"""
import re
import subprocess
import sys

ORIG, PATCHED, PROG = sys.argv[1:4]
DOM_LO, TEXT_HI = 0x21B404, 0x233FE0


def objdump(path):
    out = subprocess.run(["llvm-objdump", "-d", "--disassemble-zeroes", "--section=.text", path],
                         check=True, capture_output=True, text=True).stdout
    m = {}
    for line in out.splitlines():
        r = re.match(r"^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s", line)
        if r:
            m[int(r.group(1), 16)] = int(r.group(2), 16)
    return m


def arr(text, name):
    r = re.search(r"def %s : Array \(BitVec 32\) := #\[(.*?)\]" % name, text)
    return None if r is None else [int(x.split("#")[0], 16) for x in r.group(1).split(",")]


oL, oR = objdump(ORIG), objdump(PATCHED)
k, pc, bad, n = 0, DOM_LO, 0, 0
while pc < TEXT_HI:
    s = open(f"{PROG}/S{k}.lean").read()
    w = open(f"{PROG}/W{k}.lean").read()
    base, cnt = re.search(r"⟨0x([0-9a-f]+)#64, (\d+),", s).groups()
    base, cnt = int(base, 16), int(cnt)
    if base != pc:
        sys.exit(f"S{k}: base {base:#x}, expected {pc:#x} (gap or overlap)")
    wl = arr(w, f"wordsL{k}")
    wr = arr(w, f"wordsR{k}") or wl
    if len(wl) != cnt or len(wr) != cnt:
        sys.exit(f"W{k}: {len(wl)}/{len(wr)} words, segment has {cnt}")
    for j in range(cnt):
        a = base + 4 * j
        for side, ws, od in (("orig", wl, oL), ("patched", wr, oR)):
            if od.get(a) != ws[j]:
                bad += 1
                print(f"{side} {a:#x}: W{k} {ws[j]:#010x}, llvm-objdump {od[a]:#010x}" if a in od else f"{side} {a:#x}: W{k} {ws[j]:#010x}, llvm-objdump none", file=sys.stderr)
        n += 1
    pc = base + 4 * cnt
    k += 1
if pc != TEXT_HI:
    sys.exit(f"segments end at {pc:#x}, .text at {TEXT_HI:#x}")
print(f"{n} words x 2 files in {k} segments match llvm-objdump; {bad} mismatches")
sys.exit(1 if bad else 0)
