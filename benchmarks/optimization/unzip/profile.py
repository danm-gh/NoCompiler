"""Model where an AArch64 unzip run spends its cycles, without AArch64 hardware.

Usage: python3 -I profile.py UNZIP ARCHIVE [--cpu neoverse-v2 --cpu neoverse-n1]
                             [--llvm-mca PATH] [--json OUT]

Method (a cost model, not a measurement):
  1. Run `unzip -qq -o ARCHIVE -d TMPDIR` (extraction; `--mode test` runs `unzip -tq`)
     under qemu-aarch64 with `-d in_asm,exec,nochain`.
     Every executed translation block (TB) is logged with its start PC, and each
     newly translated TB with its machine code bytes. The log is streamed through
     a FIFO, never stored.
  2. Dynamic instruction count per function = sum over TBs of executions x length.
     PCs are mapped to functions with the (non-PIE) binary's own symbol table,
     local symbols included; libc/ld.so code counts as "(libc)". Kernel time and
     I/O are outside the model.
  3. Modeled cycles: each distinct TB is disassembled (llvm-mc) and given to
     llvm-mca as its own code region; its steady-state cycles per iteration
     times its execution count is summed per function (block-throughput model
     as in BHive: no cache misses, no branch mispredictions).
"""

import argparse
import bisect
import collections
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

WORK = Path(os.environ.get("WORK", Path.home() / ".cache/nocompiler-unzip"))
TRACE = re.compile(r"^Trace \d+: 0x[0-9a-f]+ \[[0-9a-f]+/([0-9a-f]+)/")
MATTR = "+v9a,+crc,+lse,+rcpc,+fp-armv8,+neon,+aes,+sha2,+sve,+sve2,+mte"
REGION = re.compile(r"\[(\d+)\] Code Region - b(\d+)\s+Iterations:\s+(\d+)\s+Instructions:\s+\d+\s+Total Cycles:\s+(\d+)", re.S)


# llvm-mca CPU -> QEMU CPU whose features (and hence glibc's ifunc choices) are closest.
# QEMU 11 has no neoverse-v2; neoverse-n2 is the same Armv9.0 + SVE2 generation.
QEMU_CPU = {"neoverse-v2": "neoverse-n2", "neoverse-n1": "neoverse-n1", "neoverse-n2": "neoverse-n2",
            "neoverse-v1": "neoverse-v1"}


def symbols(unzip):
    """Sorted (address, end, name) of the FUNC symbols of a non-PIE binary."""
    out = subprocess.run(["llvm-nm", "-S", "--defined-only", str(unzip)], text=True,
                         capture_output=True, check=True).stdout
    syms = []
    for line in out.splitlines():
        f = line.split()
        if len(f) == 4 and f[2] in "tTwW":
            syms.append((int(f[0], 16), int(f[0], 16) + int(f[1], 16), f[3]))
    syms.sort()
    return syms


def function_of(syms, starts, pc):
    i = bisect.bisect_right(starts, pc) - 1
    if i >= 0 and syms[i][0] <= pc < syms[i][1]:
        return syms[i][2]
    return "(libc)"


def trace(unzip, archive, qcpu, mode):
    """Return ({pc: bytes}, Counter{pc: executions})."""
    blocks, counts = {}, collections.Counter()
    with tempfile.TemporaryDirectory() as tmp:
        fifo = os.path.join(tmp, "log")
        os.mkfifo(fifo)
        cmd = ["qemu-aarch64-static", "-cpu", qcpu, "-d", "in_asm,exec,nochain", "-D", fifo,
               "-L", str(WORK / "sysroot/usr/aarch64-linux-gnu"), str(unzip)]
        cmd += ["-tq", str(archive)] if mode == "test" else ["-qq", "-o", str(archive), "-d", os.path.join(tmp, "x")]
        proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        err = []
        threading.Thread(target=lambda: err.append(proc.stderr.read()), daemon=True).start()
        name, pc, code = None, None, []
        with open(fifo) as log:
            for line in log:
                if line.startswith("Trace"):
                    m = TRACE.match(line)
                    counts[int(m[1], 16)] += 1
                elif line.startswith("IN:"):
                    name, pc, code = "", None, []
                elif line.startswith("OBJD-T:"):
                    code.append(line.split()[1])
                elif line.startswith("0x") and pc is None and name is not None:
                    pc = int(line.split(":")[0], 16)
                elif not line.strip() and name is not None and pc is not None:
                    blocks[pc] = bytes.fromhex("".join(code))
                    name = None
        if proc.wait() != 0:
            sys.exit(f"qemu/unzip failed: {b''.join(err).decode(errors='replace')}")
    return blocks, counts


def disassemble(codes):
    """Disassemble many blocks in one llvm-mc call; one line per 4-byte word."""
    words = [code[i:i + 4] for code in codes for i in range(0, len(code), 4)]
    src = "\n".join(" ".join(f"0x{b:02x}" for b in w) for w in words)
    out = subprocess.run(["llvm-mc", "--disassemble", "-triple=aarch64", f"-mattr={MATTR}"],
                         input=src, text=True, capture_output=True, check=True)
    if "invalid" in out.stderr:
        sys.exit("llvm-mc: " + out.stderr[:2000])
    lines = [l.strip() for l in out.stdout.splitlines() if l.strip() and not l.strip().startswith(".")]
    if len(lines) != len(words):
        sys.exit(f"llvm-mc returned {len(lines)} instructions for {len(words)} words")
    res, k = [], 0
    for code in codes:
        n = len(code) // 4
        res.append(lines[k:k + n])
        k += n
    return res


def mca_cycles(mca, cpu, texts):
    """Steady-state cycles per execution for each block text (list of insn lists)."""
    src = []
    for i, ins in enumerate(texts):
        src.append(f"# LLVM-MCA-BEGIN b{i}")
        src.extend(ins)
        src.append("# LLVM-MCA-END")
    out = subprocess.run([mca, "-mtriple=aarch64", f"-mcpu={cpu}", "-iterations=100", "-skip-unsupported-instructions=lack-sched"],
                         input="\n".join(src) + "\n", text=True, capture_output=True)
    if out.returncode != 0:
        sys.exit(out.stderr[-2000:])
    res = {}
    for m in REGION.finditer(out.stdout):
        res[int(m[2])] = int(m[4]) / int(m[3])
    if len(res) != len(texts):
        sys.exit(f"llvm-mca returned {len(res)} regions for {len(texts)} blocks")
    return [res[i] for i in range(len(texts))]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("unzip")
    ap.add_argument("archive")
    ap.add_argument("--cpu", action="append")
    ap.add_argument("--llvm-mca", default=str(Path.home() / ".local/opt/llvm23/llvm-mca"))
    ap.add_argument("--mode", choices=["extract", "test"], default="extract")
    ap.add_argument("--json")
    a = ap.parse_args()
    cpus = a.cpu or ["neoverse-v2", "neoverse-n1"]
    report = {"archive": Path(a.archive).name, "unzip": a.unzip, "mode": a.mode, "cpus": {}}
    syms = symbols(a.unzip)
    starts = [x[0] for x in syms]
    for cpu in cpus:
        blocks, counts = trace(a.unzip, a.archive, QEMU_CPU[cpu], a.mode)
        missing = [pc for pc in counts if pc not in blocks]
        if missing:
            sys.exit(f"{len(missing)} executed TBs without code (log parse error)")
        pcs = sorted(counts)
        texts = disassemble([blocks[pc] for pc in pcs])
        per = mca_cycles(a.llvm_mca, cpu, texts)
        insns, cycles = collections.Counter(), collections.Counter()
        for pc, t, cyc in zip(pcs, texts, per):
            fn = function_of(syms, starts, pc)
            insns[fn] += counts[pc] * len(t)
            cycles[fn] += counts[pc] * cyc
        ti, tc = sum(insns.values()), sum(cycles.values())
        print(f"== {Path(a.archive).name}  llvm-mca -mcpu={cpu} (qemu -cpu {QEMU_CPU[cpu]}): "
              f"{ti} instructions, {tc:.0f} modeled cycles, {len(pcs)} blocks")
        print("function\tinsns\tinsn%\tcycles\tcycle%")
        for fn, c in cycles.most_common(10):
            print(f"{fn}\t{insns[fn]}\t{100 * insns[fn] / ti:.1f}\t{c:.0f}\t{100 * c / tc:.1f}")
        report["cpus"][cpu] = {"qemu_cpu": QEMU_CPU[cpu], "insns": dict(insns), "cycles": dict(cycles)}
    if a.json:
        Path(a.json).write_text(json.dumps(report, indent=1))


if __name__ == "__main__":
    main()
