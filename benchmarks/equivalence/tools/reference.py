"""F3 reference mode: for every pair, whether its labelled statement is expressible in the
checker's logic, without running the checker. A pair is `expressible` when

  * every instruction of both sides is in the checker's step (F1-audit section 4: the list
    below of what the AArch64 / RV64 relational step rejects),
  * the manifest's observation can be stated as the checker's observation (full result
    registers and memory outside the stack zone; RV64 does not observe callee-saved registers):
      - `equivalent` with a 32-bit result (`x0:32`): the full registers must agree on the
        validation inputs, else the pair needs a 32-bit observation;
      - `semantic-negative`: the stored witness must differ in something the checker observes;
  * its entry facts translate to the checker's notation (run_f3.flags).

Expressible pairs are what an ideal tool with the current logic could decide; the gap between
this and the automatic / assisted results is the tool's. Writes results/reference.json.

    ~/.local/opt/nc-eval-venv/bin/python benchmarks/equivalence/tools/reference.py [-n N] [FILTER...]
"""

import argparse
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import zlib

sys.path.insert(0, os.path.dirname(__file__))
import build  # noqa: E402
import labels  # noqa: E402
import run_f3  # noqa: E402

OUT = os.path.join(run_f3.ROOT, "results", "reference.json")

# what the relational step rejects (F1-audit 4.1, 4.2), as mnemonic patterns on llvm-objdump text
UNSUPPORTED = {
    "a64": [
        (r"^crc32", "crc32*"),
        (r"^(clz|cls|rbit|rev|rev16|rev32|rev64)$", "one-operand data processing (clz/cls/rbit/rev)"),
        (r"^(cnt|abs|xtn|xtn2|sqxtn|uqxtn|sqabs|sqneg)$", "SIMD two-register misc"),
        (r"^(addp|faddp|saddlp|uaddlp|smaxp|umaxp|sminp|uminp)$", "SIMD pairwise"),
        (r"^(sqadd|uqadd|sqsub|uqsub|sqdmulh|sqrdmulh|sqshl|uqshl|sqrshl|uqrshl)$", "saturating"),
        (r"^(srshr|urshr|rshrn|shrn|sqshrn|uqshrn|sqrshrn)$", "rounding / narrowing shift"),
        (r"^(tbl|tbx|ext|zip1|zip2|uzp1|uzp2|trn1|trn2)$", "SIMD permute / table"),
        (r"^(ld2|ld3|ld4|st2|st3|st4|ldnp|stnp|ldxr|stxr|ldaxr|stlxr)$", "structure / non-temporal / exclusive access"),
        (r"^pmull", "polynomial multiply"),
        (r"^(svc|hvc|smc|msr|mrs|dmb|dsb|isb)$", "system"),
    ],
    "rv64": [
        (r"^(ecall|ebreak|fence|csrr.*|csrw.*)$", "system"),
    ],
}


def mnemonics(isa, src, fn):
    """(mnemonic, operands) of fn, from its entry to the next global symbol of the linked image
    (hand-written functions have no .size; local labels must not end the range)."""
    with tempfile.TemporaryDirectory() as d:
        o, elf = os.path.join(d, "a.o"), os.path.join(d, "a.elf")
        build.run([build.CLANG] + build.FLAGS[isa] + ["-c", src, "-o", o])
        build.run([build.LLD, "-Ttext=%#x" % build.TEXT, "--unresolved-symbols=ignore-all", "-e", "0",
                   "--no-relax", o, "-o", elf])
        syms = {}
        for line in build.run(["llvm-nm", "--defined-only", elf]).splitlines():
            f = line.split()
            if len(f) == 3 and f[1] == "T":
                syms[f[2]] = int(f[0], 16)
        start = syms[fn]
        ends = [a for a in syms.values() if a > start]
        hdr = build.run(["llvm-readelf", "-S", elf])
        m = re.search(r"\.text\s+PROGBITS\s+([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)", hdr)
        stop = min(ends) if ends else int(m.group(1), 16) + int(m.group(2), 16)
        attr = {"rv64": "+m,+zba,+zbb", "a64": "+v8.2a,+crc,+dotprod,+neon,+fp-armv8"}[isa]
        txt = build.run(["llvm-objdump", "-d", "--no-show-raw-insn", "--mattr=" + attr,
                         "--start-address=%#x" % start,
                         "--stop-address=%#x" % stop, elf])
    ms = []
    for line in txt.splitlines():
        m = re.match(r"\s*[0-9a-f]+:\s+(\S+)\s*(.*)", line)
        if m:
            ms.append((m.group(1), m.group(2)))
    return ms


def unsupported(isa, ms):
    found = set()
    for k, (mn, ops) in enumerate(ms):
        if mn == "<unknown>":
            found.add("undecoded word")
        for rx, what in UNSUPPORTED[isa]:
            if re.match(rx, mn):
                found.add("%s (%s)" % (what, mn))
        if isa == "a64" and mn in ("br", "blr") and ops.strip() != "x30":
            found.add("indirect branch (%s %s)" % (mn, ops.strip()))
        if isa == "a64" and mn == "neg" and ops.strip().startswith("v"):
            found.add("SIMD two-register misc (neg vector)")
        if isa == "rv64" and mn in ("jr", "jalr") and ops.strip() not in ("ra", "0(ra)", "x1"):
            # auipc r + jalr/jr off(r): a constant target (call / tail), which the step follows
            base = ops.strip().split("(")[-1].rstrip(")").split(",")[-1].strip()
            prev = ms[k - 1] if k else ("", "")
            if not (prev[0] == "auipc" and prev[1].split(",")[0].strip() == base):
                found.add("indirect jump (%s %s)" % (mn, ops.strip()))
    return sorted(found)


def full_regs_agree(p, n):
    """For an equivalent pair with narrow outs: do the full registers agree on n inputs?"""
    isa = p["isa"]
    imgs = (labels.image(p["dir"], p["left"], isa), labels.image(p["dir"], p["right"], isa))
    full = dict(p, outs=[o.split(":")[0] for o in p["outs"]])
    for i in range(n):
        inp, env = labels.draw(p, isa, random.Random(zlib.crc32(("%s/ref/%d" % (p["id"], i)).encode())),
                               i % 3 == 0)
        st, why = labels.compare(full, isa, imgs, inp)
        if st == "differ":
            return False, "%s with %s" % (why, env)
    return True, ""


def witness_observable(p):
    """For a negative: does the stored witness differ in what the checker observes?"""
    isa = p["isa"]
    w = p.get("witness")
    if not w:
        return False, "no witness"
    imgs = (labels.image(p["dir"], p["left"], isa), labels.image(p["dir"], p["right"], isa))
    inp = labels.witness_inputs(p, isa, w)
    st = p.get("stack")
    rl = labels.run_side(isa, imgs[0], p["left"].split(":")[1], inp, st)
    rr = labels.run_side(isa, imgs[1], p["right"].split(":")[1], inp, st)
    if rl.error or rr.error:
        return True, "a side faults (%s / %s)" % (rl.error, rr.error)
    full = dict(p, outs=[o.split(":")[0] for o in p["outs"]])
    ol, orr = labels.observe(full, isa, inp, rl), labels.observe(full, isa, inp, rr)
    diff = [k for (k, a), (_, b) in zip(ol, orr) if a != b]
    seen = [k for k in diff if not (isa == "rv64" and k in labels.CALLEE_SAVED["rv64"])]
    if seen:
        return True, "differs on " + ", ".join(seen)
    return False, "differs only on %s, which the RV64 checker does not observe" % ", ".join(diff)


def classify(p, n):
    isa = p["isa"]
    reasons = []
    for w in ("left", "right"):
        f, fn = p[w].split(":")
        u = unsupported(isa, mnemonics(isa, os.path.join(p["dir"], f), fn))
        if u:
            reasons.append("%s side: not in the step: %s" % (w, "; ".join(u)))
    if p["label"] == "equivalent" and any(":" in o for o in p.get("outs", [])):
        ok, why = full_regs_agree(p, n)
        if not ok:
            reasons.append("needs a 32-bit observation: full registers %s" % why)
    if p["label"] == "semantic-negative":
        ok, why = witness_observable(p)
        if not ok:
            reasons.append("difference not observable by the checker: " + why)
    _, mismatch = run_f3.flags(p)
    for m in mismatch:
        if "not given" in m or "not translatable" in m:
            reasons.append("precondition: " + m)
    return {"expressible": not reasons, "reasons": reasons}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("-n", type=int, default=200)
    ap.add_argument("filter", nargs="*")
    a = ap.parse_args()
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    pairs = run_f3.load_pairs(a.filter, None)
    for p in pairs:
        res[p["id"]] = classify(p, a.n)
        r = res[p["id"]]
        print("%-46s %-5s %s" % (p["id"], "yes" if r["expressible"] else "no", "; ".join(r["reasons"])[:200]),
              flush=True)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w") as f:
        json.dump(dict(sorted(res.items())), f, indent=1)
        f.write("\n")
    print("reference: %d pairs, %d expressible" % (len(pairs), sum(res[p["id"]]["expressible"] for p in pairs)))


if __name__ == "__main__":
    main()
