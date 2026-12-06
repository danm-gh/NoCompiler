"""Generate the C0 (identity) class: corpus/src/kernels.c compiled by clang 15 -O2 for each ISA,
and each function paired (a) with itself in the same image and (b) with the same code linked at
another address (a padding function before it). No checker is run here.

    python3 benchmarks/equivalence/tools/gen_c0.py
"""

import json
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
import build  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "corpus", "src", "kernels.c")

ABI = {"rv64": "RV64 LP64 psABI (32-bit arguments and results sign-extended)",
       "a64": "AAPCS64 (bits above an argument's width unspecified; 32-bit results in w0)"}

# function -> (args, buffers, outs (rv64, a64), where, ub, note)
U, I = "u64", "i64"


def ptr(r, name):
    return {"reg": r, "type": "ptr:" + name}


def buf(name, nbytes, access="ro", align=8):
    return {"name": name, "bytes": nbytes, "access": access, "align": align}


def K(isa):
    a = build_regs(isa)
    o32 = "a0" if isa == "rv64" else "x0:32"
    return {
        "k_sum": ([ptr(a[0], "p"), {"reg": a[1], "type": "count:64"}],
                  [buf("p", "8*%s" % a[1])], [a[0]], [], "none (unsigned)"),
        "k_dot": ([ptr(a[0], "a"), ptr(a[1], "b"), {"reg": a[2], "type": "count:64"}],
                  [buf("a", "8*%s" % a[2]), buf("b", "8*%s" % a[2])], [a[0]], [], "none (unsigned)"),
        "k_fill": ([ptr(a[0], "p"), {"reg": a[1], "type": "count:64"}, {"reg": a[2], "type": U}],
                   [buf("p", "8*%s" % a[1], "rw")], [], [], "none"),
        "k_copy": ([ptr(a[0], "d"), ptr(a[1], "s"), {"reg": a[2], "type": "count:64"}],
                   [buf("d", "8*%s" % a[2], "rw"), buf("s", "8*%s" % a[2])], [], [],
                   "restrict: d and s disjoint"),
        "k_strnlen": ([ptr(a[0], "s"), {"reg": a[1], "type": "count:64"}],
                      [buf("s", a[1], "ro", 1)], [a[0]], [], "none"),
        "k_clamp": ([{"reg": a[0], "type": I}, {"reg": a[1], "type": I}, {"reg": a[2], "type": I}],
                    [], [a[0]], ["%s <= %s" % (a[1], a[2])], "none; precondition lo <= hi"),
        "k_absdiff": ([{"reg": a[0], "type": I}, {"reg": a[1], "type": I}], [], [a[0]], [],
                      "none (difference computed unsigned)"),
        "k_popcount": ([{"reg": a[0], "type": U}], [], [a[0]], [], "none"),
        "k_maxv": ([ptr(a[0], "p"), {"reg": a[1], "type": "range:1:64"}],
                   [buf("p", "8*%s" % a[1])], [a[0]], [], "none; n >= 1"),
        "k_bytesum": ([ptr(a[0], "p"), {"reg": a[1], "type": "count:64"}],
                      [buf("p", a[1], "ro", 1)], [a[0]], [], "none"),
        "k_axpy32": ([ptr(a[0], "y"), ptr(a[1], "x"), {"reg": a[2], "type": "u32"},
                      {"reg": a[3], "type": "count:64"}],
                     [buf("y", "4*%s" % a[3], "rw", 4), buf("x", "4*%s" % a[3], "ro", 4)], [], [],
                     "restrict: y and x disjoint; unsigned wrap"),
        "k_memcmp": ([ptr(a[0], "a"), ptr(a[1], "b"), {"reg": a[2], "type": "count:64"}],
                     [buf("a", a[2], "ro", 1), buf("b", a[2], "ro", 1)], [o32], [], "none"),
        "k_crc32": ([ptr(a[0], "p"), {"reg": a[1], "type": "count:64"}],
                    [buf("p", a[1], "ro", 1)], [o32], [], "none"),
        "k_nibsq": ([{"reg": a[0], "type": U}], [], [a[0]], [],
                    "none; reads a 16-byte table in .rodata (each side its own copy)"),
        "k_satadd": ([{"reg": a[0], "type": "i32"}, {"reg": a[1], "type": "i32"}], [], [o32], [],
                     "none (sum formed in 64 bits)"),
        "k_mulhi": ([{"reg": a[0], "type": U}, {"reg": a[1], "type": U}], [], [a[0]], [], "none"),
    }


# one-instruction mutants: (function, old text, new text, what it breaks)
MUTANTS = {
    "rv64": [("k_clamp", "min\ta1, a0, a2", "max\ta1, a0, a2", "upper clamp inverted"),
             ("k_satadd", "max\ta0, a0, a1", "maxu\ta0, a0, a1", "lower saturation compared unsigned"),
             ("k_absdiff", "blt\ta1, a0,", "blt\ta0, a1,", "branch condition swapped"),
             ("k_crc32", "addiw\ta2, a2, 800", "addiw\ta2, a2, 801", "polynomial constant off by one")],
    "a64": [("k_clamp", "csel\tx8, x0, x2, lt", "csel\tx8, x0, x2, ge", "upper clamp inverted"),
            ("k_satadd", "eor\tw9, w9, #0x80000000", "eor\tw9, w9, #0x7fffffff",
             "saturation value wrong"),
            ("k_absdiff", "csel\tx0, x9, x8, gt", "csel\tx0, x9, x8, lt", "condition swapped"),
            ("k_crc32", "movk\tw8, #60856, lsl #16", "movk\tw8, #60857, lsl #16",
             "polynomial constant off by one")],
}


def mutate(text, fn, old, new):
    start = text.index("\n%s:\n" % fn)
    end = text.index(".Lfunc_end", start)
    body = text[start:end]
    if body.count(old) != 1:
        raise SystemExit("mutant %s: %r occurs %d times" % (fn, old, body.count(old)))
    return text[:start] + body.replace(old, new) + text[end:]


def build_regs(isa):
    return ["a%d" % i for i in range(8)] if isa == "rv64" else ["x%d" % i for i in range(8)]


def main():
    for isa in ("rv64", "a64"):
        d = os.path.join(ROOT, "corpus", isa, "c0")
        os.makedirs(d, exist_ok=True)
        s = os.path.join(d, "kernels_O2.s")
        build.compile_c(SRC, isa, s)
        text = open(s).read()
        pad = "\t.text\n\t.globl\tc0_pad\n\t.p2align\t2\nc0_pad:\n" + "\tnop\n" * 37
        open(os.path.join(d, "kernels_O2_moved.s"), "w").write(pad + text)
        mut = text
        for fn, old, new, _ in MUTANTS[isa]:
            mut = mutate(mut, fn, old, new)
        open(os.path.join(d, "kernels_O2_mut.s"), "w").write(mut)
        pairs = []
        for fn, (args, bufs, outs, where, ub) in K(isa).items():
            for kind, right, note in (
                    ("ident", "kernels_O2.s", "the same function in the same image"),
                    ("moved", "kernels_O2_moved.s",
                     "the same code linked 148 bytes later (a padding function before it)")):
                pairs.append({
                    "id": "%s-c0-%s-%s" % (isa, kind, fn[2:]),
                    "class": "C0", "transformation": "identity/" + kind, "level": "basic",
                    "left": "kernels_O2.s:" + fn, "right": right + ":" + fn,
                    "label": "equivalent",
                    "args": args, "buffers": bufs, "where": where, "outs": outs,
                    "pre": {"abi": ABI[isa], "ub": ub, "fp": "none"},
                    "source": "corpus/src/kernels.c, clang 15.0.7 -O2", "notes": note,
                })
        kern = K(isa)
        for fn, old, new, what in MUTANTS[isa]:
            args, bufs, outs, where, ub = kern[fn]
            pairs.append({
                "id": "%s-c0-mutant-%s" % (isa, fn[2:]),
                "class": "C0", "transformation": "identity/mutant", "level": "basic",
                "left": "kernels_O2.s:" + fn, "right": "kernels_O2_mut.s:" + fn,
                "label": "semantic-negative",
                "args": args, "buffers": bufs, "where": where, "outs": outs,
                "pre": {"abi": ABI[isa], "ub": ub, "fp": "none"},
                "source": "corpus/src/kernels.c, clang 15.0.7 -O2, one instruction changed",
                "notes": "%s: `%s` -> `%s`" % (what, old.replace("\t", " "), new.replace("\t", " ")),
            })
        man = os.path.join(d, "pairs.json")
        if os.path.exists(man):  # keep witnesses found by labels.py --write-witness
            old = {p["id"]: p for p in json.load(open(man))["pairs"]}
            for p in pairs:
                if "witness" in old.get(p["id"], {}):
                    p["witness"] = old[p["id"]]["witness"]
        with open(man, "w") as f:
            json.dump({"isa": isa, "group": "c0", "pairs": pairs}, f, indent=1)
            f.write("\n")
        print(isa, len(pairs), "pairs")


if __name__ == "__main__":
    main()
