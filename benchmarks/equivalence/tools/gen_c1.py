"""Write the pairs.json manifests of the C1 groups (hand-written transformations) from the
compact specification below. Registers are written r0..r7 and mapped to a0..a7 (RV64) or
x0..x7 (AArch64). Witnesses already in a manifest are kept.

    python3 benchmarks/equivalence/tools/gen_c1.py
"""

import json
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ABI = {"rv64": "RV64 LP64 psABI (32-bit arguments and results sign-extended)",
       "a64": "AAPCS64 (bits above an argument's width unspecified; 32-bit results in w0)"}
EQ, NEG = "equivalent", "semantic-negative"


def P(id, trans, level, label, args=(), outs=("r0",), bufs=(), where=(), may_alias=(),
      left=None, right=None, ub="none", fp="none", notes="", isas=("rv64", "a64")):
    return dict(id=id, trans=trans, level=level, label=label, args=list(args), outs=list(outs),
                bufs=list(bufs), where=list(where), may_alias=[list(x) for x in may_alias],
                left=left or id + "_l", right=right or id + "_r", ub=ub, fp=fp, notes=notes,
                isas=isas)


def a(r, t):
    return {"reg": r, "type": t}


def b(name, nbytes, access="ro", align=8):
    return {"name": name, "bytes": nbytes, "access": access, "align": align}


A1, A2, A3, A4 = [a("r0", "u64")], [a("r0", "u64"), a("r1", "u64")], \
    [a("r0", "u64"), a("r1", "u64"), a("r2", "u64")], [a("r%d" % i, "u64") for i in range(4)]
S1, S2 = [a("r0", "i64")], [a("r0", "i64"), a("r1", "i64")]
W2, W3 = [a("r0", "i32"), a("r1", "i32")], [a("r0", "i32"), a("r1", "i32"), a("r2", "i32")]

GROUPS = {
    "c1-arith": ("arith.s", [
        P("constfold", "arithmetic/constant-folding", "basic", EQ, A1),
        P("mul10", "arithmetic/strength-reduction", "basic", EQ, A1),
        P("mul10_bad", "arithmetic/strength-reduction", "basic", NEG, A1, right="mul10_bad",
          left="mul10_l", notes="9x instead of 10x"),
        P("reassoc", "arithmetic/reassociation", "basic", EQ, A4),
        P("andnot", "arithmetic/bit-identity", "medium", EQ, A2,
          notes="a - (a & b) == a & ~b: not a linear identity"),
        P("udiv7", "arithmetic/division-by-constant", "advanced", EQ, A1,
          notes="multiply-high by the magic number 0x2492492492492493 with the add fix-up"),
        P("udiv7_bad", "arithmetic/division-by-constant", "advanced", NEG, A1, left="udiv7_l",
          right="udiv7_bad", notes="fix-up and final shift missing"),
        P("sdiv4", "arithmetic/division-by-constant", "medium", EQ, S1,
          notes="signed division rounds toward zero: bias negative values by 3"),
        P("sdiv4_bad", "arithmetic/division-by-constant", "medium", NEG, S1, left="sdiv4_l",
          right="sdiv4_bad", notes="no bias: rounds toward minus infinity"),
        P("abs", "arithmetic/branch-to-branchless", "medium", EQ, S1),
        P("abs_max", "arithmetic/branch-to-branchless", "medium", EQ, S1, left="abs_l",
          right="abs_max", isas=("rv64",), notes="Zbb max(x, -x)"),
        P("abs_cneg", "arithmetic/branch-to-branchless", "medium", EQ, S1, left="abs_l",
          right="abs_cneg", isas=("a64",), notes="cneg on the sign"),
        P("abs_bad", "arithmetic/branch-to-branchless", "medium", NEG, S1, left="abs_l",
          right="abs_bad", notes="one's complement: off by one for negatives"),
        P("addw", "arithmetic/32-bit-operations", "basic", EQ, W2, outs=["r0:w32"],
          notes="int + int; RV64: addw against add + sext.w (full register observed, "
                "sign-extended by both); AArch64: 32-bit against 64-bit add, low 32 bits observed"),
        P("madd32", "arithmetic/32-bit-operations", "basic", EQ, W3, outs=["r0:w32"],
          ub="int a*b+c without overflow is not assumed: the pairs agree modulo 2^32"),
        P("madd32_bad", "arithmetic/32-bit-operations", "basic", NEG, W3, outs=["r0"],
          left="madd32_l", right="madd32_bad", isas=("rv64",),
          notes="result not sign-extended: violates the LP64 int return convention"),
        P("widen_bad", "arithmetic/32-bit-operations", "basic", NEG, [a("r0", "i32")],
          left="widen_l", right="widen_bad", isas=("a64",),
          notes="long f(int a) { return a; }: zero- instead of sign-extension"),
        P("mulh", "arithmetic/signed-from-unsigned-product", "advanced", EQ, S2),
        P("mulh_bad", "arithmetic/signed-from-unsigned-product", "advanced", NEG, S2,
          left="mulh_l", right="mulh_bad", notes="correction for a negative b missing"),
    ]),
}


def regmap(isa, x):
    """r0..r7 to the ISA's argument registers; an `int` result `r0:w32` is the full register on
    RV64 (sign-extended by the ABI) and its low 32 bits on AArch64."""
    x = x.replace(":w32", "" if isa == "rv64" else ":32")

    def f(m):
        return ("a" if isa == "rv64" else "x") + m.group(1)
    return re.sub(r"\br(\d)\b", f, x)


def main():
    for group, (asm, specs) in GROUPS.items():
        for isa in ("rv64", "a64"):
            d = os.path.join(ROOT, "corpus", isa, group)
            if not os.path.exists(os.path.join(d, asm)):
                continue
            man = os.path.join(d, "pairs.json")
            old = {}
            if os.path.exists(man):
                old = {p["id"]: p for p in json.load(open(man))["pairs"]}
            pairs = []
            for s in specs:
                if isa not in s["isas"]:
                    continue
                pid = "%s-%s-%s" % (isa, group, s["id"].replace("_", "-"))
                p = {
                    "id": pid, "class": "C1", "transformation": s["trans"], "level": s["level"],
                    "left": "%s:%s" % (asm, s["left"]), "right": "%s:%s" % (asm, s["right"]),
                    "label": s["label"],
                    "args": [{"reg": regmap(isa, x["reg"]), "type": x["type"]} for x in s["args"]],
                    "buffers": [dict(x, bytes=regmap(isa, str(x["bytes"]))) for x in s["bufs"]],
                    "where": [regmap(isa, w) for w in s["where"]],
                    "may_alias": s["may_alias"],
                    "outs": [regmap(isa, o) for o in s["outs"]],
                    "pre": {"abi": ABI[isa], "ub": s["ub"], "fp": s["fp"]},
                    "source": "hand-written", "notes": s["notes"],
                }
                if "witness" in old.get(pid, {}):
                    p["witness"] = old[pid]["witness"]
                pairs.append(p)
            with open(man, "w") as f:
                json.dump({"isa": isa, "group": group, "pairs": pairs}, f, indent=1)
                f.write("\n")
            print(isa, group, len(pairs))


if __name__ == "__main__":
    main()
