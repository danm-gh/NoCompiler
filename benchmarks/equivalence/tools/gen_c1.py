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
      left=None, right=None, ub="none", fp="none", notes="", isas=("rv64", "a64"), stack=0):
    return dict(id=id, trans=trans, level=level, label=label, args=list(args), outs=list(outs),
                bufs=list(bufs), where=list(where), may_alias=[list(x) for x in may_alias],
                left=left or id + "_l", right=right or id + "_r", ub=ub, fp=fp, notes=notes,
                isas=isas, stack=stack)


def a(r, t):
    return {"reg": r, "type": t}


def b(name, nbytes, access="ro", align=8):
    return {"name": name, "bytes": nbytes, "access": access, "align": align}


A1, A2, A3, A4 = [a("r0", "u64")], [a("r0", "u64"), a("r1", "u64")], \
    [a("r0", "u64"), a("r1", "u64"), a("r2", "u64")], [a("r%d" % i, "u64") for i in range(4)]
S1, S2 = [a("r0", "i64")], [a("r0", "i64"), a("r1", "i64")]
W2, W3 = [a("r0", "i32"), a("r1", "i32")], [a("r0", "i32"), a("r1", "i32"), a("r2", "i32")]

CRC = [a("r0", "range:0:0xffffffff"), a("r1", "range:0:255")]
VSUM = [a("r0", "ptr:p"), a("r1", "count:64")]
PSUM, BSUM = [a("r0", "ptr:p"), a("r1", "count:64")], [b("p", "8*r1")]
PQ = [a("r0", "ptr:p"), a("r1", "ptr:q"), a("r2", "u64"), a("r3", "u64")]
FUSE = [a("r0", "ptr:p"), a("r1", "ptr:q"), a("r2", "count:64")]
BFUSE = [b("p", "8*r2"), b("q", "8*r2")]
COPY = [a("r0", "ptr:d"), a("r1", "ptr:s"), a("r2", "count:64")]
BCOPY = [b("d", "r2", "rw"), b("s", "r2")]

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
    "c1-regalloc": ("regalloc.s", [
        P("rename", "register-allocation/renaming", "basic", EQ, A2),
        P("rename_bad", "register-allocation/renaming", "basic", NEG, A2, left="rename_l",
          right="rename_bad", notes="wrong register read after renaming"),
        P("spill", "register-allocation/spill", "basic", EQ, A2, stack=16),
        P("calleesaved", "register-allocation/callee-saved", "basic", EQ, A2, stack=16),
        P("calleesaved_bad", "register-allocation/callee-saved", "basic", NEG, A2,
          left="calleesaved_l", right="calleesaved_bad",
          notes="a callee-saved register is clobbered: violates the ABI (the outputs agree)"),
        P("loopregs", "register-allocation/loop", "medium", EQ, PSUM, bufs=BSUM),
        P("loopspill", "register-allocation/loop-spill", "medium", EQ, PSUM, bufs=BSUM,
          left="loopregs_l", right="loopspill_r", stack=32,
          notes="accumulator and pointer live in stack slots across iterations (-O0 style)"),
        P("loopspill_bad", "register-allocation/loop-spill", "medium", NEG, PSUM, bufs=BSUM,
          left="loopregs_l", right="loopspill_bad", stack=32,
          notes="the accumulator is stored to the pointer's slot"),
    ]),
    "c1-memory": ("memory.s", [
        P("storeswap", "memory/store-reordering", "basic", EQ,
          [a("r0", "ptr:p"), a("r1", "u64"), a("r2", "u64")], outs=[], bufs=[b("p", 16, "rw")]),
        P("storeptr", "memory/store-reordering", "medium", EQ, PQ, outs=[],
          bufs=[b("p", 8, "rw"), b("q", 8, "rw")], notes="p and q disjoint"),
        P("storeptr_alias", "memory/store-reordering", "medium", NEG, PQ, outs=[],
          bufs=[b("p", 8, "rw"), b("q", 8, "rw")], may_alias=[("p", "q")],
          left="storeptr_l", right="storeptr_r",
          notes="the same pair without the disjointness precondition"),
        P("forward", "memory/store-to-load-forwarding", "basic", EQ,
          [a("r0", "ptr:p"), a("r1", "u64")], bufs=[b("p", 8, "rw")]),
        P("rle", "memory/redundant-load-elimination", "basic", EQ, [a("r0", "ptr:p")],
          bufs=[b("p", 8)]),
        P("reuse", "memory/load-reuse-across-store", "medium", EQ,
          [a("r0", "ptr:p"), a("r1", "ptr:q"), a("r2", "u64")],
          bufs=[b("p", 8, "rw"), b("q", 8, "rw")], notes="p and q disjoint"),
        P("reuse_alias", "memory/load-reuse-across-store", "medium", NEG,
          [a("r0", "ptr:p"), a("r1", "ptr:q"), a("r2", "u64")],
          bufs=[b("p", 8, "rw"), b("q", 8, "rw")], may_alias=[("p", "q")],
          left="reuse_l", right="reuse_r", notes="the same pair without the disjointness precondition"),
        P("storemerge", "memory/store-merging", "basic", EQ, [a("r0", "ptr:p"), a("r1", "u64")],
          outs=[], bufs=[b("p", 8, "rw")]),
        P("storemerge_bad", "memory/store-merging", "basic", NEG, [a("r0", "ptr:p"), a("r1", "u64")],
          outs=[], bufs=[b("p", 8, "rw")], left="storemerge_l", right="storemerge_bad",
          notes="only four bytes stored"),
        P("loadwiden", "memory/load-widening", "medium", EQ, [a("r0", "ptr:p")],
          bufs=[b("p", 2, "ro", 2)]),
        P("loadwiden_bad", "memory/load-widening", "medium", NEG, [a("r0", "ptr:p")],
          bufs=[b("p", 2, "ro", 2)], left="loadwiden_l", right="loadwiden_bad",
          notes="sign- instead of zero-extending load"),
        P("frame", "memory/stack-layout", "basic", EQ, A2, stack=32),
        P("copy8", "memory/word-copy", "advanced", EQ, COPY, outs=[], bufs=BCOPY,
          where=["r2 % 8 == 0"], notes="n a multiple of 8; 8 byte iterations per word iteration"),
        P("copy8_nopre", "memory/word-copy", "advanced", NEG, COPY, outs=[], bufs=BCOPY,
          left="copy8_l", right="copy8_r",
          notes="the same pair without the precondition n % 8 == 0"),
    ]),
    "c1-control": ("control.s", [
        P("ifconv", "control-flow/if-conversion", "basic", EQ, S2),
        P("ifconv_bad", "control-flow/if-conversion", "basic", NEG, S2, left="ifconv_l",
          right="ifconv_bad", notes="unsigned instead of signed comparison"),
        P("reorder", "control-flow/block-reordering", "basic", EQ, S2,
          notes="branch inverted, blocks swapped"),
        P("taildup", "control-flow/tail-duplication", "basic", EQ, A3),
        P("sign", "control-flow/branch-to-branchless", "medium", EQ, S1),
        P("sign_bad", "control-flow/branch-to-branchless", "medium", NEG, S1, left="sign_l",
          right="sign_bad", notes="negative inputs give 1 instead of -1"),
        P("switch_jt", "control-flow/jump-table", "advanced", EQ, [a("r0", "count:8")],
          left="switch_l", right="switch_jt",
          notes="compare chain against an indirect jump through a table in .rodata"),
        P("switch_lut", "control-flow/lookup-table", "advanced", EQ, [a("r0", "count:8")],
          left="switch_l", right="switch_lut",
          notes="compare chain against a table of values in .rodata"),
        P("switch_bad", "control-flow/lookup-table", "advanced", NEG, [a("r0", "count:8")],
          left="switch_l", right="switch_bad", notes="bounds check off by one: reads past the table"),
    ]),
    "c1-loops": ("loops.s", [
        P("rotate", "loops/rotation", "basic", EQ, PSUM, bufs=BSUM, left="sum_l",
          notes="top-tested loop against guard + bottom-tested loop"),
        P("endptr", "loops/pointer-increment", "basic", EQ, PSUM, bufs=BSUM, left="sum_l",
          notes="index against pointer and end pointer"),
        P("bound_bad", "loops/pointer-increment", "basic", NEG, PSUM, bufs=BSUM, left="sum_l",
          right="bound_bad", notes="i <= n: one element too many"),
        P("unroll2", "loops/unrolling", "medium", EQ, PSUM, bufs=BSUM, left="sum_l",
          where=["r1 % 2 == 0"], notes="unrolled by two; n even"),
        P("unroll2_nopre", "loops/unrolling", "medium", NEG, PSUM, bufs=BSUM, left="sum_l",
          right="unroll2_r", notes="the same pair without the precondition n even"),
        P("unroll4", "loops/unrolling-remainder", "advanced", EQ, PSUM, bufs=BSUM, left="sum_l",
          notes="unrolled by four with a remainder loop; any n"),
        P("licm", "loops/invariant-code-motion", "basic", EQ,
          [a("r0", "ptr:p"), a("r1", "count:64"), a("r2", "u64")], bufs=BSUM),
        P("ivsr", "loops/induction-variable-strength-reduction", "medium", EQ,
          [a("r0", "count:64"), a("r1", "u64")], notes="s += i*k against t += k"),
        P("gauss", "loops/closed-form", "advanced", EQ, [a("r0", "count:200")],
          notes="sum of i < n against n(n-1)/2 modulo 2^64"),
        P("fuse", "loops/fusion", "advanced", EQ, FUSE, bufs=BFUSE,
          notes="two loops (sum p, sum q) against one"),
        P("fission", "loops/fission", "advanced", EQ, FUSE, bufs=BFUSE, left="fuse_r",
          right="fuse_l", notes="one loop against two"),
        P("fuse_bad", "loops/fusion", "advanced", NEG, FUSE, bufs=BFUSE, left="fuse_l",
          right="fuse_bad", notes="results combined with + instead of xor"),
    ]),
    "c1-calls": ("calls.s", [
        P("inline", "calls/inlining", "basic", EQ, A3, stack=32,
          notes="a call to a leaf helper in the same image against its body"),
        P("inline_bad", "calls/inlining", "basic", NEG, A3, left="inline_r", right="inline_bad",
          stack=32, notes="the helper's arguments swapped"),
        P("tail", "calls/tail-call", "medium", EQ, A2, stack=16,
          notes="call and return against a jump to the helper"),
        P("outline", "calls/outlining", "basic", EQ, A3, right="inline_l", stack=32,
          notes="the inlined body against a call to the helper"),
        P("twice", "calls/inlining", "medium", EQ, A2, stack=32,
          notes="two calls to the helper against the inlined arithmetic"),
        P("frame", "calls/frame-setup", "basic", EQ, A2, stack=16,
          notes="a frame record with the frame pointer against none"),
    ]),
    "c1-isel": ("isel.s", [
        P("shadd", "instruction-selection/address-arithmetic", "basic", EQ,
          [a("r0", "ptr:p"), a("r1", "count:7")], bufs=[b("p", 64)],
          notes="shift and add against sh3add / a scaled register offset"),
        P("rot", "instruction-selection/rotate", "basic", EQ, A1),
        P("rot_bad", "instruction-selection/rotate", "basic", NEG, A1, left="rot_l",
          right="rot_bad", notes="rotated the wrong way"),
        P("bswap", "instruction-selection/byte-swap", "medium", EQ, A1,
          notes="shifts and masks against rev8 / rev"),
        P("zext", "instruction-selection/zero-extension", "basic", EQ, A1),
        P("popcnt", "instruction-selection/popcount", "medium", EQ, A1,
          notes="clear-lowest-bit loop against cpop / cnt+addv (AArch64 SIMD)"),
        P("popcnt_tab", "instruction-selection/table-lookup", "medium", EQ, A1,
          left="popcnt_l", right="popcnt_tab", notes="loop against a 256-entry byte table"),
        P("popcnt_tabbad", "instruction-selection/table-lookup", "medium", NEG, A1,
          left="popcnt_l", right="popcnt_tabbad", notes="one table entry wrong (0xB7)"),
        P("clz", "instruction-selection/count-leading-zeros", "medium", EQ, A1,
          notes="shift loop against clz"),
        P("crc_tab", "instruction-selection/crc32", "advanced", EQ, CRC, left="crc_l",
          right="crc_tab", outs=["r0:w32"],
          notes="CRC-32 byte update: eight shift-and-xor steps against a 256-entry table"),
        P("crc_tabbad", "instruction-selection/crc32", "advanced", NEG, CRC, left="crc_l",
          right="crc_tabbad", outs=["r0:w32"], notes="one bit of one table entry wrong (0x5A)"),
        P("crc_insn", "instruction-selection/crc32", "advanced", EQ, CRC, left="crc_l",
          right="crc_insn", outs=["r0:w32"], isas=("a64",),
          notes="bitwise update against the CRC32B instruction (same polynomial, no inversion)"),
        P("satadd", "instruction-selection/saturation", "medium", EQ, W2, outs=["r0:w32"],
          notes="int32 saturating add: branches against min/max (RV64) / overflow flag (AArch64)"),
        P("satadd_simd", "instruction-selection/saturation-simd", "advanced", EQ, W2,
          left="satadd_l", right="satadd_simd", outs=["r0:w32"], isas=("a64",),
          notes="branches against the scalar SIMD SQADD"),
        P("vadd4", "instruction-selection/simd", "advanced", EQ,
          [a("r0", "ptr:d"), a("r1", "ptr:x"), a("r2", "ptr:y")], outs=[],
          bufs=[b("d", 16, "rw", 4), b("x", 16, "ro", 4), b("y", 16, "ro", 4)], isas=("a64",),
          notes="four scalar 32-bit adds against one vector add; d, x, y disjoint"),
        P("dot16", "instruction-selection/dotprod", "advanced", EQ,
          [a("r0", "ptr:x"), a("r1", "ptr:y")], outs=["r0:w32"],
          bufs=[b("x", 16, "ro", 1), b("y", 16, "ro", 1)], isas=("a64",),
          notes="signed byte dot product: scalar loop against SDOT + ADDV"),
        P("vsum", "instruction-selection/simd-loop", "advanced", EQ, VSUM, outs=["r0:w32"],
          bufs=[b("p", "4*r1", "ro", 4)], where=["r1 % 4 == 0"], isas=("a64",),
          notes="sum of 32-bit words: scalar loop against a vector accumulator; n multiple of 4"),
        P("vsum_nopre", "instruction-selection/simd-loop", "advanced", NEG, VSUM, outs=["r0:w32"],
          bufs=[b("p", "4*r1", "ro", 4)], left="vsum_l", right="vsum_r", isas=("a64",),
          notes="the same pair without the precondition n % 4 == 0"),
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
                    "stack": s["stack"],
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
