#!/usr/bin/env python3
"""Regenerate lean/RelTests/Basic.lean: small function pairs for the relational checker.

Each case is assembled with llvm-mc (RV64IM + Zba + Zbb, no compression) and its code image
written as a Lean `Code`. For each accepted pair, a first Lean run (compiled `#eval`) adds to its
certificate the refutation certificates the check needs (`Rel.withTable`), so the kernel checks
them instead of searching; rejected pairs get `search := false` (the kernel searches nothing and
the check fails). Run after changing a case:

    lean/scripts/relcases.py && (cd lean && lake build RelTests.Basic)
"""
import os
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
OUT = os.path.join(ROOT, "lean", "RelTests", "Basic.lean")
MC = os.environ.get("LLVM_MC", "llvm-mc")
OBJCOPY = os.environ.get("OBJCOPY", "llvm-objcopy")


def words(src):
    with tempfile.TemporaryDirectory() as d:
        open(os.path.join(d, "a.s"), "w").write("\t.text\nf:\n" + src + "\n")
        subprocess.run([MC, "-triple=riscv64", "-mattr=+m,+zba,+zbb,-c,-relax", "-filetype=obj",
                        "-o", os.path.join(d, "a.o"), os.path.join(d, "a.s")], check=True)
        subprocess.run([OBJCOPY, "-O", "binary", "--only-section=.text", os.path.join(d, "a.o"),
                        os.path.join(d, "a.bin")], check=True)
        b = open(os.path.join(d, "a.bin"), "rb").read()
    return [struct.unpack("<I", b[i:i + 4])[0] for i in range(0, len(b), 4)]


def code(name, base, src):
    ws = words(src)
    body = ", ".join(f"0x{w:08x}#32" for w in ws)
    asm = "; ".join(l.strip() for l in src.splitlines())
    return (f"/-- `{asm}` -/\ndef {name} : Code := ⟨0x{base:x}#64, #[{body}]⟩\n"
            f"def D{name} : Dom := [(0x{base:x}, {4 * len(ws)})]\n")


L, R = 0x1000, 0x2000
CASES = [
    ("Constant folding; a wrong constant is rejected.",
     [("add2L", L, "addi a0, a0, 1\naddi a0, a0, 1\nret"),
      ("add2R", R, "addi a0, a0, 2\nret"),
      ("add2W", R, "addi a0, a0, 3\nret")],
     """theorem add2 : check add2L Dadd2L 0x1000 add2R Dadd2R 0x2000 X0 = true := by decide +kernel
/-- The theorem a check gives. -/
theorem add2_equiv : PartialEquiv add2L Dadd2L 0x1000 add2R Dadd2R 0x2000 cert_add2.Pre cert_add2.obs :=
  check_sound add2
example : check add2L Dadd2L 0x1000 add2W Dadd2W 0x2000 X0 = false := by decide +kernel
"""),
    ("Linear forms modulo 2^64, other registers.",
     [("linL", L, "add a2, a0, a1\nslli a3, a2, 1\nsub a0, a3, a1\nret"),
      ("linR", R, "sh1add a0, a0, a1\nret")],
     """theorem lin : check linL DlinL 0x1000 linR DlinR 0x2000 X0 = true := by decide +kernel
"""),
    ("Strength reduction (`a1` clobbered on the right: not observed, unless asked).",
     [("mulL", L, "li t0, 10\nmul a0, a0, t0\nret"),
      ("mulR", R, "sh2add a1, a0, a0\nslli a0, a1, 1\nret")],
     """theorem mul10 : check mulL DmulL 0x1000 mulR DmulR 0x2000 X0 = true := by decide +kernel
example : check mulL DmulL 0x1000 mulR DmulR 0x2000 { X0 with outs := [10, 11] } = false := by
  decide +kernel
"""),
    ("Register promotion: a spill and reload through the stack. The 16 stack bytes are the zone; `sp` comes back. Without the zone the left side's stack bytes are observed.",
     [("spillL", L, "addi sp, sp, -16\nsd a0, 8(sp)\nsd a1, 0(sp)\nli a0, 0\nld a1, 8(sp)\nld a2, 0(sp)\nadd a0, a1, a2\naddi sp, sp, 16\nret"),
      ("spillR", R, "add a0, a0, a1\nret")],
     """def Xs : Cert := { outs := [10, 2], zone := 16 }
theorem spill : check spillL DspillL 0x1000 spillR DspillR 0x2000 Xs = true := by decide +kernel
example : check spillL DspillL 0x1000 spillR DspillR 0x2000 X0 = false := by decide +kernel
"""),
    ("If-conversion: a branch against `max` (Zbb); `maxu` is wrong.",
     [("maxL", L, "bge a0, a1, 1f\nmv a0, a1\n1:\nret"),
      ("maxR", R, "max a0, a0, a1\nret"),
      ("maxW", R, "maxu a0, a0, a1\nret")],
     """theorem max : check maxL DmaxL 0x1000 maxR DmaxR 0x2000 X0 = true := by decide +kernel
example : check maxL DmaxL 0x1000 maxW DmaxW 0x2000 X0 = false := by decide +kernel
"""),
    ("A branch through a flag, inverted.",
     [("selL", L, "slt t0, a0, a1\nbnez t0, 1f\nmv a0, a2\nret\n1:\nmv a0, a3\nret"),
      ("selR", R, "bge a0, a1, 1f\nmv a0, a3\nret\n1:\nmv a0, a2\nret")],
     """theorem sel : check selL DselL 0x1000 selR DselR 0x2000 X0 = true := by decide +kernel
"""),
    ("Store merging, byte by byte; an extra store is wrong.",
     [("stL", L, "sw a1, 0(a0)\nsrli a1, a1, 32\nsw a1, 4(a0)\nret"),
      ("stR", R, "sd a1, 0(a0)\nret"),
      ("stW", R, "sd a1, 0(a0)\nsb zero, 8(a0)\nret")],
     """theorem stores : check stL DstL 0x1000 stR DstR 0x2000 X0 = true := by decide +kernel
example : check stL DstL 0x1000 stW DstW 0x2000 X0 = false := by decide +kernel
"""),
    ("Clamping: branches against `min`. Under `lo ≤ x ∧ ¬ (hi < x)`, `min x hi = x` needs a case split on the conditional; in the other case the arithmetic shows `x = hi`.",
     [("clampL", L, "blt a0, a1, 1f\nble a0, a2, 2f\nmv a0, a2\nret\n1:\nmv a0, a1\nret\n2:\nret"),
      ("clampR", R, "blt a0, a1, 1f\nmin a1, a0, a2\n1:\nmv a0, a1\nret")],
     """theorem clamp : check clampL DclampL 0x1000 clampR DclampR 0x2000 X0 = true := by decide +kernel
"""),
    ("C `int` arguments: the left side re-extends them (`sext.w`, as `-O0` code reloading with `lw` does). Equal under the LP64 convention, which passes `int`s sign-extended (entry facts `aᵢ = sext32 aᵢ`), not without it.",
     [("iselL", L, "sext.w a0, a0\nbeqz a0, 1f\nsext.w a0, a1\nret\n1:\nsext.w a0, a2\nret"),
      ("iselR", R, "beqz a0, 1f\nmv a2, a1\n1:\nmv a0, a2\nret")],
     """def sextFact (r : Nat) : Tm := .br .beq (.var r) (.rwop .addw (.var r) (.lit 0))
def Xi : Cert := { outs := [10], zone := 0, pre := [sextFact 10, sextFact 11, sextFact 12] }
theorem isel : check iselL DiselL 0x1000 iselR DiselR 0x2000 Xi = true := by decide +kernel
example : check iselL DiselL 0x1000 iselR DiselR 0x2000 X0 = false := by decide +kernel
"""),
]


import re

CHECK = re.compile(r"^(theorem (\w+) :|example :) check (\w+) (\w+) (0x\w+) (\w+) (\w+) (0x\w+) (.+?) = (true|false) := by(?: decide \+kernel)?$")


def split_checks(thms):
    """The check lines of a case: (kind, name, args, cert expression, expected)."""
    out = []
    for line in thms.replace(" := by\n  decide +kernel", " := by decide +kernel").splitlines():
        m = CHECK.match(line)
        if m:
            out.append((m.group(1), m.group(2), m.group(3, 4, 5, 6, 7, 8), m.group(9), m.group(10) == "true"))
    return out


def tables(prelude):
    """Run Lean once to print the certificates with their tables, one per accepted check."""
    lines, jobs = [], []
    for doc, codes, thms in CASES:
        for i, (kind, name, args, cert, ok) in enumerate(split_checks(thms)):
            if ok:
                key = f"{name}"
                jobs.append(key)
                lines.append(f'#eval IO.println s!"TBL {key} {{(withTable {" ".join(args)} ({cert})).toLean}}"')
    src = prelude.replace("import NoCompiler.Rel.Checker.Soundness", "import NoCompiler.Rel.Certificate.Infer") + "\n".join(lines) + "\nend RelTests.Basic\n"
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "Gen.lean")
        open(f, "w").write(src)
        r = subprocess.run(["lake", "lean", f], cwd=os.path.join(ROOT, "lean"), capture_output=True, text=True)
    out = {}
    for line in (r.stdout + r.stderr).splitlines():
        m = re.match(r"^TBL (\w+) (.*)$", line)
        if m:
            out[m.group(1)] = m.group(2)
    missing = [j for j in jobs if j not in out]
    if missing:
        sys.exit(f"no table for {missing}:\n{(r.stdout + r.stderr)[-3000:]}")
    return out


def main():
    out = ['''import NoCompiler.Rel.Checker.Soundness
/-!
# Relational checker: straight-line and branching code

Generated by `lean/scripts/relcases.py` (edit the cases there). Each pair is a function and a
rewrite of it; accepted pairs are checked by the kernel, wrong rewrites are rejected
(`= false`).
-/
namespace RelTests.Basic
open NoCompiler NoCompiler.Rel

/-- Results in `a0`, no stack. -/
def X0 : Cert := { outs := [10], zone := 0 }
''']
    prelude = out[0]
    for doc, codes, thms in CASES:
        prelude += "".join(code(*c) for c in codes)
        # helper definitions of the case (certificates)
        prelude += "".join(l + "\n" for l in thms.splitlines() if l.startswith("def ") or l.startswith("  ."))
    tbl = tables(prelude)
    for doc, codes, thms in CASES:
        out.append(f"\n/-! {doc} -/\n")
        out += [code(*c) for c in codes]
        text = thms.replace(" := by\n  decide +kernel", " := by decide +kernel")
        for kind, name, args, cert, ok in split_checks(thms):
            old = next(l for l in text.splitlines() if CHECK.match(l) and CHECK.match(l).group(2) == name
                       and CHECK.match(l).group(9) == cert and CHECK.match(l).group(3, 4, 5, 6, 7, 8) == args)
            if ok:
                cname = f"cert_{name}"
                new = (f"def {cname} : Cert :=\n  {tbl[name]}\n"
                       f"theorem {name} : check {' '.join(args)} {cname} = true := by decide +kernel")
            else:
                new = f"example : check {' '.join(args)} {{ ({cert}) with search := false }} = false := by decide +kernel"
            text = text.replace(old, new, 1)
        out.append("\n" + text)
    out.append("\nend RelTests.Basic\n")
    open(OUT, "w", encoding="utf-8").write("".join(out))
    print(f"wrote {OUT}")


if __name__ == "__main__":
    sys.exit(main())
