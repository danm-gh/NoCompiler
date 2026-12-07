#!/usr/bin/env python3
"""Generate Unzip/Stepper.lean: for each pc of the region, what `stepF` does there.

Usage: python3 -I stepper.py DECODED.txt OUT.lean
DECODED.txt: lines `k: some (<repr of the instruction>)` for codeL, a line `----`, then codeR
(the output of `#eval` over `A64.instrAt`, as in the README). Each lemma is proved from the
instruction (`Unzip.Fetch`) and its step lemma (`Unzip.Steps`).
"""
import re
import sys

BASE = 0x21cb0c
RANGES = {"L": range(9, 71), "R": range(9, 27)}


def simp(t):
    t = re.sub(r"Arm64\.(Instr|RegWidth|MemWidth|Reg|AddrMode|AddSubOp|LogicalOp|ShiftType|CondCode|ExtendType)\.", "", t)
    return re.sub(r"\(([A-Za-z0-9]+)\)", r"\1", t)


def reg(x):
    m = re.fullmatch(r"\(gpr (0x[0-9a-f]+)#5\)", x.strip())
    return f"{int(m.group(1), 16)}#5" if m else None


def form(ins, pc):
    """(exec lemma application args, stepF right-hand side) for instruction text `ins`."""
    t = simp(ins)
    m = re.fullmatch(r"addSubImm W64 SUBS xzr (\(gpr \S+\)) (0x[0-9a-f]+)#12 false", t)
    if m:
        n, imm = reg(m.group(1)), int(m.group(2), 16)
        return (f"exec_cmp_imm s {n} {imm}#12 (by decide)",
                f".ok (setFl s (subsFl (rg s {n}) (BitVec.setWidth 64 ({imm}#12 : BitVec 12)))).advancePC")
    m = re.fullmatch(r"addSubImm W64 (SUBS|SUB|ADD) (\(gpr \S+\)) (\(gpr \S+\)) (0x[0-9a-f]+)#12 false", t)
    if m:
        op, d, n, imm = m.group(1), reg(m.group(2)), reg(m.group(3)), int(m.group(4), 16)
        v = f"BitVec.setWidth 64 ({imm}#12 : BitVec 12)"
        if op == "SUBS":
            return (f"exec_subs_imm s {d} {n} {imm}#12 (by decide) (by decide)",
                    f".ok (setFl (setR s {d} (rg s {n} - {v})) (subsFl (rg s {n}) ({v}))).advancePC")
        sym, lem = ("-", "exec_sub_imm") if op == "SUB" else ("+", "exec_add_imm")
        return (f"{lem} s {d} {n} {imm}#12 (by decide) (by decide)",
                f".ok (setR s {d} (rg s {n} {sym} {v})).advancePC")
    m = re.fullmatch(r"logicalShift W32 ORN (\(gpr \S+\)) xzr (\(gpr \S+\)) LSL 0", t)
    if m:
        d, mm = reg(m.group(1)), reg(m.group(2))
        return (f"exec_mvn_w s {d} {mm} (by decide) (by decide)",
                f".ok (setR s {d} ((~~~ (rg s {mm}).setWidth 32).setWidth 64)).advancePC")
    m = re.fullmatch(r"logicalShift W64 ORR (\(gpr \S+\)) xzr (\(gpr \S+\)) LSL 0", t)
    if m:
        d, mm = reg(m.group(1)), reg(m.group(2))
        return (f"exec_mov s {d} {mm} (by decide) (by decide)", f".ok (setR s {d} (rg s {mm})).advancePC")
    m = re.fullmatch(r"logicalShift W32 EOR (\(gpr \S+\)) (\(gpr \S+\)) (\(gpr \S+\)) (LSL 0|LSR 8)", t)
    if m:
        d, n, mm = reg(m.group(1)), reg(m.group(2)), reg(m.group(3))
        if m.group(4) == "LSL 0":
            return (f"exec_eor_w s {d} {n} {mm} (by decide) (by decide) (by decide)",
                    f".ok (setR s {d} (((rg s {n}).setWidth 32 ^^^ (rg s {mm}).setWidth 32).setWidth 64)).advancePC")
        return (f"exec_eor_w_lsr8 s {d} {n} {mm} (by decide) (by decide) (by decide)",
                f".ok (setR s {d} (((rg s {n}).setWidth 32 ^^^ ((rg s {mm}).setWidth 32 >>> 8)).setWidth 64)).advancePC")
    m = re.fullmatch(r"logicalImm W64 AND (\(gpr \S+\)) (\(gpr \S+\)) (0x[0-9a-f]+)#64", t)
    if m:
        d, n, k = reg(m.group(1)), reg(m.group(2)), int(m.group(3), 16)
        return (f"exec_and_imm s {d} {n} {k}#64 (by decide) (by decide)",
                f".ok (setR s {d} (rg s {n} &&& {k}#64)).advancePC")
    m = re.fullmatch(r"crc32 false (X64|B8) (\(gpr \S+\)) (\(gpr \S+\)) (\(gpr \S+\))", t)
    if m:
        sz, d, n, mm = m.group(1), reg(m.group(2)), reg(m.group(3)), reg(m.group(4))
        return (f"exec_crc32 s .{sz} {d} {n} {mm} (by decide) (by decide) (by decide)",
                f".ok (setR s {d} ((evalCrc32 false .{sz} ((rg s {n}).setWidth 32) (rg s {mm})).setWidth 64)).advancePC")
    m = re.fullmatch(r"bCond (\w+) (0x[0-9a-f]+)#64", t)
    if m:
        c, off = m.group(1), int(m.group(2), 16)
        tgt = (pc + off) % 2**64
        return (f"exec_bcond s .{c} {off:#x}#64",
                f"if ConditionHolds .{c} s.pstate then .ok (s.setPC {tgt:#x}#64) else .ok s.advancePC")
    m = re.fullmatch(r"cbz W64 false (\(gpr \S+\)) (0x[0-9a-f]+)#64", t)
    if m:
        r, off = reg(m.group(1)), int(m.group(2), 16)
        tgt = (pc + off) % 2**64
        return (f"exec_cbz s {r} {off:#x}#64 (by decide)",
                f"if rg s {r} = 0#64 then .ok (s.setPC {tgt:#x}#64) else .ok s.advancePC")
    if t == "ret (gpr 0x1e#5)":
        return ("exec_ret s", ".ok (s.setPC (rg s 30#5))")
    m = re.fullmatch(r"ldr W32 B8 false (\(gpr \S+\)) \(Offset (\(gpr \S+\)) (0x[0-9a-f]+)#64\)", t)
    if m:
        tt, n, off = reg(m.group(1)), reg(m.group(2)), int(m.group(3), 16)
        a = f"(rg s {n} + {off}#64)"
        return (f"exec_ldrb_off s {tt} {n} {off}#64 (by decide) (by decide)",
                f"if s.mem.canRead {a} 1 then .ok (setR s {tt} ((s.mem.read8 {a}).setWidth 64)).advancePC else .stuck")
    m = re.fullmatch(r"ldr (W32 B8|W64 X64) false (\(gpr \S+\)) \(PostIndex (\(gpr \S+\)) (0x[0-9a-f]+)#64\)", t)
    if m:
        tt, n, off = reg(m.group(2)), reg(m.group(3)), int(m.group(4), 16)
        if m.group(1) == "W32 B8":
            return (f"exec_ldrb_post s {tt} {n} {off}#64 (by decide) (by decide)",
                    f"if s.mem.canRead (rg s {n}) 1 then .ok (setR (setR s {n} (rg s {n} + {off}#64)) {tt} ((s.mem.read8 (rg s {n})).setWidth 64)).advancePC else .stuck")
        return (f"exec_ldr_post s {tt} {n} {off}#64 (by decide) (by decide)",
                f"if s.mem.canRead (rg s {n}) 8 then .ok (setR (setR s {n} (rg s {n} + {off}#64)) {tt} (s.mem.read64 (rg s {n}))).advancePC else .stuck")
    m = re.fullmatch(r"ldr W64 X64 false (\(gpr \S+\)) \(RegOffset (\(gpr \S+\)) (\(gpr \S+\)) UXTX 3\)", t)
    if m:
        tt, n, mm = reg(m.group(1)), reg(m.group(2)), reg(m.group(3))
        a = f"(rg s {n} + extendVal .W64 (rg s {mm}) .UXTX 3)"
        return (f"exec_ldr_lsl3 s {tt} {n} {mm} (by decide) (by decide) (by decide)",
                f"if s.mem.canRead {a} 8 then .ok (setR s {tt} (s.mem.read64 {a})).advancePC else .stuck")
    m = re.fullmatch(r"ldp W64 false (\(gpr \S+\)) (\(gpr \S+\)) \((Offset|PostIndex) sp (0x[0-9a-f]+)#64\)", t)
    if m:
        a, b, mode, off = reg(m.group(1)), reg(m.group(2)), m.group(3), int(m.group(4), 16)
        if mode == "Offset":
            ea = f"(s.sp + {off}#64)"
            return (f"exec_ldp_off_sp s {a} {b} {off}#64 (by decide) (by decide)",
                    f"if s.spAligned then if s.mem.canRead {ea} 8 && s.mem.canRead ({ea} + 8#64) 8 then .ok (setR (setR s {a} (s.mem.read64 {ea})) {b} (s.mem.read64 ({ea} + 8#64))).advancePC else .stuck else .stuck")
        return (f"exec_ldp_post_sp s {a} {b} {off}#64 (by decide) (by decide)",
                f"if s.spAligned then if s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8#64) 8 then .ok ({{ setR (setR s {a} (s.mem.read64 s.sp)) {b} (s.mem.read64 (s.sp + 8#64)) with sp := s.sp + {off}#64 }} : Arm64.State).advancePC else .stuck else .stuck")
    m = re.fullmatch(r"ldr W64 X64 false (\(gpr \S+\)) \(Offset sp (0x[0-9a-f]+)#64\)", t)
    if m:
        tt, off = reg(m.group(1)), int(m.group(2), 16)
        ea = f"(s.sp + {off}#64)"
        return (f"exec_ldr_off_sp s {tt} {off}#64 (by decide)",
                f"if s.spAligned then if s.mem.canRead {ea} 8 then .ok (setR s {tt} (s.mem.read64 {ea})).advancePC else .stuck else .stuck")
    raise SystemExit(f"unknown form at {pc:#x}: {t}")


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
    lines = ["import Unzip.Steps", "import Unzip.Seg", "import Unzip.Fetch", "",
             "/-! Generated by gen/stepper.py: what `stepF` does at each pc of the region, from the",
             "    instruction there (`Unzip.Fetch`) and its step lemma (`Unzip.Steps`). -/",
             "namespace NoCompiler.Unzip.Code", "open NoCompiler NoCompiler.Unzip Arm64", "",
             "set_option hygiene false in",
             "/-- `stepF` at a known pc: the instruction `i`, its step lemma `e`, the instruction `ins`. -/",
             "macro \"stepper\" i:term:max e:term:max ins:term:max : tactic => `(tactic| (",
             "  have hacc : accessNone (A64.access $ins s) = false := rfl",
             "  unfold stepF",
             "  rw [hpc, $i:term]",
             "  simp only [reduceCtorEq, ite_false, hacc, hs, true_and]",
             "  rw [$e:term]",
             "  all_goals (repeat' split) <;> simp_all [fault, Arm64.State.setStatus]))", ""]
    for side, rng in RANGES.items():
        for k in rng:
            pc = BASE + 4 * k
            app, rhs = form(D[side][k], pc)
            lines += [f"theorem s{side}{k} (s : Arm64.State) (hpc : s.pc = {pc:#x}#64) (hs : s.status = .Running) :",
                      f"    stepF code{side} s = {rhs} := by",
                      f"  stepper i{side}{k} ({app}) ({D[side][k]})", ""]
    lines.append("end NoCompiler.Unzip.Code")
    open(out, "w").write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
