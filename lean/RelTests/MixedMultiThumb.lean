import NoCompiler.Rel.Replacement.Mixed.Thumb

/-!
# End-to-end two-region whole-program replacement on ARMv7E-M (Thumb-2)

Exercises `ReplaceMixedThumb.refineMM_step` (which instantiates `ReplaceMixedGeneric.refineMM`
for `thumbMach .base`) on a small concrete mixed-width Thumb-2 program with two disjoint
replaced functions:

- `main` (`0x1000..0x1010`, shared):
  `bl f1; bl f2; add.w r0, r0, #10; b.n 0x1030; nop`
- Region 1 `f1` (`0x1010..0x1020`):
  - Left:  `add.w r0, r0, #1; add.w r0, r0, #2; bx lr; nop; nop; nop` (3 steps)
  - Right: `add.w r0, r0, #3; bx lr; nop; nop; nop; nop; nop` (2 steps)
- Region 2 `f2` (`0x1020..0x1030`):
  - Left:  `add.w r0, r0, #4; add.w r0, r0, #5; bx lr; nop; nop; nop` (3 steps)
  - Right: `add.w r0, r0, #9; bx lr; nop; nop; nop; nop; nop` (2 steps)

The code zone `Z` covers the replaced code bytes `[0x1010, 0x1030)`. For any pair of running
states `s0, r0` at `0x1000` with `itState = 0` agreeing outside `Z`
(`AgM (Armv7em.Lower.isa .base) Z s0 r0`), `refineMM_step` produces
`Core.TotalRefine (Armv7em.Step .base codeL (Shared.Perm.top 32))
(Armv7em.Step .base codeR (Shared.Perm.top 32)) (Armv7em.InD P) (Armv7em.InD P) _ s0 r0`,
and `thumb_multi_agree` extracts that the terminating states agree outside `Z`.
-/
namespace RelTests.MixedMultiThumb
open NoCompiler NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace
open NoCompiler.Rel.ReplaceMixedGeneric NoCompiler.Rel.ReplaceMixedThumb
open NoCompiler.Armv7em

/-! ## Concrete mixed-width 16/32-bit Thumb-2 program images (left and right) -/

def codeL : Armv7em.Code :=
  ⟨0x1000#32, #[
    0xf000#16, 0xf806#16, -- 0x1000: bl +12  (f1 = 0x1010)
    0xf000#16, 0xf80c#16, -- 0x1004: bl +24  (f2 = 0x1020)
    0xf100#16, 0x000a#16, -- 0x1008: add.w r0, r0, #10
    0xe010#16,            -- 0x100c: b.n +32 (exit = 0x1030)
    0xbf00#16,            -- 0x100e: nop
    0xf100#16, 0x0001#16, -- 0x1010: add.w r0, r0, #1
    0xf100#16, 0x0002#16, -- 0x1014: add.w r0, r0, #2
    0x4770#16,            -- 0x1018: bx lr
    0xbf00#16, 0xbf00#16, 0xbf00#16, -- 0x101a..0x101e: nop x3
    0xf100#16, 0x0004#16, -- 0x1020: add.w r0, r0, #4
    0xf100#16, 0x0005#16, -- 0x1024: add.w r0, r0, #5
    0x4770#16,            -- 0x1028: bx lr
    0xbf00#16, 0xbf00#16, 0xbf00#16  -- 0x102a..0x102e: nop x3
  ]⟩

def codeR : Armv7em.Code :=
  ⟨0x1000#32, #[
    0xf000#16, 0xf806#16, -- 0x1000: bl +12  (f1 = 0x1010)
    0xf000#16, 0xf80c#16, -- 0x1004: bl +24  (f2 = 0x1020)
    0xf100#16, 0x000a#16, -- 0x1008: add.w r0, r0, #10
    0xe010#16,            -- 0x100c: b.n +32 (exit = 0x1030)
    0xbf00#16,            -- 0x100e: nop
    0xf100#16, 0x0003#16, -- 0x1010: add.w r0, r0, #3
    0x4770#16,            -- 0x1014: bx lr
    0xbf00#16, 0xbf00#16, 0xbf00#16, 0xbf00#16, 0xbf00#16, -- 0x1016..0x101e: nop x5
    0xf100#16, 0x0009#16, -- 0x1020: add.w r0, r0, #9
    0x4770#16,            -- 0x1024: bx lr
    0xbf00#16, 0xbf00#16, 0xbf00#16, 0xbf00#16, 0xbf00#16  -- 0x1026..0x102e: nop x5
  ]⟩

abbrev M : MixedMach 32 := thumbMach .base
abbrev L : IsaLowering 32 := Armv7em.Lower.isa .base

def P : Shared.Dom 32 := [(0x1000#32, 48)]
def D1 : Shared.Dom 32 := [(0x1010#32, 16)]
def D2 : Shared.Dom 32 := [(0x1020#32, 16)]

/-- Replaced code bytes zone `[0x1010, 0x1030)`. -/
def Z : BitVec 32 → Prop := fun a => 0x1010 ≤ a.toNat ∧ a.toNat < 0x1030

/-! ## Decoded instruction sanity checks (kernel-checked) -/

private theorem fetchL_1000 : codeL.instr 0x1000#32 = some (.bl 12) := by decide +kernel
private theorem fetchL_1004 : codeL.instr 0x1004#32 = some (.bl 24) := by decide +kernel
private theorem fetchL_1008 : codeL.instr 0x1008#32 = some (.addImm 0 0 10#32 false false 4) := by decide +kernel
private theorem fetchL_100c : codeL.instr 0x100c#32 = some (.b 32 2) := by decide +kernel
private theorem fetchL_1010 : codeL.instr 0x1010#32 = some (.addImm 0 0 1#32 false false 4) := by decide +kernel
private theorem fetchL_1014 : codeL.instr 0x1014#32 = some (.addImm 0 0 2#32 false false 4) := by decide +kernel
private theorem fetchL_1018 : codeL.instr 0x1018#32 = some (.bx 14) := by decide +kernel
private theorem fetchL_1020 : codeL.instr 0x1020#32 = some (.addImm 0 0 4#32 false false 4) := by decide +kernel
private theorem fetchL_1024 : codeL.instr 0x1024#32 = some (.addImm 0 0 5#32 false false 4) := by decide +kernel
private theorem fetchL_1028 : codeL.instr 0x1028#32 = some (.bx 14) := by decide +kernel
private theorem fetchL_1030 : codeL.instr 0x1030#32 = none := by decide +kernel

private theorem fetchR_1010 : codeR.instr 0x1010#32 = some (.addImm 0 0 3#32 false false 4) := by decide +kernel
private theorem fetchR_1014 : codeR.instr 0x1014#32 = some (.bx 14) := by decide +kernel
private theorem fetchR_1020 : codeR.instr 0x1020#32 = some (.addImm 0 0 9#32 false false 4) := by decide +kernel
private theorem fetchR_1024 : codeR.instr 0x1024#32 = some (.bx 14) := by decide +kernel

/-! ## Small bitvector/domain helpers -/

private theorem bv32_add_sub (a b : BitVec 32) : a + (b - a) = b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

private theorem mem_range_iff {pc base : BitVec 32} {len : Nat}
    (hno : base.toNat + len < 2 ^ 32) :
    Shared.Dom.mem [(base, len)] pc ↔ base.toNat ≤ pc.toNat ∧ pc.toNat < base.toNat + len := by
  simp only [Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq,
    BitVec.toNat_sub]
  have hp := pc.isLt
  omega

private theorem pc_of_P {pc : BitVec 32} (h : P.mem pc) :
    ∃ k < 48, pc = 0x1000#32 + BitVec.ofNat 32 k := by
  simp only [P, Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
    decide_eq_true_eq] at h
  refine ⟨(pc - 0x1000#32).toNat, h, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, bv32_add_sub]

/-! ## `CodeLowered` for both images -/

private def checkCodeAt (c : Armv7em.Code) (pc : BitVec 32) : Bool :=
  match c.instr pc with
  | none => true
  | some i => lowerOk L i

private theorem checkCodeAt_ok {c : Armv7em.Code} {pc : BitVec 32} (h : checkCodeAt c pc = true) :
    ∀ i, c.instr pc = some i → lowerOk L i = true := by
  intro i hi
  simp only [checkCodeAt, hi] at h
  exact h

private theorem codeL_check_all :
    (List.range 48).all (fun k => checkCodeAt codeL (0x1000#32 + BitVec.ofNat 32 k)) = true := by
  decide +kernel

private theorem codeR_check_all :
    (List.range 48).all (fun k => checkCodeAt codeR (0x1000#32 + BitVec.ofNat 32 k)) = true := by
  decide +kernel

theorem codeL_lowered : CodeLowered .base codeL P := by
  intro pc hP
  obtain ⟨k, hk, rfl⟩ := pc_of_P hP
  exact checkCodeAt_ok (List.all_eq_true.mp codeL_check_all k (List.mem_range.mpr hk))

theorem codeR_lowered : CodeLowered .base codeR P := by
  intro pc hP
  obtain ⟨k, hk, rfl⟩ := pc_of_P hP
  exact checkCodeAt_ok (List.all_eq_true.mp codeR_check_all k (List.mem_range.mpr hk))

/-! ## Helpers: `AgM` preservation and single-step execution -/

private theorem agm_r0_eq {s t : Armv7em.State} (ag : AgM L Z s t) :
    s.regs 0 = t.regs 0 := by
  have h := ag.reg (some 0) rfl
  simpa [L, Armv7em.Lower.isa, Armv7em.Lower.view] using h

private theorem agm_lr_eq {s t : Armv7em.State} (ag : AgM L Z s t) :
    s.regs 14 = t.regs 14 := by
  have h := ag.reg (some 14) rfl
  simpa [L, Armv7em.Lower.isa, Armv7em.Lower.view] using h

private theorem agm_it_eq {s t : Armv7em.State} (ag : AgM L Z s t) :
    s.itState = t.itState :=
  congrArg Prod.fst (agm_aux ag)

private theorem agm_setReg_r0 {s t : Armv7em.State} {v : BitVec 32}
    (ag : AgM L Z s t) :
    AgM L Z (s.setReg 0 v) (t.setReg 0 v) where
  reg slot _ := by
    cases slot with
    | none => rfl
    | some r =>
      by_cases hr : r = 0
      · subst hr; simp [L, Armv7em.Lower.isa, Armv7em.Lower.view, Armv7em.State.setReg]
      · have h := ag.reg (some r) rfl
        simpa [L, Armv7em.Lower.isa, Armv7em.Lower.view, Armv7em.State.setReg, hr] using h
  flag := ag.flag
  pc := ag.pc
  aux := ag.aux
  mem := ag.mem

private theorem agm_setPc {s t : Armv7em.State} {p : BitVec 32}
    (ag : AgM L Z s t) :
    AgM L Z (s.setPc p) (t.setPc p) where
  reg := ag.reg
  flag := ag.flag
  pc := rfl
  aux := ag.aux
  mem := ag.mem

private theorem addWithCarry_false_fst (a b : BitVec 32) :
    (Armv7em.addWithCarry a b false).1 = a + b := by
  simp only [Armv7em.addWithCarry]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, BitVec.toNat_add]

private theorem exec_add_r0 {s : Armv7em.State} (hit : s.itState = 0#8) (k : BitVec 32) :
    Armv7em.exec .base (.addImm 0 0 k false false 4) s =
      some ((s.setReg 0 (s.regs 0 + k)).setPc (s.pc + 4#32)) := by
  have h1 : s.inITBlock = false := by simp [Armv7em.State.inITBlock, hit]
  have h2 : Armv7em.itIllegal (.addImm 0 0 k false false 4) s = false := by
    simp [Armv7em.itIllegal, h1]
  simp [Armv7em.exec, Profile.allowsFeature, Instr.feature, h2, Instr.width,
    Armv7em.spWriteGuard, Armv7em.spWriteOk, Armv7em.State.reg, Armv7em.Reg4.pc, Armv7em.Reg4.sp,
    Armv7em.State.advanceIT, Armv7em.State.inITBlock, Armv7em.State.setPc, Armv7em.State.setReg,
    addWithCarry_false_fst, hit]

private theorem exec_bx_lr {s : Armv7em.State} (hit : s.itState = 0#8)
    {tgt : BitVec 32} (hlr : s.regs 14 = tgt ||| 1#32)
    (hbx : Armv7em.bxWritePC (tgt ||| 1#32) = some tgt) :
    Armv7em.exec .base (.bx 14) s = some (s.setPc tgt) := by
  have h1 : s.inITBlock = false := by simp [Armv7em.State.inITBlock, hit]
  have h2 : Armv7em.itIllegal (.bx 14) s = false := by simp [Armv7em.itIllegal, h1]
  simp [Armv7em.exec, Profile.allowsFeature, Instr.feature, h2,
    Armv7em.spWriteGuard, Armv7em.State.reg, Armv7em.Reg4.pc, hlr, hbx,
    Armv7em.State.advanceIT, Armv7em.State.inITBlock, Armv7em.State.setPc, hit]

private theorem exec_bl {s : Armv7em.State} (hit : s.itState = 0#8) {off : Int}
    (heven : ((s.pc + 4#32) + BitVec.ofInt 32 off).getLsbD 0 = false) :
    Armv7em.exec .base (.bl off) s =
      some ((s.setReg 14 ((s.pc + 4#32) ||| 1#32)).setPc ((s.pc + 4#32) + BitVec.ofInt 32 off)) := by
  have h1 : s.inITBlock = false := by simp [Armv7em.State.inITBlock, hit]
  have h2 : Armv7em.itIllegal (.bl off) s = false := by simp [Armv7em.itIllegal, h1]
  have hev : (s.pc + 4#32 + BitVec.ofInt 32 off)[0] = false := heven
  simp [Armv7em.exec, Profile.allowsFeature, Instr.feature, h2,
    Armv7em.spWriteGuard, hev, Armv7em.Reg4.lr, Armv7em.Reg4.pc,
    Armv7em.State.advanceIT, Armv7em.State.inITBlock, Armv7em.State.setPc, Armv7em.State.setReg, hit]

private theorem exec_b {s : Armv7em.State} (hit : s.itState = 0#8) {off : Int} {w : Nat}
    (heven : ((s.pc + 4#32) + BitVec.ofInt 32 off).getLsbD 0 = false) :
    Armv7em.exec .base (.b off w) s =
      some (s.setPc ((s.pc + 4#32) + BitVec.ofInt 32 off)) := by
  have h1 : s.inITBlock = false := by simp [Armv7em.State.inITBlock, hit]
  have h2 : Armv7em.itIllegal (.b off w) s = false := by simp [Armv7em.itIllegal, h1]
  have hev : (s.pc + 4#32 + BitVec.ofInt 32 off)[0] = false := heven
  simp [Armv7em.exec, Profile.allowsFeature, Instr.feature, h2,
    Armv7em.spWriteGuard, hev, Armv7em.State.advanceIT, Armv7em.State.inITBlock,
    Armv7em.State.setPc, hit]

private theorem step_add_r0 {c : Armv7em.Code} {s : Armv7em.State} {k : BitVec 32}
    (hrun : s.halted = false) (hit : s.itState = 0#8)
    (hi : c.instr s.pc = some (.addImm 0 0 k false false 4)) :
    Armv7em.Step .base c (Shared.Perm.top 32) s
      ((s.setReg 0 (s.regs 0 + k)).setPc (s.pc + 4#32)) :=
  .exec hrun hi
    (by simp [Armv7em.InstrOk, Armv7em.access, Profile.allowsFeature, Instr.feature, Armv7em.State.inITBlock, hit])
    (exec_add_r0 hit k)

private theorem step_bx_lr {c : Armv7em.Code} {s : Armv7em.State} {tgt : BitVec 32}
    (hrun : s.halted = false) (hit : s.itState = 0#8)
    (hi : c.instr s.pc = some (.bx 14))
    (hlr : s.regs 14 = tgt ||| 1#32)
    (hbx : Armv7em.bxWritePC (tgt ||| 1#32) = some tgt) :
    Armv7em.Step .base c (Shared.Perm.top 32) s (s.setPc tgt) :=
  .exec hrun hi
    (by simp [Armv7em.InstrOk, Armv7em.access, Profile.allowsFeature, Instr.feature, Armv7em.State.inITBlock, hit])
    (exec_bx_lr hit hlr hbx)

private theorem step_bl {c : Armv7em.Code} {s : Armv7em.State} {off : Int}
    (hrun : s.halted = false) (hit : s.itState = 0#8)
    (hi : c.instr s.pc = some (.bl off))
    (heven : ((s.pc + 4#32) + BitVec.ofInt 32 off).getLsbD 0 = false) :
    Armv7em.Step .base c (Shared.Perm.top 32) s
      ((s.setReg 14 ((s.pc + 4#32) ||| 1#32)).setPc ((s.pc + 4#32) + BitVec.ofInt 32 off)) :=
  .exec hrun hi
    (by simp [Armv7em.InstrOk, Armv7em.access, Profile.allowsFeature, Instr.feature, Armv7em.State.inITBlock, hit])
    (exec_bl hit heven)

private theorem step_b {c : Armv7em.Code} {s : Armv7em.State} {off : Int} {w : Nat}
    (hrun : s.halted = false) (hit : s.itState = 0#8)
    (hi : c.instr s.pc = some (.b off w))
    (heven : ((s.pc + 4#32) + BitVec.ofInt 32 off).getLsbD 0 = false) :
    Armv7em.Step .base c (Shared.Perm.top 32) s
      (s.setPc ((s.pc + 4#32) + BitVec.ofInt 32 off)) :=
  .exec hrun hi
    (by simp [Armv7em.InstrOk, Armv7em.access, Profile.allowsFeature, Instr.feature, Armv7em.State.inITBlock, hit])
    (exec_b hit heven)

private theorem setReg_r0_twice (s : Armv7em.State) (v1 v2 : BitVec 32) :
    (s.setReg 0 v1).setReg 0 v2 = s.setReg 0 v2 := by
  cases s
  simp [Armv7em.State.setReg, Armv7em.Reg4.pc]
  funext r
  by_cases hr : r = 0 <;> simp [hr]

private theorem bx_1005 : Armv7em.bxWritePC (0x1004#32 ||| 1#32) = some 0x1004#32 := by decide +kernel
private theorem bx_1009 : Armv7em.bxWritePC (0x1008#32 ||| 1#32) = some 0x1008#32 := by decide +kernel

/-! ## Segment 1 (`f1` at `0x1010`, returns to `0x1004`) -/

private theorem f1_matchL {l l' : Armv7em.State}
    (hrun : l.halted = false) (hpc : l.pc = 0x1010#32)
    (hit : l.itState = 0#8) (hlr : l.regs 14 = 0x1004#32 ||| 1#32)
    (run : Core.Run (Armv7em.Step .base codeL (Shared.Perm.top 32)) (Armv7em.InD D1) l l') :
    l' = (l.setReg 0 (l.regs 0 + 3#32)).setPc 0x1004#32 := by
  have h1 := step_add_r0 (c := codeL) (k := 1#32) hrun hit (hpc ▸ fetchL_1010)
  have hD0 : Armv7em.InD D1 l := ⟨by rw [hpc]; decide, hrun⟩
  cases run with
  | done hnot => exact absurd hD0 hnot
  | step _ hs1 run1 =>
    have e1 := Armv7em.Step.det hs1 h1; subst e1
    let s1 := (l.setReg 0 (l.regs 0 + 1#32)).setPc (l.pc + 4#32)
    have hpc1 : s1.pc = 0x1014#32 := by simp [s1, Armv7em.State.setPc, hpc]
    have h2 := step_add_r0 (c := codeL) (s := s1) (k := 2#32) hrun hit (hpc1 ▸ fetchL_1014)
    have hD1 : Armv7em.InD D1 s1 := ⟨by rw [hpc1]; decide, hrun⟩
    cases run1 with
    | done hnot => exact absurd hD1 hnot
    | step _ hs2 run2 =>
      have e2 := Armv7em.Step.det hs2 h2; subst e2
      let s2 := (s1.setReg 0 (s1.regs 0 + 2#32)).setPc (s1.pc + 4#32)
      have hpc2 : s2.pc = 0x1018#32 := by simp [s2, Armv7em.State.setPc, hpc1]
      have hlr2 : s2.regs 14 = 0x1004#32 ||| 1#32 := by
        simpa [s2, s1, Armv7em.State.setPc, Armv7em.State.setReg] using hlr
      have h3 := step_bx_lr (c := codeL) (s := s2) hrun hit (hpc2 ▸ fetchL_1018) hlr2 bx_1005
      have hD2 : Armv7em.InD D1 s2 := ⟨by rw [hpc2]; decide, hrun⟩
      cases run2 with
      | done hnot => exact absurd hD2 hnot
      | step _ hs3 run3 =>
        have e3 := Armv7em.Step.det hs3 h3; subst e3
        have hout : ¬ Armv7em.InD D1 (s2.setPc 0x1004#32) := by
          intro h; exact absurd h.1 (by simp [Armv7em.State.setPc]; decide)
        cases run3 with
        | step hIn _ _ => exact absurd hIn hout
        | done _ =>
          have hr0 : s1.regs 0 = l.regs 0 + 1#32 := by
            simp [s1, Armv7em.State.setPc, Armv7em.State.setReg]
          change ((s1.setReg 0 (s1.regs 0 + 2#32)).setPc _).setPc 0x1004#32 = _
          rw [hr0, BitVec.add_assoc]
          have hset : ((s1.setReg 0 (l.regs 0 + (1#32 + 2#32))).setPc (s1.pc + 4#32)).setPc 0x1004#32 =
              ((l.setReg 0 _).setReg 0 (l.regs 0 + 3#32)).setPc 0x1004#32 := rfl
          rw [hset, setReg_r0_twice]

private theorem f1_runR {r : Armv7em.State}
    (hrun : r.halted = false) (hpc : r.pc = 0x1010#32)
    (hit : r.itState = 0#8) (hlr : r.regs 14 = 0x1004#32 ||| 1#32) :
    Core.Run (Armv7em.Step .base codeR (Shared.Perm.top 32)) (Armv7em.InD D1) r
      ((r.setReg 0 (r.regs 0 + 3#32)).setPc 0x1004#32) := by
  have h1 := step_add_r0 (c := codeR) (k := 3#32) hrun hit (hpc ▸ fetchR_1010)
  have hD0 : Armv7em.InD D1 r := ⟨by rw [hpc]; decide, hrun⟩
  let s1 := (r.setReg 0 (r.regs 0 + 3#32)).setPc (r.pc + 4#32)
  have hpc1 : s1.pc = 0x1014#32 := by simp [s1, Armv7em.State.setPc, hpc]
  have hlr1 : s1.regs 14 = 0x1004#32 ||| 1#32 := by
    simpa [s1, Armv7em.State.setPc, Armv7em.State.setReg] using hlr
  have h2 := step_bx_lr (c := codeR) (s := s1) hrun hit (hpc1 ▸ fetchR_1014) hlr1 bx_1005
  have hD1 : Armv7em.InD D1 s1 := ⟨by rw [hpc1]; decide, hrun⟩
  have hfin : s1.setPc 0x1004#32 = (r.setReg 0 (r.regs 0 + 3#32)).setPc 0x1004#32 := rfl
  rw [hfin] at h2
  have hout : ¬ Armv7em.InD D1 ((r.setReg 0 (r.regs 0 + 3#32)).setPc 0x1004#32) := by
    intro h; exact absurd h.1 (by simp [Armv7em.State.setPc]; decide)
  exact .step hD0 h1 (.step hD1 h2 (.done hout))

def seg1 : Seg M () codeL codeR Z :=
  segOfThumbStep codeL_lowered codeR_lowered D1 0x1010#32
    (fun s => s.itState = 0#8 ∧ s.regs 14 = 0x1004#32 ||| 1#32)
    (fun pc h => by
      rw [show D1 = [(0x1010#32, 16)] from rfl, mem_range_iff (by decide)] at h
      rw [show P = [(0x1000#32, 48)] from rfl, mem_range_iff (by decide)]
      simp only [BitVec.toNat_ofNat] at h ⊢; omega)
    (fun l r hl hpc hpre ag l' run => by
      have hl' := f1_matchL hl hpc hpre.1 hpre.2 run
      have hr_run : r.halted = false := (live_ag .base ag).mp hl
      have hr_pc : r.pc = 0x1010#32 := (agm_pc ag).symm.trans hpc
      have hr_it : r.itState = 0#8 := (agm_it_eq ag).symm.trans hpre.1
      have hr_lr : r.regs 14 = 0x1004#32 ||| 1#32 := (agm_lr_eq ag).symm.trans hpre.2
      refine ⟨_, f1_runR hr_run hr_pc hr_it hr_lr, ?_⟩
      rw [hl', agm_r0_eq ag]
      exact agm_setPc (agm_setReg_r0 ag))

/-! ## Segment 2 (`f2` at `0x1020`, returns to `0x1008`) -/

private theorem f2_matchL {l l' : Armv7em.State}
    (hrun : l.halted = false) (hpc : l.pc = 0x1020#32)
    (hit : l.itState = 0#8) (hlr : l.regs 14 = 0x1008#32 ||| 1#32)
    (run : Core.Run (Armv7em.Step .base codeL (Shared.Perm.top 32)) (Armv7em.InD D2) l l') :
    l' = (l.setReg 0 (l.regs 0 + 9#32)).setPc 0x1008#32 := by
  have h1 := step_add_r0 (c := codeL) (k := 4#32) hrun hit (hpc ▸ fetchL_1020)
  have hD0 : Armv7em.InD D2 l := ⟨by rw [hpc]; decide, hrun⟩
  cases run with
  | done hnot => exact absurd hD0 hnot
  | step _ hs1 run1 =>
    have e1 := Armv7em.Step.det hs1 h1; subst e1
    let s1 := (l.setReg 0 (l.regs 0 + 4#32)).setPc (l.pc + 4#32)
    have hpc1 : s1.pc = 0x1024#32 := by simp [s1, Armv7em.State.setPc, hpc]
    have h2 := step_add_r0 (c := codeL) (s := s1) (k := 5#32) hrun hit (hpc1 ▸ fetchL_1024)
    have hD1 : Armv7em.InD D2 s1 := ⟨by rw [hpc1]; decide, hrun⟩
    cases run1 with
    | done hnot => exact absurd hD1 hnot
    | step _ hs2 run2 =>
      have e2 := Armv7em.Step.det hs2 h2; subst e2
      let s2 := (s1.setReg 0 (s1.regs 0 + 5#32)).setPc (s1.pc + 4#32)
      have hpc2 : s2.pc = 0x1028#32 := by simp [s2, Armv7em.State.setPc, hpc1]
      have hlr2 : s2.regs 14 = 0x1008#32 ||| 1#32 := by
        simpa [s2, s1, Armv7em.State.setPc, Armv7em.State.setReg] using hlr
      have h3 := step_bx_lr (c := codeL) (s := s2) hrun hit (hpc2 ▸ fetchL_1028) hlr2 bx_1009
      have hD2 : Armv7em.InD D2 s2 := ⟨by rw [hpc2]; decide, hrun⟩
      cases run2 with
      | done hnot => exact absurd hD2 hnot
      | step _ hs3 run3 =>
        have e3 := Armv7em.Step.det hs3 h3; subst e3
        have hout : ¬ Armv7em.InD D2 (s2.setPc 0x1008#32) := by
          intro h; exact absurd h.1 (by simp [Armv7em.State.setPc]; decide)
        cases run3 with
        | step hIn _ _ => exact absurd hIn hout
        | done _ =>
          have hr0 : s1.regs 0 = l.regs 0 + 4#32 := by
            simp [s1, Armv7em.State.setPc, Armv7em.State.setReg]
          change ((s1.setReg 0 (s1.regs 0 + 5#32)).setPc _).setPc 0x1008#32 = _
          rw [hr0, BitVec.add_assoc]
          have hset : ((s1.setReg 0 (l.regs 0 + (4#32 + 5#32))).setPc (s1.pc + 4#32)).setPc 0x1008#32 =
              ((l.setReg 0 _).setReg 0 (l.regs 0 + 9#32)).setPc 0x1008#32 := rfl
          rw [hset, setReg_r0_twice]

private theorem f2_runR {r : Armv7em.State}
    (hrun : r.halted = false) (hpc : r.pc = 0x1020#32)
    (hit : r.itState = 0#8) (hlr : r.regs 14 = 0x1008#32 ||| 1#32) :
    Core.Run (Armv7em.Step .base codeR (Shared.Perm.top 32)) (Armv7em.InD D2) r
      ((r.setReg 0 (r.regs 0 + 9#32)).setPc 0x1008#32) := by
  have h1 := step_add_r0 (c := codeR) (k := 9#32) hrun hit (hpc ▸ fetchR_1020)
  have hD0 : Armv7em.InD D2 r := ⟨by rw [hpc]; decide, hrun⟩
  let s1 := (r.setReg 0 (r.regs 0 + 9#32)).setPc (r.pc + 4#32)
  have hpc1 : s1.pc = 0x1024#32 := by simp [s1, Armv7em.State.setPc, hpc]
  have hlr1 : s1.regs 14 = 0x1008#32 ||| 1#32 := by
    simpa [s1, Armv7em.State.setPc, Armv7em.State.setReg] using hlr
  have h2 := step_bx_lr (c := codeR) (s := s1) hrun hit (hpc1 ▸ fetchR_1024) hlr1 bx_1009
  have hD1 : Armv7em.InD D2 s1 := ⟨by rw [hpc1]; decide, hrun⟩
  have hfin : s1.setPc 0x1008#32 = (r.setReg 0 (r.regs 0 + 9#32)).setPc 0x1008#32 := rfl
  rw [hfin] at h2
  have hout : ¬ Armv7em.InD D2 ((r.setReg 0 (r.regs 0 + 9#32)).setPc 0x1008#32) := by
    intro h; exact absurd h.1 (by simp [Armv7em.State.setPc]; decide)
  exact .step hD0 h1 (.step hD1 h2 (.done hout))

def seg2 : Seg M () codeL codeR Z :=
  segOfThumbStep codeL_lowered codeR_lowered D2 0x1020#32
    (fun s => s.itState = 0#8 ∧ s.regs 14 = 0x1008#32 ||| 1#32)
    (fun pc h => by
      rw [show D2 = [(0x1020#32, 16)] from rfl, mem_range_iff (by decide)] at h
      rw [show P = [(0x1000#32, 48)] from rfl, mem_range_iff (by decide)]
      simp only [BitVec.toNat_ofNat] at h ⊢; omega)
    (fun l r hl hpc hpre ag l' run => by
      have hl' := f2_matchL hl hpc hpre.1 hpre.2 run
      have hr_run : r.halted = false := (live_ag .base ag).mp hl
      have hr_pc : r.pc = 0x1020#32 := (agm_pc ag).symm.trans hpc
      have hr_it : r.itState = 0#8 := (agm_it_eq ag).symm.trans hpre.1
      have hr_lr : r.regs 14 = 0x1008#32 ||| 1#32 := (agm_lr_eq ag).symm.trans hpre.2
      refine ⟨_, f2_runR hr_run hr_pc hr_it hr_lr, ?_⟩
      rw [hl', agm_r0_eq ag]
      exact agm_setPc (agm_setReg_r0 ag))

def gs : List (Seg M () codeL codeR Z) := [seg1, seg2]

/-! ## Whole-program trace of `codeL` (safety, termination, CFI, entry, miss) -/

private theorem trace_exec {s0 : Armv7em.State} (hrun : s0.halted = false)
    (hpc : s0.pc = 0x1000#32) (hit : s0.itState = 0#8) :
    Armv7em.Exec .base codeL (Shared.Perm.top 32) P (fun s => s.pc = 0x1030#32) s0 := by
  have stepR : ∀ {u v : Armv7em.State} {Q : Armv7em.State → Prop},
      Armv7em.InD P u → Armv7em.Step .base codeL (Shared.Perm.top 32) u v →
      Core.Reach (Armv7em.Step .base codeL (Shared.Perm.top 32)) (Armv7em.InD P) Q v →
      Core.Reach (Armv7em.Step .base codeL (Shared.Perm.top 32)) (Armv7em.InD P) Q u :=
    fun hIn hs hk => .step hIn ⟨_, hs⟩ (fun _ h => Armv7em.Step.det h hs ▸ hk)
  have h1 : Armv7em.Step .base codeL (Shared.Perm.top 32) s0
      ((s0.setReg 14 (0x1004#32 ||| 1#32)).setPc 0x1010#32) := by
    have := step_bl (c := codeL) (s := s0) (off := 12) hrun hit (hpc ▸ fetchL_1000) (by rw [hpc]; decide)
    simpa [hpc] using this
  let s1 := (s0.setReg 14 (0x1004#32 ||| 1#32)).setPc 0x1010#32
  have h2 : Armv7em.Step .base codeL (Shared.Perm.top 32) s1
      ((s1.setReg 0 (s1.regs 0 + 1#32)).setPc 0x1014#32) := by
    have := step_add_r0 (c := codeL) (s := s1) (k := 1#32) hrun hit (by simp [s1, Armv7em.State.setPc, fetchL_1010])
    simpa [s1, Armv7em.State.setPc] using this
  let s2 := (s1.setReg 0 (s1.regs 0 + 1#32)).setPc 0x1014#32
  have h3 : Armv7em.Step .base codeL (Shared.Perm.top 32) s2
      ((s2.setReg 0 (s2.regs 0 + 2#32)).setPc 0x1018#32) := by
    have := step_add_r0 (c := codeL) (s := s2) (k := 2#32) hrun hit (by simp [s2, Armv7em.State.setPc, fetchL_1014])
    simpa [s2, Armv7em.State.setPc] using this
  let s3 := (s2.setReg 0 (s2.regs 0 + 2#32)).setPc 0x1018#32
  have hlr3 : s3.regs 14 = 0x1004#32 ||| 1#32 := by
    simp [s3, s2, s1, Armv7em.State.setPc, Armv7em.State.setReg, Armv7em.Reg4.pc]
  have h4 : Armv7em.Step .base codeL (Shared.Perm.top 32) s3 (s3.setPc 0x1004#32) :=
    step_bx_lr (c := codeL) (s := s3) hrun hit (by simp [s3, Armv7em.State.setPc, fetchL_1018]) hlr3 bx_1005
  let s4 := s3.setPc 0x1004#32
  have h5 : Armv7em.Step .base codeL (Shared.Perm.top 32) s4
      ((s4.setReg 14 (0x1008#32 ||| 1#32)).setPc 0x1020#32) := by
    have := step_bl (c := codeL) (s := s4) (off := 24) hrun hit
      (by simp [s4, Armv7em.State.setPc, fetchL_1004]) (by simp [s4, Armv7em.State.setPc])
    simpa [s4, Armv7em.State.setPc] using this
  let s5 := (s4.setReg 14 (0x1008#32 ||| 1#32)).setPc 0x1020#32
  have h6 : Armv7em.Step .base codeL (Shared.Perm.top 32) s5
      ((s5.setReg 0 (s5.regs 0 + 4#32)).setPc 0x1024#32) := by
    have := step_add_r0 (c := codeL) (s := s5) (k := 4#32) hrun hit (by simp [s5, Armv7em.State.setPc, fetchL_1020])
    simpa [s5, Armv7em.State.setPc] using this
  let s6 := (s5.setReg 0 (s5.regs 0 + 4#32)).setPc 0x1024#32
  have h7 : Armv7em.Step .base codeL (Shared.Perm.top 32) s6
      ((s6.setReg 0 (s6.regs 0 + 5#32)).setPc 0x1028#32) := by
    have := step_add_r0 (c := codeL) (s := s6) (k := 5#32) hrun hit (by simp [s6, Armv7em.State.setPc, fetchL_1024])
    simpa [s6, Armv7em.State.setPc] using this
  let s7 := (s6.setReg 0 (s6.regs 0 + 5#32)).setPc 0x1028#32
  have hlr7 : s7.regs 14 = 0x1008#32 ||| 1#32 := by
    simp [s7, s6, s5, Armv7em.State.setPc, Armv7em.State.setReg, Armv7em.Reg4.pc]
  have h8 : Armv7em.Step .base codeL (Shared.Perm.top 32) s7 (s7.setPc 0x1008#32) :=
    step_bx_lr (c := codeL) (s := s7) hrun hit (by simp [s7, Armv7em.State.setPc, fetchL_1028]) hlr7 bx_1009
  let s8 := s7.setPc 0x1008#32
  have h9 : Armv7em.Step .base codeL (Shared.Perm.top 32) s8
      ((s8.setReg 0 (s8.regs 0 + 10#32)).setPc 0x100c#32) := by
    have := step_add_r0 (c := codeL) (s := s8) (k := 10#32) hrun hit (by simp [s8, Armv7em.State.setPc, fetchL_1008])
    simpa [s8, Armv7em.State.setPc] using this
  let s9 := (s8.setReg 0 (s8.regs 0 + 10#32)).setPc 0x100c#32
  have h10 : Armv7em.Step .base codeL (Shared.Perm.top 32) s9 (s9.setPc 0x1030#32) := by
    have := step_b (c := codeL) (s := s9) (off := 32) (w := 2) hrun hit
      (by simp [s9, Armv7em.State.setPc, fetchL_100c]) (by simp [s9, Armv7em.State.setPc])
    simpa [s9, Armv7em.State.setPc] using this
  refine stepR ⟨by rw [hpc]; decide, hrun⟩ h1
    (stepR ⟨by simp [Armv7em.State.setPc]; decide, hrun⟩ h2
    (stepR ⟨by simp [Armv7em.State.setPc]; decide, hrun⟩ h3
    (stepR ⟨by simp [Armv7em.State.setPc]; decide, hrun⟩ h4
    (stepR ⟨by simp [Armv7em.State.setPc]; decide, hrun⟩ h5
    (stepR ⟨by simp [Armv7em.State.setPc]; decide, hrun⟩ h6
    (stepR ⟨by simp [Armv7em.State.setPc]; decide, hrun⟩ h7
    (stepR ⟨by simp [Armv7em.State.setPc]; decide, hrun⟩ h8
    (stepR ⟨by simp [Armv7em.State.setPc]; decide, hrun⟩ h9
    (stepR ⟨by simp [Armv7em.State.setPc]; decide, hrun⟩ h10 (.done ?_))))))))))
  exact ⟨fun h => absurd h.1 (by simp [Armv7em.State.setPc]; decide), by simp [Armv7em.State.setPc]⟩

/-- PC/LR/IT invariant over all reachable states of `codeL` from `0x1000`. -/
private def TraceInv (s : Armv7em.State) : Prop :=
  s.itState = 0#8 ∧ (
    (s.pc = 0x1000#32) ∨
    ((s.pc = 0x1010#32 ∨ s.pc = 0x1014#32 ∨ s.pc = 0x1018#32) ∧ s.regs 14 = 0x1004#32 ||| 1#32) ∨
    (s.pc = 0x1004#32) ∨
    ((s.pc = 0x1020#32 ∨ s.pc = 0x1024#32 ∨ s.pc = 0x1028#32) ∧ s.regs 14 = 0x1008#32 ||| 1#32) ∨
    (s.pc = 0x1008#32) ∨
    (s.pc = 0x100c#32) ∨
    (s.pc = 0x1030#32))

private theorem traceInv_step {u v : Armv7em.State} (hu : TraceInv u) (hIn : Armv7em.InD P u)
    (hs : Armv7em.Step .base codeL (Shared.Perm.top 32) u v) : TraceInv v := by
  obtain ⟨hit, hpc_cases⟩ := hu
  have hrun := hIn.2
  rcases hpc_cases with hpc | ⟨hpc | hpc | hpc, hlr⟩ | hpc | ⟨hpc | hpc | hpc, hlr⟩ | hpc | hpc | hpc
  · have h := Armv7em.Step.det hs (step_bl hrun hit (hpc ▸ fetchL_1000) (by rw [hpc]; decide)); subst h
    refine ⟨hit, Or.inr (Or.inl ?_)⟩
    simp [hpc, Armv7em.State.setPc, Armv7em.State.setReg, Armv7em.Reg4.pc]
  · have h := Armv7em.Step.det hs (step_add_r0 hrun hit (hpc ▸ fetchL_1010)); subst h
    refine ⟨hit, Or.inr (Or.inl ?_)⟩
    simp [hpc, Armv7em.State.setPc, Armv7em.State.setReg, Armv7em.Reg4.pc, hlr]
  · have h := Armv7em.Step.det hs (step_add_r0 hrun hit (hpc ▸ fetchL_1014)); subst h
    refine ⟨hit, Or.inr (Or.inl ?_)⟩
    simp [hpc, Armv7em.State.setPc, Armv7em.State.setReg, Armv7em.Reg4.pc, hlr]
  · have h := Armv7em.Step.det hs (step_bx_lr hrun hit (hpc ▸ fetchL_1018) hlr bx_1005); subst h
    exact ⟨hit, Or.inr (Or.inr (Or.inl rfl))⟩
  · have h := Armv7em.Step.det hs (step_bl hrun hit (hpc ▸ fetchL_1004) (by rw [hpc]; decide)); subst h
    refine ⟨hit, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    simp [hpc, Armv7em.State.setPc, Armv7em.State.setReg, Armv7em.Reg4.pc]
  · have h := Armv7em.Step.det hs (step_add_r0 hrun hit (hpc ▸ fetchL_1020)); subst h
    refine ⟨hit, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    simp [hpc, Armv7em.State.setPc, Armv7em.State.setReg, Armv7em.Reg4.pc, hlr]
  · have h := Armv7em.Step.det hs (step_add_r0 hrun hit (hpc ▸ fetchL_1024)); subst h
    refine ⟨hit, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    simp [hpc, Armv7em.State.setPc, Armv7em.State.setReg, Armv7em.Reg4.pc, hlr]
  · have h := Armv7em.Step.det hs (step_bx_lr hrun hit (hpc ▸ fetchL_1028) hlr bx_1009); subst h
    exact ⟨hit, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  · have h := Armv7em.Step.det hs (step_add_r0 hrun hit (hpc ▸ fetchL_1008)); subst h
    refine ⟨hit, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩
    simp [hpc, Armv7em.State.setPc]
  · have h := Armv7em.Step.det hs (step_b hrun hit (hpc ▸ fetchL_100c) (by rw [hpc]; decide)); subst h
    refine ⟨hit, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))⟩
    simp [hpc, Armv7em.State.setPc]
  · have hP : P.mem u.pc := hIn.1; rw [hpc] at hP; exact absurd hP (by decide)

private theorem traceInv_steps {s s' : Armv7em.State}
    (hr : Core.Steps (M.step () codeL) (inP M P) s s')
    (ht : TraceInv s) : TraceInv s' := by
  induction hr with
  | refl => exact ht
  | step hIn hs _ ih =>
    exact ih (traceInv_step ht hIn ((step_iff_thumbStep codeL_lowered hIn).mp hs))

private theorem traceInv_reached {s0 s : Armv7em.State} (hpc0 : s0.pc = 0x1000#32)
    (hit0 : s0.itState = 0#8) (hr : Reached M () codeL P s0 s) : TraceInv s :=
  traceInv_steps hr ⟨hit0, Or.inl hpc0⟩

mutual
private def memFreeOp : Armv7em.Lower.Op → Bool
  | .load .. | .store .. => false
  | .ite _ t e => memFreeList t && memFreeList e
  | _ => true

private def memFreeList : List Armv7em.Lower.Op → Bool
  | [] => true
  | op :: ops => memFreeOp op && memFreeList ops
end

mutual
private theorem memFree_exec1 : ∀ (op : Armv7em.Lower.Op)
    (u : MState 32 Armv7em.Lower.Reg Armv7em.Lower.Aux),
    memFreeOp op = true → (MOp.exec1 Armv7em.Lower.sem u op).2 = []
  | .ite c t e, u, h => by
    simp only [memFreeOp, Bool.and_eq_true] at h
    simp only [MOp.exec1]
    split
    · exact memFree_run t u h.1
    · exact memFree_run e u h.2
  | .load .., _, h => by simp [memFreeOp] at h
  | .store .., _, h => by simp [memFreeOp] at h
  | .setReg .., _, _ => rfl
  | .setFlags .., _, _ => rfl
  | .setPc .., _, _ => rfl
  | .branch .., _, _ => by simp [MOp.exec1, MOp.step]
  | .guard .., _, _ => by simp [MOp.exec1, MOp.step]
  | .opaque .., _, _ => by simp [MOp.exec1, MOp.step]
  | .sys .., _, _ => rfl

private theorem memFree_run : ∀ (ops : List Armv7em.Lower.Op)
    (u : MState 32 Armv7em.Lower.Reg Armv7em.Lower.Aux),
    memFreeList ops = true → (MOp.run Armv7em.Lower.sem ops u).2 = []
  | [], _, _ => rfl
  | op :: ops, u, h => by
    simp only [memFreeList, Bool.and_eq_true] at h
    have h1 := memFree_exec1 op u h.1
    simp only [MOp.run, seqR]
    rcases hx : MOp.exec1 Armv7em.Lower.sem u op with ⟨o, es⟩
    rw [hx] at h1
    cases o with
    | fault => exact h1
    | trap => exact h1
    | ok v => simp [memFree_run ops v h.2]; exact h1
end

private theorem shared_memFree :
    [0x1000#32, 0x1004#32, 0x1008#32, 0x100c#32].all (fun pc =>
      match codeL.instr pc with
      | none => false
      | some i => (L.lower i).any memFreeList) = true := by
  decide +kernel

private theorem no_mem_events_shared {s : Armv7em.State} {i : Armv7em.Instr}
    {ops : List Armv7em.Lower.Op}
    (ht : TraceInv s) (hout : ¬ (unionD M gs).mem s.pc)
    (hi : codeL.instr s.pc = some i) (hl : L.lower i = some ops) :
    (MOp.run Armv7em.Lower.sem ops (Armv7em.Lower.view s)).2 = [] := by
  have hmem : s.pc ∈ [0x1000#32, 0x1004#32, 0x1008#32, 0x100c#32] := by
    rcases ht.2 with h | ⟨h | h | h, _⟩ | h | ⟨h | h | h, _⟩ | h | h | h
    · simp [h]
    · exact absurd (by rw [h]; decide) hout
    · exact absurd (by rw [h]; decide) hout
    · exact absurd (by rw [h]; decide) hout
    · simp [h]
    · exact absurd (by rw [h]; decide) hout
    · exact absurd (by rw [h]; decide) hout
    · exact absurd (by rw [h]; decide) hout
    · simp [h]
    · simp [h]
    · rw [h, fetchL_1030] at hi; cases hi
  have hall := List.all_eq_true.mp shared_memFree s.pc hmem
  rw [hi] at hall
  simp only [hl, Option.any_some] at hall
  exact memFree_run ops (Armv7em.Lower.view s) hall

/-! ## Main whole-program two-region refinement theorem on ARMv7E-M (Thumb-2) -/

/-- **Two-region Thumb-2 whole-program total refinement** via `ReplaceMixedThumb.refineMM_step`. -/
theorem thumb_multi_refine {s0 r0 : Armv7em.State}
    (hrun : s0.halted = false) (hpc : s0.pc = 0x1000#32) (hit : s0.itState = 0#8)
    (ag0 : AgM L Z s0 r0) :
    Core.TotalRefine (Armv7em.Step .base codeL (Shared.Perm.top 32))
      (Armv7em.Step .base codeR (Shared.Perm.top 32))
      (Armv7em.InD P) (Armv7em.InD P) (InvMM M () codeL codeR P s0 Z gs) s0 r0 := by
  have ⟨hsafe, hterm⟩ :=
    NoCompiler.Rel.ReplaceMixedThumb.safe_term_of_exec codeL_lowered (trace_exec hrun hpc hit)
  refine NoCompiler.Rel.ReplaceMixedThumb.refineMM_step codeL_lowered codeR_lowered
    ?_ ?_ ?_ ag0 hsafe hterm ?_ ?_ ?_
  · -- Disjointness of `D1` and `D2`
    intro g hg h hh
    simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg hh
    rcases hg with rfl | rfl <;> rcases hh with rfl | rfl
    · exact .inl rfl
    · exact .inr fun pc h1 h2 => by
        change Shared.Dom.mem [(0x1010#32, 16)] pc at h1
        change Shared.Dom.mem [(0x1020#32, 16)] pc at h2
        rw [mem_range_iff (by decide)] at h1 h2
        simp only [BitVec.toNat_ofNat] at h1 h2; omega
    · exact .inr fun pc h1 h2 => by
        change Shared.Dom.mem [(0x1020#32, 16)] pc at h1
        change Shared.Dom.mem [(0x1010#32, 16)] pc at h2
        rw [mem_range_iff (by decide)] at h1 h2
        simp only [BitVec.toNat_ofNat] at h1 h2; omega
    · exact .inl rfl
  · -- Fetch equality outside `D1 ∪ D2`
    intro pc hout
    by_cases hP : P.mem pc
    · obtain ⟨k, hk, rfl⟩ := pc_of_P hP
      have hlt : k < 16 := match Nat.lt_or_ge k 16 with
        | .inl h => h
        | .inr hge => False.elim <| hout <| by
            change Shared.Dom.mem [(0x1010#32, 16), (0x1020#32, 16)] (0x1000#32 + BitVec.ofNat 32 k)
            simp only [Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
              decide_eq_true_eq]
            by_cases h32 : k < 32
            · left
              have : (0x1000#32 + BitVec.ofNat 32 k) - 0x1010#32 = BitVec.ofNat 32 (k - 16) := by
                apply BitVec.eq_of_toNat_eq; simp; omega
              rw [this]; simp; omega
            · right
              have : (0x1000#32 + BitVec.ofNat 32 k) - 0x1020#32 = BitVec.ofNat 32 (k - 32) := by
                apply BitVec.eq_of_toNat_eq; simp; omega
              rw [this]; simp; omega
      have hall : (List.range 16).all (fun j =>
          codeL.instr (0x1000#32 + BitVec.ofNat 32 j) ==
          codeR.instr (0x1000#32 + BitVec.ofNat 32 j)) = true := by decide +kernel
      exact beq_iff_eq.mp (List.all_eq_true.mp hall k (List.mem_range.mpr hlt))
    · have hge : 48 ≤ (pc - 0x1000#32).toNat := by
        simp only [P, Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
          decide_eq_true_eq] at hP
        omega
      have hLnone : codeL.fetch16 pc = none := by
        unfold Armv7em.Code.fetch16
        split
        · rfl
        · dsimp only
          change (if (pc - 0x1000#32).toNat % 2 = 0 then codeL.halfwords[(pc - 0x1000#32).toNat / 2]? else none) = none
          split
          · have hsize : codeL.halfwords.size = 24 := rfl
            exact Array.getElem?_eq_none (by omega)
          · rfl
      have hRnone : codeR.fetch16 pc = none := by
        unfold Armv7em.Code.fetch16
        split
        · rfl
        · dsimp only
          change (if (pc - 0x1000#32).toNat % 2 = 0 then codeR.halfwords[(pc - 0x1000#32).toNat / 2]? else none) = none
          split
          · have hsize : codeR.halfwords.size = 24 := rfl
            exact Array.getElem?_eq_none (by omega)
          · rfl
      simp [Armv7em.Code.instr, Armv7em.Code.fetchRaw, hLnone, hRnone]
  · -- Sub-domains contained in `P`
    intro g hg pc hD
    simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · change Shared.Dom.mem [(0x1010#32, 16)] pc at hD
      change Shared.Dom.mem [(0x1000#32, 48)] pc
      rw [mem_range_iff (by decide)] at hD ⊢
      simp only [BitVec.toNat_ofNat] at hD ⊢; omega
    · change Shared.Dom.mem [(0x1020#32, 16)] pc at hD
      change Shared.Dom.mem [(0x1000#32, 48)] pc
      rw [mem_range_iff (by decide)] at hD ⊢
      simp only [BitVec.toNat_ofNat] at hD ⊢; omega
  · -- `CfiHyps`: only entries `0x1010` (`seg1`) and `0x1020` (`seg2`) are entered from outside
    intro g hg
    simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine ⟨atEntry_of_out M (by change ¬ D1.mem s0.pc; rw [hpc]; decide),
        fun s s' hr hIn hout hs _ hinD => ?_⟩
      have ht := traceInv_reached hpc hit hr
      have hs' := (step_iff_thumbStep codeL_lowered hIn).mp hs
      have hp' : Shared.Dom.mem [(0x1010#32, 16)] s'.pc := hinD
      rcases ht.2 with h | ⟨h | h | h, _⟩ | h | ⟨h | h | h, hlr⟩ | h | h | h
      · have hEq := Armv7em.Step.det hs' (step_bl hIn.2 ht.1 (h ▸ fetchL_1000) (by rw [h]; decide)); subst hEq
        change ((s.setReg 14 ((s.pc + 4#32) ||| 1#32)).setPc ((s.pc + 4#32) + BitVec.ofInt 32 12)).pc = 0x1010#32
        simp [h, Armv7em.State.setPc]
      · exact absurd (by change D1.mem s.pc; rw [h]; decide) hout
      · exact absurd (by change D1.mem s.pc; rw [h]; decide) hout
      · exact absurd (by change D1.mem s.pc; rw [h]; decide) hout
      · have hEq := Armv7em.Step.det hs' (step_bl hIn.2 ht.1 (h ▸ fetchL_1004) (by rw [h]; decide)); subst hEq
        simp [h, Armv7em.State.setPc] at hp'; exact absurd hp' (by decide)
      · have hEq := Armv7em.Step.det hs' (step_add_r0 hIn.2 ht.1 (h ▸ fetchL_1020)); subst hEq
        simp [h, Armv7em.State.setPc] at hp'; exact absurd hp' (by decide)
      · have hEq := Armv7em.Step.det hs' (step_add_r0 hIn.2 ht.1 (h ▸ fetchL_1024)); subst hEq
        simp [h, Armv7em.State.setPc] at hp'; exact absurd hp' (by decide)
      · have hEq := Armv7em.Step.det hs' (step_bx_lr hIn.2 ht.1 (h ▸ fetchL_1028) hlr bx_1009); subst hEq
        simp [Armv7em.State.setPc] at hp'; exact absurd hp' (by decide)
      · have hEq := Armv7em.Step.det hs' (step_add_r0 hIn.2 ht.1 (h ▸ fetchL_1008)); subst hEq
        simp [h, Armv7em.State.setPc] at hp'; exact absurd hp' (by decide)
      · have hEq := Armv7em.Step.det hs' (step_b hIn.2 ht.1 (h ▸ fetchL_100c) (by rw [h]; decide)); subst hEq
        simp [h, Armv7em.State.setPc] at hp'; exact absurd hp' (by decide)
      · have hP : P.mem s.pc := hIn.1; rw [h] at hP; exact absurd hP (by decide)
    · refine ⟨atEntry_of_out M (by change ¬ D2.mem s0.pc; rw [hpc]; decide),
        fun s s' hr hIn hout hs _ hinD => ?_⟩
      have ht := traceInv_reached hpc hit hr
      have hs' := (step_iff_thumbStep codeL_lowered hIn).mp hs
      have hp' : Shared.Dom.mem [(0x1020#32, 16)] s'.pc := hinD
      rcases ht.2 with h | ⟨h | h | h, hlr⟩ | h | ⟨h | h | h, _⟩ | h | h | h
      · have hEq := Armv7em.Step.det hs' (step_bl hIn.2 ht.1 (h ▸ fetchL_1000) (by rw [h]; decide)); subst hEq
        simp [h, Armv7em.State.setPc] at hp'; exact absurd hp' (by decide)
      · have hEq := Armv7em.Step.det hs' (step_add_r0 hIn.2 ht.1 (h ▸ fetchL_1010)); subst hEq
        simp [h, Armv7em.State.setPc] at hp'; exact absurd hp' (by decide)
      · have hEq := Armv7em.Step.det hs' (step_add_r0 hIn.2 ht.1 (h ▸ fetchL_1014)); subst hEq
        simp [h, Armv7em.State.setPc] at hp'; exact absurd hp' (by decide)
      · have hEq := Armv7em.Step.det hs' (step_bx_lr hIn.2 ht.1 (h ▸ fetchL_1018) hlr bx_1005); subst hEq
        simp [Armv7em.State.setPc] at hp'; exact absurd hp' (by decide)
      · have hEq := Armv7em.Step.det hs' (step_bl hIn.2 ht.1 (h ▸ fetchL_1004) (by rw [h]; decide)); subst hEq
        change ((s.setReg 14 ((s.pc + 4#32) ||| 1#32)).setPc ((s.pc + 4#32) + BitVec.ofInt 32 24)).pc = 0x1020#32
        simp [h, Armv7em.State.setPc]
      · exact absurd (by change D2.mem s.pc; rw [h]; decide) hout
      · exact absurd (by change D2.mem s.pc; rw [h]; decide) hout
      · exact absurd (by change D2.mem s.pc; rw [h]; decide) hout
      · have hEq := Armv7em.Step.det hs' (step_add_r0 hIn.2 ht.1 (h ▸ fetchL_1008)); subst hEq
        simp [h, Armv7em.State.setPc] at hp'; exact absurd hp' (by decide)
      · have hEq := Armv7em.Step.det hs' (step_b hIn.2 ht.1 (h ▸ fetchL_100c) (by rw [h]; decide)); subst hEq
        simp [h, Armv7em.State.setPc] at hp'; exact absurd hp' (by decide)
      · have hP : P.mem s.pc := hIn.1; rw [h] at hP; exact absurd hP (by decide)
  · -- `EntryHyps`: `itState = 0` and `lr = 0x1005` / `0x1009` at entries of `seg1` / `seg2`
    intro g hg s hr _ hpcg
    have ht := traceInv_reached hpc hit hr
    simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · change s.pc = 0x1010#32 at hpcg
      refine ⟨ht.1, ?_⟩
      rcases ht.2 with h | ⟨_, hlr⟩ | h | ⟨h | h | h, _⟩ | h | h | h <;> simp_all
    · change s.pc = 0x1020#32 at hpcg
      refine ⟨ht.1, ?_⟩
      rcases ht.2 with h | ⟨h | h | h, _⟩ | h | ⟨_, hlr⟩ | h | h | h <;> simp_all
  · -- `MissHyp`: shared instructions emit no memory read events
    intro s hr _ hout i ops hi hl e he
    have hnil := no_mem_events_shared (traceInv_reached hpc hit hr) hout hi hl
    change e ∈ (MOp.run Armv7em.Lower.sem ops (Armv7em.Lower.view s)).2 at he
    rw [hnil] at he
    cases he

/-- Corollary: terminating runs of `codeL` and `codeR` agree on all registers, flags, `pc`,
    IT state, halted flag, and all memory outside `Z`. -/
theorem thumb_multi_agree {s0 r0 s' r' : Armv7em.State}
    (hrun : s0.halted = false) (hpc : s0.pc = 0x1000#32) (hit : s0.itState = 0#8)
    (ag0 : AgM L Z s0 r0)
    (runL : Core.Run (Armv7em.Step .base codeL (Shared.Perm.top 32)) (Armv7em.InD P) s0 s')
    (runR : Core.Run (Armv7em.Step .base codeR (Shared.Perm.top 32)) (Armv7em.InD P) r0 r') :
    AgM L Z s' r' := by
  have ⟨l', runL', hinv⟩ := (thumb_multi_refine hrun hpc hit ag0).1 r' runR
  have hdet : Core.Det (Armv7em.Step .base codeL (Shared.Perm.top 32)) (Armv7em.InD P) :=
    fun _ _ _ _ h1 h2 => Armv7em.Step.det h1 h2
  have heq : l' = s' := Core.Run.det hdet runL' runL
  exact heq ▸ hinv.2.1

#print axioms thumb_multi_refine
#print axioms thumb_multi_agree

end RelTests.MixedMultiThumb
