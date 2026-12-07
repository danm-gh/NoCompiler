import NoCompiler.Rel.Replacement.Mixed.AArch64

/-!
# End-to-end two-region whole-program replacement on AArch64

Exercises `ReplaceMixedA64.refineMM_step` (which instantiates `ReplaceMixedGeneric.refineMM`
for `a64CodeMach`) on a small concrete AArch64 program with two disjoint replaced functions:

- `main` (`0x1000..0x1010`, shared):
  `bl f1; bl f2; add x0, x0, #10; b 0x1030`
- Region 1 `f1` (`0x1010..0x1020`):
  - Left:  `add x0, x0, #1; add x0, x0, #2; ret; nop` (3 steps)
  - Right: `add x0, x0, #3; ret; nop; nop` (2 steps)
- Region 2 `f2` (`0x1020..0x1030`):
  - Left:  `add x0, x0, #4; add x0, x0, #5; ret; nop` (3 steps)
  - Right: `add x0, x0, #9; ret; nop; nop` (2 steps)

The code zone `Z` covers the replaced code bytes `[0x1010, 0x1030)`. For any pair of running
states `s0, r0` at `0x1000` agreeing outside `Z` (`AgM A64.Lower.isa Z s0 r0`),
`refineMM_step` produces `Core.TotalRefine (A64.Step codeL (Shared.Perm.top 64))
(A64.Step codeR (Shared.Perm.top 64)) (A64.InD P) (A64.InD P) _ s0 r0`, from which we also
extract that the terminating states agree outside `Z`.
-/
namespace RelTests.MixedMultiA64
open NoCompiler NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace
open NoCompiler.Rel.ReplaceMixedGeneric NoCompiler.Rel.ReplaceMixedA64

/-! ## Concrete AArch64 program images (left and right) -/

def codeL : Code :=
  ⟨0x1000#64, #[
    0x94000004#32, -- 0x1000: bl +0x10  (f1 = 0x1010)
    0x94000007#32, -- 0x1004: bl +0x1c  (f2 = 0x1020)
    0x91002800#32, -- 0x1008: add x0, x0, #10
    0x14000009#32, -- 0x100c: b +0x24   (exit = 0x1030)
    0x91000400#32, -- 0x1010: add x0, x0, #1
    0x91000800#32, -- 0x1014: add x0, x0, #2
    0xd65f03c0#32, -- 0x1018: ret
    0xd503201f#32, -- 0x101c: nop
    0x91001000#32, -- 0x1020: add x0, x0, #4
    0x91001400#32, -- 0x1024: add x0, x0, #5
    0xd65f03c0#32, -- 0x1028: ret
    0xd503201f#32  -- 0x102c: nop
  ]⟩

def codeR : Code :=
  ⟨0x1000#64, #[
    0x94000004#32, -- 0x1000: bl +0x10  (f1 = 0x1010)
    0x94000007#32, -- 0x1004: bl +0x1c  (f2 = 0x1020)
    0x91002800#32, -- 0x1008: add x0, x0, #10
    0x14000009#32, -- 0x100c: b +0x24   (exit = 0x1030)
    0x91000c00#32, -- 0x1010: add x0, x0, #3
    0xd65f03c0#32, -- 0x1014: ret
    0xd503201f#32, -- 0x1018: nop
    0xd503201f#32, -- 0x101c: nop
    0x91002400#32, -- 0x1020: add x0, x0, #9
    0xd65f03c0#32, -- 0x1024: ret
    0xd503201f#32, -- 0x1028: nop
    0xd503201f#32  -- 0x102c: nop
  ]⟩

def P : Shared.Dom 64 := [(0x1000#64, 48)]
def D1 : Shared.Dom 64 := [(0x1010#64, 16)]
def D2 : Shared.Dom 64 := [(0x1020#64, 16)]

/-- Replaced code bytes zone `[0x1010, 0x1030)`. -/
def Z : Word → Prop := fun a => 0x1010 ≤ a.toNat ∧ a.toNat < 0x1030

/-! ## Decoded instruction sanity checks (kernel-checked) -/

private theorem fetchL_1000 : A64.instrAt codeL 0x1000#64 = some (.bl 0x10#64) := by decide +kernel
private theorem fetchL_1004 : A64.instrAt codeL 0x1004#64 = some (.bl 0x1c#64) := by decide +kernel
private theorem fetchL_1008 : A64.instrAt codeL 0x1008#64 = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 10#12 false) := by decide +kernel
private theorem fetchL_100c : A64.instrAt codeL 0x100c#64 = some (.b 0x24#64) := by decide +kernel
private theorem fetchL_1010 : A64.instrAt codeL 0x1010#64 = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) := by decide +kernel
private theorem fetchL_1014 : A64.instrAt codeL 0x1014#64 = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 2#12 false) := by decide +kernel
private theorem fetchL_1018 : A64.instrAt codeL 0x1018#64 = some (.ret (.gpr 30#5)) := by decide +kernel
private theorem fetchL_1020 : A64.instrAt codeL 0x1020#64 = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 4#12 false) := by decide +kernel
private theorem fetchL_1024 : A64.instrAt codeL 0x1024#64 = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 5#12 false) := by decide +kernel
private theorem fetchL_1028 : A64.instrAt codeL 0x1028#64 = some (.ret (.gpr 30#5)) := by decide +kernel
private theorem fetchL_1030 : A64.instrAt codeL 0x1030#64 = none := by decide +kernel

private theorem fetchR_1010 : A64.instrAt codeR 0x1010#64 = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 3#12 false) := by decide +kernel
private theorem fetchR_1014 : A64.instrAt codeR 0x1014#64 = some (.ret (.gpr 30#5)) := by decide +kernel
private theorem fetchR_1020 : A64.instrAt codeR 0x1020#64 = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 9#12 false) := by decide +kernel
private theorem fetchR_1024 : A64.instrAt codeR 0x1024#64 = some (.ret (.gpr 30#5)) := by decide +kernel

/-! ## Small bitvector/domain helpers -/

private theorem bv64_add_sub (a b : Word) : a + (b - a) = b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

private theorem mem_range_iff {pc base : Word} {len : Nat}
    (hno : base.toNat + len < 2 ^ 64) :
    Shared.Dom.mem [(base, len)] pc ↔ base.toNat ≤ pc.toNat ∧ pc.toNat < base.toNat + len := by
  simp only [Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq,
    BitVec.toNat_sub]
  have hp := pc.isLt
  omega

private theorem pc_of_P {pc : Word} (h : P.mem pc) :
    ∃ k < 48, pc = 0x1000#64 + BitVec.ofNat 64 k := by
  simp only [P, Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
    decide_eq_true_eq] at h
  refine ⟨(pc - 0x1000#64).toNat, h, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, bv64_add_sub]

/-! ## `CodeLowered` for both images -/

private def checkCodeAt (c : Code) (pc : Word) : Bool :=
  (A64.extAt c pc).isNone &&
  (A64.instrAt c pc != some (.system false 0#16)) &&
  match A64.instrAt c pc with
  | none => true
  | some i => lowerOk A64.Lower.isa i

private theorem checkCodeAt_ok {c : Code} {pc : Word} (h : checkCodeAt c pc = true) :
    A64.extAt c pc = none ∧
    A64.instrAt c pc ≠ some (.system false 0#16) ∧
    ∀ i, A64.instrAt c pc = some i → lowerOk A64.Lower.isa i = true := by
  simp only [checkCodeAt, Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq] at h
  refine ⟨h.1.1, h.1.2, fun i hi => ?_⟩
  rw [hi] at h
  exact h.2

private theorem codeL_check_all :
    (List.range 48).all (fun k => checkCodeAt codeL (0x1000#64 + BitVec.ofNat 64 k)) = true := by
  decide +kernel

private theorem codeR_check_all :
    (List.range 48).all (fun k => checkCodeAt codeR (0x1000#64 + BitVec.ofNat 64 k)) = true := by
  decide +kernel

theorem codeL_lowered : CodeLowered codeL P := by
  intro pc hP
  obtain ⟨k, hk, rfl⟩ := pc_of_P hP
  exact checkCodeAt_ok (List.all_eq_true.mp codeL_check_all k (List.mem_range.mpr hk))

theorem codeR_lowered : CodeLowered codeR P := by
  intro pc hP
  obtain ⟨k, hk, rfl⟩ := pc_of_P hP
  exact checkCodeAt_ok (List.all_eq_true.mp codeR_check_all k (List.mem_range.mpr hk))

/-! ## Helpers: step determinism, `AgM` preservation, and instruction evaluation -/

private theorem a64_step_det {c : Code} (hlow : CodeLowered c P) {s t1 t2 : Arm64.State}
    (hs : A64.InD P s)
    (h1 : A64.Step c (Shared.Perm.top 64) s t1)
    (h2 : A64.Step c (Shared.Perm.top 64) s t2) : t1 = t2 :=
  a64CodeMach.step_det () c (fun _ => True) s t1 t2 trivial
    ((step_iff_a64Step hlow hs).mpr h1) ((step_iff_a64Step hlow hs).mpr h2)

private theorem agm_x0_eq {s t : Arm64.State} (ag : AgM A64.Lower.isa Z s t) :
    s.readReg64 (.gpr 0#5) = t.readReg64 (.gpr 0#5) := by
  have h := ag.reg (.gpr 0#5) rfl
  simpa [A64.Lower.isa, A64.Lower.view, Arm64.State.readReg64] using h

private theorem agm_lr_eq {s t : Arm64.State} (ag : AgM A64.Lower.isa Z s t) :
    s.readReg64 (.gpr 30#5) = t.readReg64 (.gpr 30#5) := by
  have h := ag.reg (.gpr 30#5) rfl
  simpa [A64.Lower.isa, A64.Lower.view, Arm64.State.readReg64] using h

private theorem agm_writeReg64_x0 {s t : Arm64.State} {v : Word}
    (ag : AgM A64.Lower.isa Z s t) :
    AgM A64.Lower.isa Z (s.writeReg64 (.gpr 0#5) v) (t.writeReg64 (.gpr 0#5) v) where
  reg slot _ := by
    cases slot with
    | gpr i =>
      by_cases hi : i = 0#5
      · subst hi
        simp [A64.Lower.isa, A64.Lower.view, Arm64.State.writeReg64, Arm64.RegFile.write, Arm64.RegFile.read]
      · have h := ag.reg (.gpr i) rfl
        simpa [A64.Lower.isa, A64.Lower.view, Arm64.State.writeReg64, Arm64.RegFile.write, Arm64.RegFile.read, hi] using h
    | sp => exact ag.reg .sp rfl
    | scratch => exact ag.reg .scratch rfl
    | pairSecond => exact ag.reg .pairSecond rfl
    | addressTemp => exact ag.reg .addressTemp rfl
  flag := ag.flag
  pc := ag.pc
  aux := by simpa [A64.Lower.isa, A64.Lower.view, Arm64.State.writeReg64] using ag.aux
  mem := ag.mem

private theorem agm_setPC {s t : Arm64.State} {p : Word}
    (ag : AgM A64.Lower.isa Z s t) :
    AgM A64.Lower.isa Z (s.setPC p) (t.setPC p) where
  reg := ag.reg
  flag := ag.flag
  pc := rfl
  aux := by simpa [A64.Lower.isa, A64.Lower.view, Arm64.State.setPC] using ag.aux
  mem := ag.mem

private theorem exec_add_x0 (s : Arm64.State) (k : BitVec 12) :
    A64.exec (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) k false) s =
      (s.writeReg64 (.gpr 0#5) (s.readReg64 (.gpr 0#5) + k.zeroExtend 64)).setPC (s.pc + 4#64) := by
  simp only [A64.exec, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.AddWithCarry64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, BitVec.zeroExtend]
  simp only [show ((0#5 == 31#5) = false) from rfl, Bool.false_eq_true, ↓reduceIte]
  congr 1; congr 1
  apply BitVec.eq_of_toNat_eq
  have hx := (s.regs.read 0#5).isLt
  have hk := k.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : k.toNat % 2 ^ 65 = k.toNat := Nat.mod_eq_of_lt (by omega)
  have h2 : (s.regs.read 0#5).toNat % 2 ^ 65 = (s.regs.read 0#5).toNat := Nat.mod_eq_of_lt (by omega)
  have h3 : k.toNat % 2 ^ 64 = k.toNat := Nat.mod_eq_of_lt (by omega)
  rw [h3, h1, h2, Nat.mod_eq_of_lt (by omega : k.toNat + (s.regs.read 0#5).toNat < 2 ^ 65),
    Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k.toNat + (s.regs.read 0#5).toNat < 2 ^ 65),
    Nat.add_comm]

private theorem exec_ret_lr (s : Arm64.State) :
    A64.exec (.ret (.gpr 30#5)) s = s.setPC (s.readReg64 (.gpr 30#5)) := by
  simp [A64.exec, Arm64.execInstWithSvc, Arm64.State.setPC]

private theorem exec_bl (s : Arm64.State) (off : BitVec 64) :
    A64.exec (.bl off) s =
      (s.writeReg64 (.gpr 30#5) (s.pc + 4#64)).setPC (s.pc + off) := by
  simp [A64.exec, Arm64.execInstWithSvc, Arm64.State.writeReg64, Arm64.State.setPC]

private theorem exec_b (s : Arm64.State) (off : BitVec 64) :
    A64.exec (.b off) s = s.setPC (s.pc + off) := by
  simp [A64.exec, Arm64.execInstWithSvc, Arm64.State.setPC]

private theorem step_add_x0 {c : Code} {s : Arm64.State} {k : BitVec 12}
    (hrun : s.status = .Running)
    (hi : A64.instrAt c s.pc = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) k false)) :
    A64.Step c (Shared.Perm.top 64) s
      ((s.writeReg64 (.gpr 0#5) (s.readReg64 (.gpr 0#5) + k.zeroExtend 64)).setPC (s.pc + 4#64)) := by
  rw [← exec_add_x0]
  exact .exec hrun hi trivial (by rw [exec_add_x0]; exact hrun)

private theorem step_ret_lr {c : Code} {s : Arm64.State}
    (hrun : s.status = .Running)
    (hi : A64.instrAt c s.pc = some (.ret (.gpr 30#5))) :
    A64.Step c (Shared.Perm.top 64) s (s.setPC (s.readReg64 (.gpr 30#5))) := by
  rw [← exec_ret_lr]
  exact .exec hrun hi trivial (by rw [exec_ret_lr]; exact hrun)

private theorem step_bl {c : Code} {s : Arm64.State} {off : BitVec 64}
    (hrun : s.status = .Running)
    (hi : A64.instrAt c s.pc = some (.bl off)) :
    A64.Step c (Shared.Perm.top 64) s
      ((s.writeReg64 (.gpr 30#5) (s.pc + 4#64)).setPC (s.pc + off)) := by
  rw [← exec_bl]
  exact .exec hrun hi trivial (by rw [exec_bl]; exact hrun)

private theorem step_b {c : Code} {s : Arm64.State} {off : BitVec 64}
    (hrun : s.status = .Running)
    (hi : A64.instrAt c s.pc = some (.b off)) :
    A64.Step c (Shared.Perm.top 64) s (s.setPC (s.pc + off)) := by
  rw [← exec_b]
  exact .exec hrun hi trivial (by rw [exec_b]; exact hrun)

private theorem readReg64_writeReg64_other (s : Arm64.State) (v : Word) :
    (s.writeReg64 (.gpr 0#5) v).readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by
  simp [Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]

private theorem writeReg64_x0_twice (s : Arm64.State) (v1 v2 : Word) :
    (s.writeReg64 (.gpr 0#5) v1).writeReg64 (.gpr 0#5) v2 = s.writeReg64 (.gpr 0#5) v2 := by
  cases s
  simp only [Arm64.State.writeReg64, Arm64.RegFile.write,
    show ((0#5 == 31#5) = false) from rfl, Bool.false_eq_true, ↓reduceIte]
  congr 1; congr 1; funext i
  by_cases hi : i = 0#5 <;> simp [hi]

/-! ## Segment 1 (`f1` at `0x1010`, returns to `0x1004`) -/

private theorem f1_matchL {l l' : Arm64.State}
    (hrun : l.status = .Running) (hpc : l.pc = 0x1010#64)
    (hlr : l.readReg64 (.gpr 30#5) = 0x1004#64)
    (run : Core.Run (A64.Step codeL (Shared.Perm.top 64)) (A64.InD D1) l l') :
    l' = (l.writeReg64 (.gpr 0#5) (l.readReg64 (.gpr 0#5) + 3#64)).setPC 0x1004#64 := by
  have h1 := step_add_x0 (c := codeL) hrun (hpc ▸ fetchL_1010)
  have hD0 : A64.InD D1 l := ⟨by rw [hpc]; decide, hrun⟩
  have hP0 : A64.InD P l := ⟨by rw [hpc]; decide, hrun⟩
  cases run with
  | done hnot => exact absurd hD0 hnot
  | step _ hs1 run1 =>
    have e1 := a64_step_det codeL_lowered hP0 hs1 h1; subst e1
    let s1 := (l.writeReg64 (.gpr 0#5) (l.readReg64 (.gpr 0#5) + (1#12).zeroExtend 64)).setPC (l.pc + 4#64)
    have hpc1 : s1.pc = 0x1014#64 := by simp [s1, Arm64.State.setPC, hpc]
    have hrun1 : s1.status = .Running := hrun
    have h2 := step_add_x0 (c := codeL) hrun1 (hpc1 ▸ fetchL_1014)
    have hD1 : A64.InD D1 s1 := ⟨by rw [hpc1]; decide, hrun1⟩
    have hP1 : A64.InD P s1 := ⟨by rw [hpc1]; decide, hrun1⟩
    cases run1 with
    | done hnot => exact absurd hD1 hnot
    | step _ hs2 run2 =>
      have e2 := a64_step_det codeL_lowered hP1 hs2 h2; subst e2
      let s2 := (s1.writeReg64 (.gpr 0#5) (s1.readReg64 (.gpr 0#5) + (2#12).zeroExtend 64)).setPC (s1.pc + 4#64)
      have hpc2 : s2.pc = 0x1018#64 := by simp [s2, Arm64.State.setPC, hpc1]
      have hrun2 : s2.status = .Running := hrun
      have h3 := step_ret_lr (c := codeL) hrun2 (hpc2 ▸ fetchL_1018)
      have hD2 : A64.InD D1 s2 := ⟨by rw [hpc2]; decide, hrun2⟩
      have hP2 : A64.InD P s2 := ⟨by rw [hpc2]; decide, hrun2⟩
      cases run2 with
      | done hnot => exact absurd hD2 hnot
      | step _ hs3 run3 =>
        have e3 := a64_step_det codeL_lowered hP2 hs3 h3; subst e3
        have hlr2 : s2.readReg64 (.gpr 30#5) = 0x1004#64 := by
          change ((s1.writeReg64 (.gpr 0#5) _).setPC _).readReg64 (.gpr 30#5) = 0x1004#64
          have hlr1 : s1.readReg64 (.gpr 30#5) = 0x1004#64 :=
            (readReg64_writeReg64_other l _).trans hlr
          exact (readReg64_writeReg64_other s1 _).trans hlr1
        have hout : ¬ A64.InD D1 (s2.setPC (s2.readReg64 (.gpr 30#5))) := by
          intro h; have hp := h.1; simp [Arm64.State.setPC, hlr2] at hp; exact absurd hp (by decide)
        cases run3 with
        | step hIn _ _ => exact absurd hIn hout
        | done _ =>
          have hx0 : s1.readReg64 (.gpr 0#5) = l.readReg64 (.gpr 0#5) + 1#64 := by
            simp [s1, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
              Arm64.RegFile.write, Arm64.RegFile.read]
          rw [hlr2]
          change ((s1.writeReg64 (.gpr 0#5) (s1.readReg64 (.gpr 0#5) + (2#12).zeroExtend 64)).setPC _).setPC _ = _
          rw [hx0]
          have hsum : l.readReg64 (.gpr 0#5) + 1#64 + (2#12).zeroExtend 64 = l.readReg64 (.gpr 0#5) + 3#64 := by
            rw [show (2#12).zeroExtend 64 = 2#64 from rfl, BitVec.add_assoc]; rfl
          rw [hsum]
          have hset : ((s1.writeReg64 (.gpr 0#5) (l.readReg64 (.gpr 0#5) + 3#64)).setPC (s1.pc + 4#64)).setPC 0x1004#64 =
              (s1.writeReg64 (.gpr 0#5) (l.readReg64 (.gpr 0#5) + 3#64)).setPC 0x1004#64 := rfl
          rw [hset]
          have hsw : (s1.writeReg64 (.gpr 0#5) (l.readReg64 (.gpr 0#5) + 3#64)).setPC 0x1004#64 =
              (((l.writeReg64 (.gpr 0#5) _).writeReg64 (.gpr 0#5) (l.readReg64 (.gpr 0#5) + 3#64)).setPC 0x1004#64) := rfl
          rw [hsw, writeReg64_x0_twice]

private theorem f1_runR {r : Arm64.State}
    (hrun : r.status = .Running) (hpc : r.pc = 0x1010#64)
    (hlr : r.readReg64 (.gpr 30#5) = 0x1004#64) :
    Core.Run (A64.Step codeR (Shared.Perm.top 64)) (A64.InD D1) r
      ((r.writeReg64 (.gpr 0#5) (r.readReg64 (.gpr 0#5) + 3#64)).setPC 0x1004#64) := by
  have h1 := step_add_x0 (c := codeR) hrun (hpc ▸ fetchR_1010)
  have hD0 : A64.InD D1 r := ⟨by rw [hpc]; decide, hrun⟩
  let s1 := (r.writeReg64 (.gpr 0#5) (r.readReg64 (.gpr 0#5) + (3#12).zeroExtend 64)).setPC (r.pc + 4#64)
  have hpc1 : s1.pc = 0x1014#64 := by simp [s1, Arm64.State.setPC, hpc]
  have hrun1 : s1.status = .Running := hrun
  have h2 := step_ret_lr (c := codeR) hrun1 (hpc1 ▸ fetchR_1014)
  have hD1 : A64.InD D1 s1 := ⟨by rw [hpc1]; decide, hrun1⟩
  have hlr1 : s1.readReg64 (.gpr 30#5) = 0x1004#64 :=
    (readReg64_writeReg64_other r _).trans hlr
  have hfin : s1.setPC (s1.readReg64 (.gpr 30#5)) =
      (r.writeReg64 (.gpr 0#5) (r.readReg64 (.gpr 0#5) + 3#64)).setPC 0x1004#64 := by
    rw [hlr1]; rfl
  rw [hfin] at h2
  have hout : ¬ A64.InD D1 ((r.writeReg64 (.gpr 0#5) (r.readReg64 (.gpr 0#5) + 3#64)).setPC 0x1004#64) := by
    intro h; exact absurd h.1 (by simp [Arm64.State.setPC]; decide)
  exact .step hD0 h1 (.step hD1 h2 (.done hout))

def seg1 : Seg a64CodeMach () codeL codeR Z :=
  segOfA64Step codeL_lowered codeR_lowered D1 0x1010#64 (fun s => s.readReg64 (.gpr 30#5) = 0x1004#64)
    (fun pc h => by
      rw [show D1 = [(0x1010#64, 16)] from rfl, mem_range_iff (by decide)] at h
      rw [show P = [(0x1000#64, 48)] from rfl, mem_range_iff (by decide)]
      simp only [BitVec.toNat_ofNat] at h ⊢; omega)
    (fun l r hl hpc hpre ag l' run => by
      have hl' := f1_matchL hl hpc hpre run
      have hr_run : r.status = .Running := (live_ag ag).mp hl
      have hr_pc : r.pc = 0x1010#64 := (agm_pc ag).symm.trans hpc
      have hr_lr : r.readReg64 (.gpr 30#5) = 0x1004#64 := (agm_lr_eq ag).symm.trans hpre
      refine ⟨_, f1_runR hr_run hr_pc hr_lr, ?_⟩
      rw [hl', agm_x0_eq ag]
      exact agm_setPC (agm_writeReg64_x0 ag))

/-! ## Segment 2 (`f2` at `0x1020`, returns to `0x1008`) -/

private theorem f2_matchL {l l' : Arm64.State}
    (hrun : l.status = .Running) (hpc : l.pc = 0x1020#64)
    (hlr : l.readReg64 (.gpr 30#5) = 0x1008#64)
    (run : Core.Run (A64.Step codeL (Shared.Perm.top 64)) (A64.InD D2) l l') :
    l' = (l.writeReg64 (.gpr 0#5) (l.readReg64 (.gpr 0#5) + 9#64)).setPC 0x1008#64 := by
  have h1 := step_add_x0 (c := codeL) hrun (hpc ▸ fetchL_1020)
  have hD0 : A64.InD D2 l := ⟨by rw [hpc]; decide, hrun⟩
  have hP0 : A64.InD P l := ⟨by rw [hpc]; decide, hrun⟩
  cases run with
  | done hnot => exact absurd hD0 hnot
  | step _ hs1 run1 =>
    have e1 := a64_step_det codeL_lowered hP0 hs1 h1; subst e1
    let s1 := (l.writeReg64 (.gpr 0#5) (l.readReg64 (.gpr 0#5) + (4#12).zeroExtend 64)).setPC (l.pc + 4#64)
    have hpc1 : s1.pc = 0x1024#64 := by simp [s1, Arm64.State.setPC, hpc]
    have hrun1 : s1.status = .Running := hrun
    have h2 := step_add_x0 (c := codeL) hrun1 (hpc1 ▸ fetchL_1024)
    have hD1 : A64.InD D2 s1 := ⟨by rw [hpc1]; decide, hrun1⟩
    have hP1 : A64.InD P s1 := ⟨by rw [hpc1]; decide, hrun1⟩
    cases run1 with
    | done hnot => exact absurd hD1 hnot
    | step _ hs2 run2 =>
      have e2 := a64_step_det codeL_lowered hP1 hs2 h2; subst e2
      let s2 := (s1.writeReg64 (.gpr 0#5) (s1.readReg64 (.gpr 0#5) + (5#12).zeroExtend 64)).setPC (s1.pc + 4#64)
      have hpc2 : s2.pc = 0x1028#64 := by simp [s2, Arm64.State.setPC, hpc1]
      have hrun2 : s2.status = .Running := hrun
      have h3 := step_ret_lr (c := codeL) hrun2 (hpc2 ▸ fetchL_1028)
      have hD2 : A64.InD D2 s2 := ⟨by rw [hpc2]; decide, hrun2⟩
      have hP2 : A64.InD P s2 := ⟨by rw [hpc2]; decide, hrun2⟩
      cases run2 with
      | done hnot => exact absurd hD2 hnot
      | step _ hs3 run3 =>
        have e3 := a64_step_det codeL_lowered hP2 hs3 h3; subst e3
        have hlr2 : s2.readReg64 (.gpr 30#5) = 0x1008#64 := by
          change ((s1.writeReg64 (.gpr 0#5) _).setPC _).readReg64 (.gpr 30#5) = 0x1008#64
          have hlr1 : s1.readReg64 (.gpr 30#5) = 0x1008#64 :=
            (readReg64_writeReg64_other l _).trans hlr
          exact (readReg64_writeReg64_other s1 _).trans hlr1
        have hout : ¬ A64.InD D2 (s2.setPC (s2.readReg64 (.gpr 30#5))) := by
          intro h; have hp := h.1; simp [Arm64.State.setPC, hlr2] at hp; exact absurd hp (by decide)
        cases run3 with
        | step hIn _ _ => exact absurd hIn hout
        | done _ =>
          have hx0 : s1.readReg64 (.gpr 0#5) = l.readReg64 (.gpr 0#5) + 4#64 := by
            simp [s1, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
              Arm64.RegFile.write, Arm64.RegFile.read]
          rw [hlr2]
          change ((s1.writeReg64 (.gpr 0#5) (s1.readReg64 (.gpr 0#5) + (5#12).zeroExtend 64)).setPC _).setPC _ = _
          rw [hx0]
          have hsum : l.readReg64 (.gpr 0#5) + 4#64 + (5#12).zeroExtend 64 = l.readReg64 (.gpr 0#5) + 9#64 := by
            rw [show (5#12).zeroExtend 64 = 5#64 from rfl, BitVec.add_assoc]; rfl
          rw [hsum]
          have hset : ((s1.writeReg64 (.gpr 0#5) (l.readReg64 (.gpr 0#5) + 9#64)).setPC (s1.pc + 4#64)).setPC 0x1008#64 =
              (s1.writeReg64 (.gpr 0#5) (l.readReg64 (.gpr 0#5) + 9#64)).setPC 0x1008#64 := rfl
          rw [hset]
          have hsw : (s1.writeReg64 (.gpr 0#5) (l.readReg64 (.gpr 0#5) + 9#64)).setPC 0x1008#64 =
              (((l.writeReg64 (.gpr 0#5) _).writeReg64 (.gpr 0#5) (l.readReg64 (.gpr 0#5) + 9#64)).setPC 0x1008#64) := rfl
          rw [hsw, writeReg64_x0_twice]

private theorem f2_runR {r : Arm64.State}
    (hrun : r.status = .Running) (hpc : r.pc = 0x1020#64)
    (hlr : r.readReg64 (.gpr 30#5) = 0x1008#64) :
    Core.Run (A64.Step codeR (Shared.Perm.top 64)) (A64.InD D2) r
      ((r.writeReg64 (.gpr 0#5) (r.readReg64 (.gpr 0#5) + 9#64)).setPC 0x1008#64) := by
  have h1 := step_add_x0 (c := codeR) hrun (hpc ▸ fetchR_1020)
  have hD0 : A64.InD D2 r := ⟨by rw [hpc]; decide, hrun⟩
  let s1 := (r.writeReg64 (.gpr 0#5) (r.readReg64 (.gpr 0#5) + (9#12).zeroExtend 64)).setPC (r.pc + 4#64)
  have hpc1 : s1.pc = 0x1024#64 := by simp [s1, Arm64.State.setPC, hpc]
  have hrun1 : s1.status = .Running := hrun
  have h2 := step_ret_lr (c := codeR) hrun1 (hpc1 ▸ fetchR_1024)
  have hD1 : A64.InD D2 s1 := ⟨by rw [hpc1]; decide, hrun1⟩
  have hlr1 : s1.readReg64 (.gpr 30#5) = 0x1008#64 :=
    (readReg64_writeReg64_other r _).trans hlr
  have hfin : s1.setPC (s1.readReg64 (.gpr 30#5)) =
      (r.writeReg64 (.gpr 0#5) (r.readReg64 (.gpr 0#5) + 9#64)).setPC 0x1008#64 := by
    rw [hlr1]; rfl
  rw [hfin] at h2
  have hout : ¬ A64.InD D2 ((r.writeReg64 (.gpr 0#5) (r.readReg64 (.gpr 0#5) + 9#64)).setPC 0x1008#64) := by
    intro h; exact absurd h.1 (by simp [Arm64.State.setPC]; decide)
  exact .step hD0 h1 (.step hD1 h2 (.done hout))

def seg2 : Seg a64CodeMach () codeL codeR Z :=
  segOfA64Step codeL_lowered codeR_lowered D2 0x1020#64 (fun s => s.readReg64 (.gpr 30#5) = 0x1008#64)
    (fun pc h => by
      rw [show D2 = [(0x1020#64, 16)] from rfl, mem_range_iff (by decide)] at h
      rw [show P = [(0x1000#64, 48)] from rfl, mem_range_iff (by decide)]
      simp only [BitVec.toNat_ofNat] at h ⊢; omega)
    (fun l r hl hpc hpre ag l' run => by
      have hl' := f2_matchL hl hpc hpre run
      have hr_run : r.status = .Running := (live_ag ag).mp hl
      have hr_pc : r.pc = 0x1020#64 := (agm_pc ag).symm.trans hpc
      have hr_lr : r.readReg64 (.gpr 30#5) = 0x1008#64 := (agm_lr_eq ag).symm.trans hpre
      refine ⟨_, f2_runR hr_run hr_pc hr_lr, ?_⟩
      rw [hl', agm_x0_eq ag]
      exact agm_setPC (agm_writeReg64_x0 ag))

def gs : List (Seg a64CodeMach () codeL codeR Z) := [seg1, seg2]

/-! ## Whole-program trace of `codeL` (safety, termination, CFI, entry, miss) -/

private theorem trace_exec {s0 : Arm64.State} (hrun : s0.status = .Running) (hpc : s0.pc = 0x1000#64) :
    A64.Exec codeL (Shared.Perm.top 64) P (fun s => s.pc = 0x1030#64) s0 := by
  have stepR : ∀ {u v : Arm64.State} {Q : Arm64.State → Prop},
      A64.InD P u → A64.Step codeL (Shared.Perm.top 64) u v →
      Core.Reach (A64.Step codeL (Shared.Perm.top 64)) (A64.InD P) Q v →
      Core.Reach (A64.Step codeL (Shared.Perm.top 64)) (A64.InD P) Q u :=
    fun hIn hs hk => .step hIn ⟨_, hs⟩ (fun _ h => a64_step_det codeL_lowered hIn h hs ▸ hk)
  have h1 : A64.Step codeL (Shared.Perm.top 64) s0 ((s0.writeReg64 (.gpr 30#5) 0x1004#64).setPC 0x1010#64) := by
    have := step_bl (c := codeL) (off := 0x10#64) hrun (hpc ▸ fetchL_1000)
    simpa [hpc] using this
  let s1 := (s0.writeReg64 (.gpr 30#5) 0x1004#64).setPC 0x1010#64
  have hr1 : s1.status = .Running := hrun
  have h2 : A64.Step codeL (Shared.Perm.top 64) s1 ((s1.writeReg64 (.gpr 0#5) (s1.readReg64 (.gpr 0#5) + 1#64)).setPC 0x1014#64) := by
    have := step_add_x0 (c := codeL) (k := 1#12) hr1 (by simp [s1, Arm64.State.setPC, fetchL_1010])
    simpa [s1, Arm64.State.setPC] using this
  let s2 := (s1.writeReg64 (.gpr 0#5) (s1.readReg64 (.gpr 0#5) + 1#64)).setPC 0x1014#64
  have hr2 : s2.status = .Running := hr1
  have h3 : A64.Step codeL (Shared.Perm.top 64) s2 ((s2.writeReg64 (.gpr 0#5) (s2.readReg64 (.gpr 0#5) + 2#64)).setPC 0x1018#64) := by
    have := step_add_x0 (c := codeL) (k := 2#12) hr2 (by simp [s2, Arm64.State.setPC, fetchL_1014])
    simpa [s2, Arm64.State.setPC] using this
  let s3 := (s2.writeReg64 (.gpr 0#5) (s2.readReg64 (.gpr 0#5) + 2#64)).setPC 0x1018#64
  have hr3 : s3.status = .Running := hr2
  have hlr3 : s3.readReg64 (.gpr 30#5) = 0x1004#64 := by
    simp [s3, s2, s1, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
      Arm64.RegFile.write, Arm64.RegFile.read]
  have h4 : A64.Step codeL (Shared.Perm.top 64) s3 (s3.setPC 0x1004#64) := by
    have := step_ret_lr (c := codeL) hr3 (by simp [s3, Arm64.State.setPC, fetchL_1018])
    simpa [hlr3] using this
  let s4 := s3.setPC 0x1004#64
  have hr4 : s4.status = .Running := hr3
  have h5 : A64.Step codeL (Shared.Perm.top 64) s4 ((s4.writeReg64 (.gpr 30#5) 0x1008#64).setPC 0x1020#64) := by
    have := step_bl (c := codeL) (off := 0x1c#64) hr4 (by simp [s4, Arm64.State.setPC, fetchL_1004])
    simpa [s4, Arm64.State.setPC] using this
  let s5 := (s4.writeReg64 (.gpr 30#5) 0x1008#64).setPC 0x1020#64
  have hr5 : s5.status = .Running := hr4
  have h6 : A64.Step codeL (Shared.Perm.top 64) s5 ((s5.writeReg64 (.gpr 0#5) (s5.readReg64 (.gpr 0#5) + 4#64)).setPC 0x1024#64) := by
    have := step_add_x0 (c := codeL) (k := 4#12) hr5 (by simp [s5, Arm64.State.setPC, fetchL_1020])
    simpa [s5, Arm64.State.setPC] using this
  let s6 := (s5.writeReg64 (.gpr 0#5) (s5.readReg64 (.gpr 0#5) + 4#64)).setPC 0x1024#64
  have hr6 : s6.status = .Running := hr5
  have h7 : A64.Step codeL (Shared.Perm.top 64) s6 ((s6.writeReg64 (.gpr 0#5) (s6.readReg64 (.gpr 0#5) + 5#64)).setPC 0x1028#64) := by
    have := step_add_x0 (c := codeL) (k := 5#12) hr6 (by simp [s6, Arm64.State.setPC, fetchL_1024])
    simpa [s6, Arm64.State.setPC] using this
  let s7 := (s6.writeReg64 (.gpr 0#5) (s6.readReg64 (.gpr 0#5) + 5#64)).setPC 0x1028#64
  have hr7 : s7.status = .Running := hr6
  have hlr7 : s7.readReg64 (.gpr 30#5) = 0x1008#64 := by
    simp [s7, s6, s5, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
      Arm64.RegFile.write, Arm64.RegFile.read]
  have h8 : A64.Step codeL (Shared.Perm.top 64) s7 (s7.setPC 0x1008#64) := by
    have := step_ret_lr (c := codeL) hr7 (by simp [s7, Arm64.State.setPC, fetchL_1028])
    simpa [hlr7] using this
  let s8 := s7.setPC 0x1008#64
  have hr8 : s8.status = .Running := hr7
  have h9 : A64.Step codeL (Shared.Perm.top 64) s8 ((s8.writeReg64 (.gpr 0#5) (s8.readReg64 (.gpr 0#5) + 10#64)).setPC 0x100c#64) := by
    have := step_add_x0 (c := codeL) (k := 10#12) hr8 (by simp [s8, Arm64.State.setPC, fetchL_1008])
    simpa [s8, Arm64.State.setPC] using this
  let s9 := (s8.writeReg64 (.gpr 0#5) (s8.readReg64 (.gpr 0#5) + 10#64)).setPC 0x100c#64
  have hr9 : s9.status = .Running := hr8
  have h10 : A64.Step codeL (Shared.Perm.top 64) s9 (s9.setPC 0x1030#64) := by
    have := step_b (c := codeL) (off := 0x24#64) hr9 (by simp [s9, Arm64.State.setPC, fetchL_100c])
    simpa [s9, Arm64.State.setPC] using this
  refine stepR ⟨by rw [hpc]; decide, hrun⟩ h1
    (stepR ⟨by simp [Arm64.State.setPC]; decide, hr1⟩ h2
    (stepR ⟨by simp [Arm64.State.setPC]; decide, hr2⟩ h3
    (stepR ⟨by simp [Arm64.State.setPC]; decide, hr3⟩ h4
    (stepR ⟨by simp [Arm64.State.setPC]; decide, hr4⟩ h5
    (stepR ⟨by simp [Arm64.State.setPC]; decide, hr5⟩ h6
    (stepR ⟨by simp [Arm64.State.setPC]; decide, hr6⟩ h7
    (stepR ⟨by simp [Arm64.State.setPC]; decide, hr7⟩ h8
    (stepR ⟨by simp [Arm64.State.setPC]; decide, hr8⟩ h9
    (stepR ⟨by simp [Arm64.State.setPC]; decide, hr9⟩ h10 (.done ?_))))))))))
  exact ⟨fun h => absurd h.1 (by simp [Arm64.State.setPC]; decide), by simp [Arm64.State.setPC]⟩

/-- PC/LR invariant over all reachable states of `codeL` from `0x1000`. -/
private def TraceInv (s : Arm64.State) : Prop :=
  (s.pc = 0x1000#64) ∨
  ((s.pc = 0x1010#64 ∨ s.pc = 0x1014#64 ∨ s.pc = 0x1018#64) ∧ s.readReg64 (.gpr 30#5) = 0x1004#64) ∨
  (s.pc = 0x1004#64) ∨
  ((s.pc = 0x1020#64 ∨ s.pc = 0x1024#64 ∨ s.pc = 0x1028#64) ∧ s.readReg64 (.gpr 30#5) = 0x1008#64) ∨
  (s.pc = 0x1008#64) ∨
  (s.pc = 0x100c#64) ∨
  (s.pc = 0x1030#64)

private theorem traceInv_step {u v : Arm64.State} (hu : TraceInv u) (hIn : A64.InD P u)
    (hs : A64.Step codeL (Shared.Perm.top 64) u v) : TraceInv v := by
  have hrun := hIn.2
  rcases hu with hpc | ⟨hpc | hpc | hpc, hlr⟩ | hpc | ⟨hpc | hpc | hpc, hlr⟩ | hpc | hpc | hpc
  · have h := a64_step_det codeL_lowered hIn hs (step_bl hrun (hpc ▸ fetchL_1000)); subst h
    right; left; simp [hpc, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
  · have h := a64_step_det codeL_lowered hIn hs (step_add_x0 hrun (hpc ▸ fetchL_1010)); subst h
    right; left; simp [hpc, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]; exact hlr
  · have h := a64_step_det codeL_lowered hIn hs (step_add_x0 hrun (hpc ▸ fetchL_1014)); subst h
    right; left; simp [hpc, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]; exact hlr
  · have h := a64_step_det codeL_lowered hIn hs (step_ret_lr hrun (hpc ▸ fetchL_1018)); subst h
    right; right; left; simp [Arm64.State.setPC, hlr]
  · have h := a64_step_det codeL_lowered hIn hs (step_bl hrun (hpc ▸ fetchL_1004)); subst h
    right; right; right; left; simp [hpc, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
  · have h := a64_step_det codeL_lowered hIn hs (step_add_x0 hrun (hpc ▸ fetchL_1020)); subst h
    right; right; right; left; simp [hpc, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]; exact hlr
  · have h := a64_step_det codeL_lowered hIn hs (step_add_x0 hrun (hpc ▸ fetchL_1024)); subst h
    right; right; right; left; simp [hpc, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]; exact hlr
  · have h := a64_step_det codeL_lowered hIn hs (step_ret_lr hrun (hpc ▸ fetchL_1028)); subst h
    right; right; right; right; left; simp [Arm64.State.setPC, hlr]
  · have h := a64_step_det codeL_lowered hIn hs (step_add_x0 hrun (hpc ▸ fetchL_1008)); subst h
    right; right; right; right; right; left; simp [hpc, Arm64.State.setPC]
  · have h := a64_step_det codeL_lowered hIn hs (step_b hrun (hpc ▸ fetchL_100c)); subst h
    right; right; right; right; right; right; simp [hpc, Arm64.State.setPC]
  · exact absurd (hpc ▸ hIn.1) (by decide)

private theorem traceInv_steps {s s' : Arm64.State}
    (hr : Core.Steps (a64CodeMach.step () codeL) (inP a64CodeMach P) s s')
    (ht : TraceInv s) : TraceInv s' := by
  induction hr with
  | refl => exact ht
  | step hIn hs _ ih =>
    exact ih (traceInv_step ht hIn ((step_iff_a64Step codeL_lowered hIn).mp hs))

private theorem traceInv_reached {s0 s : Arm64.State} (hpc0 : s0.pc = 0x1000#64)
    (hr : Reached a64CodeMach () codeL P s0 s) : TraceInv s :=
  traceInv_steps hr (Or.inl hpc0)

mutual
private def memFreeOp : A64.Lower.Op → Bool
  | .load .. | .store .. => false
  | .ite _ t e => memFreeList t && memFreeList e
  | _ => true

private def memFreeList : List A64.Lower.Op → Bool
  | [] => true
  | op :: ops => memFreeOp op && memFreeList ops
end

mutual
private theorem memFree_exec1 : ∀ (op : A64.Lower.Op) (u : MState 64 A64.Lower.Slot Arm64.State),
    memFreeOp op = true → (MOp.exec1 A64.Lower.sem u op).2 = []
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

private theorem memFree_run : ∀ (ops : List A64.Lower.Op) (u : MState 64 A64.Lower.Slot Arm64.State),
    memFreeList ops = true → (MOp.run A64.Lower.sem ops u).2 = []
  | [], _, _ => rfl
  | op :: ops, u, h => by
    simp only [memFreeList, Bool.and_eq_true] at h
    have h1 := memFree_exec1 op u h.1
    simp only [MOp.run, seqR]
    rcases hx : MOp.exec1 A64.Lower.sem u op with ⟨o, es⟩
    rw [hx] at h1
    cases o with
    | fault => exact h1
    | trap => exact h1
    | ok v => simp [memFree_run ops v h.2]; exact h1
end

private theorem shared_memFree :
    [0x1000#64, 0x1004#64, 0x1008#64, 0x100c#64].all (fun pc =>
      match A64.instrAt codeL pc with
      | none => false
      | some i => (A64.Lower.lower i).any memFreeList) = true := by
  decide +kernel

private theorem no_mem_events_shared {s : Arm64.State} {i : Arm64.Instr} {ops : List A64.Lower.Op}
    (ht : TraceInv s) (hout : ¬ (unionD a64CodeMach gs).mem s.pc)
    (hi : A64.instrAt codeL s.pc = some i) (hl : A64.Lower.isa.lower i = some ops) :
    (MOp.run A64.Lower.sem ops (A64.Lower.view s)).2 = [] := by
  have hmem : s.pc ∈ [0x1000#64, 0x1004#64, 0x1008#64, 0x100c#64] := by
    rcases ht with h | ⟨h | h | h, _⟩ | h | ⟨h | h | h, _⟩ | h | h | h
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
  change A64.Lower.lower i = some ops at hl
  simp only [hl, Option.any_some] at hall
  exact memFree_run ops (A64.Lower.view s) hall

/-! ## Main whole-program two-region refinement theorem on AArch64 -/

/-- **Two-region AArch64 whole-program total refinement** via `ReplaceMixedA64.refineMM_step`. -/
theorem a64_multi_refine {s0 r0 : Arm64.State}
    (hrun : s0.status = .Running) (hpc : s0.pc = 0x1000#64)
    (ag0 : AgM A64.Lower.isa Z s0 r0) :
    Core.TotalRefine (A64.Step codeL (Shared.Perm.top 64)) (A64.Step codeR (Shared.Perm.top 64))
      (A64.InD P) (A64.InD P) (InvMM a64CodeMach () codeL codeR P s0 Z gs) s0 r0 := by
  have ⟨hsafe, hterm⟩ := NoCompiler.Rel.ReplaceMixedA64.safe_term_of_exec codeL_lowered (trace_exec hrun hpc)
  refine NoCompiler.Rel.ReplaceMixedA64.refineMM_step codeL_lowered codeR_lowered ?_ ?_ ?_ ag0 hsafe hterm ?_ ?_ ?_
  · -- Disjointness of `D1` and `D2`
    intro g hg h hh
    simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg hh
    rcases hg with rfl | rfl <;> rcases hh with rfl | rfl
    · exact .inl rfl
    · exact .inr fun pc h1 h2 => by
        change Shared.Dom.mem [(0x1010#64, 16)] pc at h1
        change Shared.Dom.mem [(0x1020#64, 16)] pc at h2
        rw [mem_range_iff (by decide)] at h1 h2
        simp only [BitVec.toNat_ofNat] at h1 h2; omega
    · exact .inr fun pc h1 h2 => by
        change Shared.Dom.mem [(0x1020#64, 16)] pc at h1
        change Shared.Dom.mem [(0x1010#64, 16)] pc at h2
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
            change Shared.Dom.mem [(0x1010#64, 16), (0x1020#64, 16)] (0x1000#64 + BitVec.ofNat 64 k)
            simp only [Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
              decide_eq_true_eq]
            by_cases h32 : k < 32
            · left
              have : (0x1000#64 + BitVec.ofNat 64 k) - 0x1010#64 = BitVec.ofNat 64 (k - 16) := by
                apply BitVec.eq_of_toNat_eq; simp; omega
              rw [this]; simp; omega
            · right
              have : (0x1000#64 + BitVec.ofNat 64 k) - 0x1020#64 = BitVec.ofNat 64 (k - 32) := by
                apply BitVec.eq_of_toNat_eq; simp; omega
              rw [this]; simp; omega
      have hall : (List.range 16).all (fun j =>
          A64.instrAt codeL (0x1000#64 + BitVec.ofNat 64 j) ==
          A64.instrAt codeR (0x1000#64 + BitVec.ofNat 64 j)) = true := by decide +kernel
      exact beq_iff_eq.mp (List.all_eq_true.mp hall k (List.mem_range.mpr hlt))
    · have hge : 48 ≤ (pc - 0x1000#64).toNat := by
        simp only [P, Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
          decide_eq_true_eq] at hP
        omega
      have hLnone : A64.instrAt codeL pc = none := by
        unfold A64.instrAt Code.fetch
        change (if (pc - 0x1000#64).toNat % 4 = 0 then codeL.words[(pc - 0x1000#64).toNat / 4]? else none).bind _ = none
        split
        · have hsize : codeL.words.size = 12 := rfl
          rw [Array.getElem?_eq_none (by omega)]; rfl
        · rfl
      have hRnone : A64.instrAt codeR pc = none := by
        unfold A64.instrAt Code.fetch
        change (if (pc - 0x1000#64).toNat % 4 = 0 then codeR.words[(pc - 0x1000#64).toNat / 4]? else none).bind _ = none
        split
        · have hsize : codeR.words.size = 12 := rfl
          rw [Array.getElem?_eq_none (by omega)]; rfl
        · rfl
      rw [hLnone, hRnone]
  · -- Sub-domains contained in `P`
    intro g hg pc hD
    simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · change Shared.Dom.mem [(0x1010#64, 16)] pc at hD
      change Shared.Dom.mem [(0x1000#64, 48)] pc
      rw [mem_range_iff (by decide)] at hD ⊢
      simp only [BitVec.toNat_ofNat] at hD ⊢; omega
    · change Shared.Dom.mem [(0x1020#64, 16)] pc at hD
      change Shared.Dom.mem [(0x1000#64, 48)] pc
      rw [mem_range_iff (by decide)] at hD ⊢
      simp only [BitVec.toNat_ofNat] at hD ⊢; omega
  · -- `CfiHyps`: only entries `0x1010` (`seg1`) and `0x1020` (`seg2`) are entered from outside
    intro g hg
    simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine ⟨atEntry_of_out a64CodeMach (by change ¬ D1.mem s0.pc; rw [hpc]; decide),
        fun s s' hr hIn hout hs _ hinD => ?_⟩
      have ht := traceInv_reached hpc hr
      have hs' := (step_iff_a64Step codeL_lowered hIn).mp hs
      have hp' : Shared.Dom.mem [(0x1010#64, 16)] s'.pc := hinD
      rcases ht with h | ⟨h | h | h, _⟩ | h | ⟨h | h | h, hlr⟩ | h | h | h
      · have hEq := a64_step_det codeL_lowered hIn hs' (step_bl hIn.2 (h ▸ fetchL_1000)); subst hEq
        change ((s.writeReg64 (.gpr 30#5) (s.pc + 4#64)).setPC (s.pc + 0x10#64)).pc = 0x1010#64
        simp [h, Arm64.State.setPC]
      · exact absurd (by change D1.mem s.pc; rw [h]; decide) hout
      · exact absurd (by change D1.mem s.pc; rw [h]; decide) hout
      · exact absurd (by change D1.mem s.pc; rw [h]; decide) hout
      · have hEq := a64_step_det codeL_lowered hIn hs' (step_bl hIn.2 (h ▸ fetchL_1004)); subst hEq
        simp [h, Arm64.State.setPC] at hp'; exact absurd hp' (by decide)
      · have hEq := a64_step_det codeL_lowered hIn hs' (step_add_x0 hIn.2 (h ▸ fetchL_1020)); subst hEq
        simp [h, Arm64.State.setPC] at hp'; exact absurd hp' (by decide)
      · have hEq := a64_step_det codeL_lowered hIn hs' (step_add_x0 hIn.2 (h ▸ fetchL_1024)); subst hEq
        simp [h, Arm64.State.setPC] at hp'; exact absurd hp' (by decide)
      · have hEq := a64_step_det codeL_lowered hIn hs' (step_ret_lr hIn.2 (h ▸ fetchL_1028)); subst hEq
        simp [Arm64.State.setPC, hlr] at hp'; exact absurd hp' (by decide)
      · have hEq := a64_step_det codeL_lowered hIn hs' (step_add_x0 hIn.2 (h ▸ fetchL_1008)); subst hEq
        simp [h, Arm64.State.setPC] at hp'; exact absurd hp' (by decide)
      · have hEq := a64_step_det codeL_lowered hIn hs' (step_b hIn.2 (h ▸ fetchL_100c)); subst hEq
        simp [h, Arm64.State.setPC] at hp'; exact absurd hp' (by decide)
      · have hP : P.mem s.pc := hIn.1; rw [h] at hP; exact absurd hP (by decide)
    · refine ⟨atEntry_of_out a64CodeMach (by change ¬ D2.mem s0.pc; rw [hpc]; decide),
        fun s s' hr hIn hout hs _ hinD => ?_⟩
      have ht := traceInv_reached hpc hr
      have hs' := (step_iff_a64Step codeL_lowered hIn).mp hs
      have hp' : Shared.Dom.mem [(0x1020#64, 16)] s'.pc := hinD
      rcases ht with h | ⟨h | h | h, hlr⟩ | h | ⟨h | h | h, _⟩ | h | h | h
      · have hEq := a64_step_det codeL_lowered hIn hs' (step_bl hIn.2 (h ▸ fetchL_1000)); subst hEq
        simp [h, Arm64.State.setPC] at hp'; exact absurd hp' (by decide)
      · have hEq := a64_step_det codeL_lowered hIn hs' (step_add_x0 hIn.2 (h ▸ fetchL_1010)); subst hEq
        simp [h, Arm64.State.setPC] at hp'; exact absurd hp' (by decide)
      · have hEq := a64_step_det codeL_lowered hIn hs' (step_add_x0 hIn.2 (h ▸ fetchL_1014)); subst hEq
        simp [h, Arm64.State.setPC] at hp'; exact absurd hp' (by decide)
      · have hEq := a64_step_det codeL_lowered hIn hs' (step_ret_lr hIn.2 (h ▸ fetchL_1018)); subst hEq
        simp [Arm64.State.setPC, hlr] at hp'; exact absurd hp' (by decide)
      · have hEq := a64_step_det codeL_lowered hIn hs' (step_bl hIn.2 (h ▸ fetchL_1004)); subst hEq
        change ((s.writeReg64 (.gpr 30#5) (s.pc + 4#64)).setPC (s.pc + 0x1c#64)).pc = 0x1020#64
        simp [h, Arm64.State.setPC]
      · exact absurd (by change D2.mem s.pc; rw [h]; decide) hout
      · exact absurd (by change D2.mem s.pc; rw [h]; decide) hout
      · exact absurd (by change D2.mem s.pc; rw [h]; decide) hout
      · have hEq := a64_step_det codeL_lowered hIn hs' (step_add_x0 hIn.2 (h ▸ fetchL_1008)); subst hEq
        simp [h, Arm64.State.setPC] at hp'; exact absurd hp' (by decide)
      · have hEq := a64_step_det codeL_lowered hIn hs' (step_b hIn.2 (h ▸ fetchL_100c)); subst hEq
        simp [h, Arm64.State.setPC] at hp'; exact absurd hp' (by decide)
      · have hP : P.mem s.pc := hIn.1; rw [h] at hP; exact absurd hP (by decide)
  · -- `EntryHyps`: `lr = 0x1004` at entry of `seg1`, `lr = 0x1008` at entry of `seg2`
    intro g hg s hr _ hpcg
    have ht := traceInv_reached hpc hr
    simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · change s.pc = 0x1010#64 at hpcg
      rcases ht with h | ⟨_, hlr⟩ | h | ⟨h | h | h, _⟩ | h | h | h <;>
        simp_all [seg1, segOfA64Step]
    · change s.pc = 0x1020#64 at hpcg
      rcases ht with h | ⟨h | h | h, _⟩ | h | ⟨_, hlr⟩ | h | h | h <;>
        simp_all [seg2, segOfA64Step]
  · -- `MissHyp`: shared instructions emit no memory read events
    intro s hr _ hout i ops hi hl e he
    have hnil := no_mem_events_shared (traceInv_reached hpc hr) hout hi hl
    change e ∈ (MOp.run A64.Lower.sem ops (A64.Lower.view s)).2 at he
    rw [hnil] at he
    cases he

/-- Corollary: terminating runs of `codeL` and `codeR` agree on all registers, flags, `pc`,
    auxiliary state, and all memory outside `Z`. -/
theorem a64_multi_agree {s0 r0 s' r' : Arm64.State}
    (hrun : s0.status = .Running) (hpc : s0.pc = 0x1000#64)
    (ag0 : AgM A64.Lower.isa Z s0 r0)
    (runL : Core.Run (A64.Step codeL (Shared.Perm.top 64)) (A64.InD P) s0 s')
    (runR : Core.Run (A64.Step codeR (Shared.Perm.top 64)) (A64.InD P) r0 r') :
    AgM A64.Lower.isa Z s' r' := by
  have ⟨l', runL', hinv⟩ := (a64_multi_refine hrun hpc ag0).1 r' runR
  have hdet : Core.Det (A64.Step codeL (Shared.Perm.top 64)) (A64.InD P) :=
    fun _ _ _ hIn h1 h2 => a64_step_det codeL_lowered hIn h1 h2
  have heq : l' = s' := Core.Run.det hdet runL' runL
  exact heq ▸ hinv.2.1

#print axioms a64_multi_refine
#print axioms a64_multi_agree

end RelTests.MixedMultiA64
