import RelTests.ReplaceRV64

/-! The original program's totality, and the final `TotalRefine` (split from `ReplaceRV64`). -/
namespace RelTests.ReplaceRV64
open NoCompiler NoCompiler.Rel RelTests.ReplaceLoop RelTests.ReplaceRV64Facts

abbrev QE : State → Prop := fun u => ¬ inL u ∧ True

theorem exec_iop_eq (op : IOp) (rd rs : Reg) (imm : BitVec 12) (s : State) :
    exec (.iop op rd rs imm) s =
      some ((s.setReg rd (evalI op (s.reg rs) (imm.signExtend 64))).setPc (s.pc + 4)) := by
  simp [exec]

theorem exec_jal_eq (rd : Reg) (off : BitVec 21) (s : State) (ha : aligned (s.pc + off.signExtend 64) 4) :
    exec (.jal rd off) s = some ((s.setReg rd (s.pc + 4)).setPc (s.pc + off.signExtend 64)) := by
  simp [exec, jumpTo, ha]

theorem exec_bne_eq (rs1 rs2 : Reg) (off : BitVec 13) (s : State)
    (ha : aligned (s.pc + off.signExtend 64) 4) :
    exec (.branch .bne rs1 rs2 off) s =
      some (if s.reg rs1 != s.reg rs2 then s.setPc (s.pc + off.signExtend 64) else s.setPc (s.pc + 4)) := by
  simp only [exec, jumpTo, evalBr]
  split <;> simp_all

theorem reach_step {s t : State} {i : Instr} (hin : inL s) (hi : cL.instr s.pc = some i)
    (hx : exec i s = some t) (k : Core.Reach stepL inL QE t) : Core.Reach stepL inL QE s :=
  .step hin ⟨t, .exec hin.2 hi (instrOk_top i s) hx⟩ (fun t' h => (step_det_top hi hx h) ▸ k)

theorem inL_main {s : State} {p : Word} (hp : s.pc = p) (hm : (p - 0x11120).toNat < 20)
    (hx : s.exit = none) : inL s := ⟨by rw [hp]; exact (mem_main hm).1, hx⟩

theorem pres_reg {s u : State} (h : Preserved s u) {r : Reg} (hr : r ∈ preservedRegs) :
    u.reg r = s.reg r := h r hr

theorem c2 : (0 : Word) + (2 : BitVec 12).signExtend 64 = 2 := by decide +kernel
theorem c21 : (2 : Word) + (0xfff : BitVec 12).signExtend 64 = 1 := by decide +kernel
theorem c10 : (1 : Word) + (0xfff : BitVec 12).signExtend 64 = 0 := by decide +kernel

/-- A call of a checked leaf region: its domain is given as `[(e, n)]` (`hd`, kernel-decided),
    so no tactic unfolds the generated `Fn`. -/
theorem reach_region {fL : Typed.Fn} {e : Word} {n : Nat}
    (hd : [(fL.entry, 4 * fL.size)] = [(e, n)]) (hcL : fL.check cL = true)
    (hnL : fL.callees = []) (hpL' : fL.sig.isPartial = false) (hsig : sigOkB fL.sig = true)
    (sub : ∀ u, inDom [(e, n)] u → inL u) {s : State} (hpc : s.pc = e)
    (hex : s.exit = none) (hretD : ¬ Shared.Dom.mem [(e, n)] (s.reg 1))
    (hretA : aligned (s.reg 1) 4) (hsp : aligned (s.reg 2) 16)
    (k : ∀ u, u.exit = none → u.pc = s.reg 1 → Preserved s u → Core.Reach stepL inL QE u) :
    Core.Reach stepL inL QE s := by
  obtain ⟨he, hn⟩ := Prod.mk.inj (List.cons.inj hd).1
  subst he hn
  obtain ⟨a, hpa⟩ := pre_of T0 s hsig
  have body := exec_top ((Typed.Fn.check_sound_leaf fL cL T0 hcL hnL hpL') a s
    ⟨hpc, hex, hretD, hretA, hsp⟩ hpa)
  refine Core.Reach.call (entry := (· = s)) (returned := (fL.sig.spec T0).Done a s) (.done rfl) sub
    (fun u e => by subst e; exact body) ?_
  intro u hout hdone
  rcases hdone with ⟨hx, hpc', hpres, _⟩ | ⟨hne, _⟩
  · exact k u hx hpc' hpres
  · exact .done ⟨fun h => hne h.2, trivial⟩

/-! Generic post-states (no concrete values). -/

theorem jal_post (s : State) (v p : Word) :
    ((s.setReg 1 v).setPc p).pc = p ∧ ((s.setReg 1 v).setPc p).exit = s.exit ∧
      ((s.setReg 1 v).setPc p).reg 1 = v ∧ ((s.setReg 1 v).setPc p).reg 2 = s.reg 2 ∧
      ((s.setReg 1 v).setPc p).reg 9 = s.reg 9 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp [State.setReg, State.setPc, State.reg, State.upd]

theorem addi9_post (s : State) (x i : Word) :
    ((s.setReg 9 (evalI .addi x i)).setPc (s.pc + 4)).pc = s.pc + 4 ∧
      ((s.setReg 9 (evalI .addi x i)).setPc (s.pc + 4)).exit = s.exit ∧
      ((s.setReg 9 (evalI .addi x i)).setPc (s.pc + 4)).reg 9 = x + i ∧
      ((s.setReg 9 (evalI .addi x i)).setPc (s.pc + 4)).reg 2 = s.reg 2 := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [State.setReg, State.setPc, State.reg, State.upd, evalI]

theorem reg0 (s : State) : s.reg 0 = 0 := rfl

theorem setPc_pc' (s : State) (p : Word) : (s.setPc p).pc = p := rfl
theorem setPc_exit' (s : State) (p : Word) : (s.setPc p).exit = s.exit := rfl
theorem setPc_reg' (s : State) (p : Word) (r : Reg) : (s.setPc p).reg r = s.reg r := rfl

theorem subF' : ∀ u, inDom [(eF, 8)] u → inL u := by rw [← dFL]; exact subFL
theorem subG' : ∀ u, inDom [(eG, 8)] u → inL u := by rw [← dGL]; exact subGL

/-- One loop iteration from `M1`: `jal f`, `jal g`, `s1 -= 1`, `bne`. -/
theorem iter {s : State} (hpc : s.pc = M1) (hex : s.exit = none) (hsp : aligned (s.reg 2) 16)
    (k : ∀ u, u.pc = M1 → u.exit = none → aligned (u.reg 2) 16 →
      u.reg 9 = s.reg 9 + (0xfff : BitVec 12).signExtend 64 → u.reg 9 ≠ 0 →
      Core.Reach stepL inL QE u) :
    Core.Reach stepL inL QE s := by
  -- jal ra, f
  have ha1 : aligned (s.pc + (0x14 : BitVec 21).signExtend 64) 4 := by rw [hpc, a1F]; exact alF
  refine reach_step (inL_main hpc (by decide +kernel) hex) (by rw [hpc]; exact iM1)
    (exec_jal_eq 1 0x14 s ha1) ?_
  obtain ⟨p1, x1, r1, s1, n1⟩ := jal_post s (s.pc + 4) (s.pc + (0x14 : BitVec 21).signExtend 64)
  generalize (s.setReg 1 (s.pc + 4)).setPc (s.pc + (0x14 : BitVec 21).signExtend 64) = t
    at p1 x1 r1 s1 n1 ⊢
  rw [hpc, a1F] at p1
  rw [hpc, a12] at r1
  refine reach_region dFL F.chkL rfl (by decide +kernel) (by decide +kernel) subF' p1
    (x1.trans hex) (by rw [r1]; decide +kernel) (by rw [r1]; decide +kernel) (by rw [s1]; exact hsp) ?_
  intro u ux upc upres
  rw [r1] at upc
  have u2 : u.reg 2 = s.reg 2 := (pres_reg upres (by decide)).trans s1
  have u9 : u.reg 9 = s.reg 9 := (pres_reg upres (by decide)).trans n1
  -- jal ra, g
  have ha2 : aligned (u.pc + (0x18 : BitVec 21).signExtend 64) 4 := by rw [upc, a2G]; exact alG
  refine reach_step (inL_main upc (by decide +kernel) ux) (by rw [upc]; exact iM2)
    (exec_jal_eq 1 0x18 u ha2) ?_
  obtain ⟨p2, x2, r2, s2, n2⟩ := jal_post u (u.pc + 4) (u.pc + (0x18 : BitVec 21).signExtend 64)
  generalize (u.setReg 1 (u.pc + 4)).setPc (u.pc + (0x18 : BitVec 21).signExtend 64) = w
    at p2 x2 r2 s2 n2 ⊢
  rw [upc, a2G] at p2
  rw [upc, a23] at r2
  refine reach_region dGL (gL ▸ G.chkL) rfl (by decide +kernel) (by decide +kernel) subG' p2
    (x2.trans ux) (by rw [r2]; decide +kernel) (by rw [r2]; decide +kernel)
    (by rw [s2, u2]; exact hsp) ?_
  intro v vx vpc vpres
  rw [r2] at vpc
  have v2 : v.reg 2 = s.reg 2 := ((pres_reg vpres (by decide)).trans s2).trans u2
  have v9 : v.reg 9 = s.reg 9 := ((pres_reg vpres (by decide)).trans n2).trans u9
  -- addi s1, s1, -1
  refine reach_step (inL_main vpc (by decide +kernel) vx) (by rw [vpc]; exact iM3)
    (exec_iop_eq .addi 9 9 0xfff v) ?_
  obtain ⟨tp, tx, t9, t2⟩ := addi9_post v (v.reg 9) ((0xfff : BitVec 12).signExtend 64)
  generalize (v.setReg 9 (evalI .addi (v.reg 9) ((0xfff : BitVec 12).signExtend 64))).setPc
    (v.pc + 4) = t at tp tx t9 t2 ⊢
  rw [vpc, a34] at tp
  rw [v9] at t9
  -- bne s1, zero, .Lloop
  have ha4 : aligned (t.pc + (0x1ff4 : BitVec 13).signExtend 64) 4 := by rw [tp, a41]; exact al1
  refine reach_step (inL_main tp (by decide +kernel) (tx.trans vx)) (by rw [tp]; exact iM4)
    (exec_bne_eq 9 0 0x1ff4 t ha4) ?_
  by_cases hz : t.reg 9 = 0
  · have hb : (t.reg 9 != t.reg 0) = false := by rw [hz, reg0]; rfl
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine .done ⟨fun h => ?_, trivial⟩
    have hm := h.1
    rw [setPc_pc', tp, a4E] at hm
    exact absurd hm (by decide +kernel)
  · have hb : (t.reg 9 != t.reg 0) = true := by rw [reg0]; exact bne_iff_ne.mpr hz
    simp only [hb, ↓reduceIte]
    exact k _ (by rw [setPc_pc', tp, a41]) (by rw [setPc_exit', tx, vx])
      (by rw [setPc_reg', t2, v2]; exact hsp) (by rw [setPc_reg', t9]) (by rw [setPc_reg']; exact hz)

/-- **The original is total** from `main` (with an aligned stack): two iterations, `s1 = 2, 1`. -/
theorem left_total {s : State} (hpc : s.pc = M0) (hex : s.exit = none)
    (hsp : aligned (s.reg 2) 16) : Core.Exec stepL inL (fun _ => True) s := by
  show Core.Reach stepL inL QE s
  refine reach_step (inL_main hpc (by decide +kernel) hex) (by rw [hpc]; exact iM0)
    (exec_iop_eq .addi 9 0 2 s) ?_
  obtain ⟨tp, tx, t9, t2⟩ := addi9_post s (s.reg 0) ((2 : BitVec 12).signExtend 64)
  generalize (s.setReg 9 (evalI .addi (s.reg 0) ((2 : BitVec 12).signExtend 64))).setPc
    (s.pc + 4) = t at tp tx t9 t2 ⊢
  rw [hpc, a01] at tp
  rw [reg0, c2] at t9
  refine iter tp (tx.trans hex) (by rw [t2]; exact hsp) ?_
  intro u upc ux usp u9 _
  rw [t9, c21] at u9
  refine iter upc ux usp ?_
  intro v _ _ _ v9 vnz
  rw [u9, c10] at v9
  exact absurd v9 vnz

theorem okM0 : okPc M0 := .inl (by decide +kernel)
theorem m0F : M0 ≠ eF := by decide +kernel
theorem m0G : M0 ≠ eG := by decide +kernel

/-! ## The result -/

/-- **Whole-program total refinement** of `replace_loop_l` by `replace_loop_r` from every start
    in `main` with an aligned stack: the candidate is total, and each of its final states agrees
    (up to the hidden `regs 0`) with the original's. The chain is the regions' existing typed + rel
    certificates (`ReplaceLoop.F`, `.G`), then `regionRefines_of_typedZ` (`RegionRefines`), then `sim`
    (`RelSim`), then `RelSim.totalRefine` with the original's totality (`left_total`). -/
theorem replace_loop {s : State} (hpc : s.pc = M0) (hex : s.exit = none)
    (hsp : aligned (s.reg 2) 16) :
    Core.TotalRefine stepL stepR inL inR Inv s s :=
  sim.totalRefine det_R
    ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩,
      good_of hsp rfl (hpc ▸ okM0) (fun e => absurd (hpc.symm.trans e) m0F)
        (fun e => absurd (hpc.symm.trans e) m0G)⟩
    (left_total hpc hex hsp)

end RelTests.ReplaceRV64
