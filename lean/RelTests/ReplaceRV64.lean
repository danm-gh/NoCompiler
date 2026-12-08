import RelTests.ReplaceRV64Facts
import NoCompiler.Rel.Composition

/-!
RV64 integration test of the replacement composition (review of PR #95, item 4): existing typed +
rel certificates (`RelTests/ReplaceLoop`) → `Core.RegionRefines` (`regionRefines_of_typedZ`) →
`Core.RelSim` (`sim`) → `Core.TotalRefine` (`replace_loop`). See `RelTests/ReplaceRV64Facts` for
the program and the step facts. Closed facts about the concrete code are decided by the kernel
(`decide +kernel`) only.
-/
namespace RelTests.ReplaceRV64
open NoCompiler NoCompiler.Rel RelTests.ReplaceLoop RelTests.ReplaceRV64Facts

theorem Code.ext' {a b : Code} (hb : a.base = b.base) (hw : a.words = b.words) : a = b := by
  cases a; cases b; simp_all

theorem gL : G.codeL = cL := Code.ext' (by decide +kernel) (by decide +kernel)
theorem gR : G.codeR = cR := Code.ext' (by decide +kernel) (by decide +kernel)

/-! ## The invariant -/

/-- The compared pcs: `main`, the two region entries, or outside both programs. -/
def okPc (p : Word) : Prop :=
  (p - 0x11120).toNat < 20 ∨ p = eF ∨ p = eG ∨ (¬ DLall.mem p ∧ ¬ DRall.mem p)

/-- The left-side facts the region checkers' preconditions need. -/
def Good (s : State) : Prop :=
  s.exit = none → aligned (s.reg 2) 16 ∧ okPc s.pc ∧ (s.pc = eF → s.reg 1 = M2) ∧
    (s.pc = eG → s.reg 1 = M3)

def Inv (l r : State) : Prop := Agree l r ∧ Good l

theorem mem_main {p : Word} (h : (p - 0x11120).toNat < 20) : DLall.mem p ∧ DRall.mem p := by
  constructor <;>
    simp only [Shared.Dom.mem, DLall, DRall, List.any_cons, decide_eq_true h, Bool.true_or]

theorem inv_dom {l r : State} (inv : Inv l r) : inL l ↔ inR r := by
  obtain ⟨ag, g⟩ := inv
  simp only [inL, inR, inDom]
  rw [← ag.pc, ← ag.exit]
  by_cases he : l.exit = none
  · obtain ⟨_, ok, _, _⟩ := g he
    rcases ok with h | h | h | ⟨h1, h2⟩
    · exact ⟨fun _ => ⟨(mem_main h).2, he⟩, fun _ => ⟨(mem_main h).1, he⟩⟩
    · rw [h]
      have a : DLall.mem eF := by decide +kernel
      have b : DRall.mem eF := by decide +kernel
      exact ⟨fun _ => ⟨b, he⟩, fun _ => ⟨a, he⟩⟩
    · rw [h]
      have a : DLall.mem eG := by decide +kernel
      have b : DRall.mem eG := by decide +kernel
      exact ⟨fun _ => ⟨b, he⟩, fun _ => ⟨a, he⟩⟩
    · exact ⟨fun h => absurd h.1 h1, fun h => absurd h.1 h2⟩
  · exact ⟨fun h => absurd h.2 he, fun h => absurd h.2 he⟩

/-! ## Regions: certificates → `RegionRefines` → segments -/

/-- The regions' signature shape: one integer argument in `a0`, no precondition, no
    capabilities, no stack (Bool, kernel-decided per region). -/
def sigOkB (σ : Typed.Sig) : Bool :=
  σ.inRegs == [(10, ⟨0, [(1, 0)]⟩)] && σ.pre == .tt && σ.entryCaps.isEmpty && σ.stack == 0

theorem pre_of {σ : Typed.Sig} (T : Typed.TokEnv) (s : State) (h : sigOkB σ = true) :
    ∃ a : Typed.Val × Typed.TokFp, σ.Pre T a.1 a.2 s := by
  simp only [sigOkB, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨(fun _ => ((s.reg 10).toNat : Int), fun _ => []), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [h1] at hp
    simp only [List.mem_singleton] at hp
    subst hp
    simp [Typed.HasInt, Typed.IExpr.eval]
  · rw [h2]; rfl
  · intro c hc; rw [h3] at hc; cases hc
  · intro i j hi; rw [h3] at hi; cases hi
  · intro c hc; rw [h3] at hc; cases hc
  · rw [h4]; exact Nat.zero_le _

/-- All 31 writable registers observed (Bool). -/
def outsAllB (X : Cert) : Bool := (List.finRange 32).all fun x => x == 0 || X.outs.contains x

theorem agree_of_obs {X : Cert} (ho : outsAllB X = true) (hz : X.zone = 0) {l r l' r' : State}
    (ag : Agree l r) (h : ObsFrom X.obs l l' r' r.mem) : Agree l' r' := by
  obtain ⟨hp, he, ht, hreg, hm⟩ := h
  refine ⟨hp, ?_, ht, he, fun x => ?_⟩
  · funext x
    apply hm x
    · simp [Spec.stackRegion, Shared.Region.mem, Cert.obs, hz]
    · rw [ag.mem]
  · have := List.all_eq_true.mp ho x (List.mem_finRange x)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
    rcases this with e | e
    · subst e; simp [State.reg]
    · exact hreg x e

theorem region_seg {fL fR : Typed.Fn} {X : Cert} (T : Typed.TokEnv) {ret : Word}
    (hcL : fL.check cL = true) (hcR : fR.check cR = true) (hnL : fL.callees = [])
    (hnR : fR.callees = []) (hpL' : fL.sig.isPartial = false) (hpR' : fR.sig.isPartial = false)
    (hck : checkV cL [(fL.entry, 4 * fL.size)] fL.entry cR [(fR.entry, 4 * fR.size)] fR.entry X = true)
    (ht : TableOk X.table) (hpre : sigPreOk2 fL.sig fR.sig X.pre = true)
    (hu : X.uniOkWith fL fR = true) (hw : sigWeaker fL.sig fR.sig = true)
    (hmf : fR.sig.memFree = true) (hsig : sigOkB fL.sig = true) (ho : outsAllB X = true)
    (hz : X.zone = 0) (heR : fR.entry = fL.entry)
    (hin0 : Shared.Dom.mem [(fL.entry, 4 * fL.size)] fL.entry)
    (subL : ∀ u, inDom [(fL.entry, 4 * fL.size)] u → inL u)
    (subR : ∀ u, inDom [(fR.entry, 4 * fR.size)] u → inR u)
    (hretL : ¬ Shared.Dom.mem [(fL.entry, 4 * fL.size)] ret)
    (hretR : ¬ Shared.Dom.mem [(fR.entry, 4 * fR.size)] ret) (hretA : aligned ret 4)
    (hretOk : okPc ret) (hretF : ret ≠ eF) (hretG : ret ≠ eG)
    {l r : State} (inv : Inv l r) (hpc : l.pc = fL.entry) (hra : l.reg 1 = ret) (hin : inL l) :
    ∃ DL DR : State → Prop, DL l ∧ (∀ u, DL u → inL u) ∧ (∀ u, DR u → inR u) ∧
      ∀ l', Core.Run stepL DL l l' → ∃ r', Core.Run stepR DR r r' ∧ Inv l' r' := by
  obtain ⟨ag, g⟩ := inv
  have hex : l.exit = none := hin.2
  obtain ⟨hsp, _, _, _⟩ := g hex
  have heL : Entry [(fL.entry, 4 * fL.size)] fL.entry l :=
    ⟨hpc, hex, by rw [show Reg.ra = 1 from rfl, hra]; exact hretL,
      by rw [show Reg.ra = 1 from rfl, hra]; exact hretA, hsp⟩
  obtain ⟨a, hpa⟩ := pre_of T l hsig
  have heRe : Entry [(fR.entry, 4 * fR.size)] fR.entry r :=
    ⟨by rw [heR, ← ag.pc, hpc], by rw [← ag.exit]; exact hex,
      by rw [show Reg.ra = 1 from rfl, ← ag.reg, hra]; exact hretR,
      by rw [show Reg.ra = 1 from rfl, ← ag.reg, hra]; exact hretA,
      by rw [show Reg.sp = 2 from rfl, ← ag.reg]; exact hsp⟩
  have zt : ZoneEntry X.entryZone fR.entry l r :=
    ⟨by rw [heR, ← ag.pc, hpc], fun x => (ag.reg x).symm, ag.trace.symm, ag.exit.symm,
      fun x _ => by rw [ag.mem]⟩
  have rr := regionRefines_of_typedZ (T := T) hcL hcR hnL hnR hpL' hpR' hck ht hpre hu hw hmf
  have totL := exec_top ((Typed.Fn.check_sound_leaf fL cL T hcL hnL hpL') a l heL hpa)
  refine ⟨inDom [(fL.entry, 4 * fL.size)], inDom [(fR.entry, 4 * fR.size)],
    ⟨by rw [hpc]; exact hin0, hex⟩, subL, subR, fun l' run => ?_⟩
  obtain ⟨r', hr', hob⟩ := rr.matchRun ⟨heL, ⟨a, hpa⟩, heRe, zt⟩
    (totL.mono fun _ _ => trivial) l' run
  refine ⟨r', hr', agree_of_obs ho hz ag hob, fun hx => ?_⟩
  have done := Core.Exec.run_all (step' := stepL) (fun _ _ _ _ h => h) totL l' run
  rcases done with ⟨_, hpc', hpres, _⟩ | ⟨hne, _⟩
  · rw [show Reg.ra = 1 from rfl, hra] at hpc'
    have hs2 := hpres 2 (by decide)
    refine ⟨by rw [hs2]; exact hsp, by rw [hpc']; exact hretOk,
      fun e => absurd (hpc'.symm.trans e) hretF, fun e => absurd (hpc'.symm.trans e) hretG⟩
  · exact absurd hx hne

/-! ## Shared `main`: one step at a time -/

theorem iM0 : cL.instr M0 = some (.iop .addi 9 0 2) := by decide +kernel
theorem iM1 : cL.instr M1 = some (.jal 1 0x14) := by decide +kernel
theorem iM2 : cL.instr M2 = some (.jal 1 0x18) := by decide +kernel
theorem iM3 : cL.instr M3 = some (.iop .addi 9 9 0xfff) := by decide +kernel
theorem iM4 : cL.instr M4 = some (.branch .bne 9 0 0x1ff4) := by decide +kernel

def END : Word := 0x11134

theorem a01 : M0 + 4 = M1 := by decide +kernel
theorem a12 : M1 + 4 = M2 := by decide +kernel
theorem a23 : M2 + 4 = M3 := by decide +kernel
theorem a34 : M3 + 4 = M4 := by decide +kernel
theorem a4E : M4 + 4 = END := by decide +kernel
theorem a1F : M1 + (0x14 : BitVec 21).signExtend 64 = eF := by decide +kernel
theorem a2G : M2 + (0x18 : BitVec 21).signExtend 64 = eG := by decide +kernel
theorem a41 : M4 + (0x1ff4 : BitVec 13).signExtend 64 = M1 := by decide +kernel
theorem alF : aligned eF 4 := by decide +kernel
theorem alG : aligned eG 4 := by decide +kernel
theorem al1 : aligned M1 4 := by decide +kernel

theorem okM1 : okPc M1 := .inl (by decide +kernel)
theorem okM2 : okPc M2 := .inl (by decide +kernel)
theorem okM3 : okPc M3 := .inl (by decide +kernel)
theorem okM4 : okPc M4 := .inl (by decide +kernel)
theorem okEND : okPc END := .inr (.inr (.inr ⟨by decide +kernel, by decide +kernel⟩))

theorem ne_main {p : Word} (h : p = M1 ∨ p = M2 ∨ p = M3 ∨ p = M4 ∨ p = END) : p ≠ eF ∧ p ≠ eG := by
  unfold M1 M2 M3 M4 END eF eG at *
  rcases h with h | h | h | h | h <;> subst h <;> exact ⟨by bv_omega, by bv_omega⟩

theorem good_of {l t : State} (hsp : aligned (l.reg 2) 16) (h2 : t.reg 2 = l.reg 2)
    (hok : okPc t.pc) (hF : t.pc = eF → t.reg 1 = M2) (hG : t.pc = eG → t.reg 1 = M3) : Good t :=
  fun _ => ⟨by rw [h2]; exact hsp, hok, hF, hG⟩

/-! Step shapes (generic in the state). -/

theorem exec_iop_shape {op : IOp} {rd rs : Reg} {imm : BitVec 12} {s s' : State}
    (hx : exec (.iop op rd rs imm) s = some s') :
    s'.pc = s.pc + 4 ∧ ∀ x, x ≠ rd → s'.reg x = s.reg x := by
  simp only [exec] at hx
  cases hx
  exact ⟨rfl, fun x hne => by simp [State.reg_setReg_other _ _ _ _ hne]⟩

theorem exec_jal_shape {rd : Reg} {off : BitVec 21} {s s' : State} (hrd : (2 : Reg) ≠ rd)
    (hx : exec (.jal rd off) s = some s') :
    s'.pc = s.pc + off.signExtend 64 ∧ s'.reg 2 = s.reg 2 ∧ (rd ≠ 0 → s'.reg rd = s.pc + 4) := by
  simp only [exec, jumpTo] at hx
  split at hx
  · cases hx
    refine ⟨rfl, ?_, fun h => by simp [State.reg_setReg_same _ _ _ h]⟩
    simp [State.reg_setReg_other _ _ _ _ hrd]
  · cases hx

theorem exec_branch_shape {op : BrOp} {rs1 rs2 : Reg} {off : BitVec 13} {s s' : State}
    (hx : exec (.branch op rs1 rs2 off) s = some s') :
    (s'.pc = s.pc + off.signExtend 64 ∨ s'.pc = s.pc + 4) ∧ s'.reg = s.reg := by
  simp only [exec, jumpTo] at hx
  split at hx
  · split at hx
    · cases hx; exact ⟨.inl rfl, rfl⟩
    · cases hx
  · cases hx; exact ⟨.inr rfl, rfl⟩

theorem good_main {l l' : State} (g : Good l) (hm : (l.pc - 0x11120).toNat < 20)
    (hs : stepL l l') : Good l' := by
  cases hs with
  | sys _ hi _ _ => exact absurd hi (no_ecall noL _)
  | exec live hi _ hx =>
    obtain ⟨hsp, _, _, _⟩ := g live
    rcases main_pcs hm hi with h | h | h | h | h <;> rw [h] at hi
    · rw [iM0] at hi; cases hi
      obtain ⟨hp, hr⟩ := exec_iop_shape hx
      rw [h, a01] at hp
      have := ne_main (.inl hp)
      exact good_of hsp (hr 2 (by decide)) (hp ▸ okM1) (fun e => absurd e this.1)
        (fun e => absurd e this.2)
    · rw [iM1] at hi; cases hi
      obtain ⟨hp, h2, h1⟩ := exec_jal_shape (by decide) hx
      rw [h, a1F] at hp
      refine good_of hsp h2 (hp ▸ .inr (.inl rfl)) (fun _ => by rw [h1 (by decide), h, a12])
        (fun e => absurd (hp.symm.trans e) (by unfold eF eG; bv_omega))
    · rw [iM2] at hi; cases hi
      obtain ⟨hp, h2, h1⟩ := exec_jal_shape (by decide) hx
      rw [h, a2G] at hp
      refine good_of hsp h2 (hp ▸ .inr (.inr (.inl rfl)))
        (fun e => absurd (hp.symm.trans e) (by unfold eF eG; bv_omega))
        (fun _ => by rw [h1 (by decide), h, a23])
    · rw [iM3] at hi; cases hi
      obtain ⟨hp, hr⟩ := exec_iop_shape hx
      rw [h, a34] at hp
      have := ne_main (.inr (.inr (.inr (.inl hp))))
      exact good_of hsp (hr 2 (by decide)) (hp ▸ okM4) (fun e => absurd e this.1)
        (fun e => absurd e this.2)
    · rw [iM4] at hi; cases hi
      obtain ⟨hp, hr⟩ := exec_branch_shape hx
      rw [h, a41, a4E] at hp
      have h2 : l'.reg 2 = l.reg 2 := by rw [hr]
      rcases hp with hp | hp
      · have := ne_main (.inl hp)
        exact good_of hsp h2 (hp ▸ okM1) (fun e => absurd e this.1) (fun e => absurd e this.2)
      · have := ne_main (.inr (.inr (.inr (.inr hp))))
        exact good_of hsp h2 (hp ▸ okEND) (fun e => absurd e this.1) (fun e => absurd e this.2)

theorem main_seg {l r : State} (inv : Inv l r) (hm : (l.pc - 0x11120).toNat < 20) (hin : inL l) :
    ∃ DL DR : State → Prop, DL l ∧ (∀ u, DL u → inL u) ∧ (∀ u, DR u → inR u) ∧
      ∀ l', Core.Run stepL DL l l' → ∃ r', Core.Run stepR DR r r' ∧ Inv l' r' := by
  obtain ⟨ag, g⟩ := inv
  refine ⟨(· = l), fun u => u = r ∧ ¬ stepR r r, rfl, fun u e => e ▸ hin,
    fun u ⟨e, _⟩ => e ▸ (inv_dom ⟨ag, g⟩).mp hin, fun l' run => ?_⟩
  obtain ⟨hs, _⟩ := run.single
  have hsR : Step cR Perm.top l l' :=
    (step_iff_of_same_decode (instr_main hm).symm).mp hs
  obtain ⟨r', hr', ag'⟩ := step_agree ag (no_ecall noR _) hsR
  refine ⟨r', ?_, ag', good_main g hm hs⟩
  by_cases hself : stepR r r
  · have : r' = r := det_R r r' r ((inv_dom ⟨ag, g⟩).mp hin) hr' hself
    subst this
    exact .done (fun h => h.2 hself)
  · refine .step ⟨rfl, hself⟩ hr' (.done ?_)
    rintro ⟨e, _⟩
    subst e
    exact hself hr'

/-! ## The two regions -/

/-- A token environment (the regions use no tokens). -/
def T0 : Typed.TokEnv := fun _ => { inv := fun _ _ => True, local_ := fun _ _ _ _ h => h }

theorem dFL : [(F.fnL.entry, 4 * F.fnL.size)] = [(eF, 8)] := by decide +kernel
theorem dFR : [(F.fnR.entry, 4 * F.fnR.size)] = [(eF, 8)] := by decide +kernel
theorem dGL : [(G.fnL.entry, 4 * G.fnL.size)] = [(eG, 8)] := by decide +kernel
theorem dGR : [(G.fnR.entry, 4 * G.fnR.size)] = [(eG, 12)] := by decide +kernel

theorem sub_dom {e : Word} {n : Nat} {D : Dom} (h : ∀ p, (p - e).toNat < n → D.mem p) :
    ∀ u, inDom [(e, n)] u → inDom D u := by
  intro u ⟨hm, hx⟩
  refine ⟨h _ ?_, hx⟩
  simpa [Shared.Dom.mem] using hm

theorem subFL : ∀ u, inDom [(F.fnL.entry, 4 * F.fnL.size)] u → inL u := by
  rw [dFL]; exact sub_dom fun p h => by
    unfold eF at h; simp only [Shared.Dom.mem, DLall, List.any_cons, decide_eq_true h, Bool.or_true, Bool.true_or]
theorem subFR : ∀ u, inDom [(F.fnR.entry, 4 * F.fnR.size)] u → inR u := by
  rw [dFR]; exact sub_dom fun p h => by
    unfold eF at h; simp only [Shared.Dom.mem, DRall, List.any_cons, decide_eq_true h, Bool.or_true, Bool.true_or]
theorem subGL : ∀ u, inDom [(G.fnL.entry, 4 * G.fnL.size)] u → inL u := by
  rw [dGL]; exact sub_dom fun p h => by
    unfold eG at h; simp only [Shared.Dom.mem, DLall, List.any_cons, decide_eq_true h, Bool.or_true, Bool.true_or]
theorem subGR : ∀ u, inDom [(G.fnR.entry, 4 * G.fnR.size)] u → inR u := by
  rw [dGR]; exact sub_dom fun p h => by
    unfold eG at h; simp only [Shared.Dom.mem, DRall, List.any_cons, decide_eq_true h, Bool.or_true, Bool.true_or]

theorem segF {l r : State} (inv : Inv l r) (hpc : l.pc = eF) (hra : l.reg 1 = M2) (hin : inL l) :
    ∃ DL DR : State → Prop, DL l ∧ (∀ u, DL u → inL u) ∧ (∀ u, DR u → inR u) ∧
      ∀ l', Core.Run stepL DL l l' → ∃ r', Core.Run stepR DR r r' ∧ Inv l' r' :=
  region_seg T0 F.chkL F.chkR rfl rfl (by decide) (by decide) F.rel_ok F.tab_ok F.pre_ok F.uni_ok
    F.weaker_ok F.memfree_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rw [dFL]; decide +kernel) subFL subFR
    (by rw [dFL]; decide +kernel) (by rw [dFR]; decide +kernel) (by decide +kernel) okM2
    (ne_main (.inr (.inl rfl))).1 (ne_main (.inr (.inl rfl))).2 inv
    (hpc.trans (by decide +kernel)) hra hin

theorem segG {l r : State} (inv : Inv l r) (hpc : l.pc = eG) (hra : l.reg 1 = M3) (hin : inL l) :
    ∃ DL DR : State → Prop, DL l ∧ (∀ u, DL u → inL u) ∧ (∀ u, DR u → inR u) ∧
      ∀ l', Core.Run stepL DL l l' → ∃ r', Core.Run stepR DR r r' ∧ Inv l' r' :=
  region_seg T0 (gL ▸ G.chkL) (gR ▸ G.chkR) rfl rfl (by decide) (by decide)
    (by rw [← gL, ← gR]; exact G.rel_ok) G.tab_ok G.pre_ok G.uni_ok
    G.weaker_ok G.memfree_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rw [dGL]; decide +kernel) subGL subGR
    (by rw [dGL]; decide +kernel) (by rw [dGR]; decide +kernel) (by decide +kernel) okM3
    (ne_main (.inr (.inr (.inl rfl)))).1 (ne_main (.inr (.inr (.inl rfl)))).2 inv
    (hpc.trans (by decide +kernel)) hra hin

/-! ## The simulation -/

/-- **`RelSim`** for the two whole programs: `main` matched step by step, the regions by the
    checkers' theorems. -/
theorem sim : Core.RelSim stepL stepR inL inR Inv Inv where
  dom := fun _ _ h => inv_dom h
  final := fun _ _ h _ => h
  seg := by
    intro l r inv hin
    obtain ⟨_, ok, hF, hG⟩ := inv.2 hin.2
    rcases ok with h | h | h | ⟨h1, _⟩
    · exact main_seg inv h hin
    · exact segF inv h (hF h) hin
    · exact segG inv h (hG h) hin
    · exact absurd hin.1 h1

end RelTests.ReplaceRV64
