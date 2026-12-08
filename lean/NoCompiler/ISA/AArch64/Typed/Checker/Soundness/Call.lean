import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Ret
import NoCompiler.Rel.Composition.CallProof
import NoCompiler.ISA.AArch64.Ext.Lemmas
import NoCompiler.Typed.Checker.Soundness.CallSpec
import NoCompiler.Typed.Checker.Soundness.Addr
import NoCompiler.Typed.Checker.Soundness.MemStore
import NoCompiler.Typed.Checker.Soundness.CallStep

/-
Calls (`bl`): the callee's whole run as one step of the caller.

The callee meets its signature with the memory frame (`MeetsF`) on a domain inside the
caller's. Its run is the caller's (`Core.Reach.lift`: its permission lies in the caller's, its
domain in the caller's); it starts in the callee's entry conditions (`callee_pre`), and where
it returns the type after the call holds (`Holds.afterCall`).
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-! ### The callee profile -/

theorem calleeOk_spec {g : Sig} (h : Fn.calleeOk g = true) :
    (∀ c ∈ g.entryCaps, c.guard = .tt ∧ ∃ x, c.kind = .bytes x ∧ x.fields = [] ∧ x.heap = false) ∧
    (∀ p ∈ g.inRegs, p.1 ≠ Reg.x30) ∧
    (∀ p ∈ g.outRegs, p.1 ∉ keptRegs ∧ ∀ y ∈ p.2.vars, y ∈ g.params ∨ y ∈ g.outVars) ∧
    (∀ y ∈ g.post.vars, y ∈ g.params ∨ y ∈ g.outVars) ∧
    g.outVars.Nodup ∧ (∀ y ∈ g.outVars, y ∉ g.params) := by
  unfold Fn.calleeOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, and_assoc] at h
  obtain ⟨hb, hi, ho, hp, hn, hov⟩ := h
  refine ⟨fun c hc => ?_, hi, fun p hp' => ?_, hp, hn, fun y hy => by simpa using hov y hy⟩
  · have := hb c hc
    simp only [beq_iff_eq] at this
    obtain ⟨hgd, hk⟩ := this
    refine ⟨hgd, ?_⟩
    split at hk
    · rename_i x hx
      simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hk
      exact ⟨x, hx, hk.1, hk.2⟩
    · cases hk
  · have := ho p hp'
    refine ⟨fun hm => ?_, this.2⟩
    have h1 := this.1
    rw [List.contains_iff_mem.2 hm] at h1
    cases h1

/-! ### A callee's steps are the caller's -/

theorem SysContract.Ok.mono {K : SysContract} {P P' : Perm} (hp : P.le P') {s : Arm64.State}
    (h : K.Ok P s) : K.Ok P' s := by
  obtain ⟨c, hc, hn, hok⟩ := h
  refine ⟨c, hc, hn, fun x hx => ?_⟩
  have := hok x hx
  split at this
  · rename_i hw; rw [if_pos hw]; exact hp.write x this
  · rename_i hw; rw [if_neg hw]; exact hp.read x this

theorem InstrOk.mono {P P' : Perm} (hp : P.le P') {i : Arm64.Instr} {s : Arm64.State}
    (h : InstrOk P i s) : InstrOk P' i s := by
  unfold InstrOk at h ⊢
  revert h
  cases access i s with
  | none => exact id
  | pure => exact id
  | rd a n => exact fun h j hj => hp.read _ (h j hj)
  | wr a n => exact fun h j hj => hp.write _ (h j hj)

theorem Step.mono {c : Code} {P P' : Perm} (hp : P.le P') {s s' : Arm64.State}
    (h : Step c P s s') : Step c P' s s' := by
  cases h with
  | exec hr hi hok hrun => exact .exec hr hi (hok.mono hp) hrun
  | ext hr hi hok hrun => exact .ext hr hi (ExtOk.mono hp hok) hrun
  | svc hr hi hok hst => exact .svc hr hi (hok.mono hp) hst

theorem Step.of_le {c : Code} {P P' : Perm} {s s' s1 : Arm64.State}
    (h1 : Step c P s s1) (h : Step c P' s s') : Step c P s s' := by
  cases h1 with
  | exec hr hi hok hrun =>
    obtain ⟨rfl, -, -⟩ := Step.upstream hi hok h
    exact .exec hr hi hok hrun
  | ext hr hi hok hrun =>
    obtain ⟨rfl, -, -⟩ := Step.extension hi h
    exact .ext hr hi hok hrun
  | svc hr hi hok hst =>
    cases h with
    | exec _ hi' hok' _ =>
      rw [hi] at hi'; cases hi'
      unfold InstrOk at hok'; rw [access_svc] at hok'; exact hok'.elim
    | ext _ he _ _ => rw [instrAt_none_of_extAt he] at hi; cases hi
    | svc _ _ _ hst' => exact .svc hr hi hok hst'

namespace Rel

/-- AAPCS64 integer register and return-link conventions. -/
def a64Abi : Core.Abi 64 NoCompiler.Reg where
  sp := 31
  link := 30
  preserved := A64.preservedRegs
  stackAlignment := 16
  linkTarget := id
  linkOk := fun link => decide (NoCompiler.aligned link 4)

theorem a64Abi_preserves (s t : Arm64.State) :
    a64Abi.preserves A64.reg s t ↔
      ∀ r ∈ A64.preservedRegs, A64.reg t r = A64.reg s r :=
  Iff.rfl

theorem a64Abi_checkEntry_eq (callee : Dom) (parent : Perm) (stackBytes : Nat) (sp link : Word) :
    a64Abi.checkEntry callee parent stackBytes sp link =
      NoCompiler.Rel.abi64Ok 16 4 callee parent stackBytes sp link :=
  rfl

/-- Thin `Core.CallTarget` adapter for AArch64 (`sp` 16-byte aligned, `x30` 4-byte aligned). -/
@[reducible] def a64Target : Core.CallTarget where
  State := Arm64.State
  Image := Code
  Perm := Perm
  Dom := Dom
  Word := Word
  Reg := BitVec 5
  decWord := inferInstance
  step := Step
  inD := InD
  domSub := Shared.Dom.sub
  permLe := Shared.Perm.le
  pc := Arm64.State.pc
  live := fun s => s.status = .Running
  liveOk := fun s => decide (s.status = .Running)
  live_sound := of_decide_eq_true
  sp := Arm64.State.sp
  link := fun s => s.readReg64 (.gpr 30#5)
  reg := fun s r => s.readReg64 (.gpr r)
  abiOk := fun callee P stackBytes s =>
    a64Abi.checkEntry callee P stackBytes s.sp (s.readReg64 (.gpr 30#5))
  AbiHolds := fun callee P stackBytes s =>
    NoCompiler.Rel.Abi64Holds 16 4 callee P stackBytes s.sp (s.readReg64 (.gpr 30#5))
  abi_sound := NoCompiler.Rel.abi64_sound
  loansOk := NoCompiler.Rel.checkLoans
  loans_sound := NoCompiler.Rel.checkLoans_sound
  inD_mono := fun sub h => ⟨sub _ h.1, h.2⟩
  step_mono := fun le h => h.mono le
  step_restrict := fun _ h h' => h.of_le h'

end Rel

/-! ### `bl` -/

theorem exec_bl (off : Word) (s : Arm64.State) :
    exec (.bl off) s = (s.writeReg64 (.gpr 30#5) (s.pc + 4#64)).setPC (s.pc + off) := by
  simp [exec, execInstWithSvc, Reg.lr]

theorem gpr?_x30 : gpr? (.gpr 30#5) = some Reg.x30 := rfl

theorem bl_fields (off : Word) (s : Arm64.State) :
    (exec (.bl off) s).mem = s.mem ∧ (exec (.bl off) s).vregs = s.vregs ∧
    (exec (.bl off) s).status = s.status ∧ (exec (.bl off) s).pc = s.pc + off ∧
    (∀ r, r ≠ Reg.x30 → reg (exec (.bl off) s) r = reg s r) ∧
    reg (exec (.bl off) s) Reg.x30 = s.pc + 4#64 := by
  obtain ⟨hm, hv, -, hst, -, -⟩ := writeReg64_gpr_fields (s := s) gpr?_x30 (s.pc + 4#64)
  rw [exec_bl]
  refine ⟨by simp [State.setPC, hm], by simp [State.setPC, hv], by simp [State.setPC, hst],
    by simp [State.setPC], fun r hr => ?_, ?_⟩
  · have := reg_writeReg64 (s := s) gpr?_x30 (s.pc + 4#64) r
    rw [ite_eq_right_iff.2 (fun e => (hr e).elim)] at this
    rw [← this]; rfl
  · have := reg_writeReg64 (s := s) gpr?_x30 (s.pc + 4#64) Reg.x30
    rw [ite_eq_left_iff.2 (fun e => (e rfl).elim)] at this
    rw [← this]; rfl

theorem exec_blr (rn : Arm64.Reg) (s : Arm64.State) :
    exec (.blr rn) s = (s.writeReg64 (.gpr 30#5) (s.pc + 4#64)).setPC (s.readReg64 rn) := by
  simp [exec, execInstWithSvc, Reg.lr]

theorem blr_fields (rn : Arm64.Reg) (s : Arm64.State) :
    (exec (.blr rn) s).mem = s.mem ∧ (exec (.blr rn) s).vregs = s.vregs ∧
    (exec (.blr rn) s).status = s.status ∧ (exec (.blr rn) s).pc = s.readReg64 rn ∧
    (∀ r, r ≠ Reg.x30 → reg (exec (.blr rn) s) r = reg s r) ∧
    reg (exec (.blr rn) s) Reg.x30 = s.pc + 4#64 := by
  obtain ⟨hm, hv, -, hst, -, -⟩ := writeReg64_gpr_fields (s := s) gpr?_x30 (s.pc + 4#64)
  rw [exec_blr]
  refine ⟨by simp [State.setPC, hm], by simp [State.setPC, hv], by simp [State.setPC, hst],
    by simp [State.setPC], fun r hr => ?_, ?_⟩
  · have := reg_writeReg64 (s := s) gpr?_x30 (s.pc + 4#64) r
    rw [ite_eq_right_iff.2 (fun e => (hr e).elim)] at this
    rw [← this]; rfl
  · have := reg_writeReg64 (s := s) gpr?_x30 (s.pc + 4#64) Reg.x30
    rw [ite_eq_left_iff.2 (fun e => (e rfl).elim)] at this
    rw [← this]; rfl

/-! ### The stack, by numbers -/

theorem stackRegion_mem_iff (s : Arm64.State) (n : Nat) (hn : n ≤ (reg s Reg.sp).toNat) (x : Word) :
    (Spec.stackRegion s n).mem x ↔
      (reg s Reg.sp).toNat - n ≤ x.toNat ∧ x.toNat < (reg s Reg.sp).toNat :=
  Shared.Region.below_mem_iff (reg s Reg.sp) n hn x

theorem callStack_spec {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {g : Sig} {cc : Int}
    (hc : f.callStack S g = some cc) :
    cc ≤ 0 ∧ (g.stack : Int) ≤ f.sig.stack + cc ∧ cc % 16 = 0 ∧
      ((reg s Reg.sp).toNat : Int) = (reg E.s0 Reg.sp).toNat + cc := by
  unfold Fn.callStack at hc
  cases he : S.reg Reg.sp with
  | none => rw [he] at hc; cases hc
  | some e =>
    rw [he] at hc
    simp only at hc
    cases ho : f.offOf e with
    | none => rw [ho] at hc; cases hc
    | some c =>
      rw [ho] at hc
      simp only at hc
      split at hc
      · rename_i hcond
        cases hc
        obtain ⟨h1, h2, h3⟩ := hcond
        obtain ⟨x, hx, hev⟩ := offOf_sound ho ι
        have hv : HasInt ι (reg s Reg.sp) e := h.regs _ (lookup_mem he)
        rw [C.spv x hx] at hev
        have hb := C.spBound
        have hsp := (reg E.s0 Reg.sp).isLt
        refine ⟨h1, h2, h3, ?_⟩
        rw [hv.toNat_eq (by omega) (by omega), hev]
      · cases hc

/-! ### The callee's clauses, lent from held capabilities -/

/-- Clause `i` of the callee: a byte range without fields, its footprint under the callee's
    valuation the instantiated range, inside a held capability (writable for a written clause). -/
theorem clause_lent {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι)
    {g : Sig} (hg : Fn.calleeOk g = true) {θ : Subst} {ls : List (BytesCap × HCap)}
    (hls : Typed.Fn.lends (f.styS S) g θ = some ls) (i : Nat) (hi : i < g.entryCaps.length) :
    ∃ hl : i < ls.length, ∃ x, g.entryCaps[i].kind = .bytes x ∧ g.entryCaps[i].guard = .tt ∧
      x.fields = [] ∧ x.heap = false ∧
      ls[i].1 = { x with base := x.base.subst θ, len := x.len.subst θ } ∧ ls[i].2 ∈ f.caps ∧
      (∀ y, g.entryCaps[i].fp (IExpr.upd ι θ) E.F y ↔ (ls[i].1.region ι).mem y) ∧
      (∀ y, (ls[i].1.region ι).mem y → ls[i].2.cap.fp ι E.F y) ∧
      (x.mode = .rw → ls[i].2.cap.exclusive = true) ∧
      0 ≤ ls[i].1.base.eval ι ∧ 0 ≤ ls[i].1.len.eval ι ∧
      ls[i].1.base.eval ι + ls[i].1.len.eval ι ≤ 2 ^ 64 := by
  obtain ⟨hb, -⟩ := calleeOk_spec hg
  obtain ⟨hlen, hget⟩ := Typed.Fn.lends_spec hls
  have hl : i < ls.length := by omega
  obtain ⟨hgd, x0, hk0, hf0, hh0⟩ := hb _ (List.getElem_mem hi)
  rcases hget i hi hl with ⟨x, hk, he, hlf⟩ | ⟨t, hk, -, -⟩
  · rw [hk0] at hk; cases hk
    obtain ⟨hm, -⟩ := Typed.Fn.lendFrom_spec hlf
    have hm' : ls[i].2 ∈ f.caps := hm
    obtain ⟨hb', hkb, hmode, -, r0, r1, r2, hfp⟩ :=
      lend_region (h.hypsS hs hE) (h.caps hs hE _ hm') hlf
    refine ⟨hl, x0, hk0, hgd, hf0, hh0, he, hm', fun y => ?_, hfp, fun hrw => ?_, r0, r1, r2⟩
    · unfold Cap.fp Cap.regions
      rw [hgd, he, hk0]
      simp [Constr.eval, BytesCap.region]
    · rw [he] at hmode
      simp only at hmode
      rcases hmode with e | e
      · rw [hrw] at e; cases e
      · simp [Cap.exclusive, hkb, e]
  · rw [hk0] at hk; cases hk

/-- The callee's entry conditions at the state after `bl`, its permission inside ours, and
    what it may write: held capabilities' bytes, or its stack below the call's sp. -/
theorem callee_pre {f : Fn} {E : Env} {P : Perm} {S : Ty} {s s1 : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι)
    (hsep : ∀ c ∈ f.caps, ∀ d ∈ f.caps, c.id ≠ d.id → c.cap.exclusive = true →
      ∀ x, c.cap.fp ι E.F x → ¬ d.cap.fp ι E.F x)
    {g : Sig} (hg : Fn.calleeOk g = true) {θ : Subst} {cc : Int}
    (hin : g.inRegs.all (fun p => match S.reg p.1 with
        | some e => f.entEqMod S e (p.2.subst θ)
        | none => false) = true)
    (hpre : f.ent S (g.pre.subst θ) = true)
    {ls : List (BytesCap × HCap)} (hls : Typed.Fn.lends (f.styS S) g θ = some ls)
    (hap : Typed.Fn.lendsApart (f.styS S) ls = true) (hcs : f.callStack S g = some cc)
    (hregs : ∀ r, r ≠ Reg.x30 → reg s1 r = reg s r) :
    Sig.Pre g E.T (IExpr.upd ι θ) E.F s1 ∧
      ((Sig.spec g E.T).perm (IExpr.upd ι θ, E.F) s1).le P ∧
      (∀ x, ((Sig.spec g E.T).perm (IExpr.upd ι θ, E.F) s1).writable x →
        (∃ c ∈ f.caps, c.cap.fp ι E.F x) ∨
        (((reg E.s0 Reg.sp).toNat : Int) + cc - g.stack ≤ x.toNat ∧
          (x.toNat : Int) < (reg E.s0 Reg.sp).toNat + cc)) := by
  have hs := C.sigOk
  have hE := C.caps
  obtain ⟨-, hi30, -⟩ := calleeOk_spec hg
  obtain ⟨hc0, hcst, -, hsp⟩ := callStack_spec C h hcs
  have hsp1 : ((reg s1 Reg.sp).toNat : Int) = (reg E.s0 Reg.sp).toNat + cc := by
    rw [hregs _ (by decide)]; exact hsp
  have hb := C.spBound
  have hK : g.stack ≤ (reg s1 Reg.sp).toNat := by omega
  have hsg : ∀ x, (Spec.stackRegion s1 g.stack).mem x →
      (Spec.stackRegion E.s0 f.sig.stack).mem x := by
    intro x hx
    rw [stackRegion_mem_iff s1 _ hK] at hx
    rw [stackRegion_mem_iff E.s0 _ hb]
    omega
  have hsg' : ∀ x, (Spec.stackRegion s1 g.stack).mem x →
      ((reg E.s0 Reg.sp).toNat : Int) + cc - g.stack ≤ x.toNat ∧
        (x.toNat : Int) < (reg E.s0 Reg.sp).toNat + cc := by
    intro x hx
    rw [stackRegion_mem_iff s1 _ hK] at hx
    omega
  have hentryMem : ∀ c ∈ g.entryCaps, ∃ i, ∃ hi : i < g.entryCaps.length, c = g.entryCaps[i] := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact ⟨i, hi, rfl⟩
  have hcl := clause_lent hs hE h hg hls
  -- every byte the callee may access is a held capability's or our stack's
  have hacc : ∀ c ∈ g.entryCaps, ∀ x, c.fp (IExpr.upd ι θ) E.F x →
      ∃ d ∈ f.caps, d.cap.fp ι E.F x ∧ (c.exclusive = true → d.cap.exclusive = true) := by
    intro c hc x hx
    obtain ⟨i, hi, rfl⟩ := hentryMem c hc
    obtain ⟨hl, xi, hk, -, -, -, -, mi, fpi, inci, exi, -⟩ := hcl i hi
    refine ⟨_, mi, inci x ((fpi x).1 hx), fun hex => exi ?_⟩
    simpa [Cap.exclusive, hk] using hex
  have hrd : ∀ x, ((Sig.spec g E.T).perm (IExpr.upd ι θ, E.F) s1).readable x →
      (∃ d ∈ f.caps, d.cap.fp ι E.F x) ∨ (Spec.stackRegion s1 g.stack).mem x := by
    rintro x ⟨r, hr, hm⟩
    simp only [Sig.spec, Spec.perm, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | hr | hr
    · simp only [Typed.Sig.readRegions, List.mem_flatMap, List.mem_filter] at hr
      obtain ⟨c, ⟨hc, -⟩, hrc⟩ := hr
      obtain ⟨d, hd, hfp, -⟩ := hacc c hc x ⟨r, hrc, hm⟩
      exact .inl ⟨d, hd, hfp⟩
    · simp only [Typed.Sig.writeRegions, List.mem_flatMap, List.mem_filter] at hr
      obtain ⟨c, ⟨hc, -⟩, hrc⟩ := hr
      obtain ⟨d, hd, hfp, -⟩ := hacc c hc x ⟨r, hrc, hm⟩
      exact .inl ⟨d, hd, hfp⟩
    · subst hr; exact .inr hm
  have hwr : ∀ x, ((Sig.spec g E.T).perm (IExpr.upd ι θ, E.F) s1).writable x →
      (∃ d ∈ f.caps, d.cap.exclusive = true ∧ d.cap.fp ι E.F x) ∨
        (Spec.stackRegion s1 g.stack).mem x := by
    rintro x ⟨r, hr, hm⟩
    simp only [Sig.spec, Spec.perm, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | hr
    · simp only [Typed.Sig.writeRegions, List.mem_flatMap, List.mem_filter] at hr
      obtain ⟨c, ⟨hc, hex⟩, hrc⟩ := hr
      obtain ⟨d, hd, hfp, hdx⟩ := hacc c hc x ⟨r, hrc, hm⟩
      exact .inl ⟨d, hd, hdx hex, hfp⟩
    · subst hr; exact .inr hm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hK⟩, ⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · -- registers
    intro p hp
    have := List.all_eq_true.1 hin p hp
    cases he : S.reg p.1 with
    | none => rw [he] at this; cases this
    | some e =>
      rw [he] at this
      have h1 : HasInt ι (reg s p.1) e := h.regs _ (lookup_mem he)
      have h2 := h.entEqMod hs hE this
      rw [hregs _ (hi30 p hp)]
      exact h1.congr' (by simpa using h2)
  · have := h.ent hs hE hpre
    simpa [Constr.holds] using this
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := hentryMem c hc
    obtain ⟨hl, x, hk, -, hf, hh, he, -, -, -, -, r0, r1, r2⟩ := hcl i hi
    intro _
    rw [hk]
    rw [he] at r0 r1 r2
    simp only [IExpr.eval_subst] at r0 r1 r2
    exact ⟨r0, r1, r2, by simp [hf], by simp [hh]⟩
  · intro i j hi hj hne hex y hx hy
    obtain ⟨hli, xi, hki, -, -, -, hei, mi, fpi, inci, exi, a0, a1, a2⟩ := hcl i hi
    obtain ⟨hlj, xj, hkj, -, -, -, hej, mj, fpj, incj, -, b0, b1, b2⟩ := hcl j hj
    have hxi := (fpi y).1 hx
    have hyj := (fpj y).1 hy
    have hrw : xi.mode = .rw := by simpa [Cap.exclusive, hki] using hex
    by_cases hid : ls[i].2.id = ls[j].2.id
    · have h1 := List.all_eq_true.1 hap (ls[i], i) (mem_zipIdx_of hli)
      have h2 := List.all_eq_true.1 h1 (ls[j], j) (mem_zipIdx_of hlj)
      rw [region_mem_iff a0 a1 a2] at hxi
      rw [region_mem_iff b0 b1 b2] at hyj
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.and_eq_true] at h2
      rcases h2 with ((e | e) | e) | e
      · exact hne e
      · exact e hid
      · rw [hei] at e; simp only at e; rw [hrw] at e; cases e.1
      · have hd := STy.ent_sound e (h.hypsS hs hE)
        simp only [Constr.holds, Constr.eval, Bool.or_eq_true, decide_eq_true_eq,
          IExpr.eval_add] at hd
        omega
    · exact hsep _ mi _ mj hid (exi hrw) y (inci y hxi) (incj y hyj)
  · intro c hc y hy hm
    obtain ⟨d, hd, hfp, -⟩ := hacc c hc y hy
    exact C.capsStack _ hd y hfp (hsg y hm)
  · rcases hrd x hx with ⟨d, hd, hfp⟩ | hm
    · exact C.perm _ hd x hfp
    · exact Shared.Perm.readable_of_writable (C.stackW x (hsg x hm))
  · rcases hwr x hx with ⟨d, hd, hex, hfp⟩ | hm
    · exact C.permW _ hd hex x hfp
    · exact C.stackW x (hsg x hm)
  · rcases hwr x hx with ⟨d, hd, -, hfp⟩ | hm
    · exact .inl ⟨d, hd, hfp⟩
    · exact .inr (hsg' x hm)

/-! ### The type after the call -/

theorem lookup_append_some {α β : Type} [BEq α] {l₁ l₂ : List (α × β)} {a : α} {b : β}
    (h : l₁.lookup a = some b) : (l₁ ++ l₂).lookup a = some b := by
  rw [List.lookup_append, h]; rfl

theorem lookup_append_none {α β : Type} [BEq α] {l₁ l₂ : List (α × β)} {a : α}
    (h : l₁.lookup a = none) : (l₁ ++ l₂).lookup a = l₂.lookup a := by
  rw [List.lookup_append, h]; rfl

/-- The `out` variables' renaming: the `i`-th to `x + k + i`. -/
theorem lookup_outs (x : Var) : ∀ (l : List Var) (k : Nat), l.Nodup → ∀ i (hi : i < l.length),
    ((l.zipIdx k).map fun (p : Var × Nat) => (p.1, IExpr.var (x + p.2))).lookup l[i] =
      some (IExpr.var (x + (k + i)))
  | [], _, _, i, hi => by simp at hi
  | y :: l, k, hn, i, hi => by
    rw [List.zipIdx_cons, List.map_cons]
    simp only [List.lookup]
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < l.length := by simp at hi; omega
      have hne : l[i] ≠ y := fun e => (List.nodup_cons.1 hn).1 (e ▸ List.getElem_mem _)
      have : (l[i] == y) = false := by simpa using hne
      simp only [List.getElem_cons_succ, this]
      rw [lookup_outs x l (k + 1) (List.nodup_cons.1 hn).2 i hi']
      congr 3; omega

/-- A length taken from an own heap unit mentions only the type's variables. -/
theorem unitArg_maxVar {S : Ty} {g : Sig} {y : Var} {e : IExpr} (h : Fn.unitArg S g y = some e) :
    e.maxVar ≤ S.maxVar := by
  unfold Fn.unitArg at h
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  split at hc
  · split at hc
    · obtain ⟨d, hd, hdc⟩ := List.exists_of_findSome?_eq_some hc
      split at hdc
      · rename_i u hk
        split at hdc
        · cases hdc
          have := Ty.le_maxVar_own hd
          unfold STy.capMaxVar at this
          rw [hk] at this
          simp only at this
          omega
        · cases hdc
      · cases hdc
    · cases hc
  · cases hc

theorem callInst_spec {S : Ty} {g : Sig} {θ : Subst} (h : Fn.callInst S g = some θ) :
    (∀ p ∈ θ, p.1 ∈ g.params ∧ p.2.maxVar ≤ S.maxVar) ∧ ∀ y ∈ g.params, ∃ e, θ.lookup y = some e := by
  unfold Fn.callInst at h
  obtain ⟨hlen, hget⟩ := mapM_some h
  have hp : ∀ i (hi : i < θ.length), θ[i].1 = g.params[i]'(by omega) ∧
      θ[i].2.maxVar ≤ S.maxVar := by
    intro i hi
    have := hget i (by omega) hi
    cases ha : Fn.callArg S g g.params[i] with
    | none => rw [ha] at this; cases this
    | some e =>
      rw [ha] at this
      simp only [Option.map_some, Option.some.injEq] at this
      rw [← this]
      refine ⟨rfl, ?_⟩
      unfold Fn.callArg at ha
      cases h0 : Fn.callArg0 S g g.params[i] with
      | some e0 =>
        rw [h0] at ha
        simp only [Option.orElse, Option.some.injEq] at ha
        subst ha
        unfold Fn.callArg0 at h0
        split at h0
        · exact Ty.le_maxVar_reg (lookup_mem h0)
        · obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 h0
          simp [IExpr.lit, IExpr.maxVar]
      | none =>
        rw [h0] at ha
        simp only [Option.orElse] at ha
        exact unitArg_maxVar ha
  refine ⟨fun p hp' => ?_, fun y hy => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
    obtain ⟨e1, e2⟩ := hp i hi
    exact ⟨e1 ▸ List.getElem_mem _, e2⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hi' : i < θ.length := by omega
    have e1 := (hp i hi').1
    have hm : (θ[i].1, θ[i].2) ∈ θ := List.getElem_mem hi'
    rw [e1] at hm
    exact Typed.lookup_some_of_mem hm

/-- The valuation after the call: the callee's `out` variables at `x, x + 1, …`. -/
def outVal (ι ι' : Val) (outs : List Var) (x : Var) : Val := fun v =>
  if x ≤ v then (match outs[v - x]? with | some y => ι' y | none => ι v) else ι v

theorem outVal_low {ι ι' : Val} {outs : List Var} {x v : Var} (h : v < x) :
    outVal ι ι' outs x v = ι v := by
  unfold outVal; rw [if_neg (Nat.not_le.2 h)]

/-- The renamed `out` variables and the instantiated parameters, under the valuation after
    the call: the callee's exit valuation. -/
theorem outVal_upd {S : Ty} {g : Sig} {θ : Subst} {ι ι' : Val} {x : Var}
    (hθ : Fn.callInst S g = some θ) (hnd : g.outVars.Nodup) (hov : ∀ y ∈ g.outVars, y ∉ g.params)
    (hx : S.maxVar < x) (hagree : ∀ y, y ∉ g.outVars → ι' y = IExpr.upd ι θ y) :
    ∀ y, y ∈ g.params ∨ y ∈ g.outVars →
      IExpr.upd (outVal ι ι' g.outVars x)
        (θ ++ g.outVars.zipIdx.map fun (p : Var × Nat) => (p.1, IExpr.var (x + p.2))) y = ι' y := by
  obtain ⟨hθk, hθl⟩ := callInst_spec hθ
  have hlow : ∀ v ≤ S.maxVar, outVal ι ι' g.outVars x v = ι v := fun v hv =>
    outVal_low (x := x) (v := v) (Nat.lt_of_le_of_lt hv hx)
  have hle : ∀ e : IExpr, e.maxVar ≤ S.maxVar → e.eval (outVal ι ι' g.outVars x) = e.eval ι :=
    fun e he => IExpr.eval_congr_max (fun y hy => hlow y (by omega))
  intro y hy
  by_cases ho : y ∈ g.outVars
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    have hn : θ.lookup g.outVars[i] = none :=
      lookup_none (fun p hp e => hov _ ho (e ▸ (hθk p hp).1))
    have := lookup_outs x g.outVars 0 hnd i hi
    simp only [IExpr.upd, lookup_append_none hn, this, Nat.zero_add, IExpr.eval_var]
    simp [outVal, hi]
  · have hp := hy.resolve_right ho
    obtain ⟨e, he⟩ := hθl y hp
    simp only [IExpr.upd, lookup_append_some he]
    rw [hagree y ho]
    simp only [IExpr.upd, he]
    exact hle e (hθk _ (lookup_mem he)).2

/-- The type after a call, with own capabilities `own` described by the state after it. -/
theorem Holds.afterCallG {f : Fn} {E : Env} {P : Perm} {S : Ty} {s s2 : Arm64.State} {ι ι' : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {g : Sig}
    (hor : ∀ p ∈ g.outRegs, p.1 ∉ keptRegs ∧ ∀ y ∈ p.2.vars, y ∈ g.params ∨ y ∈ g.outVars)
    (hpv : ∀ y ∈ g.post.vars, y ∈ g.params ∨ y ∈ g.outVars)
    (hnd : g.outVars.Nodup) (hov : ∀ y ∈ g.outVars, y ∉ g.params)
    {θ : Subst} (hθ : Fn.callInst S g = some θ) {cc : Int}
    (hpres : ∀ r ∈ preservedRegs, reg s2 r = reg s r)
    (hvr : ∀ i : Nat, 8 ≤ i → i < 16 → (s2.vregs.read (BitVec.ofNat 5 i)).truncate 64 =
      (s.vregs.read (BitVec.ofNat 5 i)).truncate 64)
    (hagree : ∀ y, y ∉ g.outVars → ι' y = IExpr.upd ι θ y)
    (hout : Sig.RegsHave ι' s2 g.outRegs) (hpost : g.post.holds ι')
    (hmem : MemOk f E s2.mem)
    (hsl : ∀ p ∈ S.slots, cc ≤ p.1 → s2.mem.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1) =
      s.mem.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1))
    (hsl4 : ∀ p ∈ S.slots4, cc ≤ p.1 → s2.mem.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1) =
      s.mem.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1))
    (hrun : s2.status = .Running) {own : List HCap}
    (hown : ∃ F, OwnOk f E own s2.mem (outVal ι ι' g.outVars (f.freshAt S)) F) :
    Holds f E { Fn.afterCallAt S g θ cc (f.freshAt S) with own := own } s2
        (outVal ι ι' g.outVars (f.freshAt S)) ∧
      ∀ v < f.fresh, outVal ι ι' g.outVars (f.freshAt S) v = ι v := by
  have hx : S.maxVar < f.freshAt S := by unfold Fn.freshAt; omega
  have hxf : f.fresh ≤ f.freshAt S := by unfold Fn.freshAt; omega
  have hρ := outVal_upd (ι := ι) hθ hnd hov hx hagree
  generalize f.freshAt S = x at hx hxf hρ hown ⊢
  have hlow : ∀ v ≤ S.maxVar, outVal ι ι' g.outVars x v = ι v := fun v hv =>
    outVal_low (x := x) (v := v) (Nat.lt_of_le_of_lt hv hx)
  have hle : ∀ e : IExpr, e.maxVar ≤ S.maxVar → e.eval (outVal ι ι' g.outVars x) = e.eval ι :=
    fun e he => IExpr.eval_congr_max (fun y hy => hlow y (by omega))
  have hsc : ∀ e : IExpr, (∀ y ∈ e.vars, y ∈ g.params ∨ y ∈ g.outVars) →
      (e.subst (θ ++ g.outVars.zipIdx.map fun (p : Var × Nat) => (p.1, IExpr.var (x + p.2)))).eval
        (outVal ι ι' g.outVars x) = e.eval ι' := by
    intro e he
    rw [IExpr.eval_subst]
    exact IExpr.eval_congr e (fun y hy => hρ y (he y hy))
  refine ⟨⟨fun p hp => ?_, fun p hp => ?_, trivial, fun y hy => ?_, hmem,
    fun i h1 h2 hi => (hvr i h1 h2).trans (h.vregs i h1 h2 hi), fun p hp => ?_, fun p hp => ?_, hrun,
    hown⟩, fun v hv => outVal_low (x := x) (v := v) (Nat.lt_of_lt_of_le hv hxf)⟩
  · simp only [Fn.afterCallAt, List.mem_append, List.mem_filter, List.mem_map] at hp
    rcases hp with ⟨hp, hpr⟩ | ⟨q, hq, rfl⟩
    · rw [hpres _ (by simpa using hpr)]
      exact (h.regs p hp).of_eq (hle _ (Ty.le_maxVar_reg hp)).symm
    · exact (hout q hq).of_eq (hsc _ (hor q hq).2).symm
  · simp only [Fn.afterCallAt, List.mem_cons] at hp
    rcases hp with rfl | hp
    · unfold Constr.holds at hpost ⊢
      rw [Constr.eval_subst]
      rw [Constr.eval_congr _ (fun y hy => hρ y (hpv y hy))]
      exact hpost
    · exact (Constr.holds_congr (fun y hy => (hlow y (by
        have := Ty.le_maxVar_fact hp; omega)).symm)).1 (h.facts p hp)
  · rw [outVal_low (x := x) (v := y) (Nat.lt_of_lt_of_le (C.protLt y hy) hxf)]
    exact h.prot y hy
  · simp only [Fn.afterCallAt, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨hp, hc⟩ := hp
    obtain ⟨a, b, -, c⟩ := h.slots p hp
    replace c := slotVal8.mp c
    refine ⟨a, b, Int.emod_one _, slotVal8.mpr ?_⟩
    rw [hsl p hp hc]
    exact c.of_eq (hle _ (Ty.le_maxVar_slot hp)).symm
  · simp only [Fn.afterCallAt, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨hp, hc⟩ := hp
    obtain ⟨a, b, -, c⟩ := h.slots4 p hp
    replace c := slotVal4.mp c
    refine ⟨a, b, Int.emod_one _, slotVal4.mpr ?_⟩
    rw [hsl4 p hp hc, c, hle _ (Ty.le_maxVar_slot4 hp)]

theorem Holds.afterCall {f : Fn} {E : Env} {P : Perm} {S : Ty} {s s2 : Arm64.State} {ι ι' : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {g : Sig} (hg : Fn.calleeOk g = true)
    {θ : Subst} (hθ : Fn.callInst S g = some θ) {cc : Int}
    (hpres : ∀ r ∈ preservedRegs, reg s2 r = reg s r)
    (hvr : ∀ i : Nat, 8 ≤ i → i < 16 → (s2.vregs.read (BitVec.ofNat 5 i)).truncate 64 =
      (s.vregs.read (BitVec.ofNat 5 i)).truncate 64)
    (hagree : ∀ y, y ∉ g.outVars → ι' y = IExpr.upd ι θ y)
    (hout : Sig.RegsHave ι' s2 g.outRegs) (hpost : g.post.holds ι')
    (hmem : MemOk f E s2.mem)
    (hsl : ∀ p ∈ S.slots, cc ≤ p.1 → s2.mem.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1) =
      s.mem.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1))
    (hsl4 : ∀ p ∈ S.slots4, cc ≤ p.1 → s2.mem.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1) =
      s.mem.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1))
    (hrun : s2.status = .Running) (hown : ∃ F, OwnOk f E S.own s2.mem ι F) :
    Holds f E (f.afterCall S g θ cc) s2 (outVal ι ι' g.outVars (f.freshAt S)) ∧
      ∀ v < f.fresh, outVal ι ι' g.outVars (f.freshAt S) v = ι v := by
  obtain ⟨-, -, hor, hpv, hnd, hov⟩ := calleeOk_spec hg
  have hx : S.maxVar < f.freshAt S := by unfold Fn.freshAt; omega
  exact h.afterCallG C hor hpv hnd hov hθ hpres hvr hagree hout hpost hmem hsl hsl4 hrun
    (hown.elim fun F ho => ⟨F, ho.congr fun c hc y hy => (outVal_low (Nat.lt_of_le_of_lt
      (Nat.le_trans (capVars_le hy) (Ty.le_maxVar_own hc)) hx)).symm⟩)

/-! ### The call -/

theorem step_det {c : Code} {P : Perm} {s s' : Arm64.State} {i : Arm64.Instr}
    (hi : instrAt c s.pc = some i) (hok : InstrOk P i s) (h : Step c P s s') : s' = exec i s :=
  (Step.upstream hi hok h).1

theorem pcOf_aligned {f : Fn} (h : f.entry.toNat % 4 = 0) (k : Nat) : aligned (f.pcOf k) 4 := by
  unfold aligned Fn.pcOf
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- What `f` assumes of its callees: each meets its signature with the memory frame on a
    domain inside `D` that misses `f`'s code. -/
def Fn.CalleesWith (f : Fn) (c : Code) (D : Dom) (T : TokEnv)
    (resolved : Word → Sig → Dom → Prop) : Prop :=
  ∀ p ∈ f.callees, ∃ Dg, MeetsFA c Dg p.1 T p.2 ∧ Dg.sub D ∧
    (∀ j < f.span, ¬ Dg.mem (f.pcOf j)) ∧ resolved p.1 p.2 Dg

abbrev Fn.CalleesOk (f : Fn) (c : Code) (D : Dom) (T : TokEnv) : Prop :=
  f.CalleesWith c D T (fun _ _ _ => True)

/-- The process ended (an `exit` system call, in the callee or here). -/
def Exited (s : Arm64.State) : Prop := ∃ code, s.status = .Exited code

theorem Exited.not_inD {D : Dom} {s : Arm64.State} (h : Exited s) : ¬ InD D s := by
  obtain ⟨code, hc⟩ := h
  intro hd
  rw [hd.2] at hc
  cases hc

/-- The process ended and `f`'s signature allows it (`exits`): `Spec.Done`'s second case. -/
def Fn.Ended (f : Fn) (s : Arm64.State) : Prop := f.sig.exits.Allows ∧ Exited s

theorem Fn.Ended.not_inD {f : Fn} {D : Dom} {s : Arm64.State} (h : f.Ended s) : ¬ InD D s :=
  h.2.not_inD

/-- Where the callee returns, from the caller's view: at x30, running, the kept registers and
    vector halves as at the call, the memory as `MemOk` says, the type after the call. -/
def AfterCall (f : Fn) (E : Env) (S : Ty) (s : Arm64.State) (ι : Val) (g : Sig) (θ : Subst)
    (cc : Int) (s1 s2 : Arm64.State) : Prop :=
  s2.pc = reg s1 Reg.x30 ∧ s2.status = .Running ∧
    (∀ r ∈ preservedRegs, reg s2 r = reg s r) ∧
    (∀ i : Nat, 8 ≤ i → i < 16 → (s2.vregs.read (BitVec.ofNat 5 i)).truncate 64 =
      (s.vregs.read (BitVec.ofNat 5 i)).truncate 64) ∧ MemOk f E s2.mem ∧
    ∃ ι2, Holds f E (f.afterCall S g θ cc) s2 ι2 ∧ ∀ v < f.fresh, ι2 v = ι v

/-- The callee's entry conditions at `s1` (the state after the jump to it, registers but x30
    and memory as at `s`), its permission inside ours, and what its return gives us. -/
theorem callee_setup {f : Fn} {E : Env} {P : Perm} {S : Ty}
    {s : Arm64.State} {ι : Val} (C : RuleCtx f E P s ι) (h : Holds f E S s ι)
    (hsep : ∀ c ∈ f.caps, ∀ d ∈ f.caps, c.id ≠ d.id → c.cap.exclusive = true →
      ∀ x, c.cap.fp ι E.F x → ¬ d.cap.fp ι E.F x)
    (hsp0 : aligned (reg E.s0 Reg.sp) 16)
    {g : Sig} (hgok : Fn.calleeOk g = true) (hgx : g.exits.Allows → f.sig.exits.Allows)
    (hf : f.fieldless = true) {θ : Subst} {cc : Int}
    (hθ : Fn.callInst S g = some θ) (hcs : f.callStack S g = some cc)
    (hin : g.inRegs.all (fun p => match S.reg p.1 with
        | some e => f.entEqMod S e (p.2.subst θ)
        | none => false) = true)
    (hpre : f.ent S (g.pre.subst θ) = true)
    {ls : List (BytesCap × HCap)} (hls : Typed.Fn.lends (f.styS S) g θ = some ls)
    (hlsok : Typed.Fn.lendsApart (f.styS S) ls = true)
    {Dg : Dom} {t : Word}
    {s1 : Arm64.State} (hm1 : s1.mem = s.mem) (hv1 : s1.vregs = s.vregs)
    (hst1 : s1.status = s.status) (hpc1 : s1.pc = t)
    (hr1 : ∀ r, r ≠ Reg.x30 → reg s1 r = reg s r) (hret : ¬ Dg.mem (reg s1 Reg.x30))
    (hretal : aligned (reg s1 Reg.x30) 4) :
    Entry Dg t s1 ∧ (Sig.spec g E.T).pre (IExpr.upd ι θ, E.F) s1 ∧
      Mapped ((Sig.spec g E.T).perm (IExpr.upd ι θ, E.F) s1) s1.mem ∧
      ((Sig.spec g E.T).perm (IExpr.upd ι θ, E.F) s1).le P ∧
      ∀ s2, (¬ InD Dg s2 ∧ ((Sig.spec g E.T).Done (IExpr.upd ι θ, E.F) s1 s2 ∧
        Frame ((Sig.spec g E.T).perm (IExpr.upd ι θ, E.F) s1) s1.mem s2.mem)) →
        AfterCall f E S s ι g θ cc s1 s2 ∨ (f.Ended s2 ∧ MemOk f E s2.mem) := by
  obtain ⟨hPre, hle, hW⟩ := callee_pre C h hsep hgok hin hpre hls hlsok hcs hr1
  obtain ⟨-, -, hc16, hsp⟩ := callStack_spec C h hcs
  have hentry : Entry Dg t s1 := by
    refine ⟨hpc1, by rw [hst1]; exact h.run, hret, hretal, ?_⟩
    unfold aligned
    rw [hr1 _ (by decide)]
    unfold aligned at hsp0
    omega
  have hmap : Mapped ((Sig.spec g E.T).perm (IExpr.upd ι θ, E.F) s1) s1.mem :=
    ⟨fun x hx => by rw [hm1]; exact C.mapped x (hle.read x hx),
     fun x hx => by rw [hm1]; exact C.mappedW x (hle.write x hx)⟩
  refine ⟨hentry, hPre, hmap, hle, fun s2 hq => ?_⟩
  obtain ⟨-, hdone, hfr⟩ := hq
  -- the memory: only bytes the callee may write changed
  have hmem : MemOk f E s2.mem := by
    refine h.mem.store hf ⟨fun a => by rw [hfr.2.1, hm1], fun a ha => by rw [← hm1]; exact hfr.2.2 a ha⟩
      (fun x hx => ?_)
    rw [hfr.1 x (fun hw => hx (C.hP0 x (hle.write x hw))), hm1]
  rcases hdone with ⟨hrun2, hpc2, hpres, hpost⟩ | hex
  rotate_left
  · exact .inr ⟨⟨hgx hex.1, hex.2⟩, hmem⟩
  refine .inl ?_
  obtain ⟨ι', F', hag, hout, hph, -⟩ := hpost
  have hsl : ∀ p ∈ S.slots, cc ≤ p.1 → s2.mem.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1) =
      s.mem.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1) := by
    intro p hp hc
    obtain ⟨a1, a2, -, -⟩ := h.slots p hp
    obtain ⟨b1, b2, b3⟩ := slot_byte C a1 a2
    apply read64_congr
    intro i hi
    rw [← hm1]
    apply hfr.1
    intro hw
    rcases hW _ hw with ⟨d, hd, hfp⟩ | ⟨-, hlt⟩
    · exact C.capsStack _ hd _ hfp (b3 i hi)
    · rw [toNat_add_ofNat (by omega)] at hlt
      omega
  have hsl4 : ∀ p ∈ S.slots4, cc ≤ p.1 → s2.mem.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1) =
      s.mem.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1) := by
    intro p hp hc
    obtain ⟨a1, a2, -, -⟩ := h.slots4 p hp
    obtain ⟨b1, b2, b3⟩ := slot4_byte C a1 a2
    apply read32_congr
    intro i hi
    rw [← hm1]
    apply hfr.1
    intro hw
    rcases hW _ hw with ⟨d, hd, hfp⟩ | ⟨-, hlt⟩
    · exact C.capsStack _ hd _ hfp (b3 i hi)
    · rw [toNat_add_ofNat (by omega)] at hlt
      omega
  have hpr : ∀ r ∈ preservedRegs, reg s2 r = reg s r := fun r hr => by
    rw [hpres.1 r hr, hr1 r (by intro e; subst e; revert hr; decide)]
  have hvr : ∀ i : Nat, 8 ≤ i → i < 16 → (s2.vregs.read (BitVec.ofNat 5 i)).truncate 64 =
      (s.vregs.read (BitVec.ofNat 5 i)).truncate 64 := fun i h1 h2 => by
    rw [hpres.2 i h1 h2, hv1]
  -- the own capabilities: apart from what the callee may write
  have hown : ∃ F, OwnOk f E S.own s2.mem ι F := by
    obtain ⟨Fo, ho⟩ := h.own
    refine ⟨Fo, ho.store fun x ⟨c, hc, _, hx⟩ => ?_⟩
    rw [← hm1]
    apply hfr.1
    intro hw
    rcases hW _ hw with ⟨d, hd, hfp⟩ | ⟨hge, hlt⟩
    · refine ho.apart c hc d hd (.inl (ho.excl c hc)) x hx ?_
      exact ((cap_congr (T := E.T) (fun y hy =>
        h.prot y (param_protected (capVars_params C.sigOk d hd y hy)))).1 x).1 hfp
    · obtain ⟨hc0, hcst, -, -⟩ := callStack_spec C h hcs
      have hb := C.spBound
      exact ho.stack c hc x hx ((stackRegion_mem_iff E.s0 f.sig.stack hb x).2 ⟨by omega, by omega⟩)
  obtain ⟨hH, hlow⟩ := h.afterCall C hgok hθ (cc := cc) (s2 := s2) (ι' := ι') hpr hvr hag hout hph
    hmem hsl hsl4 hrun2 hown
  exact ⟨hpc2, hrun2, hpr, hvr, hmem, _, hH, hlow⟩

namespace Spec

/-- Machine boundary of a typed call. The signature precondition supplies the logical arguments. -/
def callContract {α : Type} (sp : Spec α) (a : α) (D : Dom) (entry : Word) (s : Arm64.State) :
    Core.CallContract Rel.a64Target where
  target := entry
  returnAddr := some (s.readReg64 (.gpr 30#5))
  callee := D
  arguments := []
  stackBytes := sp.stack
  loans := sp.perm a s

theorem callContract_holds {α : Type} (sp : Spec α) {D : Dom} {entry : Word}
    {s : Arm64.State} {P : Perm} (a : α) (he : Entry D entry s) (hP : (sp.perm a s).le P) :
    (sp.callContract a D entry s).Holds P s := by
  refine ⟨he.pc, he.live, fun _ h => Option.some.inj h, ?_, ?_, hP⟩
  · simp [callContract]
  · exact NoCompiler.Rel.abi64_of_frame he.sp he.retAligned he.ret
      (by
        change stackRegion s sp.stack ∈ (sp.perm a s).wr
        simp [perm]) hP

end Spec

/-- What the callee promises at `s1`, from the caller's view: its run, total or not, keeps
    to our permission and domain and returns as `AfterCall` says. -/
def CalleeRun (c : Code) (P : Perm) (D : Dom) (Dg : Dom) (t : Word) (T : TokEnv) (g : Sig)
    (a : Val × TokFp) (s1 : Arm64.State) (R : Arm64.State → Prop) : Prop :=
  MeetsFA c Dg t T g ∧ Dg.sub D ∧ Entry Dg t s1 ∧ (Sig.spec g T).pre a s1 ∧
    Mapped ((Sig.spec g T).perm a s1) s1.mem ∧ ((Sig.spec g T).perm a s1).le P ∧
    ∀ s2, (¬ InD Dg s2 ∧ ((Sig.spec g T).Done a s1 s2 ∧
      Frame ((Sig.spec g T).perm a s1) s1.mem s2.mem)) → R s2

/-- Compose the concrete call instruction, the checked ABI boundary, and the callee return. -/
theorem CalleeRun.afterStep {c : Code} {P : Perm} {D Dg : Dom} {t : Word} {T : TokEnv} {g : Sig}
    {a : Val × TokFp} {s s1 : Arm64.State} {R : Arm64.State → Prop}
    (h : CalleeRun c P D Dg t T g a s1 R) (hpr : Protected c P) (hp : g.isPartial = false)
    (hd : InD D s) (hstep : Step c P s s1) (hdet : ∀ u, Step c P s u → u = s1) :
    Reach c P D R s := by
  obtain ⟨hm, hDg, he, hpre, hmap, hle, hpost⟩ := h
  let spec := Sig.spec g T
  let contract := spec.callContract a Dg t s1
  refine Rel.a64Target.callOfHolds (c := contract) (extra := fun u => u = s1)
    (returned := fun u v => spec.Done a u v ∧ Frame (spec.perm a u) u.mem v.mem)
    ?_ hDg ?_ ?_
  · refine Core.Reach.one hd ⟨s1, hstep⟩ ?_
    intro u hu
    rw [hdet u hu]
    exact ⟨spec.callContract_holds a he hle, rfl⟩
  · intro u _ hu
    subst u
    exact hm.total hp a s1 he hpre hmap (fun x hx => hpr x (hle.write x hx))
  · intro u v _ hu outside result
    subst u
    exact .done (hpost v ⟨outside, result⟩)

theorem CalleeRun.reachP {c : Code} {P : Perm} {D Dg : Dom} {t : Word} {T : TokEnv} {g : Sig}
    {a : Val × TokFp} {s1 : Arm64.State} {R : Arm64.State → Prop}
    (h : CalleeRun c P D Dg t T g a s1 R) (hpr : Protected c P) : ∀ n, ReachP c P D R n s1 := by
  obtain ⟨hm, hDg, he, hpre, hmap, hle, hpost⟩ := h
  exact fun n => Core.ReachP.mono hpost
    (Rel.a64Target.liftPrefix hDg ((Sig.spec g T).callContract_holds a he hle).loans
      (hm.partial a s1 he hpre hmap (fun x hx => hpr x (hle.write x hx)) n))

/-- **A tail call** (`b` to a callee in the table, the frame given back), unpacked: the step to
    the callee and its run, returning (to the caller's caller) with the exit conditions. -/
theorem tail_parts {f : Fn} {c : Code} {D : Dom} {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (hst : f.structOk = true) (he : Entry D f.entry s0)
    (hpre0 : Sig.Pre f.sig T ιp F s0) {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    {off : Word} {resolved : Word → Sig → Dom → Prop}
    (C : RuleCtx f (f.env T ιp F s0) ((Sig.spec f.sig T).perm (ιp, F) s0) s ι)
    (h : Holds f (f.env T ιp F s0) S s ι) (hpc : s.pc = f.pcOf k)
    (hsep : ∀ c ∈ f.caps, ∀ d ∈ f.caps, c.id ≠ d.id → c.cap.exclusive = true →
      ∀ x, c.cap.fp ι F x → ¬ d.cap.fp ι F x)
    (hcall : f.CalleesWith c D T resolved)
    (hi : instrAt c s.pc = some (.b off)) (hok : f.tailOk k S off = true) :
    ∃ g Dg a, f.callees.lookup (f.pcOf k + off) = some g ∧ resolved (f.pcOf k + off) g Dg ∧
      (!g.isPartial || f.sig.isPartial) = true ∧
      Step c ((Sig.spec f.sig T).perm (ιp, F) s0) s (exec (.b off) s) ∧
      CalleeRun c ((Sig.spec f.sig T).perm (ιp, F) s0) D Dg (f.pcOf k + off) T g a
        (exec (.b off) s) (fun s' => ¬ InD D s' ∧
          ((Sig.spec f.sig T).Done (ιp, F) s0 s' ∧
            Frame ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem s'.mem)) := by
  unfold Fn.tailOk at hok
  cases hgl : f.callees.lookup (f.pcOf k + off) with
  | none => rw [hgl] at hok; cases hok
  | some g =>
  rw [hgl] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hgok, hgp⟩, hf⟩, hkept⟩, hok⟩ := hok
  cases hθ : Fn.callInst S g with
  | none => rw [hθ] at hok; cases hok
  | some θ =>
  cases hcs : f.callStack S g with
  | none => rw [hθ, hcs] at hok; cases hok
  | some cc =>
  rw [hθ, hcs] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hin, hpre⟩, hlsok⟩, hout⟩ := hok
  cases hls : Typed.Fn.lends (f.styS S) g θ with
  | none => rw [hls] at hlsok; cases hlsok
  | some ls =>
  rw [hls] at hlsok
  simp only [Bool.and_eq_true] at hlsok
  replace hlsok := hlsok.1
  have hE := env_caps hst hpre0
  have hk := kept_eq hst h hE hkept
  obtain ⟨Dg, hmeets, hDg, _, linked⟩ := hcall _ (lookup_mem hgl)
  have hx30 : reg (exec (.b off) s) Reg.x30 = reg s0 Reg.x30 := by
    rw [exec_b]; exact hk _ (List.mem_cons_self ..)
  obtain ⟨hentry, hPre, hmap, hle, hpost⟩ := callee_setup (s1 := exec (.b off) s) C h hsep he.sp
    hgok (structOk_exits C.struct (lookup_mem hgl)) hf hθ hcs hin hpre hls hlsok (by rw [exec_b]; rfl) (by rw [exec_b]; rfl)
    (by rw [exec_b]; rfl) (by rw [exec_b, hpc]; try rfl) (fun r _ => by rw [exec_b]; rfl)
    (by rw [hx30]; exact fun hm => he.ret (hDg _ hm)) (by rw [hx30]; exact he.retAligned)
  obtain ⟨hallow, hrun'⟩ := Lower.checkScalar_sound h.run ((Sig.spec f.sig T).perm (ιp, F) s0) (Lower.checkScalar_b off)
  refine ⟨g, Dg, _, rfl, linked, hgp, .exec h.run hi hallow hrun', hmeets, hDg,
    hentry, hPre, hmap, hle, fun s2 hq => ?_⟩
  rcases hpost s2 hq with ⟨hpc2, hrun2, hpr, hvr, hmem, ι2, hH, _⟩ | ⟨hex, hmem⟩
  rotate_left
  · exact ⟨hex.not_inD, .inr hex, hmem.frame, hmem.mono.1, hmem.mono.2⟩
  rw [hx30] at hpc2
  refine ⟨fun hd => he.ret (by rw [← hpc2]; exact hd.1), .inl ⟨hrun2, hpc2, ⟨fun r hr => ?_, fun i h1 h2 => ?_⟩,
    retOut_post hst hpre0 hH hout (fun _ => rfl) rfl⟩, hmem.frame, hmem.mono.1, hmem.mono.2⟩
  · rw [hpr r hr]; exact hk r (List.mem_cons_of_mem _ hr)
  · rw [hvr i h1 h2]; simpa [Fn.env] using h.vregs i h1 h2 (by simp [retKept_vdirty hkept])

/-- **A tail call**, total. -/
theorem tail_sound {f : Fn} {c : Code} {D : Dom} {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (hp : f.sig.isPartial = false) (hst : f.structOk = true)
    (he : Entry D f.entry s0)
    (hpre0 : Sig.Pre f.sig T ιp F s0) {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    {off : Word}
    (C : RuleCtx f (f.env T ιp F s0) ((Sig.spec f.sig T).perm (ιp, F) s0) s ι)
    (h : Holds f (f.env T ιp F s0) S s ι) (hpc : s.pc = f.pcOf k)
    (hsep : ∀ c ∈ f.caps, ∀ d ∈ f.caps, c.id ≠ d.id → c.cap.exclusive = true →
      ∀ x, c.cap.fp ι F x → ¬ d.cap.fp ι F x)
    (hcall : f.CalleesOk c D T) (hpr : Protected c ((Sig.spec f.sig T).perm (ιp, F) s0))
    (hi : instrAt c s.pc = some (.b off)) (hd : InD D s) (hok : f.tailOk k S off = true) :
    Reach c ((Sig.spec f.sig T).perm (ιp, F) s0) D (fun s' => ¬ InD D s' ∧
      ((Sig.spec f.sig T).Done (ιp, F) s0 s' ∧
        Frame ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem s'.mem)) s := by
  obtain ⟨g, Dg, a, _, _, hgp, hstep, hrun⟩ := tail_parts hst he hpre0 C h hpc hsep hcall hi hok
  have hg : g.isPartial = false := by rw [hp] at hgp; simpa using hgp
  exact hrun.afterStep hpr hg hd hstep (fun _ hs' => step_det hi trivial hs')

end NoCompiler.A64
