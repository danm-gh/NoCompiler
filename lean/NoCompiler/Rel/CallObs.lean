import NoCompiler.Rel.Point
import NoCompiler.Typed.Sound.Prog

/-
The type checker's guarantees at calls and returns, exported (review 11ea12de points 3 and 2).

`Fn.check_sound` concludes only `Meets` (every run from an admitted entry stays in the function and
ends in `Done`). What the call rule knows at a `jal ra` (the callee's precondition) and what the
return rule knows at a `ret` (`ra` still holds the entry's return address) is proved inside that
proof but not exported. This file exports both, reusing the per-instruction part of the soundness
proof (`Fn.runStep`) with one more `Runner` (`Runner.obs`):

* `ObsAt c A J D u`: if `u` (inside `D`, live) is a `jal ra`, the callee's entry state satisfies
  `A` (indexed by the entry); if it is a `jalr`, its target is in the row's jump table `J u.pc`.
  `CallObsFrom`: this at every state a run from `s` reaches inside `D`.
* `MeetsO` = `Meets` ∧ the entry is in `D` ∧ `CallObsFrom` from every admitted entry satisfying
  `A` at that entry.
* `Fn.check_soundO`: a function the checker accepts, whose callees meet `MeetsO`, meets `MeetsO`,
  given (Bool) `noIndirect` — its only `jalr` is `ret` (`jalr x0, 0(ra)`, not a tail call) — and
  two conditions on `A`/`J`: each of its call sites `q` establishes `A` for the callee from the
  callee's precondition and `ra = q + 4`; `A` at its own entry puts `ra` into `J` of its `ret`s.
  At a point of the function the observation comes from the point's type (`Fn.obsAt_of_inv`:
  the call rule's precondition, and the return rule's `ra` = entry `ra`); inside a callee, from
  the callee's `MeetsO`.
* `Prog.check_soundO`: Theorem D with `MeetsO` (same induction as `Prog.check_sound`).
* `Prog.check_soundR`: the same with `A` built from per-entry facts and the `ret` rows (`ARet`).

Proved once for the original program, so that a whole-program argument can use what the type
checker knows at every call and `ret` without re-checking the program.
-/
namespace NoCompiler.Rel
open NoCompiler.Typed

section defs
variable (c : Code) (A : Word → State → Prop) (J : Word → List Word)

/-- At a live `jal ra` inside `D` the callee entry satisfies `A`; a live `jalr` lands in `J`. -/
def ObsAt (D : Dom) (u : State) : Prop :=
  D.mem u.pc → u.exit = none →
    (∀ (off : BitVec 21) (u₁ : State), c.instr u.pc = some (.jal 1 off) →
      NoCompiler.exec (.jal 1 off) u = some u₁ → A u₁.pc u₁) ∧
    (∀ (rd rs : Reg) (off : BitVec 12) (u₁ : State), c.instr u.pc = some (.jalr rd rs off) →
      NoCompiler.exec (.jalr rd rs off) u = some u₁ → u₁.pc ∈ J u.pc)

/-- Every state reached from `s` inside `D`. -/
def CallObsFrom (D : Dom) (s : State) : Prop := ∀ u, Steps c D s u → ObsAt c A J D u

/-- Every state after at least one step from `s`. -/
def ObsAfter (D : Dom) (s : State) : Prop :=
  ∀ u₁ u, D.mem s.pc → Step c Perm.top s u₁ → Steps c D u₁ u → ObsAt c A J D u

/-- `Meets`, the entry inside `D`, and the observation on every run from an admitted entry
    satisfying `A`. -/
def MeetsO (D : Dom) (entry : Word) (T : TokEnv) (σ : Sig) : Prop :=
  Meets c D entry T σ ∧ (∀ a s, Entry D entry s → (σ.spec T).pre a s → D.mem entry) ∧
    ∀ a s, Entry D entry s → (σ.spec T).pre a s → A entry s → CallObsFrom c A J D s
end defs

/-- A `jalr` of a function's own code leaves its region (it is a `ret`). -/
def LeaveAt (c : Code) (D : Dom) (u : State) : Prop :=
  D.mem u.pc → u.exit = none → ∀ (rd rs : Reg) (off : BitVec 12) (u₁ : State),
    c.instr u.pc = some (.jalr rd rs off) → NoCompiler.exec (.jalr rd rs off) u = some u₁ →
    ¬ D.mem u₁.pc

/-- The function's only `jalr` instructions are returns `jalr x0, 0(ra)` that the checker
    accepts as returns (not as tail calls). -/
def noIndirect (f : Fn) (c : Code) : Bool :=
  (List.range f.size).all fun k => match c.instr (f.pcOf k) with
    | some (.jalr rd rs off) => rd == 0 && rs == 1 && off == 0 &&
        (match f.tyAt k with
          | some S => !f.tailRegOk k S 1 0
          | none => false)
    | _ => true

section lemmas
variable {c : Code} {A : Word → State → Prop} {J : Word → List Word}

theorem obsAt_final {D : Dom} {s : State} (h : Final D s) : ObsAt c A J D s := by
  intro hd hx
  rcases h with h | h
  · exact absurd hd h
  · exact absurd hx h

theorem obsAt_mono {D Dg : Dom} {u : State} (h : ObsAt c A J Dg u) (hm : Dg.mem u.pc) :
    ObsAt c A J D u := fun _ hx => h hm hx

theorem obsAfter_final {D : Dom} {s : State} (h : Final D s) : ObsAfter c A J D s := by
  intro u₁ u hd hst _
  rcases h with h | h
  · exact absurd hd h
  · cases hst <;> contradiction

theorem step_det_top {s s₁ u₁ : State} {i : Instr} (hi : c.instr s.pc = some i)
    (hx : NoCompiler.exec i s = some s₁) (hst : Step c Perm.top s u₁) : u₁ = s₁ := by
  cases hst with
  | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; rw [hx] at hx'; cases hx'; rfl
  | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; rw [exec_ecall] at hx; cases hx

theorem obsAfter_exec {D : Dom} {s s₁ : State} {i : Instr} (hi : c.instr s.pc = some i)
    (hx : NoCompiler.exec i s = some s₁) (hn : ObsAt c A J D s₁ ∧ ObsAfter c A J D s₁) :
    ObsAfter c A J D s := by
  intro u₁ u _ hst hs
  cases step_det_top hi hx hst
  cases hs with
  | refl => exact hn.1
  | step hd' hst' hs' => exact hn.2 _ _ hd' hst' hs'

theorem obsAfter_sys {D : Dom} {s : State} (hi : c.instr s.pc = some .ecall)
    (hn : ∀ s', Sys s s' → ObsAt c A J D s' ∧ ObsAfter c A J D s') : ObsAfter c A J D s := by
  intro u₁ u _ hst hs
  cases hst with
  | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; rw [exec_ecall] at hx'; cases hx'
  | sys _ _ _ hsy =>
    have h := hn _ hsy
    cases hs with
    | refl => exact h.1
    | step hd' hst' hs' => exact h.2 _ _ hd' hst' hs'

/-- A run inside `D` from a state whose runs inside `Dg` reach `Q`: it is still inside `Dg`, or it
    passed a state satisfying `Q`. -/
theorem steps_split {P : Perm} {Dg D : Dom} {Q : State → Prop} {s u : State}
    (h : Reach c P Dg Q s) (hs : Steps c D s u) :
    (Steps c Dg s u ∧ Dg.mem u.pc) ∨ ∃ m, Q m ∧ Steps c D m u := by
  revert h
  induction hs with
  | refl x =>
    intro h
    cases h with
    | done hq => exact .inr ⟨x, hq, .refl x⟩
    | step hd _ _ => exact .inl ⟨.refl x, hd⟩
  | @step x x₁ y hd hst rest ih =>
    intro h
    cases h with
    | done hq => exact .inr ⟨x, hq, .step hd hst rest⟩
    | step hdg hex hall =>
      obtain ⟨_, h₁⟩ := hex
      rcases ih (hall _ (h₁.restrict hst)) with ⟨hs', hm⟩ | r
      · exact .inl ⟨.step hdg hst hs', hm⟩
      · exact .inr r

/-- The callee judgment of `Runner.obs`: verified, its entry in its region, observed on its
    region from entries satisfying `A`. -/
def CalleeO (c : Code) (A : Word → State → Prop) (J : Word → List Word) {α : Type} (Dg : Dom)
    (entry : Word) (sp : Spec α) : Prop :=
  VerifiedImg c Dg entry sp ∧ (∀ a s, Entry Dg entry s → sp.pre a s → Dg.mem entry) ∧
    ∀ a s, Entry Dg entry s → sp.pre a s → A entry s → CallObsFrom c A J Dg s

/-- The call rule of `Runner.obs`: a `jal ra` establishes `A` for the callee (the observation at
    the call state); a `jalr` of the function's own code is a return, which leaves `D`, so it is
    no call (the callee's entry is in `Dg ⊆ D`). -/
theorem obsAfter_call {D Dg : Dom} {α : Type} {entry : Word} {sp : Spec α} {s s₁ : State}
    {i : Instr} (hd : D.mem s.pc) (hx : s.exit = none) (hi : c.instr s.pc = some i)
    (hic : i.IsCall) (hs : NoCompiler.exec i s = some s₁)
    (hg : CalleeO c A J Dg entry sp) (a : α) (he : Entry Dg entry s₁) (hpre : sp.pre a s₁)
    (hD : Dg.sub D)
    (k : ∀ s', sp.Done a s₁ s' → (∀ x, ¬ (sp.perm a s₁).writable x → s'.mem x = s₁.mem x) →
      ObsAt c A J D s' ∧ ObsAfter c A J D s')
    (ho : ObsAt c A J D s) (hl : LeaveAt c D s) : ObsAfter c A J D s := by
  have hA : A entry s₁ := by
    cases i with
    | jal rd off =>
      obtain rfl : rd = 1 := hic
      have := (ho hd hx).1 off s₁ hi hs
      rwa [he.pc] at this
    | jalr rd rs off =>
      exfalso
      refine hl hd hx rd rs off s₁ hi hs (hD _ ?_)
      rw [he.pc]; exact hg.2.1 a s₁ he hpre
    | _ => exact (hic : False).elim
  intro u₁ u _ hst hsteps
  cases step_det_top hi hs hst
  rcases steps_split (hg.1.frame a _ he hpre) hsteps with ⟨hs', hdg⟩ | ⟨m, ⟨_, hdn, hfr⟩, hm⟩
  · exact obsAt_mono (hg.2.2 a _ he hpre hA u hs') hdg
  · obtain ⟨c1, o1⟩ := k m hdn hfr
    cases hm with
    | refl => exact c1
    | step hd' hst' hs'' => exact o1 _ _ hd' hst' hs''

/-- The runner whose judgment is `ObsAfter` (given the observation and `LeaveAt` at the state);
    callees are `CalleeO`. -/
def Runner.obs {P : Perm} {D : Dom} {Q : State → Prop} (hQ : ∀ s, Q s → Final D s) :
    Runner c P D Q where
  R := fun s => ObsAt c A J D s → LeaveAt c D s → ObsAfter c A J D s
  next := fun s => ObsAt c A J D s ∧ ObsAfter c A J D s
  later := fun s => ObsAt c A J D s ∧ ObsAfter c A J D s
  callee := fun Dg entry sp => CalleeO c A J Dg entry sp
  later_next := fun _ h => h
  done := fun _ hq _ _ => obsAfter_final (hQ _ hq)
  done_later := fun _ hq => ⟨obsAt_final (hQ _ hq), obsAfter_final (hQ _ hq)⟩
  exec := fun _ _ hi _ hx hn _ _ => obsAfter_exec hi hx hn
  sys := fun _ _ hi _ _ hn _ _ => obsAfter_sys hi hn
  call := fun hd hx hi hic _ hs hg a he hpre hD _ k ho hl =>
    obsAfter_call hd hx hi hic hs hg a he hpre hD k ho hl

end lemmas

/-! ## The call rule's first half and the return rule, at a point of the function -/

section callpre
variable {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val}

/-- At a point whose type admits `jal ra, off` (`callOk`), the state after the jump satisfies the
    callee's precondition and has an aligned sp (as in `Fn.callAt_step`). -/
theorem Fn.callOk_pre (hst : f.StructSpec) {S : STy} {s : State} {ι : Val} {Ft : TokFp}
    {k : Nat} {off : BitVec 21} (hI : Inv f T P s0 ι0 S s ι Ft) (hk : f.callOk k S off = true) :
    ∃ g, (f.pcOf k + off.signExtend 64, g) ∈ f.callees ∧ ∃ a,
      (g.spec T).pre a ((s.setReg 1 (s.pc + 4)).setPc (f.pcOf k + off.signExtend 64)) ∧
      aligned (((s.setReg 1 (s.pc + 4)).setPc (f.pcOf k + off.signExtend 64)).reg Reg.sp) 16 := by
  unfold Fn.callOk at hk
  generalize f.pcOf k + off.signExtend 64 = t at hk ⊢
  unfold Fn.callAt at hk
  cases hg : f.callees.lookup t with
  | none => rw [hg] at hk; cases hk
  | some g =>
  rw [hg] at hk
  simp only at hk
  cases hθ : Fn.callInst S g with
  | none => rw [hθ] at hk; cases hk
  | some θ =>
  rw [hθ] at hk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨hin, hpre⟩, hstk⟩, hk⟩ := hk
  cases hls : Fn.lends S g θ with
  | none => rw [hls] at hk; cases hk
  | some ls =>
  rw [hls] at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨hap, -⟩, -⟩, -⟩, -⟩ := hk
  have hgm := lookup_mem hg
  have hok := Fn.calleeOk_spec (hst.callees _ hgm)
  have hregs1 : ∀ r : Reg, r ≠ 1 → ((s.setReg 1 (s.pc + 4)).setPc t).reg r = s.reg r := by
    intro r hr; simp [State.reg_setReg_other _ _ _ _ hr]
  have hmem1 : ((s.setReg 1 (s.pc + 4)).setPc t).mem = s.mem := by simp
  obtain ⟨hpre', -⟩ := f.callee_pre hst hI hok
    (fun p hp => by have := hin p hp; revert this; cases S.reg p.1 <;> simp) hpre hstk hls hap _
    hregs1 hmem1
  have hspn := hI.sp_toNat hst
  refine ⟨g, hgm, _, hpre', ?_⟩
  unfold aligned
  rw [hregs1 2 (by decide), hspn.1]
  have := hI.spAl; have := hspn.2.2; have := hspn.2.1; have := hI.stackLe
  omega

/-- At a `jalr` of the function's own code (a return, by `noIndirect`), `ra` still holds the
    entry's return address (the return rule: `ra` is a kept register). -/
theorem Fn.ret_of_inv (hst : f.StructSpec) {c : Code} (hinstr : ∀ k < f.size, f.instr c k = true)
    (hni : noIndirect f c = true) {a : Val × TokFp}
    (hι0r : ∀ r x, (r, x) ∈ f.regVar → f.entryVal a.1 s0 x = (s0.reg r).toNat)
    (hι0p : ∀ x ∈ f.sig.params, f.entryVal a.1 s0 x = a.1 x)
    {k : Nat} {S : STy} {s : State} {ι : Val} {F : TokFp} (hS : f.tyAt k = some S) (hk : k < f.size)
    (hpc : s.pc = f.pcOf k)
    (hI : Inv f T ((f.sig.spec T).perm a s0) s0 (f.entryVal a.1 s0) S s ι F)
    (hUF : f.UnitFrame T a s0 F) {rd rs : Reg} {off : BitVec 12}
    (hi : c.instr s.pc = some (.jalr rd rs off)) :
    rd = 0 ∧ rs = 1 ∧ off = 0 ∧ s.reg 1 = s0.reg 1 := by
  have hn := List.all_eq_true.1 hni k (List.mem_range.2 hk)
  rw [hpc] at hi
  have hn' : rd = 0 ∧ rs = 1 ∧ off = 0 ∧ f.tailRegOk k S 1 0 = false := by
    simp only [hi, hS, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hn
    exact ⟨hn.1.1.1, hn.1.1.2, hn.1.2, hn.2⟩
  obtain ⟨rfl, rfl, rfl, htl⟩ := hn'
  obtain ⟨S', i, hS', hci, hk1⟩ := Fn.instr_spec hS (hinstr k hk)
  rw [hS] at hS'; cases hS'
  rw [hi] at hci; cases hci
  have h01 : ((0 : Reg) == 1) = false := by decide
  simp only [Fn.instrAt, h01, Bool.false_eq_true, if_false, beq_self_eq_true, Bool.true_and, htl,
    Bool.or_false, Bool.and_eq_true] at hk1
  have hk1 := hk1.1
  unfold Fn.ret at hk1
  obtain ⟨hkept, -⟩ := f.retOk_sound (Fα := a.2) hst hI hk1 hι0r hι0p rfl hUF
  exact ⟨rfl, rfl, rfl, hkept 1 (by simp [keptRegs])⟩

variable {A : Word → State → Prop} {J : Word → List Word}

/-- At a point of a checked function, its type gives the observation: at a `jal ra` the callee's
    precondition (hence `A`, by `hG`); at a `jalr` (a return) the target is the entry's `ra`,
    in `J` by `hR0`, and outside the region. -/
theorem Fn.obsAt_of_inv (hst : f.StructSpec) {c : Code} (hinstr : ∀ k < f.size, f.instr c k = true)
    (hni : noIndirect f c = true) {a : Val × TokFp} {D : Dom} (he : Entry D f.entry s0)
    (hι0r : ∀ r x, (r, x) ∈ f.regVar → f.entryVal a.1 s0 x = (s0.reg r).toNat)
    (hι0p : ∀ x ∈ f.sig.params, f.entryVal a.1 s0 x = a.1 x)
    (hal : ∀ p ∈ f.callees, aligned p.1 4)
    (hG : ∀ p ∈ f.callees, ∀ k < f.size, ∀ off : BitVec 21, c.instr (f.pcOf k) = some (.jal 1 off) →
      f.pcOf k + off.signExtend 64 = p.1 → ∀ a s₁, (p.2.spec T).pre a s₁ →
      aligned (s₁.reg Reg.sp) 16 → s₁.reg 1 = f.pcOf k + 4 → A p.1 s₁)
    (hR0 : ∀ k < f.size, c.instr (f.pcOf k) = some (.jalr 0 1 0) → s0.reg 1 ∈ J (f.pcOf k))
    {k : Nat} {S : STy} {s : State} {ι : Val} {F : TokFp} (hS : f.tyAt k = some S) (hk : k < f.size)
    (hpc : s.pc = f.pcOf k)
    (hI : Inv f T ((f.sig.spec T).perm a s0) s0 (f.entryVal a.1 s0) S s ι F)
    (hUF : f.UnitFrame T a s0 F) :
    ObsAt c A J D s ∧ LeaveAt c D s := by
  have hjalr : ∀ (rd rs : Reg) (off : BitVec 12) (u₁ : State), c.instr s.pc = some (.jalr rd rs off) →
      NoCompiler.exec (.jalr rd rs off) s = some u₁ →
      u₁.pc = s0.reg 1 ∧ c.instr (f.pcOf k) = some (.jalr 0 1 0) := by
    intro rd rs off u₁ hi hx
    obtain ⟨rfl, rfl, rfl, hra⟩ := Fn.ret_of_inv hst hinstr hni hι0r hι0p hS hk hpc hI hUF hi
    have hs0 : s.setReg 0 (s.pc + 4) = s := by simp [State.setReg]
    have hal' := he.retAligned
    unfold aligned at hal'
    have ht : (s0.reg 1 + BitVec.signExtend 64 (0 : BitVec 12)) &&& ~~~1 = s0.reg 1 := by
      have hz : s0.reg 1 + BitVec.signExtend 64 (0 : BitVec 12) = s0.reg 1 := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hz]; exact NoCompiler.Typed.and_not_one_of_aligned _ hal'
    simp only [exec, hs0, hra, ht, jumpTo, if_pos he.retAligned] at hx
    cases hx
    exact ⟨by simp, hpc ▸ hi⟩
  refine ⟨fun _ _ => ⟨?_, ?_⟩, fun _ _ rd rs off u₁ hi hx => ?_⟩
  · intro off u₁ hi hx
    obtain ⟨S', i, hS', hci, hk1⟩ := Fn.instr_spec hS (hinstr k hk)
    rw [hS] at hS'; cases hS'
    rw [hpc] at hi; rw [hi] at hci; cases hci
    simp only [Fn.instrAt, beq_self_eq_true, if_true, Bool.and_eq_true] at hk1
    obtain ⟨g, hgm, a', hpre, hsp⟩ := Fn.callOk_pre hst hI hk1.1
    have hal' := hal _ hgm
    have hx' : NoCompiler.exec (.jal 1 off) s =
        some ((s.setReg 1 (s.pc + 4)).setPc (f.pcOf k + off.signExtend 64)) := by
      simp only [exec, jumpTo, hpc, hal', if_true]
    rw [hx] at hx'; cases hx'
    have hra : ((s.setReg 1 (s.pc + 4)).setPc (f.pcOf k + off.signExtend 64)).reg 1 = f.pcOf k + 4 := by
      simp only [State.setPc_reg]; rw [State.reg_setReg_same _ _ _ (by decide), hpc]
    have := hG _ hgm k hk off hi rfl a' _ hpre hsp hra
    simpa using this
  · intro rd rs off u₁ hi hx
    obtain ⟨h1, h2⟩ := hjalr rd rs off u₁ hi hx
    rw [h1, hpc]; exact hR0 k hk h2
  · obtain ⟨h1, -⟩ := hjalr rd rs off u₁ hi hx
    rw [h1]; exact he.ret

theorem Fn.runObs (hst : f.StructSpec) {c : Code} (hinstr : ∀ k < f.size, f.instr c k = true)
    (hp : f.sig.isPartial = false) (hni : noIndirect f c = true) {D : Dom}
    (hDf : ∀ k < f.size, D.mem (f.pcOf k))
    (hcall : ∀ p ∈ f.callees, aligned p.1 4 ∧ ∃ Dg, CalleeO c A J Dg p.1 (p.2.spec T) ∧ Dg.sub D ∧
      ∀ j < f.callSpan p.2, ¬ Dg.mem (f.pcOf j))
    (hG : ∀ p ∈ f.callees, ∀ k < f.size, ∀ off : BitVec 21, c.instr (f.pcOf k) = some (.jal 1 off) →
      f.pcOf k + off.signExtend 64 = p.1 → ∀ a s₁, (p.2.spec T).pre a s₁ →
      aligned (s₁.reg Reg.sp) 16 → s₁.reg 1 = f.pcOf k + 4 → A p.1 s₁)
    {a : Val × TokFp} {s0 : State} (he : Entry D f.entry s0)
    (hι0r : ∀ r x, (r, x) ∈ f.regVar → f.entryVal a.1 s0 x = (s0.reg r).toNat)
    (hι0p : ∀ x ∈ f.sig.params, f.entryVal a.1 s0 x = a.1 x)
    (hR0 : ∀ k < f.size, c.instr (f.pcOf k) = some (.jalr 0 1 0) → s0.reg 1 ∈ J (f.pcOf k)) :
    ∀ p : Nat × Val, ∀ (F : TokFp) S s, f.tyAt p.1 = some S → p.1 < f.size → s.pc = f.pcOf p.1 →
      Inv f T ((f.sig.spec T).perm a s0) s0 (f.entryVal a.1 s0) S s p.2 F →
      f.UnitFrame T a s0 F → ObsAfter c A J D s := by
  have hal : ∀ p ∈ f.callees, aligned p.1 4 := fun p hp => (hcall p hp).1
  intro p
  refine WellFounded.induction (C := fun p : Nat × Val => ∀ (F : TokFp) S s, f.tyAt p.1 = some S →
      p.1 < f.size → s.pc = f.pcOf p.1 →
      Inv f T ((f.sig.spec T).perm a s0) s0 (f.entryVal a.1 s0) S s p.2 F →
      f.UnitFrame T a s0 F → ObsAfter c A J D s)
    (InvImage.wf (fun p : Nat × Val => f.rank p.1 p.2) Core.rankLt_wf) p ?_
  intro p ih
  obtain ⟨k, ι⟩ := p
  intro F S s hS hk hpc hI hUF
  simp only at hS hk hpc hI
  have hR := f.runStep hst hinstr hDf he
    (Runner.obs (c := c) (A := A) (J := J) (Q := fun s => Final D s ∧ (f.sig.spec T).Done a s0 s)
      (fun _ h => h.1)) hcall hι0r hι0p hS hk hpc hI hUF
    (fun F1 S1 s' ι1 k' hpc' hI1 hUF1 hag he' => by
      rcases Fn.edge_cases _ he' with he' | he'
      · simp only [Bool.and_eq_true] at he'
        exact absurd (hI1.ent he'.2) (by simp [Constr.holds, Constr.eval])
      unfold Fn.edgeCore at he'
      split at he'
      · simp only [Bool.and_eq_true] at he'
        exact absurd (hI1.ent he'.2) (by simp [Constr.holds, Constr.eval])
      · rename_i S2 hS2
        obtain ⟨hk', hI2, hrk⟩ := f.edgeOk_sound hst he' hI1 hag
        exact ⟨(Fn.obsAt_of_inv hst hinstr hni he hι0r hι0p hal hG hR0 hS2 hk' hpc' hI2 hUF1).1,
          ih (k', _) (hrk hp k rfl) F1 S2 s' hS2 hk' hpc' hI2 hUF1⟩)
  obtain ⟨ho, hl⟩ := Fn.obsAt_of_inv hst hinstr hni he hι0r hι0p hal hG hR0 hS hk hpc hI hUF
  exact hR ho hl

/-- **The soundness theorem with the observation**: a function the checker accepts, whose only
    `jalr` are returns, and whose callees meet `MeetsO`, meets `MeetsO`. -/
theorem Fn.check_soundO (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true)
    (hp : f.sig.isPartial = false) (hni : noIndirect f c = true) {D : Dom}
    (hDf : ∀ k < f.size, D.mem (f.pcOf k))
    (hcall : ∀ p ∈ f.callees, aligned p.1 4 ∧ ∃ Dg, MeetsO c A J Dg p.1 T p.2 ∧ Dg.sub D ∧
      ∀ j < f.callSpan p.2, ¬ Dg.mem (f.pcOf j))
    (hG : ∀ p ∈ f.callees, ∀ k < f.size, ∀ off : BitVec 21, c.instr (f.pcOf k) = some (.jal 1 off) →
      f.pcOf k + off.signExtend 64 = p.1 → ∀ a s₁, (p.2.spec T).pre a s₁ →
      aligned (s₁.reg Reg.sp) 16 → s₁.reg 1 = f.pcOf k + 4 → A p.1 s₁)
    (hR : ∀ s, A f.entry s → ∀ k < f.size, c.instr (f.pcOf k) = some (.jalr 0 1 0) →
      s.reg 1 ∈ J (f.pcOf k)) :
    MeetsO c A J D f.entry T f.sig := by
  have hcall' : ∀ p ∈ f.callees, aligned p.1 4 ∧ ∃ Dg, CalleeO c A J Dg p.1 (p.2.spec T) ∧
      Dg.sub D ∧ ∀ j < f.callSpan p.2, ¬ Dg.mem (f.pcOf j) :=
    fun p hp' => let ⟨h1, Dg, hm, h2, h3⟩ := hcall p hp'; ⟨h1, Dg, hm, h2, h3⟩
  have hsound := f.check_sound c T h hp hDf
    (fun p hp' => let ⟨h1, Dg, hm, h2, h3⟩ := hcall p hp'; ⟨h1, Dg, hm.1, h2, h3⟩)
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hso, hentry⟩, hinstr⟩ := h
  have hst := Fn.structOk_spec hso
  have hal : ∀ p ∈ f.callees, aligned p.1 4 := fun p hp => (hcall p hp).1
  have key : ∀ a s0, Entry D f.entry s0 → (f.sig.spec T).pre a s0 →
      D.mem f.entry ∧ (A f.entry s0 → CallObsFrom c A J D s0) := by
    intro a s0 he hpre
    have hI0 := f.entry_inv (T := T) hst he hpre
    rcases Fn.edge_cases _ hentry with hentry | hentry
    · simp only [Bool.and_eq_true] at hentry
      exact absurd (hI0.ent hentry.2) (by simp [Constr.holds, Constr.eval])
    unfold Fn.edgeCore at hentry
    split at hentry
    · simp only [Bool.and_eq_true] at hentry
      exact absurd (hI0.ent hentry.2) (by simp [Constr.holds, Constr.eval])
    · rename_i S0 hS0
      obtain ⟨hk0, hI1, -⟩ := f.edgeOk_sound hst hentry hI0 (ιpre := f.entryVal a.1 s0) (fun _ _ => rfl)
      have hpc0 : s0.pc = f.pcOf 0 := by simp [Fn.pcOf, he.pc]
      refine ⟨by have := hDf 0 hk0; simpa [Fn.pcOf] using this, fun hA0 => ?_⟩
      have hR0 := hR s0 hA0
      have hι0r : ∀ r x, (r, x) ∈ f.regVar → f.entryVal a.1 s0 x = (s0.reg r).toNat :=
        fun r x h => f.entryVal_reg hst a.1 s0 h
      have hι0p : ∀ x ∈ f.sig.params, f.entryVal a.1 s0 x = a.1 x :=
        fun x h => f.entryVal_param hst a.1 s0 h
      have hc0 := (Fn.obsAt_of_inv hst hinstr hni he hι0r hι0p hal hG hR0 hS0 hk0 hpc0 hI1
        (Fn.unitFrame_entry a s0)).1
      have ho := Fn.runObs (f := f) hst hinstr hp hni hDf hcall' hG he hι0r hι0p hR0 (0, _) a.2 S0 s0
        hS0 hk0 hpc0 hI1 (Fn.unitFrame_entry a s0)
      intro u hu
      cases hu with
      | refl => exact hc0
      | step hd hst' rest => exact ho _ _ hd hst' rest
  exact ⟨hsound, fun a s he hpre => (key a s he hpre).1, fun a s he hpre hA => (key a s he hpre).2 hA⟩

end callpre

/-! ## Theorem D with the observation -/

/-- **Theorem D with `MeetsO`**. -/
theorem Prog.check_soundO {c : Code} {T : TokEnv} {A : Word → State → Prop} {J : Word → List Word} :
    ∀ (fs : List Fn) (E : NoCompiler.Typed.Env),
    (∀ f ∈ fs, noIndirect f c = true) →
    (∀ f ∈ fs, ∀ p ∈ f.callees, ∀ k < f.size, ∀ off : BitVec 21,
      c.instr (f.pcOf k) = some (.jal 1 off) → f.pcOf k + off.signExtend 64 = p.1 →
      ∀ a s₁, (p.2.spec T).pre a s₁ → aligned (s₁.reg Reg.sp) 16 → s₁.reg 1 = f.pcOf k + 4 →
      A p.1 s₁) →
    (∀ f ∈ fs, ∀ s, A f.entry s → ∀ k < f.size, c.instr (f.pcOf k) = some (.jalr 0 1 0) →
      s.reg 1 ∈ J (f.pcOf k)) →
    (∀ x ∈ E, MeetsO c A J x.2.2 x.1 T x.2.1) → NoCompiler.Typed.Prog.check c E fs = true →
    ∀ x ∈ NoCompiler.Typed.Prog.env E fs, MeetsO c A J x.2.2 x.1 T x.2.1
  | [], _, _, _, _, hE, _ => hE
  | f :: fs, E, hni, hG, hR, hE, h => by
    simp only [NoCompiler.Typed.Prog.check, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hc, hnp⟩, hcalls⟩, hrest⟩ := h
    refine Prog.check_soundO fs _ (fun g hg => hni g (List.mem_cons_of_mem _ hg))
      (fun g hg => hG g (List.mem_cons_of_mem _ hg)) (fun g hg => hR g (List.mem_cons_of_mem _ hg))
      ?_ hrest
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have hso : f.structOk = true := by
        unfold Fn.check at hc; simp only [Bool.and_eq_true] at hc; exact hc.1.1
      have hst := Fn.structOk_spec hso
      refine Fn.check_soundO f c T hc hnp (hni f (List.mem_cons_self ..))
        (fun k hk => Dom.mem_head (f.pcOf_mem hst hk)) ?_ (hG f (List.mem_cons_self ..))
        (hR f (List.mem_cons_self ..))
      intro p hp
      have hq := List.all_eq_true.1 hcalls p hp
      cases hl : E.lookup p.1 with
      | none => rw [hl] at hq; cases hq
      | some q =>
      obtain ⟨σ, Dg⟩ := q
      rw [hl] at hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      obtain ⟨⟨rfl, hap⟩, hal⟩ := hq
      refine ⟨hal, Dg, hE _ (lookup_mem hl), ?_, fun j hj => Fn.apart_sound hap hj⟩
      intro y hy
      unfold Shared.Dom.mem at hy ⊢
      obtain ⟨r, hr, hry⟩ := List.any_eq_true.1 hy
      refine List.any_eq_true.2 ⟨r, ?_, hry⟩
      refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨p, hp, ?_⟩)
      rw [hl]; exact hr
    · exact hE x hx

/-! ## `A` and `J` from a table of return rows

`A x s := B x s ∧ ∀ p ∈ rets x, s.ra ∈ J p`: entering the function at `x`, `B` (e.g. the
precondition the walker's `box` needs) and the return address is in the jump table of each of the
function's return rows `rets x`. Bool checks: every `jalr` of a function is in `rets` of its entry
(`retRowsOk`); every `jal ra` call site `q` into `x` has `q + 4` in `J` of each `rets x`
(`callSitesOk`). -/

/-- The entry condition of a function with return rows `rets x`. -/
def ARet (B : Word → State → Prop) (rets : Word → List Word) (J : Word → List Word)
    (x : Word) (s : State) : Prop :=
  B x s ∧ ∀ p ∈ rets x, s.reg 1 ∈ J p

def retRowsOk (f : Fn) (c : Code) (rets : Word → List Word) : Bool :=
  (List.range f.size).all fun k => match c.instr (f.pcOf k) with
    | some (.jalr ..) => (rets f.entry).contains (f.pcOf k)
    | _ => true

def callSitesOk (f : Fn) (c : Code) (rets : Word → List Word) (J : Word → List Word) : Bool :=
  (List.range f.size).all fun k => match c.instr (f.pcOf k) with
    | some (.jal rd off) => rd != 1 || f.callees.all fun p =>
        p.1 != f.pcOf k + off.signExtend 64 || (rets p.1).all fun q => (J q).contains (f.pcOf k + 4)
    | _ => true

theorem hR_of_retRows {f : Fn} {c : Code} {rets : Word → List Word} {J : Word → List Word}
    {B : Word → State → Prop} (h : retRowsOk f c rets = true) :
    ∀ s, ARet B rets J f.entry s → ∀ k < f.size, c.instr (f.pcOf k) = some (.jalr 0 1 0) →
      s.reg 1 ∈ J (f.pcOf k) := by
  intro s hs k hk hi
  have h1 := List.all_eq_true.1 h k (List.mem_range.2 hk)
  rw [hi] at h1
  exact hs.2 _ (by simpa using h1)

theorem hG_of_callSites {f : Fn} {c : Code} {T : TokEnv} {rets : Word → List Word}
    {J : Word → List Word} {B : Word → State → Prop} (h : callSitesOk f c rets J = true)
    (hB : ∀ p ∈ f.callees, ∀ a s₁, (p.2.spec T).pre a s₁ → aligned (s₁.reg Reg.sp) 16 → B p.1 s₁) :
    ∀ p ∈ f.callees, ∀ k < f.size, ∀ off : BitVec 21, c.instr (f.pcOf k) = some (.jal 1 off) →
      f.pcOf k + off.signExtend 64 = p.1 → ∀ a s₁, (p.2.spec T).pre a s₁ →
      aligned (s₁.reg Reg.sp) 16 → s₁.reg 1 = f.pcOf k + 4 → ARet B rets J p.1 s₁ := by
  intro p hp k hk off hi ht a s₁ hpre hsp hra
  refine ⟨hB p hp a s₁ hpre hsp, fun q hq => ?_⟩
  have h1 := List.all_eq_true.1 h k (List.mem_range.2 hk)
  rw [hi] at h1
  have h01 : ((1 : Reg) != 1) = false := by decide
  simp only [h01, Bool.false_or] at h1
  have h2 := List.all_eq_true.1 h1 p hp
  rw [ht] at h2
  simp only [bne_self_eq_false, Bool.false_or] at h2
  have h3 := List.all_eq_true.1 h2 q hq
  rw [hra]; simpa using h3

/-- **Theorem D with `MeetsO`**, `A` = `ARet B rets J`, from the Bool checks. -/
theorem Prog.check_soundR {c : Code} {T : TokEnv} {B : Word → State → Prop}
    {rets : Word → List Word} {J : Word → List Word} (fs : List Fn) (E : NoCompiler.Typed.Env)
    (hok : fs.all (fun f => noIndirect f c && retRowsOk f c rets && callSitesOk f c rets J) = true)
    (hB : ∀ f ∈ fs, ∀ p ∈ f.callees, ∀ a s₁, (p.2.spec T).pre a s₁ →
      aligned (s₁.reg Reg.sp) 16 → B p.1 s₁)
    (hE : ∀ x ∈ E, MeetsO c (ARet B rets J) J x.2.2 x.1 T x.2.1)
    (h : NoCompiler.Typed.Prog.check c E fs = true) :
    ∀ x ∈ NoCompiler.Typed.Prog.env E fs, MeetsO c (ARet B rets J) J x.2.2 x.1 T x.2.1 := by
  have hf : ∀ f ∈ fs, noIndirect f c = true ∧ retRowsOk f c rets = true ∧
      callSitesOk f c rets J = true := by
    intro f hf
    have := List.all_eq_true.1 hok f hf
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  exact Prog.check_soundO fs E (fun f hm => (hf f hm).1)
    (fun f hm => hG_of_callSites (hf f hm).2.2 (hB f hm)) (fun f hm => hR_of_retRows (hf f hm).2.1)
    hE h


end NoCompiler.Rel
