import NoCompiler.Armv7em.Sound.Step
import NoCompiler.Generic.Affine
import NoCompiler.Generic.Transfer

namespace NoCompiler.Armv7em

open NoCompiler.Shared NoCompiler.Typed

namespace Lower

theorem affine_sound {f : Fn} {E : Env32} {S : Ty} {ι : Val} {pc : Addr32}
    {m : MState 32 Reg Aux} {e : VExp 32 Reg} {v : IExpr}
    (h : Holds f E S (unview m) ι) (hpc : m.pc = pc) (hev : affine S pc e = some v) :
    HasInt32 ι (e.eval m) v := by
  cases hknown : Generic.Known.eval (fun _ => none) pc (fun _ => none) e with
  | some word =>
    simp [affine, hknown] at hev
    subst v
    rw [Generic.Known.eval_sound (s := m) (by simp) hpc (by simp) hknown]
    exact HasIntW.lit_toNat word
  | none =>
    simp [affine, hknown] at hev
    apply Generic.Affine.eval_sound Generic.Affine.signedLiteral_sound _ _ hev
    · intro r x hx
      cases r with
      | none => simp [typedReg] at hx
      | some r =>
        by_cases hn : r = Reg4.pc
        · simp [typedReg, hn] at hx
        · simp [typedReg, hn] at hx
          simpa [unview, State.reg, hn, HasInt32, HasIntW] using h.regs (r, x) (lookup_mem hx)
    · rw [hpc]
      exact HasIntW.lit_toNat pc

theorem assignTransfer_sound {f : Fn} {E : Env32} {S S' : Ty} {ι : Val}
    {m : MState 32 Reg Aux} {pc : Addr32} {dest : Reg4} {value : VExp 32 Reg}
    (sf : StructFacts f) (h : Holds f E S (unview m) ι) (hpc : m.pc = pc)
    (hc : f.assignTransfer S pc dest value = some S') :
    ∃ m' ι', MOp.step sem m (.setReg (some dest) value) = (.ok m', []) ∧
      Holds f E S' (unview m') ι' ∧ (∀ x < f.fresh, ι' x = ι x) := by
  by_cases hd : dest = Reg4.pc
  · simp [Fn.assignTransfer, hd] at hc
  let word := value.eval m
  let m' := m.setReg (some dest) word
  have hm' : unview m' = (unview m).setReg dest word := by
    simp [m', unview, MState.setReg, State.setReg, hd]
  cases hv : affine S pc value with
  | none =>
    simp [Fn.assignTransfer, hd, hv] at hc
    subst S'
    obtain ⟨hnext, hlow⟩ := h.writeFresh_sound sf hd (Nat.le_refl _) word.isLt
    exact ⟨m', _, rfl, hm'.symm ▸ hnext,
      fun x hx => hlow x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..))⟩
  | some x =>
    simp [Fn.assignTransfer, hd, hv] at hc
    subst S'
    exact ⟨m', ι, rfl, hm'.symm ▸ h.setReg_expr hd (affine_sound h hpc hv), fun _ _ => rfl⟩

theorem storeTransfer_sound {f : Fn} {E : Env32} {D : Dom32} {S S' : Ty} {ι : Val}
    {m : MState 32 Reg Aux} {pc : Addr32}
    {acc : Shared.Access} {addr value : VExp 32 Reg}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S (unview m) ι) (hpc : m.pc = pc)
    (hw : 1 ≤ acc.bytes) (hal : 1 ≤ acc.align)
    (hc : f.storeTransfer S pc acc addr value = some S') :
    ∃ m' trace, MOp.step sem m (.store acc addr value) = (.ok m', trace) ∧
      Holds f E S' (unview m') ι ∧
      (∀ e ∈ trace, e.allowedBy ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0)) := by
  cases hea : affine S pc addr with
  | none => simp [Fn.storeTransfer, hea] at hc
  | some ea =>
    by_cases hck : f.memAccessOk S ea acc.bytes acc.align true = true
    · simp [Fn.storeTransfer, Fn.storeAt, hea, hck] at hc
      subst S'
      have ha := affine_sound h hpc hea
      have ⟨halign, hwritable⟩ := memAccessOk_sound sf he hpre h ha hw hal hck
      have ⟨hnext, _, _⟩ := storeUpdate_sound (word := value.eval m) (value := affine S pc value)
        sf he hpre h ha
        (fun _ hv => affine_sound h hpc hv) hw hal hck
      let a := addr.eval m
      let v := value.eval m
      refine ⟨{ m with mem := writeLE m.mem a v.toNat acc.bytes }, [.wr a acc.bytes],
        ?_, hnext, ?_⟩
      · simp [MOp.step, a, v, show (addr.eval m).toNat % acc.align = 0 from halign]
      · simpa [Ev.allowedBy] using hwritable
    · simp [Fn.storeTransfer, Fn.storeAt, hea, hck] at hc

theorem loadTransfer_sound {f : Fn} {E : Env32} {D : Dom32} {S S' : Ty} {ι : Val}
    {m : MState 32 Reg Aux} {pc : Addr32} {dest : Reg4}
    {acc : Shared.Access} {addr : VExp 32 Reg}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S (unview m) ι) (hpc : m.pc = pc)
    (hw : 1 ≤ acc.bytes) (hal : 1 ≤ acc.align)
    (hc : f.loadTransfer S pc dest acc addr = some S') :
    ∃ m' trace ι', MOp.step sem m (.load (some dest) acc addr) = (.ok m', trace) ∧
      Holds f E S' (unview m') ι' ∧ (∀ x < f.fresh, ι' x = ι x) ∧
      (∀ e ∈ trace, e.allowedBy ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0)) := by
  cases hea : affine S pc addr with
  | none => simp [Fn.loadTransfer, hea] at hc
  | some ea =>
    by_cases hd : dest = Reg4.pc ∨ dest = Reg4.sp
    · simp [Fn.loadTransfer, hea, hd] at hc
    by_cases hck : f.capCovers S ea acc.bytes acc.align false = true
    · simp [Fn.loadTransfer, hea, hd, hck] at hc
      subst S'
      have ha := affine_sound h hpc hea
      have ⟨halign, _, hperm⟩ := capCovers_sound sf he hpre h ha hw hal hck
      let a := addr.eval m
      let v := Shared.loadVal m.mem acc a
      have hdest : dest ≠ Reg4.pc := fun e => hd (.inl e)
      obtain ⟨hnext, hlow⟩ := h.writeFresh_sound sf hdest (Nat.le_refl _)
        (Generic.loadVal_bound m.mem a acc)
      refine ⟨m.setReg (some dest) v, [.rd a acc.bytes], _, ?_, ?_,
        fun n hn => hlow n (Nat.lt_of_lt_of_le hn (Nat.le_max_left ..)), ?_⟩
      · simp [MOp.step, a, v, show (addr.eval m).toNat % acc.align = 0 from halign]
      · simpa [unview, MState.setReg, State.setReg, hdest] using hnext
      · simpa [Ev.allowedBy] using hperm
    · simp [Fn.loadTransfer, hea, hd, hck] at hc

theorem literalTransfer_sound {f : Fn} {E : Env32} {D : Dom32} {S S' : Ty}
    {ι : Val} {s : State} {pc : Addr32} {dest : Reg4}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (hpc : s.pc = pc) (size : MemWidth) (signed : Bool) (imm : Int)
    (hc : f.loadTransfer S pc dest ⟨size.bytes, size.bytes, signed⟩ (literalAddress imm) = some S') :
    let a := alignDown4 (pc + 4#32) + BitVec.ofInt 32 imm
    let v := loadMemVal s.mem a size signed
    aligned32 a size.bytes ∧ ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canRead a size.bytes ∧
      ∃ ι', Holds f E S' (s.setReg dest v) ι' ∧ ∀ x < f.fresh, ι' x = ι x := by
  have hU : unview (view s) = s := by cases s; rfl
  have hwidth : 1 ≤ size.bytes := by cases size <;> decide
  have hdest : dest ≠ Reg4.pc := by
    intro eq
    simp [Fn.loadTransfer_literal, eq] at hc
  obtain ⟨m', trace, ι', hrun, hnext, hlow, hperm⟩ :=
    loadTransfer_sound sf he hpre (m := view s) (hU ▸ h) hpc hwidth hwidth hc
  dsimp only
  let a := alignDown4 (pc + 4#32) + BitVec.ofInt 32 imm
  have hea : (literalAddress imm).eval (view s) = a := by
    change alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm = a
    rw [hpc]
  have hal : aligned32 a size.bytes := by
    by_cases hp : a.toNat % size.bytes = 0
    · exact hp
    · simp [MOp.step, hea, hp] at hrun
  simp [MOp.step, hea, show a.toNat % size.bytes = 0 from hal, loadVal_eq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  refine ⟨hal, hperm (.rd a size.bytes) (by simp), ι', ?_, hlow⟩
  simpa [unview, view, MState.setReg, State.setReg, hdest] using hnext

end Lower
end NoCompiler.Armv7em
