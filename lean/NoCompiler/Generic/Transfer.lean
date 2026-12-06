import NoCompiler.Shared.MOp

namespace NoCompiler.Generic
open Shared

namespace Known

/-- Evaluate an expression using the concrete values known by an abstract domain. -/
def eval {w : Nat} {R : Type} (reg : R → Option (BitVec w)) (pc : BitVec w)
    (flag : FlagBit → Option Bool) : VExp w R → Option (BitVec w)
  | .lit x => some x
  | .reg r => reg r
  | .pc => some pc
  | .bin op a b => do
      let x ← eval reg pc flag a
      let y ← eval reg pc flag b
      some (op.eval x y)
  | .not a => (eval reg pc flag a).map (~~~ ·)
  | .zext bits a => (eval reg pc flag a).map fun v => (v.setWidth bits).setWidth w
  | .sext bits a => (eval reg pc flag a).map fun v => (v.setWidth bits).signExtend w
  | .flag f => (flag f).map (fun b => if b then 1 else 0)

theorem eval_sound {w : Nat} {R A : Type} {s : MState w R A}
    {reg : R → Option (BitVec w)} {pc : BitVec w} {flag : FlagBit → Option Bool}
    (hr : ∀ r x, reg r = some x → s.reg r = x) (hp : s.pc = pc)
    (hf : ∀ f b, flag f = some b → s.flags.get f = b)
    {e : VExp w R} {v : BitVec w} (h : eval reg pc flag e = some v) : e.eval s = v := by
  induction e generalizing v with
  | lit x => simpa [eval, VExp.eval] using h
  | reg r => exact hr r v h
  | pc => simpa [eval, VExp.eval, hp] using h
  | bin op a b ia ib =>
    cases ha : eval reg pc flag a <;> cases hb : eval reg pc flag b <;>
      simp [eval, ha, hb] at h
    subst v
    simp [VExp.eval, ia ha, ib hb]
  | not a ih | zext _ a ih | sext _ a ih =>
    cases ha : eval reg pc flag a <;> simp [eval, ha] at h
    subst v
    simp [VExp.eval, ih ha]
  | flag f =>
    cases hb : flag f <;> simp [eval, hb] at h
    subst v
    simp [VExp.eval, hf _ _ hb]

/-- Evaluate a branch condition when its operands are known. -/
def cond {w : Nat} {R : Type} (reg : R → Option (BitVec w)) (pc : BitVec w)
    (flag : FlagBit → Option Bool) : CExp w R → Option Bool
  | .tt => some true
  | .eq a b => do
      let x ← eval reg pc flag a
      let y ← eval reg pc flag b
      some (x == y)
  | .ult a b => do
      let x ← eval reg pc flag a
      let y ← eval reg pc flag b
      some (x.ult y)
  | .slt a b => do
      let x ← eval reg pc flag a
      let y ← eval reg pc flag b
      some (x.slt y)
  | .flag f => flag f
  | .not c => (cond reg pc flag c).map (! ·)
  | .and c d => do
      let x ← cond reg pc flag c
      let y ← cond reg pc flag d
      some (x && y)
  | .or c d => do
      let x ← cond reg pc flag c
      let y ← cond reg pc flag d
      some (x || y)

theorem cond_sound {w : Nat} {R A : Type} {s : MState w R A}
    {reg : R → Option (BitVec w)} {pc : BitVec w} {flag : FlagBit → Option Bool}
    (hr : ∀ r x, reg r = some x → s.reg r = x) (hp : s.pc = pc)
    (hf : ∀ f b, flag f = some b → s.flags.get f = b)
    {c : CExp w R} {v : Bool} (h : cond reg pc flag c = some v) : c.eval s = v := by
  induction c generalizing v
  case tt => simpa [cond, CExp.eval] using h
  case flag f => exact hf _ _ h
  case not c ih =>
    cases ha : cond reg pc flag c <;> simp [cond, ha] at h
    simp [CExp.eval, ih ha, h]
  case and c d ic id =>
    cases ha : cond reg pc flag c <;> cases hb : cond reg pc flag d <;>
      simp [cond, ha, hb] at h
    subst v
    simp [CExp.eval, ic ha, id hb]
  case or c d ic id =>
    cases ha : cond reg pc flag c <;> cases hb : cond reg pc flag d <;>
      simp [cond, ha, hb] at h
    subst v
    simp [CExp.eval, ic ha, id hb]
  all_goals
    rename_i a b
    cases ha : eval reg pc flag a <;> cases hb : eval reg pc flag b <;>
      simp [cond, ha, hb] at h
    subst v
    simp [CExp.eval, eval_sound hr hp hf ha, eval_sound hr hp hf hb]

/-- Resolve equality with zero when the abstract state knows only zero or nonzero. -/
def zeroCond {w : Nat} {R : Type} (zero : R → Option Bool) : CExp w R → Option Bool
  | .eq (.reg r) (.lit value) => if value = 0 then zero r else none
  | .not c => (zeroCond zero c).map (! ·)
  | _ => none

theorem zeroCond_sound {w : Nat} {R A : Type} {s : MState w R A} {zero : R → Option Bool}
    (hz : ∀ r b, zero r = some b → (s.reg r == 0) = b)
    {c : CExp w R} {b : Bool} (h : zeroCond zero c = some b) : c.eval s = b := by
  induction c generalizing b
  case not c ih =>
    cases hc : zeroCond zero c <;> simp [zeroCond, hc] at h
    simp [CExp.eval, ih hc, h]
  case eq a c =>
    cases a <;> cases c <;> simp [zeroCond] at h
    obtain ⟨rfl, h⟩ := h
    exact hz _ _ h
  all_goals simp [zeroCond] at h

end Known

/-- An unsigned bound for a computed word when only its expression shape is known. -/
def wordBound {w : Nat} {R : Type} : VExp w R → Nat
  | .zext bits _ => 2 ^ min bits w
  | _ => 2 ^ w

theorem eval_lt_wordBound {w : Nat} {R A : Type} (s : MState w R A) (e : VExp w R) :
    (e.eval s).toNat < wordBound e := by
  cases e
  case zext bits a =>
    simp only [wordBound, VExp.eval]
    by_cases h : bits ≤ w
    · rw [Nat.min_eq_left h, BitVec.toNat_setWidth]
      have ha := ((a.eval s).setWidth bits).isLt
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) h))]
      exact ha
    · rw [Nat.min_eq_right (by omega)]
      exact BitVec.isLt _
  all_goals exact BitVec.isLt _

/-- A zero-extending read is bounded by the bytes it reads. A signed read is
    bounded by the destination width. -/
theorem loadVal_bound {w : Nat} (m : BitVec w → Byte) (a : BitVec w) (acc : Access) :
    (loadVal m acc a).toNat < (if acc.signed then 2 ^ w else 2 ^ (8 * acc.bytes)) := by
  cases h : acc.signed
  · simp [loadVal, h, Nat.pow_mul]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (readLE_lt m a acc.bytes)
  · simpa [h] using (loadVal m acc a).isLt

/-- The abstract domain supplies primitive transfers and branch refinements. -/
structure Transfer (w : Nat) (R X S : Type) where
  step : S → MOp w R X → Option S
  assume : S → CExp w R → Bool → Option S

namespace Transfer

variable {w : Nat} {R X A S : Type}

private def checkAux (T : Transfer w R X S) (post : S → Bool) (handoff : Option (S → Bool)) :
    Nat → List (MOp w R X) → S → Bool
  | _, [], q => post q
  | 0, _ :: _, _ => false
  | fuel + 1, .ite c yes no :: rest, q =>
    let branch (taken : Bool) (body : List (MOp w R X)) :=
      match T.assume q c taken with
      | none => true
      | some q' => checkAux T post handoff fuel (body ++ rest) q'
    branch true yes && branch false no
  | fuel + 1, .sys :: rest, q =>
    match handoff with
    | some accept => accept q
    | none => (T.step q .sys).any (checkAux T post none fuel rest)
  | fuel + 1, op :: rest, q =>
    (T.step q op).any (checkAux T post handoff fuel rest)

mutual
private def opCount : MOp w R X → Nat
  | .ite _ yes no => 1 + count yes + count no
  | _ => 1

private def count : List (MOp w R X) → Nat
  | [] => 0
  | op :: rest => opCount op + count rest
end

/-- Check every feasible path through a lowering and the exit abstract state. -/
def check (T : Transfer w R X S) (ops : List (MOp w R X)) (q : S) (post : S → Bool) : Bool :=
  T.checkAux post none (count ops) ops q

/-- Check ordinary completions against `post` and system handoffs against `handoff`. -/
def checkWithHandoff (T : Transfer w R X S) (ops : List (MOp w R X))
    (q : S) (post handoff : S → Bool) : Bool :=
  T.checkAux post (some handoff) (count ops) ops q

@[simp] theorem check_nil (T : Transfer w R X S) (q : S) (post : S → Bool) :
    T.check [] q post = post q := rfl

/-- An ordinary micro-op uses the primitive transfer before checking the remaining list. -/
theorem check_cons (T : Transfer w R X S) {op : MOp w R X}
    (h : ∀ c yes no, op ≠ .ite c yes no) (ops : List (MOp w R X)) (q : S) (post : S → Bool) :
    T.check (op :: ops) q post = (T.step q op).any (fun q' => T.check ops q' post) := by
  cases op
  case ite c yes no => exact (h c yes no rfl).elim
  all_goals simp only [check, count, opCount, Nat.add_comm 1, checkAux]

/-- Soundness obligations for an abstract domain. A primitive transfer guarantees ordinary
    progress and accounts for the permissions of every access it performs. -/
structure Sound [DecidableEq R] (T : Transfer w R X S) (I : OpSem w R X A)
    (P : Perm w) (holds : S → MState w R A → Prop) : Prop where
  step : ∀ {q q' op s}, T.step q op = some q' → holds q s →
    ∃ m es, MOp.step I s op = (.ok m, es) ∧ holds q' m ∧ ∀ e ∈ es, e.allowedBy P
  assume : ∀ {q c s}, holds q s →
    ∃ q', T.assume q c (c.eval s) = some q' ∧ holds q' s

variable [DecidableEq R] {T : Transfer w R X S} {I : OpSem w R X A}
variable {P : Perm w} {holds : S → MState w R A → Prop}

/-- The checked postcondition at the concrete endpoint of the instruction. -/
def Endpoint (holds : S → MState w R A → Prop) (post : S → Bool)
    (handoff : Option (S → Bool)) : Out w R A → Prop
  | .ok m => ∃ q, holds q m ∧ post q = true
  | .trap m => ∃ q, holds q m ∧ handoff.any (· q) = true
  | .fault => False

private theorem checkAux_sound (H : Sound T I P holds) (post : S → Bool)
    (handoff : Option (S → Bool))
    (fuel : Nat) (ops : List (MOp w R X)) (q : S) (s : MState w R A)
    (hq : holds q s) (hc : T.checkAux post handoff fuel ops q = true) :
    ∃ out es, MOp.run I ops s = (out, es) ∧ Endpoint holds post handoff out ∧
      ∀ e ∈ es, e.allowedBy P := by
  induction fuel generalizing handoff ops q s with
  | zero =>
    cases ops with
    | nil => exact ⟨.ok s, [], rfl, ⟨q, hq, hc⟩, by simp⟩
    | cons op rest => simp [checkAux] at hc
  | succ fuel ih =>
    cases ops with
    | nil => exact ⟨.ok s, [], rfl, ⟨q, hq, hc⟩, by simp⟩
    | cons op rest =>
      cases op
      case ite c yes no =>
        obtain ⟨q', href, hq'⟩ := H.assume (c := c) hq
        cases hb : c.eval s
        · have hno : T.checkAux post handoff fuel (no ++ rest) q' = true := by
            rw [hb] at href
            exact (Bool.and_eq_true_iff.mp (by simpa only [checkAux, href] using hc)).2
          simpa [MOp.run_cons, MOp.exec1, hb, MOp.run_append] using ih handoff (no ++ rest) q' s hq' hno
        · have hyes : T.checkAux post handoff fuel (yes ++ rest) q' = true := by
            rw [hb] at href
            exact (Bool.and_eq_true_iff.mp (by simpa only [checkAux, href] using hc)).1
          simpa [MOp.run_cons, MOp.exec1, hb, MOp.run_append] using ih handoff (yes ++ rest) q' s hq' hyes
      case sys =>
        cases handoff with
        | none =>
          simp only [checkAux, Option.any_eq_true] at hc
          obtain ⟨q', hstep, _⟩ := hc
          obtain ⟨m, es, hrun, _, _⟩ := H.step hstep hq
          simp [MOp.step] at hrun
        | some accept =>
          exact ⟨.trap s, [], by simp [MOp.run_cons, MOp.exec1, MOp.step, seqR],
            ⟨q, hq, hc⟩, by simp⟩
      all_goals
        simp only [checkAux, Option.any_eq_true] at hc
        obtain ⟨result, hstep, hc⟩ := hc
        obtain ⟨m, es, hr, hm, he⟩ := H.step hstep hq
        obtain ⟨out, tail, hout, endpoint, ht⟩ := ih handoff rest result m hm hc
        refine ⟨out, es ++ tail, ?_, endpoint, ?_⟩
        · simp [MOp.run_cons, MOp.exec1, hr, seqR, hout]
        · intro e he'
          exact (List.mem_append.mp he').elim (he e) (ht e)

theorem check_sound (H : Sound T I P holds) {post : S → Bool}
    {ops : List (MOp w R X)} {q : S} {s : MState w R A}
    (hq : holds q s) (hc : T.check ops q post = true) :
    ∃ m es q', MOp.run I ops s = (.ok m, es) ∧ holds q' m ∧ post q' = true ∧
      ∀ e ∈ es, e.allowedBy P := by
  obtain ⟨out, es, hr, he, hp⟩ := checkAux_sound H post none _ ops q s hq hc
  cases out with
  | fault => exact False.elim he
  | trap m =>
    obtain ⟨q', _, hz⟩ := he
    cases hz
  | ok m =>
    obtain ⟨q', h', hpost⟩ := he
    exact ⟨m, es, q', hr, h', hpost, hp⟩

theorem checkWithHandoff_sound (H : Sound T I P holds)
    {post handoff : S → Bool} {ops : List (MOp w R X)} {q : S} {s : MState w R A}
    (hq : holds q s) (hc : T.checkWithHandoff ops q post handoff = true) :
    ∃ out es, MOp.run I ops s = (out, es) ∧ Endpoint holds post (some handoff) out ∧
      ∀ e ∈ es, e.allowedBy P :=
  checkAux_sound H post (some handoff) _ ops q s hq hc

end Transfer

namespace Transfer

/-- Check a suffix when the lowering starts with a verified, state-preserving guard. -/
theorem checkInstructionSuffix_sound {w : Nat} {D : Type} (L : IsaLowering w)
    (T : Transfer w L.R L.X D) {P : Perm w}
    {holds : D → MState w L.R L.A → Prop}
    (H : @Sound w L.R L.X L.A D L.decR T L.I P holds)
    {s : L.State} {i : L.Instr} {q : D} {post : D → Bool}
    {pre : List (MOp w L.R L.X)}
    (hshape : ∀ ops, L.lower i = some ops → ∃ body, ops = pre ++ body)
    (hpre : @MOp.run w L.R L.X L.A L.decR L.I pre (L.view s) = (.ok (L.view s), []))
    (hq : holds q (L.view s))
    (hc : L.checkTransfer i (fun ops => T.check (ops.drop pre.length) q post) = true) :
    ∃ s' q', L.InstrOk P i s ∧ L.exec i s = some s' ∧ holds q' (L.view s') ∧ post q' = true := by
  letI := L.decR
  obtain ⟨ops, hl, hc'⟩ := L.checkTransfer_sound hc
  obtain ⟨body, rfl⟩ := hshape ops hl
  rw [List.drop_left] at hc'
  obtain ⟨m, es, q', hbody, hm, hpost, he⟩ := check_sound H hq hc'
  have hr : MOp.run L.I (pre ++ body) (L.view s) = (.ok m, es) := by
    rw [MOp.run_append, hpre, seqR, hbody, List.nil_append]
  have hex := L.exec_of_run_ok hl (congrArg Prod.fst hr)
  have hv := L.exec_view hl hex
  change (MOp.run L.I (pre ++ body) (L.view s)).1.toOption = _ at hv
  rw [hr] at hv
  have heq : m = L.view (L.unview m) := Option.some.inj hv
  refine ⟨L.unview m, q', ?_, hex, heq ▸ hm, hpost⟩
  apply (L.lower_access_ok P hl (congrArg Prod.fst hr)).mpr
  simpa [IsaLowering.runAt, hr] using he

theorem checkInstruction_sound {w : Nat} {D : Type} (L : IsaLowering w)
    (T : Transfer w L.R L.X D) {P : Perm w}
    {holds : D → MState w L.R L.A → Prop}
    (H : @Sound w L.R L.X L.A D L.decR T L.I P holds)
    {s : L.State} {i : L.Instr} {q : D} {post : D → Bool}
    (hq : holds q (L.view s))
    (hc : L.checkTransfer i (fun ops => T.check ops q post) = true) :
    ∃ s' q', L.InstrOk P i s ∧ L.exec i s = some s' ∧ holds q' (L.view s') ∧ post q' = true :=
  checkInstructionSuffix_sound L T H (pre := []) (fun ops _ => ⟨ops, rfl⟩) rfl hq hc

/-- Reflect a checked ordinary prefix followed by `.sys`. The environment permission is
    supplied for the actual state reached at the handoff. -/
theorem checkTerminalHandoff_sound {w : Nat} {D : Type} (L : IsaLowering w)
    (T : Transfer w L.R L.X D) {P : Perm w}
    {holds : D → MState w L.R L.A → Prop}
    (H : @Sound w L.R L.X L.A D L.decR T L.I P holds)
    {s : L.State} {i : L.Instr} {pre : List (MOp w L.R L.X)} {q : D} {post : D → Bool}
    (hl : L.lower i = some (pre ++ [.sys]))
    (hq : holds q (L.view s))
    (hc : T.check pre q post = true) :
    ∃ s' q', L.handoff i s = some s' ∧ holds q' (L.view s') ∧ post q' = true ∧
      (L.handoffOk P s' → L.InstrOk P i s) := by
  letI := L.decR
  obtain ⟨m, es, q', hpre, hm, hpost, hp⟩ := check_sound H hq hc
  have hr : MOp.run L.I (pre ++ [.sys]) (L.view s) = (.trap m, es) := by
    rw [MOp.run_append, hpre]
    simp only [seqR, MOp.run_cons, MOp.exec1, MOp.step, List.append_nil]
  have hrun := congrArg Prod.fst hr
  have hh := L.handoff_of_run_trap hl hrun
  have hv : m = L.view (L.unview m) := Out.trap.inj (hrun.symm.trans (L.run_trap_of_handoff hl hh))
  refine ⟨L.unview m, q', hh, hv ▸ hm, hpost, fun henv => ?_⟩
  exact (L.lower_access_trap P hl hrun).mpr ⟨by simpa [IsaLowering.runAt, hr] using hp, henv⟩

/-- A checked handoff proves permissions at the state actually passed to the environment. -/
theorem checkInstructionWithHandoff_sound {w : Nat} {D : Type} (L : IsaLowering w)
    (T : Transfer w L.R L.X D) {P : Perm w}
    {holds : D → MState w L.R L.A → Prop}
    (H : @Sound w L.R L.X L.A D L.decR T L.I P holds)
    {s : L.State} {i : L.Instr} {q : D} {post handoff : D → Bool}
    (hHandoff : ∀ q m, holds q m → handoff q = true → L.handoffOk P (L.unview m))
    (hq : holds q (L.view s))
    (hc : L.checkTransfer i (fun ops => T.checkWithHandoff ops q post handoff) = true) :
    L.InstrOk P i s ∧
      ((∃ s' q', L.exec i s = some s' ∧ holds q' (L.view s') ∧ post q' = true) ∨
       (∃ s' q', L.handoff i s = some s' ∧ holds q' (L.view s') ∧ handoff q' = true)) := by
  letI := L.decR
  obtain ⟨ops, hl, hc'⟩ := L.checkTransfer_sound hc
  obtain ⟨out, es, hr, endpoint, hp⟩ := checkWithHandoff_sound H hq hc'
  cases out with
  | fault => exact False.elim endpoint
  | ok m =>
    obtain ⟨q', hm, hpost⟩ := endpoint
    have hrun := congrArg Prod.fst hr
    have he := L.exec_of_run_ok hl hrun
    have hv : m = L.view (L.unview m) := Out.ok.inj (hrun.symm.trans (L.run_ok_of_exec hl he))
    have hperm := (L.lower_access_ok P hl hrun).mpr (by simpa [IsaLowering.runAt, hr] using hp)
    exact ⟨hperm, Or.inl ⟨L.unview m, q', he, hv ▸ hm, hpost⟩⟩
  | trap m =>
    obtain ⟨q', hm, hpost⟩ := endpoint
    have hrun := congrArg Prod.fst hr
    have he := L.handoff_of_run_trap hl hrun
    have hv : m = L.view (L.unview m) := Out.trap.inj (hrun.symm.trans (L.run_trap_of_handoff hl he))
    have hperm := (L.lower_access_trap P hl hrun).mpr
      ⟨by simpa [IsaLowering.runAt, hr] using hp, hHandoff q' m hm hpost⟩
    exact ⟨hperm, Or.inr ⟨L.unview m, q', he, hv ▸ hm, hpost⟩⟩

end Transfer
end NoCompiler.Generic
