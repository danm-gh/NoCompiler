import NoCompiler.Shared.MOp

/-!
One congruence theorem for every ISA, over the shared micro-operations (`Shared.MOp.run`;
docs/implementation/replacement-notes.md §5, review item 6): two machine states that agree on some registers,
some flags, the pc, the ISA-local state and memory outside a set `Z`, run through the same lowered
instruction, end agreeing on a computed set, with the same accesses — provided the run reads no
byte of `Z`.

* Registers and flags read by an expression are syntactic in `MOp` (`vok`), so the agreeing
  set after a micro-operation is computed (`postOp`, `postList`); an operand that may differ makes
  its destination leave the set, and an address, a branch target or condition, a guard or a
  stored value that may differ makes the computation fail (`none`): the context checker rejects.
* Memory is not syntactic: the bytes a run loads depend on run-time values. The premise is the
  run's own access trace (`MissesRd Z`): every loaded byte lies outside `Z`. A context checker
  establishes it from a static bound (e.g. the typed checker's access ranges), not from syntax.
* A system call (`sys`) is admitted only as the last micro-operation of the instruction, so the
  trap state carries the final agreement.
* `opaque` operations: the results are equal when the sources, all flags and the ISA-local state
  agree, but how many destinations `opSem` writes is not known statically, so the destinations do
  not join the agreeing set (they keep their agreement if they had it). An arity field of
  `OpSem` would lift this.
-/
namespace NoCompiler.Rel.Replace
open NoCompiler.Shared

variable {w : Nat} {R X A : Type} [DecidableEq R]

/-! ## Agreement -/

/-- Two micro-op states agree on the registers `V`, the flags `F`, memory outside `Z`, the pc
    and the ISA-local state. -/
structure MAgree (V : R → Bool) (F : FlagBit → Bool) (Z : BitVec w → Prop)
    (s t : MState w R A) : Prop where
  reg : ∀ r, V r = true → s.reg r = t.reg r
  flag : ∀ f, F f = true → s.flags.get f = t.flags.get f
  mem : ∀ a, ¬ Z a → s.mem a = t.mem a
  pc : s.pc = t.pc
  aux : s.aux = t.aux

/-- Two outcomes of a run, related. -/
inductive OutRel (P : MState w R A → MState w R A → Prop) : Out w R A → Out w R A → Prop
  | ok {s t} : P s t → OutRel P (.ok s) (.ok t)
  | fault : OutRel P .fault .fault
  | trap {s t} : P s t → OutRel P (.trap s) (.trap t)

/-- A read access misses `Z`. -/
def MissesRd (Z : BitVec w → Prop) : Ev w → Prop
  | .rd a n => ∀ i < n, ¬ Z (a + BitVec.ofNat w i)
  | .wr _ _ => True

/-! ## Expressions read agreeing locations -/

def vok (V : R → Bool) (F : FlagBit → Bool) : VExp w R → Bool
  | .lit _ => true
  | .reg r => V r
  | .pc => true
  | .bin _ a b => vok V F a && vok V F b
  | .not a | .zext _ a | .sext _ a => vok V F a
  | .flag f => F f

def cok (V : R → Bool) (F : FlagBit → Bool) : CExp w R → Bool
  | .tt => true
  | .eq a b | .ult a b | .slt a b => vok V F a && vok V F b
  | .flag f => F f
  | .not c => cok V F c
  | .and c d | .or c d => cok V F c && cok V F d

section
variable {V : R → Bool} {F : FlagBit → Bool} {Z : BitVec w → Prop} {s t : MState w R A}

omit [DecidableEq R] in
theorem VExp.eval_congr (h : MAgree V F Z s t) :
    ∀ (e : VExp w R), vok V F e = true → e.eval s = e.eval t
  | .lit _, _ => rfl
  | .reg r, ok => h.reg r ok
  | .pc, _ => h.pc
  | .bin _ a b, ok => by
    simp only [vok, Bool.and_eq_true] at ok
    simp only [VExp.eval, VExp.eval_congr h a ok.1, VExp.eval_congr h b ok.2]
  | .not a, ok | .zext _ a, ok | .sext _ a, ok => by simp only [VExp.eval, VExp.eval_congr h a ok]
  | .flag f, ok => by simp only [VExp.eval, h.flag f ok]

omit [DecidableEq R] in
theorem CExp.eval_congr (h : MAgree V F Z s t) :
    ∀ (c : CExp w R), cok V F c = true → c.eval s = c.eval t
  | .tt, _ => rfl
  | .eq a b, ok | .ult a b, ok | .slt a b, ok => by
    simp only [cok, Bool.and_eq_true] at ok
    simp only [CExp.eval, VExp.eval_congr h a ok.1, VExp.eval_congr h b ok.2]
  | .flag f, ok => h.flag f ok
  | .not c, ok => by simp only [CExp.eval, CExp.eval_congr h c ok]
  | .and c d, ok | .or c d, ok => by
    simp only [cok, Bool.and_eq_true] at ok
    simp only [CExp.eval, CExp.eval_congr h c ok.1, CExp.eval_congr h d ok.2]

omit [DecidableEq R] in
theorem MAgree.mono {V' : R → Bool} {F' : FlagBit → Bool} (h : MAgree V F Z s t)
    (hv : ∀ r, V' r = true → V r = true) (hf : ∀ f, F' f = true → F f = true) :
    MAgree V' F' Z s t :=
  ⟨fun r hr => h.reg r (hv r hr), fun f hf' => h.flag f (hf f hf'), h.mem, h.pc, h.aux⟩

end

/-! ## The agreeing set after a micro-operation -/

def addR (V : R → Bool) (d : R) : R → Bool := fun r => decide (r = d) || V r
def delR (V : R → Bool) (d : R) : R → Bool := fun r => !decide (r = d) && V r

/-- The flags that agree after `setFlags f`. -/
def fpost (V : R → Bool) (F : FlagBit → Bool) : FlagExp w R → FlagBit → Bool
  | .awc a b cin | .awcN _ a b cin => fun
    | .q => F .q
    | _ => vok V F a && vok V F b && cok V F cin
  | .nzc v c => fun
    | .n | .z => vok V F v
    | .c => cok V F c
    | .v => F .v
    | .q => F .q
  | .set n z c v => fun
    | .n => cok V F n
    | .z => cok V F z
    | .c => cok V F c
    | .v => cok V F v
    | .q => F .q

def allFlags (F : FlagBit → Bool) : Bool := F .n && F .z && F .c && F .v && F .q

def isSys : MOp w R X → Bool
  | .sys => true
  | _ => false

abbrev Ab (R : Type) := (R → Bool) × (FlagBit → Bool)

/-- `V` with the registers `ds` added. -/
def addRs (V : R → Bool) (ds : List R) : R → Bool := fun r => V r || decide (r ∈ ds)

def meet (a b : Ab R) : Ab R := (fun r => a.1 r && b.1 r, fun f => a.2 f && b.2 f)

mutual
/-- The agreeing set after one micro-operation (`sys` only at the end of an instruction:
    `postList`). -/
def postOp (ar : X → Nat) (V : R → Bool) (F : FlagBit → Bool) : MOp w R X → Option (Ab R)
  | .setReg d e => some (if vok V F e then addR V d else delR V d, F)
  | .load d _ a => if vok V F a then some (addR V d, F) else none
  | .store _ a v => if vok V F a && vok V F v then some (V, F) else none
  | .setFlags f => some (V, fpost V F f)
  | .setPc t => if vok V F t then some (V, F) else none
  | .branch c t => if cok V F c && vok V F t then some (V, F) else none
  | .guard c => if cok V F c then some (V, F) else none
  | .opaque x ds srcs =>
    if srcs.all V && allFlags F then some (if ds.length ≤ ar x then addRs V ds else V, F) else none
  | .sys => none
  | .ite c t e =>
    if cok V F c then
      match postList ar false V F t, postList ar false V F e with
      | some a, some b => some (meet a b)
      | _, _ => none
    else none

/-- The agreeing set after a list; `top`: a final `sys` is admitted. -/
def postList (ar : X → Nat) (top : Bool) (V : R → Bool) (F : FlagBit → Bool) :
    List (MOp w R X) → Option (Ab R)
  | [] => some (V, F)
  | op :: ops =>
    if isSys op && ops.isEmpty then (if top then some (V, F) else none) else
    match postOp ar V F op with
    | some a => postList ar top a.1 a.2 ops
    | none => none
end

/-! ## Soundness -/

def NoTrap : Out w R A → Prop
  | .trap _ => False
  | _ => True

section
variable {Z : BitVec w → Prop}

theorem writeLE_congr {m m' : BitVec w → Byte} (h : ∀ x, ¬ Z x → m x = m' x) :
    ∀ (n : Nat) (a : BitVec w) (v : Nat) (x : BitVec w), ¬ Z x → writeLE m a v n x = writeLE m' a v n x
  | 0, _, _, x, hx => h x hx
  | n + 1, a, v, x, hx => by
    simp only [writeLE]
    split
    · rfl
    · exact writeLE_congr h n _ _ x hx

variable {V : R → Bool} {F : FlagBit → Bool} {s t : MState w R A}

theorem MAgree.setReg_add (h : MAgree V F Z s t) (d : R) (v : BitVec w) :
    MAgree (addR V d) F Z (s.setReg d v) (t.setReg d v) := by
  refine ⟨fun r hr => ?_, h.flag, h.mem, h.pc, h.aux⟩
  simp only [MState.setReg]
  by_cases e : r = d
  · simp [e]
  · simp only [addR, e, decide_false, Bool.false_or] at hr
    simp [e, h.reg r hr]

theorem MAgree.setReg_del (h : MAgree V F Z s t) (d : R) (v v' : BitVec w) :
    MAgree (delR V d) F Z (s.setReg d v) (t.setReg d v') := by
  refine ⟨fun r hr => ?_, h.flag, h.mem, h.pc, h.aux⟩
  simp only [delR, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hr
  simp only [MState.setReg, hr.1, ite_false]
  exact h.reg r hr.2

omit [DecidableEq R] in
theorem fpost_congr (h : MAgree V F Z s t) (fe : FlagExp w R) :
    ∀ f, fpost V F fe f = true → (fe.eval s).get f = (fe.eval t).get f := by
  intro f hf
  cases fe with
  | awc a b cin | awcN _ a b cin =>
    cases f <;> simp only [fpost, Bool.and_eq_true] at hf <;>
      first
      | exact h.flag _ hf
      | simp only [FlagExp.eval, awcFlags, Flags.get, VExp.eval_congr h a hf.1.1,
          VExp.eval_congr h b hf.1.2, CExp.eval_congr h cin hf.2]
  | nzc v c =>
    cases f <;> simp only [fpost] at hf <;>
      first
      | simp only [FlagExp.eval, Flags.get, VExp.eval_congr h v hf]
      | simp only [FlagExp.eval, Flags.get, CExp.eval_congr h c hf]
      | exact h.flag _ hf
  | set n z c v =>
    cases f <;> simp only [fpost] at hf <;>
      first
      | simp only [FlagExp.eval, Flags.get]; exact CExp.eval_congr h _ hf
      | exact h.flag _ hf

end

section
variable {Z : BitVec w → Prop}

theorem MAgree.setRegs {V : R → Bool} {F : FlagBit → Bool} :
    ∀ (ds : List R) (vs : List (BitVec w)) {s t : MState w R A}, MAgree V F Z s t →
      MAgree V F Z (s.setRegs ds vs) (t.setRegs ds vs)
  | d :: ds, v :: vs, _, _, h => by
    simp only [MState.setRegs]
    exact MAgree.setRegs ds vs ((h.setReg_add d v).mono (fun r hr => by simp [addR, hr])
      (fun _ h => h))
  | [], _, _, _, h => by simpa [MState.setRegs] using h
  | _ :: _, [], _, _, h => by simpa [MState.setRegs] using h

theorem flags_eq {F : FlagBit → Bool} {f g : Flags} (hF : allFlags F = true)
    (h : ∀ b, F b = true → f.get b = g.get b) : f = g := by
  simp only [allFlags, Bool.and_eq_true] at hF
  obtain ⟨⟨⟨⟨hn, hz⟩, hc⟩, hv⟩, hq⟩ := hF
  have := h .n hn; have := h .z hz; have := h .c hc; have := h .v hv; have := h .q hq
  cases f; cases g; simp_all [Flags.get]

theorem loadVal_congr {m m' : BitVec w → Byte} {acc : Access} {a : BitVec w}
    (h : ∀ x, ¬ Z x → m x = m' x) (miss : ∀ i < acc.bytes, ¬ Z (a + BitVec.ofNat w i)) :
    loadVal m acc a = loadVal m' acc a := by
  have e : readLE m a acc.bytes = readLE m' a acc.bytes :=
    readLE_congr (fun i hi => h _ (miss i hi))
  simp only [loadVal, e]

omit [DecidableEq R] in
theorem outRel_mono {P Q : MState w R A → MState w R A → Prop} (hpq : ∀ s t, P s t → Q s t) :
    ∀ {o o' : Out w R A}, OutRel P o o' → OutRel Q o o'
  | _, _, .ok h => .ok (hpq _ _ h)
  | _, _, .fault => .fault
  | _, _, .trap h => .trap (hpq _ _ h)

/-- All destinations written (at least as many results as destinations): they agree. -/
theorem MAgree.setRegs_add {V : R → Bool} {F : FlagBit → Bool} :
    ∀ (ds : List R) (vs : List (BitVec w)) {s t : MState w R A}, ds.length ≤ vs.length →
      MAgree V F Z s t → MAgree (addRs V ds) F Z (s.setRegs ds vs) (t.setRegs ds vs)
  | d :: ds, v :: vs, _, _, hl, h => by
    simp only [MState.setRegs]
    exact (MAgree.setRegs_add ds vs (by simpa using hl) (h.setReg_add d v)).mono
      (fun r hr => by
        simp only [addRs, addR, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons] at hr ⊢
        by_cases h1 : r = d <;> by_cases h2 : V r = true <;> simp_all)
      (fun _ h => h)
  | [], _, _, _, _, h => by
    simpa [MState.setRegs] using h.mono (fun r hr => by simpa [addRs] using hr) (fun _ h => h)
  | _ :: _, [], _, _, hl, _ => by simp at hl

variable (I : OpSem w R X A) (ar : X → Nat)
  (har : ∀ x vs f a, ar x ≤ (I.opSem x vs f a).1.length)
include har

mutual
theorem exec1_congr : ∀ (op : MOp w R X) {V : R → Bool} {F : FlagBit → Bool} {a : Ab R}
    {s t : MState w R A}, postOp ar V F op = some a → MAgree V F Z s t →
    (∀ e ∈ (MOp.exec1 I s op).2, MissesRd Z e) →
    (MOp.exec1 I t op).2 = (MOp.exec1 I s op).2 ∧
      OutRel (MAgree a.1 a.2 Z) (MOp.exec1 I s op).1 (MOp.exec1 I t op).1 ∧
      NoTrap (MOp.exec1 I s op).1
  | .setReg d e, V, F, a, s, t, hp, h, _ => by
    simp only [postOp, Option.some.injEq] at hp
    subst hp
    simp only [MOp.exec1, MOp.step]
    refine ⟨by simp, .ok ?_, trivial⟩
    split
    · next ok => rw [VExp.eval_congr h e ok]; exact h.setReg_add d _
    · exact h.setReg_del d _ _
  | .load d acc ae, V, F, a, s, t, hp, h, miss => by
    simp only [postOp] at hp
    split at hp
    · next ok =>
      simp only [Option.some.injEq] at hp
      subst hp
      have ea := VExp.eval_congr h ae ok
      simp only [MOp.exec1, MOp.step]
      rw [← ea, ← h.aux]
      by_cases hal : (I.accessOk s.aux false (VExp.eval s ae) acc.bytes &&
          decide ((VExp.eval s ae).toNat % acc.align = 0)) = true
      · simp only [MOp.exec1, MOp.step, hal, ite_true, List.mem_singleton, forall_eq] at miss
        simp only [hal, ite_true]
        refine ⟨by simp, .ok ?_, trivial⟩
        rw [loadVal_congr h.mem miss]
        exact h.setReg_add d _
      · simp only [hal, ite_false]
        exact ⟨by simp, .fault, trivial⟩
    · cases hp
  | .store acc ae ve, V, F, a, s, t, hp, h, _ => by
    simp only [postOp] at hp
    split at hp
    · next ok =>
      simp only [Option.some.injEq] at hp
      subst hp
      simp only [Bool.and_eq_true] at ok
      have ea := VExp.eval_congr h ae ok.1
      have ev := VExp.eval_congr h ve ok.2
      simp only [MOp.exec1, MOp.step]
      rw [← ea, ← ev, ← h.aux]
      split
      · exact ⟨by simp, .ok ⟨h.reg, h.flag, writeLE_congr h.mem _ _ _, h.pc, rfl⟩, trivial⟩
      · exact ⟨by simp, .fault, trivial⟩
    · cases hp
  | .setFlags fe, V, F, a, s, t, hp, h, _ => by
    simp only [postOp, Option.some.injEq] at hp
    subst hp
    simp only [MOp.exec1, MOp.step]
    exact ⟨by simp, .ok ⟨h.reg, fpost_congr h fe, h.mem, h.pc, h.aux⟩, trivial⟩
  | .setPc te, V, F, a, s, t, hp, h, _ => by
    simp only [postOp] at hp
    split at hp
    · next ok =>
      simp only [Option.some.injEq] at hp
      subst hp
      simp only [MOp.exec1, MOp.step]
      exact ⟨by simp, .ok ⟨h.reg, h.flag, h.mem, VExp.eval_congr h te ok, h.aux⟩, trivial⟩
    · cases hp
  | .branch c te, V, F, a, s, t, hp, h, _ => by
    simp only [postOp] at hp
    split at hp
    · next ok =>
      simp only [Option.some.injEq] at hp
      subst hp
      simp only [Bool.and_eq_true] at ok
      simp only [MOp.exec1, MOp.step]
      rw [CExp.eval_congr h c ok.1]
      refine ⟨by simp, .ok ?_, trivial⟩
      split
      · exact ⟨h.reg, h.flag, h.mem, VExp.eval_congr h te ok.2, h.aux⟩
      · exact h
    · cases hp
  | .guard c, V, F, a, s, t, hp, h, _ => by
    simp only [postOp] at hp
    split at hp
    · next ok =>
      simp only [Option.some.injEq] at hp
      subst hp
      simp only [MOp.exec1, MOp.step]
      rw [CExp.eval_congr h c ok]
      split
      · exact ⟨by simp, .ok h, trivial⟩
      · exact ⟨by simp, .fault, trivial⟩
    · cases hp
  | .opaque x ds srcs, V, F, a, s, t, hp, h, _ => by
    simp only [postOp] at hp
    split at hp
    · next ok =>
      simp only [Option.some.injEq] at hp
      subst hp
      simp only [Bool.and_eq_true, List.all_eq_true] at ok
      have esrc : srcs.map s.reg = srcs.map t.reg :=
        List.map_congr_left (fun r hr => h.reg r (ok.1 r hr))
      have efl : s.flags = t.flags := flags_eq ok.2 h.flag
      simp only [MOp.exec1, MOp.step]
      rw [esrc, efl, h.aux]
      refine ⟨by simp, .ok ?_, trivial⟩
      split
      · next hle =>
        have hr := MAgree.setRegs_add (Z := Z) (V := V) (F := F) ds
          (I.opSem x (srcs.map t.reg) t.flags t.aux).1 (Nat.le_trans hle (har _ _ _ _)) h
        exact ⟨hr.reg, fun _ _ => rfl, hr.mem, hr.pc, rfl⟩
      · have hr := MAgree.setRegs (Z := Z) (V := V) (F := F) ds
          (I.opSem x (srcs.map t.reg) t.flags t.aux).1 h
        exact ⟨hr.reg, fun _ _ => rfl, hr.mem, hr.pc, rfl⟩
    · cases hp
  | .sys, _, _, _, _, _, hp, _, _ => by simp [postOp] at hp
  | .ite c te ee, V, F, a, s, t, hp, h, miss => by
    simp only [postOp] at hp
    split at hp
    · next ok =>
      split at hp
      · next a1 a2 h1 h2 =>
        simp only [Option.some.injEq] at hp
        subst hp
        simp only [MOp.exec1] at miss ⊢
        rw [← CExp.eval_congr h c ok]
        split
        · next hc =>
          simp only [hc, ite_true] at miss
          obtain ⟨ev, rel, nt⟩ := run_congr false te h1 h miss
          exact ⟨ev, outRel_mono (fun _ _ hh => hh.mono (fun r hr => by
            simp only [meet, Bool.and_eq_true] at hr; exact hr.1)
            (fun f hf => by simp only [meet, Bool.and_eq_true] at hf; exact hf.1)) rel, nt rfl⟩
        · next hc =>
          simp only [hc, Bool.false_eq_true, ite_false] at miss
          obtain ⟨ev, rel, nt⟩ := run_congr false ee h2 h miss
          exact ⟨ev, outRel_mono (fun _ _ hh => hh.mono (fun r hr => by
            simp only [meet, Bool.and_eq_true] at hr; exact hr.2)
            (fun f hf => by simp only [meet, Bool.and_eq_true] at hf; exact hf.2)) rel, nt rfl⟩
      · cases hp
    · cases hp

theorem run_congr : ∀ (top : Bool) (ops : List (MOp w R X)) {V : R → Bool} {F : FlagBit → Bool}
    {a : Ab R} {s t : MState w R A}, postList ar top V F ops = some a → MAgree V F Z s t →
    (∀ e ∈ (MOp.run I ops s).2, MissesRd Z e) →
    (MOp.run I ops t).2 = (MOp.run I ops s).2 ∧
      OutRel (MAgree a.1 a.2 Z) (MOp.run I ops s).1 (MOp.run I ops t).1 ∧
      (top = false → NoTrap (MOp.run I ops s).1)
  | _, [], V, F, a, s, t, hp, h, _ => by
    simp only [postList, Option.some.injEq] at hp
    subst hp
    exact ⟨by simp, .ok h, fun _ => trivial⟩
  | top, op :: ops, V, F, a, s, t, hp, h, miss => by
    simp only [postList] at hp
    split at hp
    · next hs =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
      obtain ⟨hsys, rfl⟩ := hs
      cases op <;> simp [isSys] at hsys
      cases top
      · simp at hp
      · simp only [ite_true, Option.some.injEq] at hp
        subst hp
        simp only [MOp.run_cons, MOp.exec1, MOp.step, seqR]
        exact ⟨by simp, .trap h, fun hc => by cases hc⟩
    · split at hp
      · next a1 h1 =>
        rw [MOp.run_cons] at miss ⊢
        rw [MOp.run_cons]
        have full := exec1_congr op (s := s) (t := t) h1 h
        rcases hxs : MOp.exec1 I s op with ⟨os, es⟩
        rcases hxt : MOp.exec1 I t op with ⟨ot, et⟩
        rw [hxs, hxt] at full
        rw [hxs] at miss
        cases os with
        | ok s1 =>
          simp only [seqR] at miss
          obtain ⟨ev1, rel1, _⟩ := full (fun e he => miss e (List.mem_append_left _ he))
          cases rel1 with
          | @ok _ t1 h' =>
            obtain ⟨ev2, rel2, nt2⟩ := run_congr top ops hp h'
              (fun e he => miss e (List.mem_append_right _ he))
            simp only at ev1
            simp only [seqR, ev1, ev2]
            exact ⟨by simp, rel2, nt2⟩
        | fault =>
          simp only [seqR] at miss
          obtain ⟨ev1, rel1, _⟩ := full miss
          cases rel1
          simp only at ev1
          simp only [seqR, ev1]
          exact ⟨by simp, .fault, fun _ => trivial⟩
        | trap _ =>
          simp only [seqR] at miss
          obtain ⟨_, _, nt1⟩ := full miss
          exact absurd nt1 id
      · cases hp
end

end

/-! ## For an ISA, through its lowering -/

namespace Lowered
variable {w : Nat} (L : IsaLowering w)

/-- **ISA congruence.** For an instruction lowered to `ops` with a computed agreeing set: two
    ISA states whose views agree, the run of the first loading no byte of `Z`, perform the same
    accesses (so one is allowed by a permission exactly when the other is: `lower_access`), and
    either both steps fail or both succeed with views that agree on the computed set. -/
theorem exec_congr {i : L.Instr} {ops : List (MOp w L.R L.X)} {V : L.R → Bool} {F : FlagBit → Bool}
    {a : @Ab L.R} {Z : BitVec w → Prop} {s t : L.State} (ar : L.X → Nat)
    (har : ∀ x vs f a, ar x ≤ (L.I.opSem x vs f a).1.length)
    (hl : L.lower i = some ops)
    (hp : @postList w L.R L.X L.decR ar true V F ops = some a)
    (h : MAgree V F Z (L.view s) (L.view t))
    (miss : ∀ e ∈ (L.runAt i ops s).2, MissesRd Z e) :
    (L.runAt i ops t).2 = (L.runAt i ops s).2 ∧
    ((L.exec i s = none ∧ L.exec i t = none) ∨
      ∃ s' t', L.exec i s = some s' ∧ L.exec i t = some t' ∧
        MAgree a.1 a.2 Z (L.view s') (L.view t')) := by
  letI := L.decR
  obtain ⟨ev, rel, _⟩ := run_congr (Z := Z) L.I ar har true ops hp h miss
  refine ⟨ev, ?_⟩
  have es := L.lower_exact i ops s hl
  have et := L.lower_exact i ops t hl
  unfold IsaLowering.runAt at *
  generalize MOp.run L.I ops (L.view s) = rs at rel es
  generalize MOp.run L.I ops (L.view t) = rt at rel et
  rcases rs with ⟨os, _⟩
  rcases rt with ⟨ot, _⟩
  simp only at rel es et
  cases rel with
  | @ok ms mt hm =>
    rcases hs : L.exec i s with _ | s'
    · rw [hs] at es; simp [Out.toOption] at es
    rcases ht : L.exec i t with _ | t'
    · rw [ht] at et; simp [Out.toOption] at et
    rw [hs] at es; rw [ht] at et
    simp only [Option.map_some, Out.toOption, Option.some.injEq] at es et
    exact .inr ⟨s', t', rfl, rfl, es ▸ et ▸ hm⟩
  | fault =>
    left
    constructor
    · cases hs : L.exec i s <;> simp_all [Out.toOption]
    · cases ht : L.exec i t <;> simp_all [Out.toOption]
  | @trap ms mt _ =>
    left
    constructor
    · cases hs : L.exec i s <;> simp_all [Out.toOption]
    · cases ht : L.exec i t <;> simp_all [Out.toOption]

/-- Ordinary runs with the same trace require the same permissions. -/
theorem instrOk_congr {i : L.Instr} {ops : List (MOp w L.R L.X)} {s t : L.State} (P : Perm w)
    (hl : L.lower i = some ops) (ev : (L.runAt i ops t).2 = (L.runAt i ops s).2)
    {ms mt : MState w L.R L.A}
    (hs : (L.runAt i ops s).1 = .ok ms) (ht : (L.runAt i ops t).1 = .ok mt) :
    L.InstrOk P i s ↔ L.InstrOk P i t := by
  rw [L.lower_access_ok P hl hs, L.lower_access_ok P hl ht, ev]

end Lowered

end NoCompiler.Rel.Replace
