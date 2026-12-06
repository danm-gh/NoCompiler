import NoCompiler.Armv7em.Sound.Core
import NoCompiler.Armv7em.CallProof

/-!
Single-instruction and call soundness helpers for the ARMv7E-M typed checker (`Check.lean`).
-/

namespace NoCompiler.Armv7em
open NoCompiler.Typed

/-! ## Offset parity, `pcOf` bounds, and `popcount16` -/

theorem offsetsOk_even : ∀ (l : List Nat) (a : Nat),
    Fn.offsetsOk l = true → l.head? = some a → a % 2 = 0 →
    ∀ k, (l.getD k 0) % 2 = 0
  | [], _, h, _, _, _ => by cases h
  | [x], a, _, hh, ha, k => by
    simp at hh; subst hh
    cases k <;> simp [ha]
  | x :: y :: rest, a, h, hh, ha, k => by
    simp at hh; subst hh
    unfold Fn.offsetsOk at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have hy : y % 2 = 0 := by rcases h.1 with rfl | rfl <;> omega
    cases k with
    | zero => simpa using ha
    | succ k' =>
      simpa using offsetsOk_even (y :: rest) y h.2 rfl hy k'

theorem offsetsOk_le_last : ∀ (l : List Nat) (k : Nat),
    Fn.offsetsOk l = true → k ≤ l.length - 1 → l.getD k 0 ≤ l.getD (l.length - 1) 0
  | [], _, h, _ => by cases h
  | [_], k, _, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp
  | a :: b :: rest, 0, h, _ => by
    have := offsetsOk_mono (a :: b :: rest) 0 h (by simp)
    omega
  | a :: b :: rest, k + 1, h, hk => by
    unfold Fn.offsetsOk at h
    simp only [Bool.and_eq_true] at h
    have ih := offsetsOk_le_last (b :: rest) k h.2 (by simp at hk ⊢; omega)
    simpa [List.getD_eq_getElem?_getD] using ih

theorem pcOf_even {f : Fn} (sf : StructFacts f) (k : Nat) :
    (f.pcOf k).getLsbD 0 = false := by
  have hev : (f.offOf k) % 2 = 0 :=
    offsetsOk_even f.offsets 0 sf.offsetsOk sf.offsetsHead (by decide) k
  have hfe : f.entry.toNat % 2 = 0 := by
    have := sf.entryEven
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero] at this
    have : f.entry.toNat % 2 ≠ 1 := by simpa using this
    omega
  unfold Fn.pcOf
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [decide_eq_false_iff_not]
  omega

theorem pcOf_lt_exc {f : Fn} (sf : StructFacts f) {k : Nat} (hk : k ≤ f.size) :
    (f.pcOf k).toNat < 0xF0000000 := by
  have hle : f.offOf k ≤ f.byteSize := offsetsOk_le_last f.offsets k sf.offsetsOk hk
  have hnw := sf.noWrap
  unfold Fn.pcOf
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : f.offOf k % 2 ^ 32 = f.offOf k := Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt (by omega)]
  omega

theorem pcOf_step {f : Fn} {k : Nat} {w : Nat}
    (hstep : f.offOf (k + 1) = f.offOf k + w) :
    f.pcOf k + BitVec.ofNat 32 w = f.pcOf (k + 1) := by
  unfold Fn.pcOf
  rw [hstep]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## `Holds` update helpers -/

theorem Holds.setPc_it {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (hnoPc : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc)
    (h : Holds f E S s ι) (pc' : Addr32) (it' : BitVec 8) :
    Holds f E { S with it := it' } { s with pc := pc', itState := it' } ι where
  live := h.live
  it := rfl
  prot := h.prot
  regs := fun p hp => by
    have hne : p.1 ≠ Reg4.pc := hnoPc p hp
    have hreq : ({ s with pc := pc', itState := it' } : State).reg p.1 = s.reg p.1 := by
      simp [State.reg, hne]
    rw [hreq]; exact h.regs p hp
  facts := h.facts
  flags := fun fl hfl => by
    obtain ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩ := h.flags fl hfl
    exact ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩
  slots4 := h.slots4
  frame := h.frame

theorem Holds.withFacts {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (h : Holds f E S s ι) {ps : List Constr} (hps : ∀ p ∈ ps, p.holds ι) :
    Holds f E (S.addFacts ps) s ι where
  live := h.live
  it := h.it
  prot := h.prot
  regs := h.regs
  facts := fun p hp => by
    simp only [Ty.addFacts, List.mem_append] at hp
    rcases hp with h1 | h2
    · exact hps p h1
    · exact h.facts p h2
  flags := h.flags
  slots4 := h.slots4
  frame := h.frame

theorem Holds.setReg_expr {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    {rd : Reg4} {v : Word32} {e : IExpr}
    (hrd : rd ≠ Reg4.pc) (h : Holds f E S s ι) (hv : HasInt32 ι v e) :
    Holds f E (S.setReg rd e) (s.setReg rd v) ι where
  live := by simp [State.setReg, hrd, h.live]
  it := by simp [State.setReg, Ty.setReg, hrd, h.it]
  prot := h.prot
  regs := fun p hp => by
    simp only [Ty.setReg, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq] at hp
    rcases hp with rfl | ⟨hm, hne⟩
    · simp only [State.reg, State.setReg, hrd, ↓reduceIte]; exact hv
    · have hreg : (s.setReg rd v).reg p.1 = s.reg p.1 := by
        simp only [State.reg, State.setReg, hrd, ↓reduceIte]
        by_cases hpc : p.1 = Reg4.pc
        · simp [hpc]
        · simp [hpc, hne]
      rw [hreg]; exact h.regs p hm
  facts := h.facts
  flags := fun fl hfl => by
    obtain ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩ := h.flags fl hfl
    exact ⟨va, vb, hva, hvb, by simpa [State.setReg, hrd] using hN,
      by simpa [State.setReg, hrd] using hZ,
      by simpa [State.setReg, hrd] using hC,
      by simpa [State.setReg, hrd] using hV⟩
  slots4 := fun p hp => by simpa [State.setReg, hrd] using h.slots4 p hp
  frame := by simpa [State.setReg, hrd] using h.frame

theorem Holds.setFlags_none {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (h : Holds f E S s ι) (n z c v : Bool) :
    Holds f E { S with flags := none } (s.setNZCV n z c v) ι where
  live := h.live
  it := h.it
  prot := h.prot
  regs := fun p hp => by
    have hreg : (s.setNZCV n z c v).reg p.1 = s.reg p.1 := by simp [State.reg, State.setNZCV]
    rw [hreg]; exact h.regs p hp
  facts := h.facts
  flags := fun _ hfl => by cases hfl
  slots4 := h.slots4
  frame := h.frame

theorem Holds.setNZC_none {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (h : Holds f E S s ι) (n z c : Bool) :
    Holds f E { S with flags := none } (s.setNZC n z c) ι where
  live := h.live
  it := h.it
  prot := h.prot
  regs := fun p hp => by
    have hreg : (s.setNZC n z c).reg p.1 = s.reg p.1 := by simp [State.reg, State.setNZC]
    rw [hreg]; exact h.regs p hp
  facts := h.facts
  flags := fun _ hfl => by cases hfl
  slots4 := h.slots4
  frame := h.frame

theorem Holds.setQ_same {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (h : Holds f E S s ι) (q : Bool) :
    Holds f E S (s.setQ q) ι where
  live := by unfold State.setQ; split <;> exact h.live
  it := by unfold State.setQ; split <;> exact h.it
  prot := h.prot
  regs := fun p hp => by
    have : (s.setQ q).reg p.1 = s.reg p.1 := by unfold State.setQ; split <;> simp [State.reg]
    rw [this]; exact h.regs p hp
  facts := h.facts
  flags := fun fl hfl => by
    obtain ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩ := h.flags fl hfl
    unfold State.setQ; split
    · exact ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩
    · exact ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩
  slots4 := fun p hp => by unfold State.setQ; split <;> exact h.slots4 p hp
  frame := by unfold State.setQ; split <;> exact h.frame

theorem Holds.setFlags_add {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    {va vb : Word32} {a b : IExpr}
    (h : Holds f E S s ι) (ha : HasInt32 ι va a) (hb : HasInt32 ι vb b) :
    Holds f E { S with flags := some { sub := false, a := a, b := b } }
      (s.setNZCV (addWithCarry va vb false).1.msb ((addWithCarry va vb false).1 == 0#32)
        (addWithCarry va vb false).2.1 (addWithCarry va vb false).2.2) ι where
  live := h.live
  it := h.it
  prot := h.prot
  regs := fun p hp => by
    have hreg : (s.setNZCV (addWithCarry va vb false).1.msb ((addWithCarry va vb false).1 == 0#32)
        (addWithCarry va vb false).2.1 (addWithCarry va vb false).2.2).reg p.1 = s.reg p.1 := by
      simp [State.reg, State.setNZCV]
    rw [hreg]; exact h.regs p hp
  facts := h.facts
  flags := fun fl hfl => by
    cases hfl
    exact ⟨va, vb, ha, hb, rfl, rfl, rfl, rfl⟩
  slots4 := h.slots4
  frame := h.frame

theorem Holds.setFlags_sub {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    {va vb : Word32} {a b : IExpr}
    (h : Holds f E S s ι) (ha : HasInt32 ι va a) (hb : HasInt32 ι vb b) :
    Holds f E { S with flags := some { sub := true, a := a, b := b } }
      (s.setNZCV (addWithCarry va (~~~vb) true).1.msb ((addWithCarry va (~~~vb) true).1 == 0#32)
        (addWithCarry va (~~~vb) true).2.1 (addWithCarry va (~~~vb) true).2.2) ι where
  live := h.live
  it := h.it
  prot := h.prot
  regs := fun p hp => by
    have hreg : (s.setNZCV (addWithCarry va (~~~vb) true).1.msb ((addWithCarry va (~~~vb) true).1 == 0#32)
        (addWithCarry va (~~~vb) true).2.1 (addWithCarry va (~~~vb) true).2.2).reg p.1 = s.reg p.1 := by
      simp [State.reg, State.setNZCV]
    rw [hreg]; exact h.regs p hp
  facts := h.facts
  flags := fun fl hfl => by
    cases hfl
    exact ⟨va, vb, ha, hb, rfl, rfl, rfl, rfl⟩
  slots4 := h.slots4
  frame := h.frame

/-! ### `maxVar` bounds and fresh variable update (`writeFresh`) -/

private theorem foldr_max_ge {α : Type} (g : α → Nat) (l : List α) :
    ∀ x ∈ l, g x ≤ l.foldr (fun p m => max (g p) m) 0 := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a t ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | ht
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih x ht) (Nat.le_max_right ..)

private theorem foldr_max_le {α : Type} (g : α → Nat) (l : List α) (bound : Nat)
    (h : ∀ x ∈ l, g x ≤ bound) : l.foldr (fun p m => max (g p) m) 0 ≤ bound := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact Nat.max_le.2 ⟨h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private theorem foldr_max_filter_le {α : Type} (g : α → Nat) (p : α → Bool) (l : List α) :
    (l.filter p).foldr (fun x m => max (g x) m) 0 ≤ l.foldr (fun x m => max (g x) m) 0 :=
  foldr_max_le g (l.filter p) _ (fun x hx => foldr_max_ge g l x (List.mem_filter.1 hx).1)

theorem IExpr.var_le_maxVar (e : IExpr) {v : Var} (hv : v ∈ e.vars) : v ≤ e.maxVar := by
  unfold IExpr.vars at hv
  unfold IExpr.maxVar
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
  exact foldr_max_ge (fun p : Int × Var => p.2) e.terms t ht

theorem Constr.var_le_maxVar (p : Constr) {v : Var} (hv : v ∈ p.vars) : v ≤ p.maxVar := by
  induction p with
  | tt | ff => cases hv
  | le a b | eq a b =>
    simp only [Constr.vars, List.mem_append] at hv
    simp only [Constr.maxVar]
    rcases hv with h1 | h2
    · exact Nat.le_trans (IExpr.var_le_maxVar a h1) (Nat.le_max_left ..)
    · exact Nat.le_trans (IExpr.var_le_maxVar b h2) (Nat.le_max_right ..)
  | dvd _ e => exact IExpr.var_le_maxVar e hv
  | and a b iha ihb | or a b iha ihb =>
    simp only [Constr.vars, List.mem_append] at hv
    simp only [Constr.maxVar]
    rcases hv with h1 | h2
    · exact Nat.le_trans (iha h1) (Nat.le_max_left ..)
    · exact Nat.le_trans (ihb h2) (Nat.le_max_right ..)
  | not a iha => exact iha hv

theorem Ty.maxVar_bound (S : Ty) :
    (∀ p ∈ S.regs, ∀ v ∈ p.2.vars, v ≤ S.maxVar) ∧
    (∀ p ∈ S.facts, ∀ v ∈ p.vars, v ≤ S.maxVar) ∧
    (∀ fl, S.flags = some fl → (∀ v ∈ fl.a.vars, v ≤ S.maxVar) ∧ (∀ v ∈ fl.b.vars, v ≤ S.maxVar)) ∧
    (∀ p ∈ S.slots4, ∀ v ∈ p.2.vars, v ≤ S.maxVar) := by
  unfold Ty.maxVar
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp v hv
    exact Nat.le_trans (IExpr.var_le_maxVar p.2 hv)
      (Nat.le_trans (foldr_max_ge (fun q : Reg4 × IExpr => q.2.maxVar) S.regs p hp) (Nat.le_max_left ..))
  · intro p hp v hv
    exact Nat.le_trans (Constr.var_le_maxVar p hv)
      (Nat.le_trans (foldr_max_ge Constr.maxVar S.facts p hp)
        (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)))
  · intro fl hfl
    simp only [hfl, Ty.flagsMaxVar]
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · exact Nat.le_trans (IExpr.var_le_maxVar fl.a hv)
        (Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_left ..)
          (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))))
    · exact Nat.le_trans (IExpr.var_le_maxVar fl.b hv)
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_left ..)
          (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))))
  · intro p hp v hv
    exact Nat.le_trans (IExpr.var_le_maxVar p.2 hv)
      (Nat.le_trans (foldr_max_ge (fun q : Int × IExpr => q.2.maxVar) S.slots4 p hp)
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))))

theorem Holds.reval {f : Fn} {E : Env32} {S : Ty} {s : State} {ι ι' : Val}
    (sf : StructFacts f) (h : Holds f E S s ι)
    (hlow : ∀ x, x < max f.fresh (S.maxVar + 1) → ι' x = ι x) :
    Holds f E S s ι' := by
  have hmv := S.maxVar_bound
  have hge1 : ∀ x, x ≤ S.maxVar → ι' x = ι x := fun x hx =>
    hlow x (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hx) (Nat.le_max_right ..))
  have hgeF : ∀ x, x < f.fresh → ι' x = ι x := fun x hx =>
    hlow x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..))
  refine ⟨h.live, h.it, ?_, ?_, ?_, ?_, ?_, h.frame⟩
  · intro x hx
    have hlt : x < f.fresh := by
      unfold Fn.protectedVars at hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with h1 | ⟨p, hp, rfl⟩
      · exact sf.paramsFresh x h1
      · exact (sf.regVarDisj p.2 (List.mem_map.2 ⟨p, hp, rfl⟩)).2
    rw [hgeF x hlt]; exact h.prot x hx
  · intro p hp
    have heq := IExpr.eval_congr_vars p.2 (fun v hv => hge1 v (hmv.1 p hp v hv))
    have := h.regs p hp; simp only [HasInt32, Shared.HasIntW] at this ⊢; rwa [heq]
  · intro p hp
    have heq := Constr.eval_congr_vars p (fun v hv => hge1 v (hmv.2.1 p hp v hv))
    have := h.facts p hp; unfold Constr.holds at this ⊢; rwa [heq]
  · intro fl hfl
    obtain ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩ := h.flags fl hfl
    have ea := IExpr.eval_congr_vars fl.a (fun v hv => hge1 v ((hmv.2.2.1 fl hfl).1 v hv))
    have eb := IExpr.eval_congr_vars fl.b (fun v hv => hge1 v ((hmv.2.2.1 fl hfl).2 v hv))
    exact ⟨va, vb, by unfold HasInt32 at hva ⊢; rwa [ea],
      by unfold HasInt32 at hvb ⊢; rwa [eb], hN, hZ, hC, hV⟩
  · intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := h.slots4 p hp
    have heq := IExpr.eval_congr_vars p.2 (fun v hv => hge1 v (hmv.2.2.2 p hp v hv))
    exact ⟨h1, h2, h3, by unfold HasInt32 at h4 ⊢; rwa [heq]⟩

theorem Holds.writeFresh_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (sf : StructFacts f) {rd : Reg4} {v : Word32} {x b : Nat}
    (hrd : rd ≠ Reg4.pc) (hx : max f.fresh (S.maxVar + 1) ≤ x) (hb : v.toNat < b)
    (h : Holds f E S s ι) :
    let ι' := fun y => if y == x then Int.ofNat v.toNat else ι y
    Holds f E (Fn.writeFresh S rd x b) (s.setReg rd v) ι' ∧ (∀ y < x, ι' y = ι y) := by
  intro ι'
  have hlow : ∀ y < x, ι' y = ι y := fun y hy => by
    have hne : (y == x) = false := beq_false_of_ne (by omega)
    dsimp only [ι']; rw [hne]; rfl
  have hre : Holds f E S s ι' :=
    h.reval sf (fun y hy => hlow y (Nat.lt_of_lt_of_le hy hx))
  have hvx : ι' x = Int.ofNat v.toNat := by simp [ι']
  have hhas : HasInt32 ι' v (.var x) := by
    unfold HasInt32; simp [IExpr.eval, IExpr.var, hvx]
  have h1 := hre.setReg_expr hrd hhas
  have h2 := h1.withFacts (ps := [.le (.lit 0) (.var x), .lt (.var x) (.lit (Int.ofNat b))]) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [Constr.holds, Constr.eval, IExpr.eval, IExpr.lit, IExpr.var, hvx]
    · simp [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_lit, IExpr.eval_var, hvx]; omega)
  exact ⟨h2, hlow⟩

theorem Ty.setReg_noPc {S : Ty} {rd : Reg4} {e : IExpr}
    (h : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc) (hrd : rd ≠ Reg4.pc) :
    ∀ p ∈ (S.setReg rd e).regs, p.1 ≠ Reg4.pc := by
  intro p hp
  simp only [Ty.setReg, List.mem_cons, List.mem_filter] at hp
  rcases hp with rfl | ⟨hm, _⟩
  · exact hrd
  · exact h p hm

theorem Ty.writeFresh_noPc {S : Ty} {rd : Reg4} {x b : Nat}
    (h : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc) (hrd : rd ≠ Reg4.pc) :
    ∀ p ∈ (Fn.writeFresh S rd x b).regs, p.1 ≠ Reg4.pc :=
  Ty.setReg_noPc h hrd

theorem Ty.setReg_maxVar {S : Ty} {rd : Reg4} {e : IExpr} :
    (S.setReg rd e).maxVar ≤ max S.maxVar e.maxVar := by
  unfold Ty.maxVar Ty.setReg
  simp only [List.foldr_cons]
  have h1 := foldr_max_filter_le (fun p : Reg4 × IExpr => p.2.maxVar) (fun p => p.1 != rd) S.regs
  omega

theorem Ty.writeFresh_maxVar {S : Ty} {rd : Reg4} {x b : Nat} :
    (Fn.writeFresh S rd x b).maxVar ≤ max S.maxVar x := by
  unfold Fn.writeFresh Ty.maxVar Ty.addFacts Ty.setReg
  simp only [List.cons_append, List.nil_append, List.foldr_cons]
  have h1 := foldr_max_filter_le (fun p : Reg4 × IExpr => p.2.maxVar) (fun p => p.1 != rd) S.regs
  have hv : (IExpr.var x).maxVar = x := by simp [IExpr.maxVar, IExpr.var]
  have hc1 : (Constr.le (.lit 0) (.var x)).maxVar = x := by
    simp [Constr.maxVar, IExpr.maxVar, IExpr.lit, IExpr.var]
  have hc2 : (Constr.lt (.var x) (.lit (Int.ofNat b))).maxVar = x := by
    simp [Constr.lt, Constr.maxVar, IExpr.maxVar, IExpr.add, IExpr.lit, IExpr.var]
  rw [hv, hc1, hc2]
  omega

/-! ### Memory write & stack-slot preservation helpers -/

theorem writeLE_other_of_ne (m : Addr32 → Byte) (a : Addr32) (v w : Nat) (x : Addr32)
    (hne : ∀ j < w, a + BitVec.ofNat 32 j ≠ x) : writeLE m a v w x = m x := by
  apply writeLE_other
  exact Nat.le_of_not_lt fun hlt' => hne (x - a).toNat hlt' (by
    have := (x - a).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
    have hx := x.isLt; have ha := a.isLt
    omega)

theorem Holds.writeMem_cap {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) {a : Addr32} {val w : Nat}
    (hperm : ∀ j < w, ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).writable (a + BitVec.ofNat 32 j))
    (hdisj : ∃ b ∈ f.sig.borrow, ∀ j < w, Shared.CapW.fp E.ιp E.F b.cap (a + BitVec.ofNat 32 j)) :
    Holds f E S (s.setMem (writeLE s.mem a val w)) ι where
  live := h.live
  it := h.it
  prot := h.prot
  regs := h.regs
  facts := h.facts
  flags := h.flags
  slots4 := fun p hp => by
    obtain ⟨hc1, hc2, hc4, hval⟩ := h.slots4 p hp
    refine ⟨hc1, hc2, hc4, ?_⟩
    have hneq := cap_write_disj_slot hpre hdisj hc1 hc2
    have heq := read32_writeLE_disj (m := s.mem) (v := val) hneq
    simpa [State.setMem, heq] using hval
  frame := fun x hnw => by
    simp only [State.setMem]
    rw [writeLE_other_of_ne s.mem a val w x (fun j hj heq => hnw (heq ▸ hperm j hj))]
    exact h.frame x hnw

theorem Holds.writeMem_clearSlots {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (h : Holds f E S s ι) {a : Addr32} {val w : Nat}
    (hperm : ∀ j < w, ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).writable (a + BitVec.ofNat 32 j)) :
    Holds f E S.clearSlots (s.setMem (writeLE s.mem a val w)) ι where
  live := h.live
  it := h.it
  prot := h.prot
  regs := h.regs
  facts := h.facts
  flags := h.flags
  slots4 := fun _ hp => by cases hp
  frame := fun x hnw => by
    simp only [State.setMem]
    rw [writeLE_other_of_ne s.mem a val w x (fun j hj heq => hnw (heq ▸ hperm j hj))]
    exact h.frame x hnw

theorem Holds.writeMem_killSlots {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) {c : Int} {val w : Nat}
    (hc1 : -(Int.ofNat f.sig.stack) ≤ c) (hc2 : c + Int.ofNat w ≤ 0)
    (hperm : ∀ j < w, ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).writable
      ((E.s0.reg Reg4.sp + BitVec.ofInt 32 c) + BitVec.ofNat 32 j)) :
    Holds f E (S.killSlots c (c + Int.ofNat w))
      (s.setMem (writeLE s.mem (E.s0.reg Reg4.sp + BitVec.ofInt 32 c) val w)) ι where
  live := h.live
  it := h.it
  prot := h.prot
  regs := h.regs
  facts := h.facts
  flags := h.flags
  slots4 := fun p hp => by
    simp only [Ty.killSlots, Generic.Typed.Slots.keep, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hm, hsep⟩ := hp
    obtain ⟨hp1, hp2, hp4, hval⟩ := h.slots4 p hm
    refine ⟨hp1, hp2, hp4, ?_⟩
    have hneq := stack_off_disj hpre hp1 hp2 hc1 hc2 (by rcases hsep with h1 | h2; exact .inl h1; exact .inr h2)
    have heq := read32_writeLE_disj (m := s.mem) (v := val) hneq
    simpa [State.setMem, heq] using hval
  frame := fun x hnw => by
    simp only [State.setMem]
    rw [writeLE_other_of_ne s.mem _ val w x (fun j hj heq => hnw (heq ▸ hperm j hj))]
    exact h.frame x hnw

theorem Holds.writeMem_setSlot4 {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) {c : Int} {v : Word32} {e : IExpr}
    (hc1 : -(Int.ofNat f.sig.stack) ≤ c) (hc2 : c + 4 ≤ 0) (hc4 : c % 4 = 0)
    (hv : HasInt32 ι v e)
    (hperm : ∀ j < 4, ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).writable
      ((E.s0.reg Reg4.sp + BitVec.ofInt 32 c) + BitVec.ofNat 32 j)) :
    Holds f E (S.setSlot4 c e)
      (s.setMem (writeLE s.mem (E.s0.reg Reg4.sp + BitVec.ofInt 32 c) v.toNat 4)) ι where
  live := h.live
  it := h.it
  prot := h.prot
  regs := h.regs
  facts := h.facts
  flags := h.flags
  slots4 := fun p hp => by
    change p ∈ (c, e) :: Generic.Typed.Slots.keep S.slots4 4 c (c + 4) at hp
    simp only [Generic.Typed.Slots.keep, List.mem_cons, List.mem_filter,
      Bool.or_eq_true, decide_eq_true_eq] at hp
    rcases hp with rfl | ⟨hm, hsep⟩
    · refine ⟨hc1, hc2, hc4, ?_⟩
      have hread := read32_writeLE4 s.mem (E.s0.reg Reg4.sp + BitVec.ofInt 32 c) v
      simpa [State.setMem, hread] using hv
    · obtain ⟨hp1, hp2, hp4, hval⟩ := h.slots4 p hm
      refine ⟨hp1, hp2, hp4, ?_⟩
      have hneq := stack_off_disj hpre hp1 hp2 hc1 hc2 (by rcases hsep with h1 | h2; exact .inl h1; exact .inr h2)
      have heq := read32_writeLE_disj (m := s.mem) (v := v.toNat) hneq
      simpa [State.setMem, heq] using hval
  frame := fun x hnw => by
    simp only [State.setMem]
    rw [writeLE_other_of_ne s.mem _ v.toNat 4 x (fun j hj heq => hnw (heq ▸ hperm j hj))]
    exact h.frame x hnw

/-! ### `storeRegs` and `loadRegs` induction lemmas (`push`/`pop`/`ldm`/`stm`) -/

theorem bv_add_ofInt_ofNat (b : Addr32) (c : Int) (n : Nat) :
    (b + BitVec.ofInt 32 c) + BitVec.ofNat 32 n = b + BitVec.ofInt 32 (c + Int.ofNat n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Int.ofNat_eq_natCast]
  have h1 : ((c % (2 ^ 32 : Int)).toNat : Int) = c % (2 ^ 32 : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have h2 : (((c + (n : Int)) % (2 ^ 32 : Int)).toNat : Int) = (c + (n : Int)) % (2 ^ 32 : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  omega

/-- A checked byte store updates the slots indicated by its abstract address and value. -/
theorem storeUpdate_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32}
    {a : Addr32} {ea : IExpr} {word : Word32} {value : Option IExpr} {width align : Nat}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (ha : HasInt32 ι a ea)
    (hv : ∀ v, value = some v → HasInt32 ι word v)
    (hwidth : 1 ≤ width) (halign : 1 ≤ align)
    (hc : f.memAccessOk S ea width align true = true) :
    let S' := f.storeUpdate S ea width align value
    Holds f E S' (s.setMem (writeLE s.mem a word.toNat width)) ι ∧
      S'.regs = S.regs ∧ S'.it = S.it := by
  have ⟨_, hperm⟩ := memAccessOk_sound sf he hpre h ha hwidth halign hc
  dsimp only [Fn.storeUpdate]
  by_cases hcap : f.capCovers S ea width align true = true
  · simp only [hcap, ↓reduceIte]
    obtain ⟨_, ⟨b, hbm, hfp, _⟩, _⟩ := capCovers_sound sf he hpre h ha hwidth halign hcap
    exact ⟨h.writeMem_cap hpre hperm ⟨b, hbm, hfp⟩, trivial, trivial⟩
  · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
    cases hstack : f.stackOffset? S ea width align with
    | none => exact ⟨h.writeMem_clearSlots hperm, rfl, rfl⟩
    | some c =>
      obtain ⟨rfl, hc1, hc2, _⟩ := stackOffset_sound sf h ha hstack
      by_cases hs : width = 4 ∧ c % 4 = 0
      · obtain ⟨rfl, hc4⟩ := hs
        simp only [beq_self_eq_true, hc4, Bool.and_self, ↓reduceIte]
        cases hvalue : value with
        | none => exact ⟨h.writeMem_killSlots hpre hc1 hc2 hperm, rfl, rfl⟩
        | some v =>
          exact ⟨h.writeMem_setSlot4 hpre hc1 hc2 hc4 (hv v hvalue) hperm, rfl, rfl⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, hs, ↓reduceIte]
        exact ⟨h.writeMem_killSlots hpre hc1 hc2 hperm, rfl, rfl⟩

theorem storeRegs_frame {P : Perm32} {m0 : Addr32 → Byte} {s : State}
    (regs : List Reg4) (a : Addr32) (m : Addr32 → Byte)
    (hfr : Frame P m0 m)
    (hperm : ∀ j < 4 * regs.length, P.writable (a + BitVec.ofNat 32 j)) :
    Frame P m0 (storeRegs m a s regs) := by
  induction regs generalizing a m with
  | nil => exact hfr
  | cons r rs ih =>
    simp only [storeRegs, List.length_cons] at hperm ⊢
    apply ih (a + 4#32) (writeLE m a (s.reg r).toNat 4)
    · intro x hnw
      rw [writeLE_other_of_ne m a (s.reg r).toNat 4 x (fun j hj heq => hnw (heq ▸ hperm j (by omega)))]
      exact hfr x hnw
    · intro j hj
      have : (a + 4#32) + BitVec.ofNat 32 j = a + BitVec.ofNat 32 (4 + j) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [this]; exact hperm (4 + j) (by omega)

theorem storeRegs_disj {s : State} (regs : List Reg4) (a : Addr32) (m : Addr32 → Byte)
    {b : Addr32} (hdisj : ∀ i < 4, ∀ j < 4 * regs.length, b + BitVec.ofNat 32 i ≠ a + BitVec.ofNat 32 j) :
    read32 (storeRegs m a s regs) b = read32 m b := by
  induction regs generalizing a m with
  | nil => rfl
  | cons r rs ih =>
    simp only [storeRegs, List.length_cons] at hdisj ⊢
    rw [ih (a + 4#32) (writeLE m a (s.reg r).toNat 4) (fun i hi j hj => by
      have : (a + 4#32) + BitVec.ofNat 32 j = a + BitVec.ofNat 32 (4 + j) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [this]; exact hdisj i hi (4 + j) (by omega))]
    exact read32_writeLE_disj (m := m) (v := (s.reg r).toNat)
      (fun i hi j hj => hdisj i hi j (by omega))

theorem storeRegs_stack_slots {f : Fn} {E : Env32} {S0 : Ty} {s0_s : State} {ι : Val}
    (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hS0 : Holds f E S0 s0_s ι)
    (regs : List Reg4) (c0 : Int) (idx0 : Nat)
    (hc1 : -(Int.ofNat f.sig.stack) ≤ c0 + Int.ofNat (4 * idx0))
    (hc2 : c0 + Int.ofNat (4 * (idx0 + regs.length)) ≤ 0)
    (hc4 : c0 % 4 = 0)
    (hperm : ∀ j < 4 * regs.length,
      ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).writable
        ((E.s0.reg Reg4.sp + BitVec.ofInt 32 (c0 + Int.ofNat (4 * idx0))) + BitVec.ofNat 32 j))
    (st : Ty) (m : Addr32 → Byte) (hm : Holds f E st (s0_s.setMem m) ι) :
    let st' := (regs.zipIdx idx0).foldl (fun (acc : Ty) (r, j) =>
      let off := c0 + Int.ofNat (4 * j)
      match S0.reg r with
      | some v => acc.setSlot4 off v
      | none => acc.killSlots off (off + 4)) st
    Holds f E st' (s0_s.setMem (storeRegs m (E.s0.reg Reg4.sp + BitVec.ofInt 32 (c0 + Int.ofNat (4 * idx0))) s0_s regs)) ι := by
  induction regs generalizing idx0 st m with
  | nil => exact hm
  | cons r rs ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, storeRegs, List.length_cons] at hc2 hperm ⊢
    have hcur1 : -(Int.ofNat f.sig.stack) ≤ c0 + Int.ofNat (4 * idx0) := hc1
    have hcur2 : (c0 + Int.ofNat (4 * idx0)) + 4 ≤ 0 := by
      simp only [Int.ofNat_eq_natCast] at hc2 ⊢; omega
    have hcur4 : (c0 + Int.ofNat (4 * idx0)) % 4 = 0 := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hstepPerm : ∀ j < 4, ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).writable
        ((E.s0.reg Reg4.sp + BitVec.ofInt 32 (c0 + Int.ofNat (4 * idx0))) + BitVec.ofNat 32 j) :=
      fun j hj => hperm j (by omega)
    have hnext : Holds f E
        (match S0.reg r with
         | some v => st.setSlot4 (c0 + Int.ofNat (4 * idx0)) v
         | none => st.killSlots (c0 + Int.ofNat (4 * idx0)) (c0 + Int.ofNat (4 * idx0) + 4))
        (s0_s.setMem (writeLE m (E.s0.reg Reg4.sp + BitVec.ofInt 32 (c0 + Int.ofNat (4 * idx0))) (s0_s.reg r).toNat 4)) ι := by
      cases hsr : S0.reg r with
      | some ev =>
        have hv : HasInt32 ι (s0_s.reg r) ev := hS0.regs (r, ev) (lookup_mem hsr)
        simpa [State.setMem] using hm.writeMem_setSlot4 hpre hcur1 hcur2 hcur4 hv hstepPerm
      | none =>
        simpa [State.setMem] using hm.writeMem_killSlots hpre hcur1 hcur2 hstepPerm
    have haddr : (E.s0.reg Reg4.sp + BitVec.ofInt 32 (c0 + Int.ofNat (4 * idx0))) + 4#32 =
        E.s0.reg Reg4.sp + BitVec.ofInt 32 (c0 + Int.ofNat (4 * (idx0 + 1))) := by
      rw [bv_add_ofInt_ofNat]; congr 2; simp only [Int.ofNat_eq_natCast]; omega
    rw [haddr]
    apply ih (idx0 + 1)
      (by simp only [Int.ofNat_eq_natCast] at hc1 ⊢; omega)
      (by simp only [Int.ofNat_eq_natCast] at hc2 ⊢; omega)
    · intro j hj
      have : (E.s0.reg Reg4.sp + BitVec.ofInt 32 (c0 + Int.ofNat (4 * (idx0 + 1)))) + BitVec.ofNat 32 j =
          (E.s0.reg Reg4.sp + BitVec.ofInt 32 (c0 + Int.ofNat (4 * idx0))) + BitVec.ofNat 32 (4 + j) := by
        rw [← haddr]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [this]; exact hperm (4 + j) (by omega)
    · exact hnext

theorem loadRegs_fresh_sound {f : Fn} {E : Env32}
    (sf : StructFacts f) (m : Addr32 → Byte) (regs : List Reg4)
    (hnoPc : ∀ r ∈ regs, r ≠ Reg4.pc)
    (a : Addr32) (x0 idx0 : Nat) (S : Ty) (s : State) (ι : Val)
    (h : Holds f E S s ι)
    (hSNoPc : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc)
    (hx : max f.fresh (S.maxVar + 1) ≤ x0 + idx0) :
    let (s', pcv?) := loadRegs s m a regs
    let S' := (regs.zipIdx idx0).foldl (fun st (r, j) => Fn.writeFresh st r (x0 + j) (2 ^ 32)) S
    pcv? = none ∧ s'.mem = s.mem ∧ s'.pc = s.pc ∧ s'.itState = s.itState ∧
    (∀ p ∈ S'.regs, p.1 ≠ Reg4.pc) ∧
    ∃ ι', Holds f E S' s' ι' ∧ ∀ y < x0 + idx0, ι' y = ι y := by
  induction regs generalizing a idx0 S s ι with
  | nil =>
    exact ⟨rfl, rfl, rfl, rfl, hSNoPc, ι, h, fun _ _ => rfl⟩
  | cons r rs ih =>
    simp only [loadRegs, List.zipIdx_cons, List.foldl_cons]
    have hne : r ≠ Reg4.pc := hnoPc r (List.mem_cons_self ..)
    simp only [hne, ↓reduceIte]
    have hlt : (read32 m a).toNat < 2 ^ 32 := (read32 m a).isLt
    obtain ⟨h1, hlow1⟩ := h.writeFresh_sound sf hne hx hlt
    have hmv1 : (Fn.writeFresh S r (x0 + idx0) (2 ^ 32)).maxVar ≤ max S.maxVar (x0 + idx0) :=
      Ty.writeFresh_maxVar
    have hx' : max f.fresh ((Fn.writeFresh S r (x0 + idx0) (2 ^ 32)).maxVar + 1) ≤ x0 + (idx0 + 1) := by
      have ⟨hxf, hxs⟩ := Nat.max_le.1 hx
      exact Nat.max_le.2 ⟨by omega, by omega⟩
    obtain ⟨hpcv, hmem, hpc, hit, hnoPc', ι', h', hlow'⟩ :=
      ih (fun r' hr' => hnoPc r' (List.mem_cons_of_mem _ hr')) (a + 4#32) (idx0 + 1) _ _ _ h1
        (Ty.writeFresh_noPc hSNoPc hne) hx'
    refine ⟨hpcv, ?_, ?_, ?_, hnoPc', ι', h', fun y hy => ?_⟩
    · simpa [State.setReg, hne] using hmem
    · simpa [State.setReg, hne] using hpc
    · simpa [State.setReg, hne] using hit
    · rw [hlow' y (by omega)]; exact hlow1 y hy

theorem loadRegs_pop_loop {f : Fn} {E : Env32} {S0 : Ty} {s0_s : State} {ι0 : Val}
    (sf : StructFacts f) (hS0 : Holds f E S0 s0_s ι0)
    (regs : List Reg4) (c0? : Option Int) (baseAddr : Addr32) (idx0 : Nat)
    (hc0 : ∀ c0, c0? = some c0 → baseAddr = E.s0.reg Reg4.sp + BitVec.ofInt 32 c0)
    (x0 : Nat) (hx0 : max f.fresh (S0.maxVar + 1) ≤ x0)
    (S : Ty) (s : State) (ι : Val) (pcE0 : Option IExpr)
    (h : Holds f E S s ι)
    (hι0 : ∀ y < x0, ι y = ι0 y)
    (hx : max f.fresh (S.maxVar + 1) ≤ x0 + idx0)
    (hnoPc : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc)
    (hnodup : regs.Nodup) :
    let (s', pcv?) := loadRegs s s0_s.mem (baseAddr + BitVec.ofNat 32 (4 * idx0)) regs
    let (S', pcE') := (regs.zipIdx idx0).foldl (fun (st, pcE) (r, j) =>
      let val? := c0?.bind (fun c0 => S0.getSlot4 (c0 + Int.ofNat (4 * j)))
      if r == Reg4.pc then (st, val?)
      else match val? with
        | some ev => (st.setReg r ev, pcE)
        | none => (Fn.writeFresh st r (x0 + j) (2 ^ 32), pcE)) (S, pcE0)
    s'.mem = s.mem ∧ s'.pc = s.pc ∧ s'.itState = s.itState ∧
    (∀ p ∈ S'.regs, p.1 ≠ Reg4.pc) ∧
    (pcv?.isSome = regs.contains Reg4.pc) ∧
    (∀ pcv, pcv? = some pcv → ∀ e, pcE' = some e → HasInt32 ι0 pcv e) ∧
    ∃ ι', Holds f E S' s' ι' ∧ ∀ y < x0 + idx0, ι' y = ι y := by
  induction regs generalizing idx0 S s ι pcE0 with
  | nil =>
    refine ⟨rfl, rfl, rfl, hnoPc, rfl, (fun _ hnone _ _ => nomatch hnone), ι, h, fun _ _ => rfl⟩
  | cons r rs ih =>
    simp only [loadRegs, List.zipIdx_cons, List.foldl_cons, List.nodup_cons] at hnodup ⊢
    have hnextAddr : (baseAddr + BitVec.ofNat 32 (4 * idx0)) + 4#32 =
        baseAddr + BitVec.ofNat 32 (4 * (idx0 + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hnextAddr]
    by_cases hrpc : r = Reg4.pc
    · subst hrpc
      simp only [↓reduceIte, beq_self_eq_true]
      have hnotIn : Reg4.pc ∉ rs := hnodup.1
      have ihRes := ih (idx0 + 1) S s ι (c0?.bind fun c0 => S0.getSlot4 (c0 + Int.ofNat (4 * idx0)))
        h hι0 (Nat.le_trans hx (by omega)) hnoPc hnodup.2
      dsimp only at ihRes
      obtain ⟨hmem, hpc, hit, hnoPc', _, _, ι', h', hlow'⟩ := ihRes
      have hpcE_keep : ∀ (l : List Reg4) (k : Nat) (st : Ty) (pe : Option IExpr),
          Reg4.pc ∉ l →
          ((l.zipIdx k).foldl (fun (st, pcE) (r, j) =>
            let val? := c0?.bind (fun c0 => S0.getSlot4 (c0 + Int.ofNat (4 * j)))
            if r == Reg4.pc then (st, val?)
            else match val? with
              | some ev => (st.setReg r ev, pcE)
              | none => (Fn.writeFresh st r (x0 + j) (2 ^ 32), pcE)) (st, pe)).2 = pe := by
        intro l
        induction l with
        | nil => intro _ _ _ _; rfl
        | cons z zs ihz =>
          intro k st pe hz
          simp only [List.zipIdx_cons, List.foldl_cons]
          have hne : (z == Reg4.pc) = false := beq_false_of_ne (fun he => hz (he ▸ List.mem_cons_self ..))
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          split <;> exact ihz (k + 1) _ pe (fun hm => hz (List.mem_cons_of_mem _ hm))
      have hcontT : (Reg4.pc :: rs).contains Reg4.pc = true := by
        simp [List.contains, List.elem]
      refine ⟨hmem, hpc, hit, hnoPc', by simp [hcontT], ?_, ι', h', fun y hy => hlow' y (by omega)⟩
      intro pcv hpcv e he
      cases hpcv
      rw [hpcE_keep rs (idx0 + 1) S _ hnotIn] at he
      cases hc : c0? with
      | none => rw [hc] at he; cases he
      | some c0 =>
        rw [hc] at he
        simp only [Option.bind_some] at he
        have hsl := hS0.slots4 (c0 + Int.ofNat (4 * idx0), e) (lookup_mem he)
        have ha := hc0 c0 hc
        rw [ha, bv_add_ofInt_ofNat]
        exact hsl.2.2.2
    · have hrpcB : (r == Reg4.pc) = false := beq_false_of_ne hrpc
      simp only [hrpc, ↓reduceIte, hrpcB, Bool.false_eq_true]
      have hcontEq : (r :: rs).contains Reg4.pc = rs.contains Reg4.pc := by
        have hrpcB' : (Reg4.pc == r) = false := beq_false_of_ne (Ne.symm hrpc)
        simp only [List.contains_cons, hrpcB', Bool.false_or]
      cases hval : c0?.bind (fun c0 => S0.getSlot4 (c0 + Int.ofNat (4 * idx0))) with
      | some ev =>
        have hv0 : HasInt32 ι0 (read32 s0_s.mem (baseAddr + BitVec.ofNat 32 (4 * idx0))) ev := by
          cases hc : c0? with
          | none => rw [hc] at hval; cases hval
          | some c0 =>
            rw [hc] at hval; simp only [Option.bind_some] at hval
            have hsl := hS0.slots4 (c0 + Int.ofNat (4 * idx0), ev) (lookup_mem hval)
            rw [hc0 c0 hc, bv_add_ofInt_ofNat]; exact hsl.2.2.2
        have hv : HasInt32 ι (read32 s0_s.mem (baseAddr + BitVec.ofNat 32 (4 * idx0))) ev := by
          cases hc : c0? with
          | none => rw [hc] at hval; cases hval
          | some c0 =>
            rw [hc] at hval; simp only [Option.bind_some] at hval
            have heq := IExpr.eval_congr_vars ev (fun v hv' =>
              hι0 v (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (S0.maxVar_bound.2.2.2 _ (lookup_mem hval) v hv'))
                (Nat.max_le.1 hx0).2))
            unfold HasInt32 at hv0 ⊢; rwa [heq]
        have h1 := h.setReg_expr hrpc hv
        have hevMax : ev.maxVar ≤ S0.maxVar := by
          cases hc : c0? with
          | none => rw [hc] at hval; cases hval
          | some c0 =>
            rw [hc] at hval; simp only [Option.bind_some] at hval
            unfold Ty.maxVar
            exact Nat.le_trans (foldr_max_ge (fun q : Int × IExpr => q.2.maxVar) S0.slots4 _ (lookup_mem hval))
              (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))
        have hmv1 : (S.setReg r ev).maxVar ≤ max S.maxVar S0.maxVar :=
          Nat.le_trans Ty.setReg_maxVar (Nat.max_le.2 ⟨Nat.le_max_left .., Nat.le_trans hevMax (Nat.le_max_right ..)⟩)
        have hx' : max f.fresh ((S.setReg r ev).maxVar + 1) ≤ x0 + (idx0 + 1) := by
          have ⟨hxf, hxs⟩ := Nat.max_le.1 hx
          have ⟨_, hxs0⟩ := Nat.max_le.1 hx0
          exact Nat.max_le.2 ⟨by omega, by omega⟩
        have ihRes := ih (idx0 + 1) (S.setReg r ev) (s.setReg r (read32 s0_s.mem (baseAddr + BitVec.ofNat 32 (4 * idx0))))
          ι pcE0 h1 hι0 hx' (Ty.setReg_noPc hnoPc hrpc) hnodup.2
        dsimp only at ihRes
        obtain ⟨hmem, hpc, hit, hnoPc', hisSome, hpcOk, ι', h', hlow'⟩ := ihRes
        refine ⟨by simpa [State.setReg, hrpc] using hmem, by simpa [State.setReg, hrpc] using hpc,
          by simpa [State.setReg, hrpc] using hit, hnoPc', by rw [hcontEq]; exact hisSome,
          hpcOk, ι', h', fun y hy => hlow' y (by omega)⟩
      | none =>
        have hlt : (read32 s0_s.mem (baseAddr + BitVec.ofNat 32 (4 * idx0))).toNat < 2 ^ 32 :=
          (read32 s0_s.mem _).isLt
        obtain ⟨h1, hlow1⟩ := h.writeFresh_sound sf hrpc hx hlt
        have hmv1 : (Fn.writeFresh S r (x0 + idx0) (2 ^ 32)).maxVar ≤ max S.maxVar (x0 + idx0) :=
          Ty.writeFresh_maxVar
        have hx' : max f.fresh ((Fn.writeFresh S r (x0 + idx0) (2 ^ 32)).maxVar + 1) ≤ x0 + (idx0 + 1) := by
          have ⟨hxf, hxs⟩ := Nat.max_le.1 hx
          exact Nat.max_le.2 ⟨by omega, by omega⟩
        have ihRes := ih (idx0 + 1) (Fn.writeFresh S r (x0 + idx0) (2 ^ 32))
          (s.setReg r (read32 s0_s.mem (baseAddr + BitVec.ofNat 32 (4 * idx0))))
          _ pcE0 h1 (fun y hy => by exact (hlow1 y (by omega)).trans (hι0 y hy))
          hx' (Ty.writeFresh_noPc hnoPc hrpc) hnodup.2
        dsimp only at ihRes
        obtain ⟨hmem, hpc, hit, hnoPc', hisSome, hpcOk, ι', h', hlow'⟩ := ihRes
        refine ⟨by simpa [State.setReg, hrpc] using hmem, by simpa [State.setReg, hrpc] using hpc,
          by simpa [State.setReg, hrpc] using hit, hnoPc', by rw [hcontEq]; exact hisSome,
          hpcOk, ι', h', fun y hy => ?_⟩
        exact (hlow' y (by omega)).trans (hlow1 y hy)

theorem regListIndices_nodup (rl : BitVec 16) : (regListIndices rl).Nodup := by
  unfold regListIndices
  suffices ∀ (l : List Nat), l.Nodup →
      (l.filterMap (fun i => if h : i < 16 then if rl.getLsbD i then some (⟨i, h⟩ : Reg4) else none else none)).Nodup by
    exact this (List.range 16) List.nodup_range
  intro l
  induction l with
  | nil => intro _; exact .nil
  | cons a t ih =>
    intro hnd
    simp only [List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    by_cases ha : a < 16
    · simp only [ha, ↓reduceDIte]
      cases rl.getLsbD a
      · exact ih hnd.2
      · simp only [↓reduceIte, List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hm
        obtain ⟨j, hj, hjeq⟩ := List.mem_filterMap.1 hm
        by_cases hjl : j < 16
        · simp only [hjl, ↓reduceDIte] at hjeq
          split at hjeq
          · simp only [Option.some.injEq, Fin.mk.injEq] at hjeq
            exact hnd.1 (hjeq ▸ hj)
          · cases hjeq
        · simp [hjl] at hjeq
    · simp only [ha, ↓reduceDIte]; exact ih hnd.2

theorem regListIndices_mem_getLsbD {rl : BitVec 16} {r : Reg4} :
    r ∈ regListIndices rl ↔ rl.getLsbD r.val = true := by
  unfold regListIndices
  constructor
  · intro hm
    obtain ⟨i, _, hEq⟩ := List.mem_filterMap.1 hm
    by_cases hi : i < 16
    · simp only [hi, ↓reduceDIte] at hEq
      cases hlsb : rl.getLsbD i
      · simp [hlsb] at hEq
      · simp only [hlsb, ↓reduceIte, Option.some.injEq] at hEq
        subst hEq; exact hlsb
    · simp [hi] at hEq
  · intro hlsb
    refine List.mem_filterMap.2 ⟨r.val, List.mem_range.2 r.isLt, ?_⟩
    simp only [r.isLt, ↓reduceDIte, hlsb, ↓reduceIte, Fin.eta]

/-! ## Callee environment & `applyCall_sound` -/

/-- Every callee of `f` has a verified `MeetsF` proof on a disjoint sub-domain inside `D`. -/
def Fn.CalleesOk (prof : Profile) (c : Code) (D : Dom32) (T : TokEnv32) (f : Fn) : Prop :=
  ∀ p ∈ f.callees, ∃ Dg : Dom32,
    Dg.sub D ∧
    (∀ a, Shared.Dom.mem [(f.entry, f.byteSize)] a → ¬ Dg.mem a) ∧
    MeetsF prof c Dg p.1 T p.2

/-- Runtime position `(k, ι)` inside `f`. -/
def At (f : Fn) (E : Env32) (a : Nat × Val) (s : State) : Prop :=
  a.1 < f.size ∧ s.pc = f.pcOf a.1 ∧ ∃ S, f.tyAt a.1 = some S ∧ Holds f E S s a.2

/-- Target postcondition of a single point inside `f`: either exit `D` cleanly meeting `f.sig`
    and `Frame`, or land at another point of `f` with strictly smaller `Core.Rank`. -/
def PointPost (f : Fn) (E : Env32) (D : Dom32) (a : Nat × Val) (s' : State) : Prop :=
  (¬ InD D s' ∧ (Sig32.spec f.sig E.T).Done (E.ιp, E.F) E.s0 s' ∧
    Frame ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) E.s0.mem s'.mem) ∨
  ∃ a', At f E a' s' ∧ Core.RankLt (f.rk a') (f.rk a)

theorem spans_meas {f : Fn} (sf : StructFacts f) {ι ι' : Val}
    (h : ∀ x < f.fresh, ι' x = ι x) :
    ∀ K ∈ f.spans, K.meas ι' = K.meas ι := by
  intro K hK
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hK
  exact IExpr.eval_congr_vars L.meas (fun x hx => h x ((sf.loopsOk L hL).2.2.2 x hx))

theorem rank_congr {f : Fn} (sf : StructFacts f) {k : Nat} {ι ι' : Val}
    (h : ∀ x < f.fresh, ι' x = ι x) :
    f.rk (k, ι') = f.rk (k, ι) := by
  unfold Fn.rk Core.rank
  congr 1
  have go : ∀ (ls : List (Core.Span Val)), (∀ K ∈ ls, K.meas ι' = K.meas ι) →
      ls.flatMap (fun K => K.entry k ι') = ls.flatMap (fun K => K.entry k ι) := by
    intro ls hls
    induction ls with
    | nil => rfl
    | cons K Ks ih =>
      simp only [List.flatMap_cons]
      rw [ih (fun K' hK' => hls K' (List.mem_cons_of_mem _ hK'))]
      unfold Core.Span.entry
      rw [hls K (List.mem_cons_self ..)]
  exact go f.spans (spans_meas sf h)

/-- A local checked transition or a summarized call. A leaf can only take the first case. -/
inductive PointProgress (prof : Profile) (c : Code) (f : Fn) (E : Env32) (D : Dom32)
    (a : Nat × Val) (s : State) : Prop where
  | one (inside : InD D s) {t : State}
      (step : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s t)
      (post : PointPost f E D a t)
  | call (hasCallee : f.callees ≠ [])
      (reach : Reach prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) D
        (PointPost f E D a) s)

theorem PointProgress.toReach {prof c f E D a s} (h : PointProgress prof c f E D a s) :
    Reach prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) D (PointPost f E D a) s := by
  cases h with
  | one hd hs hp => exact Core.Reach.one hd ⟨_, hs⟩ (fun _ ht => Step.det hs ht ▸ hp)
  | call _ hr => exact hr

/-- Lift a single non-call instruction step landing at `k'` with checked edge `f.edgeOk k k' S'`
    into a local checked transition. -/
theorem step_to_edge {prof : Profile} {c : Code} {f : Fn} {E : Env32} {D : Dom32}
    {S' : Ty} {s s' : State} {ι ι' : Val} {k k' : Nat}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hk : k < f.size) (hd : InD D s)
    (hstep : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s s')
    (hpc' : s'.pc = f.pcOf k') (hholds' : Holds f E S' s' ι')
    (hlow : ∀ x < f.fresh, ι' x = ι x)
    (hedge : f.edgeOk k k' S' = true) :
    PointProgress prof c f E D (k, ι) s := by
  refine .one hd hstep ?_
  obtain ⟨hk', S'', ι'', hS'', hholds'', hrk⟩ := edgeOk_sound sf he hpre hk hholds' hedge
  rw [rank_congr sf hlow] at hrk
  exact .inr ⟨(k', ι''), ⟨hk', hpc', S'', hS'', hholds''⟩, hrk⟩

/-- Lift a single return instruction step (`bx lr` or `pop {..., pc}`) into a local checked transition. -/
theorem step_to_ret {prof : Profile} {c : Code} {f : Fn} {E : Env32} {D : Dom32}
    {S : Ty} {s s' : State} {ι : Val} {ι' : Val} {k : Nat}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hd : InD D s)
    (hstep : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s s')
    (hpc' : s'.pc = returnPc (E.s0.reg Reg4.lr)) (hit' : s'.itState = 0#8)
    (hholds' : Holds f E S s' ι')
    (hret : f.retOk S = true) :
    PointProgress prof c f E D (k, ι) s := by
  refine .one hd hstep ?_
  obtain ⟨hpres, hpost⟩ := retOk_sound sf he hpre hholds' hret
  refine .inl ⟨?_, ⟨hholds'.live, hpc', hit', hpres, hpost⟩, hholds'.frame⟩
  intro ⟨hmem, _⟩
  exact he.retOutside (hpc' ▸ hmem)

private theorem foldl_dedup_lookup_some {l : Subst} :
    ∀ (acc : Subst) (x : Var),
      (l.foldl (fun a p => if a.any (fun q => q.1 == p.1) then a else a ++ [p]) acc).lookup x =
        match acc.lookup x with
        | some e => some e
        | none => l.lookup x := by
  induction l with
  | nil =>
    intro acc x
    simp only [List.foldl_nil, List.lookup]
    cases acc.lookup x <;> rfl
  | cons p ps ih =>
    intro acc x
    simp only [List.foldl_cons]
    rw [ih]
    have hlookup_app : ∀ (a : Subst) (q : Var × IExpr),
        (a ++ [q]).lookup x = match a.lookup x with | some e => some e | none => if (x == q.1) then some q.2 else none := by
      intro a q
      induction a with
      | nil => simp only [List.nil_append, List.lookup]; cases (x == q.1) <;> rfl
      | cons hd tl iht =>
        simp only [List.cons_append, List.lookup]
        cases (x == hd.1) <;> simp [iht]
    have hany : (acc.any (fun q => q.1 == p.1)) = (acc.lookup p.1).isSome := by
      induction acc with
      | nil => rfl
      | cons hd tl iht =>
        simp only [List.any_cons, List.lookup]
        by_cases he : p.1 = hd.1
        · have h1 : (hd.1 == p.1) = true := beq_iff_eq.2 he.symm
          have h2 : (p.1 == hd.1) = true := beq_iff_eq.2 he
          simp [h1, h2]
        · have h1 : (hd.1 == p.1) = false := beq_false_of_ne (Ne.symm he)
          have h2 : (p.1 == hd.1) = false := beq_false_of_ne he
          simpa [h1, h2] using iht
    cases hex : acc.any (fun q => q.1 == p.1)
    · simp only [Bool.false_eq_true, ↓reduceIte, hlookup_app]
      cases hax : acc.lookup x with
      | some e => rfl
      | none =>
        simp only [List.lookup]
        cases (x == p.1) <;> rfl
    · simp only [↓reduceIte]
      cases hax : acc.lookup x with
      | some e => rfl
      | none =>
        simp only [List.lookup]
        by_cases hxp : x = p.1
        · subst hxp; rw [hany, hax] at hex; cases hex
        · simp [beq_false_of_ne hxp]

private theorem zipIdx_lookup {l : List Var} (hnd : l.Nodup) {x0 : Nat} :
    ∀ {v : Var} {i : Nat}, (v, i) ∈ l.zipIdx →
      (l.zipIdx.map fun (w, j) => (w, IExpr.var (x0 + j))).lookup v = some (.var (x0 + i)) := by
  have go : ∀ (xs : List Var) (k : Nat), xs.Nodup →
      ∀ {v : Var} {i : Nat}, (v, i) ∈ xs.zipIdx k →
        ((xs.zipIdx k).map fun (w, j) => (w, IExpr.var (x0 + j))).lookup v = some (.var (x0 + i)) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ hm; cases hm
    | cons a t ih =>
      intro k hnd v i hm
      simp only [List.nodup_cons] at hnd
      simp only [List.zipIdx_cons, List.map_cons, List.lookup] at hm ⊢
      rcases List.mem_cons.1 hm with ⟨rfl, rfl⟩ | ht
      · simp
      · have hne : v ≠ a := fun he => by
          subst he
          obtain ⟨idx, hidxLt, hidxEq⟩ := List.mem_iff_getElem.1 ht
          simp only [List.length_zipIdx] at hidxLt
          simp only [List.getElem_zipIdx, Prod.mk.injEq] at hidxEq
          exact hnd.1 (hidxEq.1 ▸ List.getElem_mem hidxLt)
        simp only [beq_false_of_ne hne]
        exact ih (k + 1) hnd.2 ht
  intro v i hm
  exact go l 0 hnd hm

private theorem lookup_append_left {a b : Subst} {x : Var} {e : IExpr}
    (h : a.lookup x = some e) : (a ++ b).lookup x = some e := by
  induction a with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.cons_append, List.lookup] at h ⊢
    cases heq : (x == hd.1)
    · rw [heq] at h; exact ih h
    · rw [heq] at h; exact h

private theorem lookup_append_right {a b : Subst} {x : Var}
    (h : a.lookup x = none) : (a ++ b).lookup x = b.lookup x := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.cons_append, List.lookup] at h ⊢
    cases heq : (x == hd.1)
    · rw [heq] at h; exact ih h
    · rw [heq] at h; cases h

private theorem zipIdx_lookup_none {l : List Var} {x0 : Nat} {v : Var} (hv : v ∉ l) :
    (l.zipIdx.map fun (w, j) => (w, IExpr.var (x0 + j))).lookup v = none := by
  have go : ∀ (xs : List Var) (k : Nat), v ∉ xs →
      ((xs.zipIdx k).map fun (w, j) => (w, IExpr.var (x0 + j))).lookup v = none := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons a t ih =>
      intro k hni
      simp only [List.zipIdx_cons, List.map_cons, List.lookup]
      have hne : (v == a) = false := beq_false_of_ne (fun h => hni (h ▸ List.mem_cons_self ..))
      simp only [hne]
      exact ih (k + 1) (fun hm => hni (List.mem_cons_of_mem _ hm))
  exact go l 0 hv

/-- Soundness of calling a verified callee `σg` at `tgt` via `bl` or `blx`. -/
theorem applyCall_sound {prof : Profile} {c : Code} {f : Fn} {E : Env32} {D : Dom32}
    {S S' : Ty} {s s1 : State} {ι : Val} {k : Nat} {tgt : Addr32} {σg : Typed.Sig}
    {nextIt : BitVec 8}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hprot : Protected c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0))
    (hcall : f.CalleesOk prof c D E.T) (hk : k < f.size)
    (hmemCallee : (tgt, σg) ∈ f.callees)
    (hd : InD D s)
    (hstep : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s s1)
    (h : Holds f E S s ι)
    (hs1_pc : s1.pc = tgt)
    (hs1_lr : s1.reg Reg4.lr = (f.pcOf (k + 1)) ||| 1#32)
    (hs1_it : s1.itState = nextIt)
    (hs1_halted : s1.halted = false)
    (hs1_mem : s1.mem = s.mem)
    (hs1_regs : ∀ r : Reg4, r ≠ Reg4.lr → r ≠ Reg4.pc → s1.reg r = s.reg r)
    (happ : f.applyCall S σg nextIt = some S')
    (hedge : f.edgeOk k (k + 1) S' = true) :
    Reach prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) D (PointPost f E D (k, ι)) s := by
  have hH := baseFacts_hold sf he rfl hpre h
  obtain ⟨htgtEven, _, hsigG, _, hGoutNd, _⟩ := sf.calleesOk (tgt, σg) hmemCallee
  obtain ⟨Dg, hDgSub, hDgApart, hMeetsG⟩ := hcall (tgt, σg) hmemCallee
  unfold Fn.applyCall at happ
  have hIt0 : nextIt = 0#8 := by
    by_cases h : nextIt = 0#8
    · exact h
    · exfalso; have hne : (nextIt != 0#8) = true := bne_iff_ne.2 h; simp [hne] at happ
  simp only [hIt0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at happ
  cases hcurSp : S.reg Reg4.sp with
  | none => simp only [hcurSp, Bool.not_false, ↓reduceIte] at happ; cases happ
  | some curSp =>
  cases hsp0E : f.spExpr with
  | none => simp only [hcurSp, hsp0E, Bool.not_false, ↓reduceIte] at happ; cases happ
  | some sp0 =>
  simp only [hcurSp, hsp0E] at happ
  cases hspOk : (ent (f.hypsOf S) (.dvd 8 curSp) &&
      ent (f.hypsOf S) (.le (sp0.sub (.lit (Int.ofNat f.sig.stack))) (curSp.sub (.lit (Int.ofNat σg.stack)))) &&
      ent (f.hypsOf S) (.le curSp sp0)) with
  | false =>
    exfalso; simp only [hspOk, Bool.not_false, ↓reduceIte] at happ; cases happ
  | true =>
  simp only [hspOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at happ
  simp only [Bool.and_eq_true] at hspOk
  obtain ⟨⟨hspDvd, hspLow⟩, hspHigh⟩ := hspOk
  obtain ⟨vsp, hvsp, rfl⟩ : ∃ vsp, f.spVar = some vsp ∧ sp0 = .var vsp := by
    unfold Fn.spExpr at hsp0E
    cases h : f.spVar with
    | none => rw [h] at hsp0E; cases hsp0E
    | some v => rw [h] at hsp0E; cases hsp0E; exact ⟨v, rfl, rfl⟩
  have hvspVal : ι vsp = Int.ofNat (E.s0.reg Reg4.sp).toNat := by
    have hm := lookup_mem hvsp
    rw [h.prot vsp (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))]
    exact entryVal_reg sf.regVarNodup E.ιp E.s0 hm
  have hcurSpHas : HasInt32 ι (s.reg Reg4.sp) curSp := h.regs (Reg4.sp, curSp) (lookup_mem hcurSp)
  have hspDvdH := ent_sound hspDvd ι hH
  have hspLowH := ent_sound hspLow ι hH
  have hspHighH := ent_sound hspHigh ι hH
  simp only [Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_lit, IExpr.eval_var,
    hvspVal, decide_eq_true_eq, Int.ofNat_eq_natCast] at hspDvdH hspLowH hspHighH
  have hsp0Bnd : f.sig.stack ≤ (E.s0.reg Reg4.sp).toNat := hpre.2.2.2.2.2
  have hsp0Lt : (E.s0.reg Reg4.sp).toNat < 2 ^ 32 := (E.s0.reg Reg4.sp).isLt
  have hcurSpEq : ((s.reg Reg4.sp).toNat : Int) = curSp.eval ι :=
    hasInt32_toNat_eq hcurSpHas (by omega) (by omega)
  have hs1_sp : s1.reg Reg4.sp = s.reg Reg4.sp := hs1_regs Reg4.sp (by decide) (by decide)
  let θ : Subst :=
    (σg.inRegs.filterMap (fun (r, e') =>
      match e'.asVar, S.reg (regOfTyped r) with
      | some x, some e => if x ∈ σg.params then some (x, e) else none
      | _, _ => none)).foldl
      (fun acc p => if acc.any (fun q => q.1 == p.1) then acc else acc ++ [p]) []
  let checks : Bool :=
    σg.params.all (fun x => (θ.lookup x).isSome) &&
    σg.inRegs.all (fun (r, e') =>
      match S.reg (regOfTyped r) with
      | some e => ent (f.hypsOf S) (eqMod32 e (e'.subst θ))
      | none => false) &&
    ent (f.hypsOf S) (σg.pre.subst θ) &&
    σg.borrow.all (fun bg =>
      match bg.cap.kind with
      | .bytes bcg =>
        let baseG := bcg.base.subst θ
        let lenG := bcg.len.subst θ
        ent (f.hypsOf S) (.le (.lit 0) baseG) &&
        ent (f.hypsOf S) (.le (.lit 0) lenG) &&
        ent (f.hypsOf S) (.le (baseG.add lenG) (.lit (2 ^ 32))) &&
        f.sig.borrow.any (fun bf =>
          match bf.cap.kind with
          | .bytes bcf =>
            (bcg.mode == .ro || bcf.mode == .rw) &&
            ent (f.hypsOf S) (.le bcf.base baseG) &&
            ent (f.hypsOf S) (.le (baseG.add lenG) (bcf.base.add bcf.len))
          | .token _ => false)
      | .token _ => false) &&
    (σg.borrow.zipIdx).all (fun (bi, i) =>
      match bi.cap.kind with
      | .bytes bci =>
        if bci.mode != .rw then true
        else (σg.borrow.zipIdx).all (fun (bj, j) =>
          if i == j then true
          else match bj.cap.kind with
          | .bytes bcj =>
            let bi0 := bci.base.subst θ; let li0 := bci.len.subst θ
            let bj0 := bcj.base.subst θ; let lj0 := bcj.len.subst θ
            ent (f.hypsOf S) (.le (bi0.add li0) bj0) || ent (f.hypsOf S) (.le (bj0.add lj0) bi0)
          | .token _ => false)
      | .token _ => false)
  let θout0 : Subst := σg.outVars.zipIdx.map fun p => (p.1, IExpr.var (max f.fresh (S.maxVar + 1) + p.2))
  let outRegs0 : List (Reg4 × IExpr) := σg.outRegs.map fun p => (regOfTyped p.1, p.2.subst (θout0 ++ θ))
  let resTy : Ty := {
      regs := outRegs0 ++
        (S.regs.filter fun p => p.1 ∈ preservedRegs).filter (fun p => outRegs0.all (fun q => q.1 != p.1)),
      facts := [σg.post.subst (θout0 ++ θ)] ++ S.facts,
      flags := none,
      it := 0#8,
      slots4 := S.slots4.filter fun (c, _) => ent (f.hypsOf S) (.le curSp ((IExpr.var vsp).add (.lit c))) }
  have happ' : (if (!checks) = true then none else some resTy) = some S' := happ
  have hchecks : checks = true := by
    cases hc : checks with
    | true => rfl
    | false => exfalso; rw [hc] at happ'; cases happ'
  have hS'eq : S' = resTy := by
    rw [hchecks] at happ'; simpa using happ'.symm
  subst hS'eq
  dsimp only [checks] at hchecks
  clear happ happ' checks
  simp only [Bool.and_eq_true, List.all_eq_true] at hchecks
  obtain ⟨⟨⟨⟨hallParams, hinRegsOk⟩, hpreOk⟩, hcapsOk⟩, hsepOk⟩ := hchecks
  let ιg : Val := IExpr.upd ι θ
  have hretPc : returnPc (s1.reg Reg4.lr) = f.pcOf (k + 1) := by
    unfold returnPc
    rw [hs1_lr]
    have hev := pcOf_even sf (k + 1)
    have hbit : ∀ (x : Word32), x.getLsbD 0 = false → (x ||| 1#32) &&& 0xFFFFFFFE#32 = x := by
      intro x hx
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
      cases i with
      | zero => simpa using hx.symm
      | succ j =>
        have h1 : (1#32 : Word32).getLsbD (j + 1) = false := by
          have : j + 1 < 32 := hi
          rw [BitVec.getLsbD_eq_getElem this, BitVec.getElem_eq_testBit_toNat]
          simp [Nat.testBit_succ]
        have h2 : (0xFFFFFFFE#32 : Word32).getLsbD (j + 1) = true := by
          have hlt : j + 1 < 32 := hi
          revert hlt; generalize j = m
          intro hlt
          have : m < 31 := by omega
          have hdec : ∀ (n : Fin 31), (0xFFFFFFFE#32 : Word32).getLsbD (n.val + 1) = true := by decide
          exact hdec ⟨m, this⟩
        simp [h1, h2]
    exact hbit (f.pcOf (k + 1)) hev
  have hEntryG : Entry Dg tgt s1 := by
    refine ⟨hs1_pc, htgtEven, hs1_halted, by rw [hs1_it, hIt0], ?_, ?_, ?_, ?_⟩
    · rw [hs1_lr]; simp
    · rw [hs1_lr]
      have hlt : (f.pcOf (k + 1)).toNat < 0xF0000000 := pcOf_lt_exc sf (Nat.succ_le_of_lt hk)
      have hev := pcOf_even sf (k + 1)
      have hmod2 : (f.pcOf (k + 1)).toNat % 2 = 0 := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero] at hev
        have : (f.pcOf (k + 1)).toNat % 2 ≠ 1 := by simpa using hev
        omega
      have hor : ((f.pcOf (k + 1)) ||| 1#32).toNat = (f.pcOf (k + 1)).toNat + 1 := by
        have hnat : ∀ q : Nat, (2 * q) ||| 1 = 2 * q + 1 := fun q => by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_or]
          cases i with
          | zero => simp [Nat.testBit_zero]
          | succ j =>
            rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
            have h10 : (1 : Nat) / 2 = 0 := rfl
            rw [h10, Nat.zero_testBit, Bool.or_false]
            congr 1; omega
        have hq : (f.pcOf (k + 1)).toNat = 2 * ((f.pcOf (k + 1)).toNat / 2) := by omega
        rw [BitVec.toNat_or, show (1#32 : Word32).toNat = 1 from rfl, hq, hnat, ← hq]
      rw [hor]; omega
    · rw [hretPc]
      by_cases hlt1 : k + 1 < f.size
      · exact hDgApart _ (pcOf_mem sf hlt1)
      · exfalso
        unfold Fn.edgeOk at hedge
        split at hedge
        · cases hedge
        · rename_i hge; omega
    · rw [hs1_sp]
      unfold aligned32
      have h8 : ((s.reg Reg4.sp).toNat : Int) % 8 = 0 := by rw [hcurSpEq]; exact hspDvdH
      omega
  have hθ_eval : ∀ (e : IExpr), (e.subst θ).eval ι = e.eval ιg := fun e => IExpr.eval_subst ι θ e
  have hθ_constr : ∀ (p : Constr), (p.subst θ).eval ι = p.eval ιg := fun p => Constr.eval_subst ι θ p
  have hborrowCover : ∀ b ∈ σg.borrow,
      ∃ bcg, b.cap.kind = .bytes bcg ∧ bcg.fields = [] ∧ bcg.heap = false ∧ b.cap.guard = .tt ∧
      0 ≤ bcg.base.eval ιg ∧ 0 ≤ bcg.len.eval ιg ∧ bcg.base.eval ιg + bcg.len.eval ιg ≤ 2 ^ 32 ∧
      ∃ bf ∈ f.sig.borrow, ∃ bcf, bf.cap.kind = .bytes bcf ∧ bcf.fields = [] ∧ bcf.heap = false ∧ bf.cap.guard = .tt ∧
        (bcg.mode = .ro ∨ bcf.mode = .rw) ∧
        bcf.base.eval E.ιp ≤ bcg.base.eval ιg ∧
        bcg.base.eval ιg + bcg.len.eval ιg ≤ bcf.base.eval E.ιp + bcf.len.eval E.ιp := by
    intro b hbm
    obtain ⟨_, bcg, hkind, hflds, hhp, hgrd⟩ := hsigG.borrowOk b hbm
    have hcb := hcapsOk b hbm
    rw [hkind] at hcb
    simp only [Bool.and_eq_true, List.any_eq_true] at hcb
    obtain ⟨⟨⟨hb0, hl0⟩, hsum⟩, bf, hbfm, hbfOk⟩ := hcb
    obtain ⟨_, bcf, hbfKind, hbfFlds, hbfHp, hbfGrd⟩ := sf.sigF.borrowOk bf hbfm
    rw [hbfKind] at hbfOk
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbfOk
    have e1 := ent_sound hb0 ι hH
    have e2 := ent_sound hl0 ι hH
    have e3 := ent_sound hsum ι hH
    have e4 := ent_sound hbfOk.1.2 ι hH
    have e5 := ent_sound hbfOk.2 ι hH
    simp only [Constr.holds, Constr.eval, IExpr.eval_lit, IExpr.eval_add,
      decide_eq_true_eq, hθ_eval] at e1 e2 e3 e4 e5
    have hιpBase : bcf.base.eval ι = bcf.base.eval E.ιp :=
      IExpr.eval_congr_vars bcf.base (fun v hv => by
        have hvm : v ∈ f.sig.params := sf.sigF.borrowVars bf hbfm v (by
          unfold capVars; rw [hbfKind]; simp [hv])
        rw [h.prot v (List.mem_append_left _ hvm)]
        exact entryVal_param (fun u hu => (sf.regVarDisj u hu).1) E.ιp E.s0 hvm)
    have hιpLen : bcf.len.eval ι = bcf.len.eval E.ιp :=
      IExpr.eval_congr_vars bcf.len (fun v hv => by
        have hvm : v ∈ f.sig.params := sf.sigF.borrowVars bf hbfm v (by
          unfold capVars; rw [hbfKind]; simp [hv])
        rw [h.prot v (List.mem_append_left _ hvm)]
        exact entryVal_param (fun u hu => (sf.regVarDisj u hu).1) E.ιp E.s0 hvm)
    rw [hιpBase] at e4 e5; rw [hιpLen] at e5
    exact ⟨bcg, hkind, hflds, hhp, hgrd, e1, e2, e3, bf, hbfm, bcf, hbfKind, hbfFlds, hbfHp, hbfGrd,
      hbfOk.1.1, e4, e5⟩
  have hPreG : Sig32.Pre σg E.T ιg E.F s1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have hlt14 := hsigG.inRegsLt p hp
      have hnePc : regOfTyped p.1 ≠ Reg4.pc := by
        unfold regOfTyped; intro heq
        have := congrArg Fin.val heq
        simp [Reg4.pc, Nat.mod_eq_of_lt (by omega : p.1.val < 16)] at this
        omega
      have hneLr : regOfTyped p.1 ≠ Reg4.lr := by
        unfold regOfTyped; intro heq
        have := congrArg Fin.val heq
        simp [Reg4.lr, Nat.mod_eq_of_lt (by omega : p.1.val < 16)] at this
        omega
      have hin := hinRegsOk p hp
      cases hsr : S.reg (regOfTyped p.1) with
      | none => rw [hsr] at hin; cases hin
      | some e =>
        rw [hsr] at hin
        have hhas := h.regs (regOfTyped p.1, e) (lookup_mem hsr)
        have hent := ent_sound hin ι hH
        have hmod := hasInt32_of_eqMod32 hhas hent
        rw [hs1_regs (regOfTyped p.1) hneLr hnePc]
        unfold HasInt32 at hmod ⊢; rwa [hθ_eval] at hmod
    · have := ent_sound hpreOk ι hH
      unfold Constr.holds at this ⊢; rwa [hθ_constr] at this
    · intro cap hcap
      unfold Typed.Sig.entryCaps at hcap
      rw [hsigG.noTake, List.append_nil] at hcap
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hcap
      obtain ⟨bcg, hkind, hflds, hhp, hgrd, hb0, hl0, hsum, _⟩ := hborrowCover b hbm
      unfold capValid32
      intro _
      rw [hkind]
      refine ⟨hb0, hl0, hsum, fun _ hf => ?_, fun h => ?_⟩
      · rw [hflds] at hf; cases hf
      · rw [hhp] at h; cases h
    · unfold Shared.CapW.Separated Typed.Sig.entryCaps
      rw [hsigG.noTake, List.append_nil]
      intro i j hi hj hij hexcl x hfp1 hfp2
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at hexcl hfp1 hfp2
      have hbiMem : (σg.borrow[i], i) ∈ σg.borrow.zipIdx :=
        List.mem_iff_getElem.2 ⟨i, by simp [hi], by simp [List.getElem_zipIdx]⟩
      have hbjMem : (σg.borrow[j], j) ∈ σg.borrow.zipIdx :=
        List.mem_iff_getElem.2 ⟨j, by simp [hj], by simp [List.getElem_zipIdx]⟩
      have hsep := hsepOk _ hbiMem
      obtain ⟨bci, hki, _, _, hgi, hb0i, hl0i, hsumi, _⟩ := hborrowCover _ (List.getElem_mem hi)
      obtain ⟨bcj, hkj, _, _, hgj, hb0j, hl0j, hsumj, _⟩ := hborrowCover _ (List.getElem_mem hj)
      rw [hki] at hsep
      have hrw : bci.mode = .rw := by
        unfold Typed.Cap.exclusive at hexcl; rw [hki] at hexcl; simpa using hexcl
      simp only [hrw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hsep
      have hsep2 := hsep _ hbjMem
      have hneB : (i == j) = false := beq_false_of_ne hij
      simp only [hneB, Bool.false_eq_true, ↓reduceIte, hkj, Bool.or_eq_true] at hsep2
      have hxi : bci.base.eval ιg ≤ (x.toNat : Int) ∧ (x.toNat : Int) < bci.base.eval ιg + bci.len.eval ιg := by
        unfold Shared.CapW.fp Shared.CapW.regions at hfp1
        rw [hki] at hfp1
        simp only [hgi, Constr.holds, Constr.eval, ↓reduceIte, List.mem_singleton,
          exists_eq_left, Shared.Region.mem, Shared.CapW.bytesRegion, Shared.Region.ofInt] at hfp1
        have hbn : (BitVec.ofInt 32 (bci.base.eval ιg)).toNat = (bci.base.eval ιg).toNat := by
          rw [BitVec.toNat_ofInt]; by_cases htop : bci.base.eval ιg = 2 ^ 32
          · exfalso; omega
          · rw [Int.emod_eq_of_lt hb0i (by omega)]
        have hxt := x.isLt
        rw [BitVec.toNat_sub, hbn] at hfp1
        omega
      have hxj : bcj.base.eval ιg ≤ (x.toNat : Int) ∧ (x.toNat : Int) < bcj.base.eval ιg + bcj.len.eval ιg := by
        unfold Shared.CapW.fp Shared.CapW.regions at hfp2
        rw [hkj] at hfp2
        simp only [hgj, Constr.eval, ↓reduceIte, List.mem_singleton,
          exists_eq_left, Shared.Region.mem, Shared.CapW.bytesRegion, Shared.Region.ofInt] at hfp2
        have hbn : (BitVec.ofInt 32 (bcj.base.eval ιg)).toNat = (bcj.base.eval ιg).toNat := by
          rw [BitVec.toNat_ofInt]; by_cases htop : bcj.base.eval ιg = 2 ^ 32
          · exfalso; omega
          · rw [Int.emod_eq_of_lt hb0j (by omega)]
        have hxt := x.isLt
        rw [BitVec.toNat_sub, hbn] at hfp2
        omega
      rcases hsep2 with hle1 | hle2
      · have he := ent_sound hle1 ι hH
        simp only [Constr.holds, Constr.eval, IExpr.eval_add, decide_eq_true_eq, hθ_eval] at he
        omega
      · have he := ent_sound hle2 ι hH
        simp only [Constr.holds, Constr.eval, IExpr.eval_add, decide_eq_true_eq, hθ_eval] at he
        omega
    · intro cap hcap x hfp hst
      unfold Typed.Sig.entryCaps at hcap
      rw [hsigG.noTake, List.append_nil] at hcap
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hcap
      obtain ⟨bcg, hkind, _, _, hgrd, hb0, hl0, hsum, bf, hbfm, bcf, hbfKind, _, _, hbfGrd, _, hle1, hle2⟩ :=
        hborrowCover b hbm
      have hfpCaller : Shared.CapW.fp E.ιp E.F bf.cap x := by
        unfold Shared.CapW.fp Shared.CapW.regions at hfp ⊢
        rw [hkind] at hfp; rw [hbfKind]
        simp only [hgrd, hbfGrd, Constr.eval, ↓reduceIte, List.mem_singleton,
          exists_eq_left, Shared.Region.mem, Shared.CapW.bytesRegion, Shared.Region.ofInt] at hfp ⊢
        have hbfValid := hpre.2.2.1 bf.cap (List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩))
        unfold capValid32 at hbfValid; rw [hbfKind] at hbfValid
        obtain ⟨hbf0, hbl0, hbfSum, _⟩ := hbfValid (by simp [hbfGrd, Constr.holds, Constr.eval])
        have hbn1 : (BitVec.ofInt 32 (bcg.base.eval ιg)).toNat = (bcg.base.eval ιg).toNat := by
          rw [BitVec.toNat_ofInt]; by_cases htop : bcg.base.eval ιg = 2 ^ 32
          · exfalso; omega
          · rw [Int.emod_eq_of_lt hb0 (by omega)]
        have hbn2 : (BitVec.ofInt 32 (bcf.base.eval E.ιp)).toNat = (bcf.base.eval E.ιp).toNat := by
          rw [BitVec.toNat_ofInt]; by_cases htop : bcf.base.eval E.ιp = 2 ^ 32
          · exfalso; omega
          · rw [Int.emod_eq_of_lt hbf0 (by omega)]
        have hxt := x.isLt
        rw [BitVec.toNat_sub, hbn1] at hfp
        rw [BitVec.toNat_sub, hbn2]
        omega
      have hstCaller : (Spec.stackRegion E.s0 f.sig.stack).mem x := by
        unfold Spec.stackRegion Shared.Region.mem at hst ⊢
        dsimp only at hst ⊢
        rw [hs1_sp] at hst
        have hxt := x.isLt
        have hcsLt := (s.reg Reg4.sp).isLt
        have hσgLt : σg.stack < 2 ^ 32 := by omega
        have hfLt : f.sig.stack < 2 ^ 32 := by omega
        rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hσgLt] at hst
        rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfLt]
        omega
      exact hpre.2.2.2.2.1 bf.cap (List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩)) x hfpCaller hstCaller
    · rw [hs1_sp]; omega
  have hPermLe : ((Sig32.spec σg E.T).perm (ιg, E.F) s1).le
      ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) := by
    have hStackSub : ∀ x, (Spec.stackRegion s1 σg.stack).mem x → (Spec.stackRegion E.s0 f.sig.stack).mem x := by
      intro x hst
      unfold Spec.stackRegion Shared.Region.mem at hst ⊢
      dsimp only at hst ⊢
      rw [hs1_sp] at hst
      have hxt := x.isLt
      have hcsLt := (s.reg Reg4.sp).isLt
      have hσgLt : σg.stack < 2 ^ 32 := by omega
      have hfLt : f.sig.stack < 2 ^ 32 := by omega
      rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hσgLt] at hst
      rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfLt]
      omega
    have hCapInCaller : ∀ b ∈ σg.borrow, ∀ x, Shared.CapW.fp ιg E.F b.cap x →
        ∃ bf ∈ f.sig.borrow, Shared.CapW.fp E.ιp E.F bf.cap x ∧
          (Typed.Cap.exclusive b.cap = true → Typed.Cap.exclusive bf.cap = true) := by
      intro b hbm x hfp
      obtain ⟨bcg, hkind, _, _, hgrd, hb0, hl0, hsum, bf, hbfm, bcf, hbfKind, _, _, hbfGrd, hmode, hle1, hle2⟩ :=
        hborrowCover b hbm
      have hfpCaller : Shared.CapW.fp E.ιp E.F bf.cap x := by
        unfold Shared.CapW.fp Shared.CapW.regions at hfp ⊢
        rw [hkind] at hfp; rw [hbfKind]
        simp only [hgrd, hbfGrd, Constr.eval, ↓reduceIte, List.mem_singleton,
          exists_eq_left, Shared.Region.mem, Shared.CapW.bytesRegion, Shared.Region.ofInt] at hfp ⊢
        have hbfValid := hpre.2.2.1 bf.cap (List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩))
        unfold capValid32 at hbfValid; rw [hbfKind] at hbfValid
        obtain ⟨hbf0, hbl0, hbfSum, _⟩ := hbfValid (by simp [hbfGrd, Constr.holds, Constr.eval])
        have hbn1 : (BitVec.ofInt 32 (bcg.base.eval ιg)).toNat = (bcg.base.eval ιg).toNat := by
          rw [BitVec.toNat_ofInt]; by_cases htop : bcg.base.eval ιg = 2 ^ 32
          · exfalso; omega
          · rw [Int.emod_eq_of_lt hb0 (by omega)]
        have hbn2 : (BitVec.ofInt 32 (bcf.base.eval E.ιp)).toNat = (bcf.base.eval E.ιp).toNat := by
          rw [BitVec.toNat_ofInt]; by_cases htop : bcf.base.eval E.ιp = 2 ^ 32
          · exfalso; omega
          · rw [Int.emod_eq_of_lt hbf0 (by omega)]
        have hxt := x.isLt
        rw [BitVec.toNat_sub, hbn1] at hfp
        rw [BitVec.toNat_sub, hbn2]
        omega
      refine ⟨bf, hbfm, hfpCaller, fun hexcl => ?_⟩
      unfold Typed.Cap.exclusive at hexcl ⊢
      rw [hkind] at hexcl; rw [hbfKind]
      have : bcg.mode = .rw := by simpa using hexcl
      rcases hmode with hro | hrw
      · rw [this] at hro; cases hro
      · simp [hrw]
    refine ⟨?_, ?_⟩
    · intro x hx
      unfold Spec.perm Shared.Perm.readable Sig32.spec at hx ⊢
      obtain ⟨r, hr, hxr⟩ := hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hr | (hr | rfl)
      · unfold Shared.SigW.readRegions Typed.Sig.entryCaps at hr
        rw [hsigG.noTake, List.append_nil] at hr
        obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr
        simp only [List.mem_filter, List.mem_map] at hc
        obtain ⟨⟨b, hbm, rfl⟩, _⟩ := hc
        obtain ⟨bf, hbfm, hfpC, _⟩ := hCapInCaller b hbm x ⟨r, hrc, hxr⟩
        obtain ⟨rf, hrf, hxrf⟩ := hfpC
        by_cases hex : Typed.Cap.exclusive bf.cap
        · refine ⟨rf, List.mem_append_right _ (List.mem_append_left _ ?_), hxrf⟩
          unfold Shared.SigW.writeRegions Typed.Sig.entryCaps
          exact List.mem_flatMap.2 ⟨bf.cap, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩), hex⟩, hrf⟩
        · refine ⟨rf, List.mem_append_left _ ?_, hxrf⟩
          unfold Shared.SigW.readRegions Typed.Sig.entryCaps
          exact List.mem_flatMap.2 ⟨bf.cap, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩), by simp [hex]⟩, hrf⟩
      · unfold Shared.SigW.writeRegions Typed.Sig.entryCaps at hr
        rw [hsigG.noTake, List.append_nil] at hr
        obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr
        simp only [List.mem_filter, List.mem_map] at hc
        obtain ⟨⟨b, hbm, rfl⟩, hex⟩ := hc
        obtain ⟨bf, hbfm, hfpC, hexC⟩ := hCapInCaller b hbm x ⟨r, hrc, hxr⟩
        obtain ⟨rf, hrf, hxrf⟩ := hfpC
        refine ⟨rf, List.mem_append_right _ (List.mem_append_left _ ?_), hxrf⟩
        unfold Shared.SigW.writeRegions Typed.Sig.entryCaps
        exact List.mem_flatMap.2 ⟨bf.cap, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩), hexC hex⟩, hrf⟩
      · exact ⟨Spec.stackRegion E.s0 f.sig.stack, List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..)), hStackSub x hxr⟩
    · intro x hx
      unfold Spec.perm Shared.Perm.writable Sig32.spec at hx ⊢
      obtain ⟨r, hr, hxr⟩ := hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hr | rfl
      · unfold Shared.SigW.writeRegions Typed.Sig.entryCaps at hr
        rw [hsigG.noTake, List.append_nil] at hr
        obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr
        simp only [List.mem_filter, List.mem_map] at hc
        obtain ⟨⟨b, hbm, rfl⟩, hex⟩ := hc
        obtain ⟨bf, hbfm, hfpC, hexC⟩ := hCapInCaller b hbm x ⟨r, hrc, hxr⟩
        obtain ⟨rf, hrf, hxrf⟩ := hfpC
        refine ⟨rf, List.mem_append_left _ ?_, hxrf⟩
        unfold Shared.SigW.writeRegions Typed.Sig.entryCaps
        exact List.mem_flatMap.2 ⟨bf.cap, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩), hexC hex⟩, hrf⟩
      · exact ⟨Spec.stackRegion E.s0 f.sig.stack, List.mem_append_right _ (List.mem_cons_self ..), hStackSub x hxr⟩
  let contract : Core.CallContract (thumbTarget prof) := {
    target := tgt
    returnAddr := some (f.pcOf (k + 1))
    callee := Dg
    arguments := σg.inRegs.map fun (r, e) => (regOfTyped r, BitVec.ofInt 32 (e.eval ιg))
    stackBytes := σg.stack
    loans := (Sig32.spec σg E.T).perm (ιg, E.F) s1 }
  have hcontract :
      contract.Holds ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s1 := by
    refine ⟨hEntryG.pc, hEntryG.live, ?_, ?_, ?_, hPermLe⟩
    · intro ret hret
      cases hret
      exact hretPc
    · intro r v hm
      obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
      cases heq
      have hreg : Shared.HasIntW 32 ιg (s1.reg (regOfTyped p.1)) p.2 := hPreG.1 p hp
      exact hreg.word_eq ((Shared.HasIntW.ofInt (n := 32) (ι := ιg) (p.2.eval ιg)).of_eq
        (IExpr.eval_lit _ _))
    · exact hEntryG.abiThumbHolds
        (List.mem_append_right _ (List.mem_singleton_self _)) hPermLe
  refine (thumbTarget prof).callReturnOfHolds (c := contract) (extra := fun u => u = s1)
    (returned := fun u v => (Sig32.spec σg E.T).Done (ιg, E.F) u v ∧
      Frame ((Sig32.spec σg E.T).perm (ιg, E.F) u) u.mem v.mem)
    rfl (Core.Reach.one hd ⟨s1, hstep⟩ (fun t ht => by
      have eq := Step.det hstep ht
      exact eq ▸ ⟨hcontract, rfl⟩)) hDgSub ?_ ?_
  · intro u _ hu
    subst u
    have run := hMeetsG (ιg, E.F) s1 hEntryG hPreG (fun x hx => hprot x (hPermLe.2 x hx))
    exact Core.Exec.mono (fun _ hv => ⟨hv.1.2.1.trans hretPc, hv⟩) run
  intro u s2 _ hu _ hpc2 ⟨hDoneG, hFrameG⟩
  subst u
  obtain ⟨hhalt2, _, hit2, hpres2, hpostG⟩ := hDoneG
  obtain ⟨ιg', _, hιg'Eq, houtRegsG, hpostHoldG, _, _, _, _⟩ := hpostG
  let x0 := max f.fresh (S.maxVar + 1)
  have hx0F : f.fresh ≤ x0 := Nat.le_max_left ..
  have hx0S : S.maxVar + 1 ≤ x0 := Nat.le_max_right ..
  let θout : Subst := σg.outVars.zipIdx.map fun (v, i) => (v, .var (x0 + i))
  let θfull : Subst := θout ++ θ
  let ι2 : Val := fun y =>
    match σg.outVars.zipIdx.find? (fun p => x0 + p.2 == y) with
    | some (v, _) => ιg' v
    | none => ι y
  have hlow2 : ∀ y < x0, ι2 y = ι y := fun y hy => by
    have hnone : σg.outVars.zipIdx.find? (fun p => x0 + p.2 == y) = none := by
      cases hf : σg.outVars.zipIdx.find? (fun p => x0 + p.2 == y) with
      | none => rfl
      | some p =>
        have hp := List.find?_some hf
        have hpeq : x0 + p.2 = y := eq_of_beq hp
        exact False.elim (Nat.not_le.2 hy (hpeq ▸ Nat.le_add_right x0 p.2))
    simp [ι2, hnone]
  have hlowFresh : ∀ y < f.fresh, ι2 y = ι y := fun y hy =>
    hlow2 y (Nat.lt_of_lt_of_le hy hx0F)
  have hι2_outVar : ∀ {v : Var} {i : Nat}, (v, i) ∈ σg.outVars.zipIdx → ι2 (x0 + i) = ιg' v := by
    intro v i hvi
    cases hf : σg.outVars.zipIdx.find? (fun p => x0 + p.2 == x0 + i) with
    | none =>
      have := List.find?_eq_none.1 hf (v, i) hvi
      simp at this
    | some p =>
      have hp1 := List.mem_of_find?_eq_some hf
      have hp2b := List.find?_some hf
      have hp2 : x0 + p.2 = x0 + i := eq_of_beq hp2b
      have hidx : p.2 = i := Nat.add_left_cancel hp2
      have hpeq : p.1 = v := by
        obtain ⟨idx1, hidx1Lt, hidx1Eq⟩ := List.mem_iff_getElem.1 hp1
        obtain ⟨idx2, hidx2Lt, hidx2Eq⟩ := List.mem_iff_getElem.1 hvi
        simp only [List.length_zipIdx] at hidx1Lt hidx2Lt
        simp only [List.getElem_zipIdx, Nat.zero_add] at hidx1Eq hidx2Eq
        have h1a := congrArg Prod.fst hidx1Eq
        have h1b := congrArg Prod.snd hidx1Eq
        have h2a := congrArg Prod.fst hidx2Eq
        have h2b := congrArg Prod.snd hidx2Eq
        dsimp only at h1a h1b h2a h2b
        have heqIdx : idx1 = idx2 := by omega
        subst heqIdx
        rw [← h1a, h2a]
      simp [ι2, hf, hpeq]
  have hθfull_var : ∀ v, (v ∈ σg.params ∨ v ∈ σg.outVars) →
      ((IExpr.var v).subst θfull).eval ι2 = ιg' v := by
    intro v hv
    by_cases hout : v ∈ σg.outVars
    · obtain ⟨i, hiLt, hiEq⟩ := List.mem_iff_getElem.1 hout
      have hvi : (v, i) ∈ σg.outVars.zipIdx :=
        List.mem_iff_getElem.2 ⟨i, by simp [hiLt], by simp [List.getElem_zipIdx, hiEq]⟩
      have hlu : θout.lookup v = some (.var (x0 + i)) := zipIdx_lookup hGoutNd hvi
      have hluFull : θfull.lookup v = some (.var (x0 + i)) := lookup_append_left hlu
      have heval : ((IExpr.var v).subst θfull).eval ι2 = ι2 (x0 + i) := by
        rw [IExpr.eval_subst]; simp [IExpr.eval, IExpr.var, IExpr.upd, hluFull]
      rw [heval, hι2_outVar hvi]
    · have hpar : v ∈ σg.params := hv.resolve_right hout
      have hluNone : θout.lookup v = none := zipIdx_lookup_none hout
      have hluFull : θfull.lookup v = θ.lookup v := lookup_append_right hluNone
      rw [hιg'Eq v hout, IExpr.eval_subst]
      simp only [IExpr.eval_var, IExpr.upd, hluFull]
      cases hth : θ.lookup v with
      | none =>
        have hs := hallParams v hpar; rw [hth] at hs; cases hs
      | some e =>
        have hinS : ∀ w ∈ e.vars, w ≤ S.maxVar := by
          have hmemRaw : (v, e) ∈ σg.inRegs.filterMap (fun (r, e') =>
              match e'.asVar, S.reg (regOfTyped r) with
              | some x, some e => if x ∈ σg.params then some (x, e) else none
              | _, _ => none) := by
            have hfl := foldl_dedup_lookup_some (l := σg.inRegs.filterMap (fun (r, e') =>
                match e'.asVar, S.reg (regOfTyped r) with
                | some x, some e => if x ∈ σg.params then some (x, e) else none
                | _, _ => none)) [] v
            simp only [List.lookup] at hfl
            rw [hfl] at hth
            exact lookup_mem hth
          obtain ⟨p, _, hp⟩ := List.mem_filterMap.1 hmemRaw
          cases hasv : p.2.asVar with
          | none => simp [hasv] at hp
          | some xv =>
            cases hsr : S.reg (regOfTyped p.1) with
            | none => simp [hasv, hsr] at hp
            | some ev =>
              simp only [hasv, hsr] at hp
              by_cases hmemP : xv ∈ σg.params
              · simp only [hmemP, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
                rw [← hp.2]
                exact S.maxVar_bound.1 _ (lookup_mem hsr)
              · simp [hmemP] at hp
        have heq := IExpr.eval_congr_vars e (fun w hw =>
          hlow2 w (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (hinS w hw)) hx0S))
        simpa [ιg, IExpr.upd, hth] using heq
  have hθfull_expr : ∀ (e : IExpr), (∀ v ∈ e.vars, v ∈ σg.params ∨ v ∈ σg.outVars) →
      (e.subst θfull).eval ι2 = e.eval ιg' := by
    intro e hvs
    rw [IExpr.eval_subst]
    apply IExpr.eval_congr_vars e
    intro v hv
    have := hθfull_var v (hvs v hv)
    rwa [IExpr.eval_subst, IExpr.eval_var] at this
  have hθfull_constr : ∀ (p : Constr), (∀ v ∈ p.vars, v ∈ σg.params ∨ v ∈ σg.outVars) →
      (p.subst θfull).eval ι2 = p.eval ιg' := by
    intro p hvs
    rw [Constr.eval_subst]
    apply Constr.eval_congr_vars p
    intro v hv
    have := hθfull_var v (hvs v hv)
    rwa [IExpr.eval_subst, IExpr.eval_var] at this
  have hHolds2 : Holds f E resTy s2 ι2 := by
    refine ⟨hhalt2, by rw [hit2], ?_, ?_, ?_, (fun _ hfl => nomatch hfl), ?_, ?_⟩
    · intro x hx
      have hlt : x < f.fresh := by
        unfold Fn.protectedVars at hx
        simp only [List.mem_append, List.mem_map] at hx
        rcases hx with h1 | ⟨p, hp, rfl⟩
        · exact sf.paramsFresh x h1
        · exact (sf.regVarDisj p.2 (List.mem_map.2 ⟨p, hp, rfl⟩)).2
      rw [hlowFresh x hlt]; exact h.prot x hx
    · intro p hp
      simp only [resTy, outRegs0, List.mem_append, List.mem_map, List.mem_filter] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨⟨hpm, hpres⟩, _⟩
      · have hhas := houtRegsG q hq
        have heq := hθfull_expr q.2 (hsigG.outRegsVars q hq)
        simp only [HasInt32, Shared.HasIntW] at hhas ⊢; rwa [heq]
      · have hpres' : p.1 ∈ preservedRegs := of_decide_eq_true hpres
        have hneLr : p.1 ≠ Reg4.lr := by
          intro h1; rw [h1] at hpres'; simp [preservedRegs] at hpres'
        have hnePc : p.1 ≠ Reg4.pc := by
          intro h1; rw [h1] at hpres'; simp [preservedRegs] at hpres'
        have hreq : s2.reg p.1 = s.reg p.1 := by
          rw [hpres2 p.1 hpres', hs1_regs p.1 hneLr hnePc]
        rw [hreq]
        have heq := IExpr.eval_congr_vars p.2 (fun w hw =>
          hlow2 w (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (S.maxVar_bound.1 p hpm w hw)) hx0S))
        have hhas := h.regs p hpm
        simp only [HasInt32, Shared.HasIntW] at hhas ⊢; rwa [heq]
    · intro p hp
      simp only [resTy, List.cons_append, List.nil_append, List.mem_cons] at hp
      rcases hp with rfl | hpS
      · have heq := hθfull_constr σg.post hsigG.postVars
        unfold Constr.holds at hpostHoldG ⊢; rwa [heq]
      · have heq := Constr.eval_congr_vars p (fun w hw =>
          hlow2 w (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (S.maxVar_bound.2.1 p hpS w hw)) hx0S))
        have hf := h.facts p hpS
        unfold Constr.holds at hf ⊢; rwa [heq]
    · intro p hp
      simp only [resTy, List.mem_filter] at hp
      obtain ⟨hpm, hgeCur⟩ := hp
      obtain ⟨hc1, hc2, hc4, hval⟩ := h.slots4 p hpm
      refine ⟨hc1, hc2, hc4, ?_⟩
      have hgeH := ent_sound hgeCur ι hH
      simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_var, IExpr.eval_lit,
        hvspVal, decide_eq_true_eq, Int.ofNat_eq_natCast] at hgeH
      have hnotW : ∀ j < 4, ¬ ((Sig32.spec σg E.T).perm (ιg, E.F) s1).writable
          ((E.s0.reg Reg4.sp + BitVec.ofInt 32 p.1) + BitVec.ofNat 32 j) := by
        intro j hj hw
        unfold Spec.perm Shared.Perm.writable Sig32.spec at hw
        obtain ⟨r, hr, hxr⟩ := hw
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hr | rfl
        · unfold Shared.SigW.writeRegions Typed.Sig.entryCaps at hr
          rw [hsigG.noTake, List.append_nil] at hr
          obtain ⟨cap, hcap, hrc⟩ := List.mem_flatMap.1 hr
          simp only [List.mem_filter, List.mem_map] at hcap
          obtain ⟨⟨b, hbm, rfl⟩, _⟩ := hcap
          obtain ⟨bcg, hkind, _, _, hgrd, hb0, hl0, hsum, bf, hbfm, bcf, hbfKind, _, _, hbfGrd, _, hle1, hle2⟩ :=
            hborrowCover b hbm
          have hfpC : Shared.CapW.fp E.ιp E.F bf.cap ((E.s0.reg Reg4.sp + BitVec.ofInt 32 p.1) + BitVec.ofNat 32 j) := by
            have hfpG : Shared.CapW.fp ιg E.F b.cap ((E.s0.reg Reg4.sp + BitVec.ofInt 32 p.1) + BitVec.ofNat 32 j) := ⟨r, hrc, hxr⟩
            unfold Shared.CapW.fp Shared.CapW.regions at hfpG ⊢
            rw [hkind] at hfpG; rw [hbfKind]
            simp only [hgrd, hbfGrd, Constr.eval, ↓reduceIte, List.mem_singleton,
              exists_eq_left, Shared.Region.mem, Shared.CapW.bytesRegion, Shared.Region.ofInt] at hfpG ⊢
            have hbfValid := hpre.2.2.1 bf.cap (List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩))
            unfold capValid32 at hbfValid; rw [hbfKind] at hbfValid
            obtain ⟨hbf0, hbl0, hbfSum, _⟩ := hbfValid (by simp [hbfGrd, Constr.holds, Constr.eval])
            have hbn1 : (BitVec.ofInt 32 (bcg.base.eval ιg)).toNat = (bcg.base.eval ιg).toNat := by
              rw [BitVec.toNat_ofInt]; by_cases htop : bcg.base.eval ιg = 2 ^ 32
              · exfalso; omega
              · rw [Int.emod_eq_of_lt hb0 (by omega)]
            have hbn2 : (BitVec.ofInt 32 (bcf.base.eval E.ιp)).toNat = (bcf.base.eval E.ιp).toNat := by
              rw [BitVec.toNat_ofInt]; by_cases htop : bcf.base.eval E.ιp = 2 ^ 32
              · exfalso; omega
              · rw [Int.emod_eq_of_lt hbf0 (by omega)]
            have hxt := ((E.s0.reg Reg4.sp + BitVec.ofInt 32 p.1) + BitVec.ofNat 32 j).isLt
            rw [BitVec.toNat_sub, hbn1] at hfpG
            rw [BitVec.toNat_sub, hbn2]
            omega
          exact cap_write_disj_slot
            (a := (E.s0.reg Reg4.sp + BitVec.ofInt 32 p.1) + BitVec.ofNat 32 j) (w := 1)
            hpre ⟨bf, hbfm, fun k hk => by
              have hk0 : k = 0 := by omega
              subst hk0; simpa using hfpC⟩ hc1 hc2 j hj 0 (by omega) (by simp)
        · unfold Spec.stackRegion Shared.Region.mem at hxr
          dsimp only at hxr
          rw [hs1_sp] at hxr
          have hltAddr : ((E.s0.reg Reg4.sp + BitVec.ofInt 32 p.1) + BitVec.ofNat 32 j).toNat =
              (((E.s0.reg Reg4.sp).toNat : Int) + p.1 + (j : Int)).toNat := by
            rw [bv_add_ofInt_ofNat]
            simp only [BitVec.toNat_add, BitVec.toNat_ofInt, Int.ofNat_eq_natCast]
            have h1 : (((p.1 + (j : Int)) % (2 ^ 32 : Int)).toNat : Int) = (p.1 + (j : Int)) % (2 ^ 32 : Int) :=
              Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
            omega
          have hσgLt : σg.stack < 2 ^ 32 := by omega
          have hcsLt := (s.reg Reg4.sp).isLt
          rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hσgLt, hltAddr] at hxr
          omega
      have hreadEq : read32 s2.mem (E.s0.reg Reg4.sp + BitVec.ofInt 32 p.1) =
          read32 s.mem (E.s0.reg Reg4.sp + BitVec.ofInt 32 p.1) := by
        unfold read32
        congr 1
        apply readLE_congr (n := 4)
        intro j hj
        rw [hFrameG _ (hnotW j hj), hs1_mem]
      rw [hreadEq]
      have heq := IExpr.eval_congr_vars p.2 (fun w hw =>
        hlow2 w (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (S.maxVar_bound.2.2.2 p hpm w hw)) hx0S))
      unfold HasInt32 at hval ⊢; rwa [heq]
    · intro x hnw
      have hnwG : ¬ ((Sig32.spec σg E.T).perm (ιg, E.F) s1).writable x := fun hw => hnw (hPermLe.2 x hw)
      rw [hFrameG x hnwG, hs1_mem]
      exact h.frame x hnw
  obtain ⟨hk1, S'', ι'', hS'', hholds'', hrk⟩ := edgeOk_sound sf he hpre hk hHolds2 hedge
  rw [rank_congr sf hlowFresh] at hrk
  exact Core.Reach.done (.inr ⟨(k + 1, ι''), ⟨hk1, hpc2, S'', hS'', hholds''⟩, hrk⟩)

end NoCompiler.Armv7em
