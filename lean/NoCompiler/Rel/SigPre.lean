import NoCompiler.Rel.Main
import NoCompiler.Typed.Sem

/-
The certificate's entry facts from a function's typed signature.

The relational checker reasons about words (`var r` is register `r` at the entry); the type
checker's signature speaks about integers: register `r` is `int(e)` (`e` modulo 2^64), the
entry constraint, the byte capabilities lie inside the address space. `sigPreOk σ fs` checks,
one fact at a time, that these entail each fact of `fs`: the fact's negation, encoded as in
Rel/Arith.lean, together with the signature's constraints (its variables shifted above the
encoding's), is refuted by the Presburger procedure. `sigPre_sound`: then every entry state
the signature admits satisfies the certificate's facts, so the relational theorem's `pre` is
the unary one's (`equiv_of_sig`).
-/
namespace NoCompiler.Rel
open NoCompiler.Typed

def IExpr.shift (k : Nat) (e : IExpr) : IExpr := ⟨e.const, e.terms.map fun t => (t.1, t.2 + k)⟩

def Constr.shift (k : Nat) : Constr → Constr
  | .tt => .tt
  | .ff => .ff
  | .le a b => .le (IExpr.shift k a) (IExpr.shift k b)
  | .eq a b => .eq (IExpr.shift k a) (IExpr.shift k b)
  | .dvd c e => .dvd c (IExpr.shift k e)
  | .and p q => .and (Constr.shift k p) (Constr.shift k q)
  | .or p q => .or (Constr.shift k p) (Constr.shift k q)
  | .not p => .not (Constr.shift k p)

theorem IExpr.eval_shift (ι : Val) (k : Nat) (e : IExpr) :
    (IExpr.shift k e).eval ι = e.eval (fun v => ι (v + k)) := by
  simp [IExpr.shift, IExpr.eval, List.map_map, Function.comp_def]

theorem Constr.eval_shift (ι : Val) (k : Nat) :
    ∀ c : Constr, (Constr.shift k c).eval ι = c.eval (fun v => ι (v + k))
  | .tt | .ff => rfl
  | .le a b | .eq a b => by simp [Constr.shift, Constr.eval, IExpr.eval_shift]
  | .dvd c e => by simp [Constr.shift, Constr.eval, IExpr.eval_shift]
  | .and p q | .or p q => by
    simp [Constr.shift, Constr.eval, Constr.eval_shift ι k p, Constr.eval_shift ι k q]
  | .not p => by simp [Constr.shift, Constr.eval, Constr.eval_shift ι k p]

/-- An unguarded byte capability misses the stack (the `stack` bytes below the entry `sp`, the
    integer variable `j`): it is empty, ends below the stack, or starts at or above `sp`. -/
def sepHyp (n j stack : Nat) (b : BytesCap) : Constr :=
  .or (cLe (IExpr.shift n b.len) (.lit 0))
    (.or (cLe ((IExpr.shift n b.base).add (IExpr.shift n b.len)) ((IExpr.var j).sub (.lit stack)))
      (cLe (.var j) (IExpr.shift n b.base)))

/-- Two byte ranges inside the address space with no common byte: one is empty or one ends
    before the other starts. -/
theorem bytes_disjoint (B1 L1 B2 L2 : Int) (h1 : 0 ≤ B1) (h1' : B1 + L1 ≤ 2 ^ 64) (h2 : 0 ≤ B2)
    (h2' : B2 + L2 ≤ 2 ^ 64)
    (H : ∀ x : Word, (x - BitVec.ofInt 64 B1).toNat < L1.toNat →
      ¬ (x - BitVec.ofInt 64 B2).toNat < L2.toNat) :
    L1 ≤ 0 ∨ L2 ≤ 0 ∨ B1 + L1 ≤ B2 ∨ B2 + L2 ≤ B1 := by
  apply Classical.byContradiction; intro hc
  simp only [not_or, Int.not_le] at hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  let y : Nat := max B1.toNat B2.toNat
  have hy : y < 2 ^ 64 := by simp only [y]; omega
  have e1 : (BitVec.ofInt 64 B1).toNat = B1.toNat := by rw [BitVec.toNat_ofInt]; omega
  have e2 : (BitVec.ofInt 64 B2).toNat = B2.toNat := by rw [BitVec.toNat_ofInt]; omega
  apply H (BitVec.ofNat 64 y)
  · rw [BitVec.toNat_sub, e1, BitVec.toNat_ofNat]; simp only [y]; omega
  · rw [BitVec.toNat_sub, e2, BitVec.toNat_ofNat]; simp only [y]; omega

/-- The constraint that two byte ranges are disjoint (as `bytes_disjoint` concludes). -/
def disjC (n : Nat) (b d : BytesCap) : Constr :=
  .or (cLe (IExpr.shift n b.len) (.lit 0)) (.or (cLe (IExpr.shift n d.len) (.lit 0))
    (.or (cLe ((IExpr.shift n b.base).add (IExpr.shift n b.len)) (IExpr.shift n d.base))
      (cLe ((IExpr.shift n d.base).add (IExpr.shift n d.len)) (IExpr.shift n b.base))))

/-- The unguarded byte capabilities of a list. -/
def bytesOf : Cap → Option BytesCap
  | ⟨.tt, .bytes b⟩ => some b
  | _ => none

theorem bytesOf_some {c : Cap} {b : BytesCap} (h : bytesOf c = some b) :
    c.guard = .tt ∧ c.kind = .bytes b := by
  unfold bytesOf at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- What the signature says, as constraints: the entry constraint, the in-registers (for the
    registers the encoding has as atoms), the bounds of unguarded byte capabilities, and that
    they miss the stack (when the encoding has `sp` as an atom). -/
def sigHyps0 (σ : Sig) (K : Tables) : List Constr :=
  let n := K.size
  let regs := σ.inRegs.filterMap fun (r, e) =>
    (K.A.idxOf? (Tm.var r.val)).map fun j => cDvd ((IExpr.var j).sub (IExpr.shift n e))
  let caps := σ.entryCaps.flatMap fun c =>
    match c.guard, c.kind with
    | .tt, .bytes b =>
      [cLe (.lit 0) (IExpr.shift n b.base), cLe (.lit 0) (IExpr.shift n b.len),
        cLe ((IExpr.shift n b.base).add (IExpr.shift n b.len)) (.lit two64)] ++
      (if 0 < σ.stack then ((K.A.idxOf? (Tm.var 2)).map fun j => sepHyp n j σ.stack b).toList else [])
    | _, _ => []
  -- the stack fits below sp
  let spOk := ((K.A.idxOf? (Tm.var 2)).map fun j => cLe (.lit σ.stack) (.var j)).toList
  Constr.shift n σ.pre :: (regs ++ caps ++ spOk)

/-- A writable capability of the signature meets no other one (`Separated`). -/
def sigSepH (σ : Sig) (K : Tables) : List Constr :=
  let n := K.size
  -- a writable capability meets no other one
  let cs := σ.entryCaps
  let seps := (List.range cs.length).flatMap fun i => (List.range cs.length).filterMap fun j =>
    match cs[i]?, cs[j]? with
    | some c, some d =>
      if i ≠ j ∧ c.exclusive = true then
        match bytesOf c, bytesOf d with
        | some b, some b' => some (disjC n b b')
        | _, _ => none
      else none
    | _, _ => none
  seps

def sigHyps (σ : Sig) (K : Tables) : List Constr := sigHyps0 σ K ++ sigSepH σ K

/-- A true literal that makes `sp` an atom of the encoding (so the signature's stack facts apply). -/
def spLit : Tm × Bool := (.br .beq (.var 2) (.var 2), true)

/-- The signature entails fact `f` (a condition on the entry registers). -/
def sigEntails (σ : Sig) (f : Tm) : Bool :=
  let l := litOf (norm f)
  let L := [(l.1, !l.2), spLit]
  let K := tables L
  Query.decide ⟨ranges K ++ exts K ++ L.flatMap (fun q => encF K q.1 q.2) ++ sigHyps σ K, .ff⟩

def sigPreOk (σ : Sig) (fs : List Tm) : Bool := fs.all (sigEntails σ)

theorem ival_shift (ρ : Env) (K : Tables) (ι : Val) :
    (fun v => ival ρ K ι (v + (K.size))) = ι := by
  funext v
  unfold ival
  have hs : K.size = K.A.length + 2 * K.T.length + K.A.length := rfl
  have hA : K.A.length ≤ K.size := by rw [hs]; omega
  have hB : K.base ≤ K.size := by unfold Tables.base; rw [hs]; omega
  have h1 : ¬ (v + K.size < K.A.length) := Nat.not_lt.2 (Nat.le_trans hA (Nat.le_add_left _ _))
  have h2 : ¬ (v + K.size < K.base) := Nat.not_lt.2 (Nat.le_trans hB (Nat.le_add_left _ _))
  have h3 : ¬ (v + K.size < K.size) := Nat.not_lt.2 (Nat.le_add_left _ _)
  simp only [h1, if_false, h2, h3, Nat.add_sub_cancel]

theorem sep_of_disjoint (B L : Int) (K : Nat) (sp : Word) (hK : 0 < K) (hKS : K ≤ sp.toNat)
    (hB : 0 ≤ B) (hBL : B + L ≤ 2 ^ 64)
    (H : ∀ x : Word, (x - BitVec.ofInt 64 B).toNat < L.toNat →
      ¬ (x - (sp - BitVec.ofNat 64 K)).toNat < K) :
    L ≤ 0 ∨ B + L ≤ (sp.toNat : Int) - K ∨ (sp.toNat : Int) ≤ B := by
  apply Classical.byContradiction; intro hc
  simp only [not_or, Int.not_le] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  have hsp := sp.isLt
  let y : Nat := max B.toNat (sp.toNat - K)
  have hy : y < 2 ^ 64 := by simp only [y]; omega
  apply H (BitVec.ofNat 64 y)
  · have e : (BitVec.ofInt 64 B).toNat = B.toNat := by
      rw [BitVec.toNat_ofInt]; omega
    rw [BitVec.toNat_sub, e, BitVec.toNat_ofNat]; simp only [y]; omega
  · rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [y]; omega

theorem sigHyps0_holds {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig} (K : Tables)
    (hp : σ.Pre T ι F s) : ∀ p ∈ sigHyps0 σ K, p.holds (ival (entryEnv s) K ι) := by
  obtain ⟨hregs, hpre, hcaps, _, hst, hK⟩ := hp
  have hsh : ∀ c : Constr, (Constr.shift (K.size) c).holds
      (ival (entryEnv s) K ι) ↔ c.holds ι := by
    intro c; unfold Constr.holds; rw [Constr.eval_shift, ival_shift]
  have hsE : ∀ e : IExpr, (IExpr.shift (K.size) e).eval
      (ival (entryEnv s) K ι) = e.eval ι := by
    intro e; rw [IExpr.eval_shift, ival_shift]
  intro p hp
  simp only [sigHyps0, List.mem_cons, List.mem_append, List.mem_filterMap, List.mem_flatMap] at hp
  rcases hp with rfl | (⟨⟨r, e⟩, hre, hpe⟩ | ⟨c, hc, hpc⟩) | hsp
  rotate_left 3
  · cases hj : K.A.idxOf? (Tm.var 2) with
    | none => simp [hj] at hsp
    | some j =>
      simp only [hj, Option.map_some, Option.toList_some, List.mem_singleton] at hsp
      subst hsp
      have hv : ival (entryEnv s) K ι j = ((s.reg Reg.sp).toNat : Int) := by
        simp only [ival, idx_lt hj, if_true, idx_get hj, Tm.W_var, entryEnv, regN]; rfl
      rw [le_ev, IExpr.eval_lit, IExpr.eval_var, hv]; exact_mod_cast hK
  · exact (hsh _).2 hpre
  · cases hj : K.A.idxOf? (Tm.var r.val) with
    | none => rw [hj] at hpe; cases hpe
    | some j =>
      rw [hj] at hpe; cases hpe
      have hv : ival (entryEnv s) K ι j = ((s.reg r).toNat : Int) := by
        simp only [ival, idx_lt hj, if_true, idx_get hj, Tm.W_var, entryEnv, regN, r.isLt, dif_pos]
      have := hregs (r, e) hre
      unfold HasInt at this
      rw [dvd_ev, IExpr.eval_sub, IExpr.eval_var, hv, hsE]
      unfold two64; dsimp only at this ⊢; omega
  · have hv := hcaps c hc
    revert hpc
    split
    · rename_i b hg hk
      intro hpc
      have := hv (by rw [Constr.holds, hg]; rfl)
      rw [hk] at this
      obtain ⟨h1, h2, h3, _⟩ := this
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
      rcases hpc with (rfl | rfl | rfl) | hpc
      · rw [le_ev, IExpr.eval_lit, hsE]; exact h1
      · rw [le_ev, IExpr.eval_lit, hsE]; exact h2
      · rw [le_ev, IExpr.eval_add, IExpr.eval_lit, hsE, hsE]; unfold two64; exact h3
      · split at hpc
        · rename_i hpos
          cases hj : K.A.idxOf? (Tm.var 2) with
          | none => simp [hj] at hpc
          | some j =>
            simp only [hj, Option.map_some, Option.toList_some, List.mem_singleton] at hpc
            subst hpc
            have hv : ival (entryEnv s) K ι j = ((s.reg Reg.sp).toNat : Int) := by
              simp only [ival, idx_lt hj, if_true, idx_get hj, Tm.W_var, entryEnv, regN]; rfl
            have hsep := sep_of_disjoint _ _ σ.stack (s.reg Reg.sp) hpos hK h1 h3 (by
              intro x hx hxs
              apply hst c hc x _ hxs
              refine ⟨b.region ι, ?_, hx⟩
              simp [Cap.regions, hg, hk, Constr.eval])
            unfold sepHyp Constr.holds
            simp only [Constr.eval, Bool.or_eq_true]
            rw [← Constr.holds, ← Constr.holds, ← Constr.holds, le_ev, le_ev, le_ev]
            simp only [IExpr.eval_add, IExpr.eval_sub, IExpr.eval_lit, IExpr.eval_var, hsE, hv]
            omega
        · simp at hpc
    · intro hpc; simp at hpc

theorem sigSepH_holds {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig} (K : Tables)
    (hp : σ.Pre T ι F s) : ∀ p ∈ sigSepH σ K, p.holds (ival (entryEnv s) K ι) := by
  obtain ⟨_, _, hcaps, hsep, _, _⟩ := hp
  have hsE : ∀ e : IExpr, (IExpr.shift (K.size) e).eval
      (ival (entryEnv s) K ι) = e.eval ι := by
    intro e; rw [IExpr.eval_shift, ival_shift]
  intro p hp
  simp only [sigSepH, List.mem_flatMap, List.mem_filterMap, List.mem_range] at hp
  obtain ⟨i, hi, j, hj, hpd⟩ := hp
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hpd
  simp only at hpd
  split at hpd
  · rename_i hcd
    cases hb : bytesOf σ.entryCaps[i] with
    | none => rw [hb] at hpd; cases hpd
    | some b =>
      cases hb' : bytesOf σ.entryCaps[j] with
      | none => rw [hb, hb'] at hpd; cases hpd
      | some b' =>
        rw [hb, hb'] at hpd; cases hpd
        obtain ⟨hg, hk⟩ := bytesOf_some hb
        obtain ⟨hg', hk'⟩ := bytesOf_some hb'
        have vc := hcaps _ (List.getElem_mem hi)
        have vd := hcaps _ (List.getElem_mem hj)
        unfold Cap.valid at vc vd
        have vc' := vc (by rw [Constr.holds, hg]; rfl)
        have vd' := vd (by rw [Constr.holds, hg']; rfl)
        rw [hk] at vc'; rw [hk'] at vd'
        obtain ⟨c1, c2, c3, _⟩ := vc'
        obtain ⟨d1, d2, d3, _⟩ := vd'
        have hdis := bytes_disjoint _ _ _ _ c1 c3 d1 d3 (by
          intro x hx hx'
          apply hsep i j hi hj hcd.1 hcd.2 x
          · exact ⟨b.region ι, by simp [Cap.regions, hg, hk, Constr.eval], hx⟩
          · exact ⟨b'.region ι, by simp [Cap.regions, hg', hk', Constr.eval], hx'⟩)
        unfold disjC Constr.holds
        simp only [Constr.eval, Bool.or_eq_true]
        rw [← Constr.holds, ← Constr.holds, ← Constr.holds, ← Constr.holds, le_ev, le_ev, le_ev,
          le_ev]
        simp only [IExpr.eval_add, IExpr.eval_lit, hsE]
        omega
  · cases hpd

theorem sigHyps_holds {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig} (K : Tables)
    (hp : σ.Pre T ι F s) : ∀ p ∈ sigHyps σ K, p.holds (ival (entryEnv s) K ι) := by
  intro p h
  rcases List.mem_append.1 h with h | h
  · exact sigHyps0_holds K hp p h
  · exact sigSepH_holds K hp p h

theorem sigEntails_sound {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig} {f : Tm}
    (h : sigEntails σ f = true) (hp : σ.Pre T ι F s) : f.B (entryEnv s) = true := by
  unfold sigEntails at h
  apply Classical.byContradiction; intro hf
  have hl := litOf_B (entryEnv s) (norm f)
  rw [norm_B] at hl
  have := Query.decide_sound h (ival (entryEnv s) (tables [((litOf (norm f)).1, !(litOf (norm f)).2), spLit]) ι)
    (by
      intro p hp'
      rcases List.mem_append.1 hp' with hp' | hp'
      · rcases List.mem_append.1 hp' with hp' | hp'
        · rcases List.mem_append.1 hp' with hp' | hp'
          · exact ranges_holds _ _ p hp'
          · exact exts_holds _ _ p hp'
        · obtain ⟨q, hq, hp'⟩ := List.mem_flatMap.1 hp'
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · refine encF_holds _ _ _ _ ?_ p hp'
            simp only; revert hl hf; cases f.B (entryEnv s) <;> cases (litOf (norm f)).1.B (entryEnv s) <;>
              cases (litOf (norm f)).2 <;> simp
          · exact encF_holds _ _ _ _ (by simp [spLit, evalBr]) p hp'
      · exact sigHyps_holds _ hp p hp')
  simp [Constr.holds, Constr.eval] at this

theorem sigPre_sound {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig} {X : Cert}
    (h : sigPreOk σ X.pre = true) (hp : σ.Pre T ι F s) : X.Pre s :=
  fun f hf => sigEntails_sound (List.all_eq_true.1 h f hf) hp

/-- Each fact is entailed by one of the two signatures (both hold of the same entry state). -/
def sigPreOk2 (σL σR : Sig) (fs : List Tm) : Bool := fs.all fun f => sigEntails σL f || sigEntails σR f

theorem sigPre2_sound {T : TokEnv} {ι ι' : Val} {F F' : TokFp} {s : State} {σL σR : Sig} {X : Cert}
    {eR : Word} (h : sigPreOk2 σL σR X.pre = true) (hpL : σL.Pre T ι F s)
    (hpR : σR.Pre T ι' F' (s.setPc eR)) : X.Pre s := by
  intro f hf
  have := List.all_eq_true.1 h f hf
  rcases Bool.or_eq_true_iff.1 this with h1 | h1
  · exact sigEntails_sound h1 hpL
  · have := sigEntails_sound h1 hpR
    exact this

/-! ## The right signature asks no more than the left one -/

/-- The right function's entry conditions follow from the left one's, with the same valuation
    and footprints: its in-registers are among the left one's, its capabilities are the same, its
    stack is not larger, and its constraint follows from the left one's. (`Sig.Pre` does not
    read the pc, so this holds at the right entry as well.) -/
def sigWeaker (σL σR : Sig) : Bool :=
  σR.inRegs.all (σL.inRegs.contains ·) && σR.entryCaps == σL.entryCaps &&
    decide (σR.stack ≤ σL.stack) && Query.decide ⟨[σL.pre], σR.pre⟩

theorem stackRegion_mono {s : State} {n m : Nat} (h : n ≤ m) (hm : m ≤ (s.reg Reg.sp).toNat)
    {x : Word} (hx : (Spec.stackRegion s n).mem x) : (Spec.stackRegion s m).mem x := by
  simp only [Spec.stackRegion, Region.mem] at *
  have hm' : m < 2 ^ 64 := by have := (s.reg Reg.sp).isLt; omega
  have e : x - (s.reg Reg.sp - BitVec.ofNat 64 m) =
      (x - (s.reg Reg.sp - BitVec.ofNat 64 n)) + BitVec.ofNat 64 (m - n) := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) h |>.symm] <;> try omega
    · bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := m - n) (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem sigWeaker_sound {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σL σR : Sig}
    (h : sigWeaker σL σR = true) (hp : σL.Pre T ι F s) (pc : Word) : σR.Pre T ι F (s.setPc pc) := by
  simp only [sigWeaker, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr, hc⟩, hs⟩, hq⟩ := h
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq'
    have hm : q ∈ σL.inRegs := by simpa using hr q hq'
    simpa using p1 q hm
  · exact Query.decide_sound hq ι (by simpa using p2)
  · rw [hc]; simpa using p3
  · rw [hc]; exact p4
  · rw [hc]; intro c hcm x hx hst
    exact p5 c hcm x hx (stackRegion_mono hs p6 (by simpa [Spec.stackRegion] using hst))
  · simp; omega

/-- **Total equivalence of two typed functions.** Both meet their signatures (the type checker's
    theorem), the relational checker accepts the certificate, and the signatures entail the
    certificate's entry facts. Then from every state the left signature admits (and the right
    one, at its entry), both runs finish, both meet their signatures, and their results are
    observably equal. -/
theorem equiv_of_sig {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : TokEnv} {σL σR : Sig}
    {X : Cert} (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (hck : check cL DL eL cR DR eR X = true) (hpre : sigPreOk2 σL σR X.pre = true)
    (hu : X.noUni = true)
    (s : State) (a : Val × TokFp) (b : Val × TokFp) (heL : Entry DL eL s)
    (hpL : σL.Pre T a.1 a.2 s) (heR : Entry DR eR (s.setPc eR)) (hpR : σR.Pre T b.1 b.2 (s.setPc eR)) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPc eR) sR) ∧
    (∀ sL, Run cL DL s sL → (σL.spec T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPc eR) sR → (σR.spec T).Done b (s.setPc eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPc eR) sR → X.obs.Eq s sL sR) :=
  equiv_of_meets hL hR (check_sound hck hu) s a b heL hpL heR hpR (sigPre2_sound hpre hpL hpR)

/-- **Total equivalence on the left function's inputs.** When the right signature asks no more
    than the left one (`sigWeaker`), every state the left signature admits is covered: the
    equivalence does not silently assume a stronger precondition of the rewritten function. -/
theorem equiv_of_sig_left {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : TokEnv} {σL σR : Sig}
    {X : Cert} (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (hck : check cL DL eL cR DR eR X = true) (hpre : sigPreOk2 σL σR X.pre = true)
    (hw : sigWeaker σL σR = true) (hu : X.noUni = true)
    (s : State) (a : Val × TokFp) (heL : Entry DL eL s) (hpL : σL.Pre T a.1 a.2 s)
    (heR : Entry DR eR (s.setPc eR)) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPc eR) sR) ∧
    (∀ sL, Run cL DL s sL → (σL.spec T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPc eR) sR → (σR.spec T).Done a (s.setPc eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPc eR) sR → X.obs.Eq s sL sR) :=
  equiv_of_sig hL hR hck hpre hu s a a heL hpL heR (sigWeaker_sound hw hpL eR)

end NoCompiler.Rel
