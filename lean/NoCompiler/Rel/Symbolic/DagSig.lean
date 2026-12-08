import NoCompiler.Rel.Checker.SigPre
import NoCompiler.Rel.Symbolic.DagSound
import NoCompiler.Rel.Symbolic.DagNRun
import NoCompiler.Typed.Checker.Soundness

/-!
# From a typed signature to the shared-graph checkers' regions

The shared-graph checkers (`dag_sound`, `dagN_sound`) take as precondition that their regions
are disjoint where it matters (`RegionsOk`): each region is a register's entry value plus an
offset, and a pair with a writable member must not overlap. This file derives that precondition
from a function's typed signature: when every region lies inside one of the signature's
unguarded byte capabilities or inside its stack, and every pair with a writable member comes from
two capabilities of which one is exclusive, or from a capability and the stack, then the
signature's entry condition `σ.Pre` implies `RegionsOk`. The check is a Boolean
(`sigRegionsOk`), so the bridge composes with the checkers' theorems.
-/

namespace NoCompiler.Rel.DagSig
open NoCompiler.Typed
open NoCompiler.Rel.Dag (inRegion RegionsOk DagCert dagCheck dag_sound)
open NoCompiler.Rel.DagN (DagCertN dagCheckN dagN_sound PreN InputsOk Inputs Rule)

/-- The bytes `[off, off + len)` from register `g.1` lie inside byte capability `b`: its base is
    that register's in-register expression, and its length is a literal at least `off + len`. -/
def capFor (σ : Sig) (g : Dag.Region) (b : BytesCap) : Bool :=
  (σ.inRegs.any fun (r, e) => r.val == g.1 && e == b.base) &&
    b.len.terms.isEmpty && decide ((g.2.1.toNat + g.2.2.1 : Int) ≤ b.len.const)

/-- The region is the top `z` bytes of the signature's stack: `sp − z` for `z` bytes. -/
def isStack (σ : Sig) (g : Dag.Region) : Bool :=
  g.1 == 2 && g.2.1 == 0 - BitVec.ofNat 64 g.2.2.1 && decide (g.2.2.1 ≤ σ.stack)

/-- Where a region lies: `some none` for the stack, `some (some k)` for capability `k`. -/
def srcOf (σ : Sig) (g : Dag.Region) : Option (Option Nat) :=
  if isStack σ g then some none else
    ((List.range σ.entryCaps.length).find? fun k =>
      match σ.entryCaps[k]? with
      | some c => match bytesOf c with
        | some b => capFor σ g b
        | none => false
      | none => false).map some

/-- Two sources whose regions the signature keeps apart. -/
def apart (σ : Sig) : Option Nat → Option Nat → Bool
  | some k, some k' => k != k' &&
      ((σ.entryCaps[k]?.map Cap.exclusive).getD false || (σ.entryCaps[k']?.map Cap.exclusive).getD false)
  | some _, none | none, some _ => true
  | none, none => false

/-- Every region has a source, and every pair with a writable member is kept apart. -/
def sigRegionsOk (σ : Sig) (R : List Dag.Region) : Bool :=
  (List.range R.length).all fun i => (List.range R.length).all fun j =>
    match R[i]?, R[j]? with
    | some g, some h =>
      i == j || !(g.2.2.2 || h.2.2.2) ||
        match srcOf σ g, srcOf σ h with
        | some a, some b => apart σ a b
        | _, _ => false
    | _, _ => false

/-! ## Soundness -/

set_option maxHeartbeats 2000000 in
theorem in_cap_bv (x B off : Word) (len L : Nat) (hx : (x - (B + off)).toNat < len)
    (hL : off.toNat + len ≤ L) : (x - B).toNat < L := by
  have : x - B = (x - (B + off)) + off := by bv_omega
  rw [this, BitVec.toNat_add]
  have h1 := (x - (B + off)).isLt
  have h2 := off.isLt
  omega

set_option maxHeartbeats 2000000 in
theorem in_stack_bv (x sp : Word) (z S : Nat) (hx : (x - (sp + (0 - BitVec.ofNat 64 z))).toNat < z)
    (hz : z ≤ S) (hS : S ≤ sp.toNat) : (x - (sp - BitVec.ofNat 64 S)).toNat < S := by
  have hS64 : S < 2 ^ 64 := Nat.lt_of_le_of_lt hS sp.isLt
  have hz64 : z < 2 ^ 64 := by omega
  have e : x - (sp - BitVec.ofNat 64 S) = (x - (sp + (0 - BitVec.ofNat 64 z))) + BitVec.ofNat 64 (S - z) := by
    have : BitVec.ofNat 64 S = BitVec.ofNat 64 z + BitVec.ofNat 64 (S - z) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [this]; bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := (x - (sp + (0 - BitVec.ofNat 64 z))).isLt
  omega

theorem bytes_fp {ι : Val} {F : TokFp} {c : Cap} {b : BytesCap} (hb : bytesOf c = some b) {x : Word}
    (hx : (b.region ι).mem x) : c.fp ι F x := by
  obtain ⟨hg, hk⟩ := bytesOf_some hb
  refine ⟨b.region ι, ?_, hx⟩
  simp [Cap.regions, hg, hk, Constr.eval]

/-- A region inside capability `b` (by `capFor`) is inside its footprint. -/
theorem capFor_mem {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig} {c : Cap}
    {b : BytesCap} (hp : σ.Pre T ι F s) (hc : c ∈ σ.entryCaps) (hb : bytesOf c = some b)
    {g : Dag.Region} (h : capFor σ g b = true) {x : Word} (hx : inRegion s g x) : c.fp ι F x := by
  obtain ⟨hregs, _, hcaps, _, _, _⟩ := hp
  simp only [capFor, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨r, e⟩, hre, hr, he⟩, hlen⟩, hL⟩ := h
  obtain ⟨hg, hk⟩ := bytesOf_some hb
  have hv := hcaps c hc (by rw [Constr.holds, hg]; rfl)
  rw [hk] at hv
  obtain ⟨h0, _, hend, _⟩ := hv
  have hval : b.len.eval ι = b.len.const := by simp [IExpr.eval, hlen]
  have hint := hregs (r, e) hre
  unfold HasInt at hint
  simp only at hr he hint
  subst he
  apply bytes_fp hb
  unfold Shared.Region.mem BytesCap.region
  simp only
  -- the capability's base is the register's entry value
  have hbase : BitVec.ofInt 64 (b.base.eval ι) = s.reg r := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]
    have := (s.reg r).isLt
    omega
  have hreg : regN s g.1 = s.reg r := by
    unfold regN; rw [← hr]; simp [r.isLt]
  unfold inRegion at hx
  rw [hreg] at hx
  rw [hbase, hval]
  have := in_cap_bv x (s.reg r) g.2.1 g.2.2.1 (b.len.const).toNat hx (by omega)
  exact this

theorem isStack_mem {s : State} {σ : Sig} {g : Dag.Region} (h : isStack σ g = true)
    (hS : σ.stack ≤ (s.reg Reg.sp).toNat) {x : Word} (hx : inRegion s g x) :
    (Spec.stackRegion s σ.stack).mem x := by
  simp only [isStack, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold inRegion at hx
  have hreg : regN s g.1 = s.reg Reg.sp := by rw [h1]; rfl
  rw [hreg, h2] at hx
  unfold Spec.stackRegion Shared.Region.mem
  exact in_stack_bv x (s.reg Reg.sp) g.2.2.1 σ.stack hx h3 hS

theorem srcOf_stack {σ : Sig} {g : Dag.Region} (h : srcOf σ g = some none) : isStack σ g = true := by
  unfold srcOf at h
  split at h
  · assumption
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    cases h

theorem srcOf_cap {σ : Sig} {g : Dag.Region} {k : Nat} (h : srcOf σ g = some (some k)) :
    ∃ hk : k < σ.entryCaps.length, ∃ b, bytesOf σ.entryCaps[k] = some b ∧ capFor σ g b = true := by
  unfold srcOf at h
  split at h
  · cases h
  · simp only [Option.map_eq_some_iff, Option.some.injEq] at h
    obtain ⟨k', hf, rfl⟩ := h
    obtain ⟨hp, hlt⟩ := List.find?_some hf, List.mem_range.1 (List.mem_of_find?_eq_some hf)
    refine ⟨hlt, ?_⟩
    rw [List.getElem?_eq_getElem hlt] at hp
    simp only at hp
    cases hb : bytesOf σ.entryCaps[k'] with
    | none => rw [hb] at hp; cases hp
    | some b => rw [hb] at hp; exact ⟨b, rfl, hp⟩

/-- A region with a source is inside that source's footprint. -/
theorem src_mem {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig} (hp : σ.Pre T ι F s)
    {g : Dag.Region} {x : Word} (hx : inRegion s g x) :
    ∀ {a : Option Nat}, srcOf σ g = some a →
      match a with
      | none => (Spec.stackRegion s σ.stack).mem x
      | some k => ∃ hk : k < σ.entryCaps.length, σ.entryCaps[k].fp ι F x
  | none, h => isStack_mem (srcOf_stack h) hp.2.2.2.2.2 hx
  | some k, h => by
    obtain ⟨hk, b, hb, hc⟩ := srcOf_cap h
    exact ⟨hk, capFor_mem hp (List.getElem_mem hk) hb hc hx⟩

/-- **The bridge**: a signature's entry condition gives the shared-graph checkers' region
    precondition, for regions that `sigRegionsOk` places inside its capabilities and stack. -/
theorem sigRegions_ok {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig} {R : List Dag.Region}
    (h : sigRegionsOk σ R = true) (hp : σ.Pre T ι F s) : RegionsOk R s := by
  intro i j hi hj hne hwr x hxi hxj
  have hpair := List.all_eq_true.1 (List.all_eq_true.1 h i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hpair
  simp only at hpair
  have hne' : (i == j) = false := by simp [hne]
  rw [hne', hwr] at hpair
  simp only [Bool.not_true, Bool.false_or] at hpair
  have hsep := hp.2.2.2.1
  have hst := hp.2.2.2.2.1
  revert hpair
  cases ha : srcOf σ R[i] with
  | none => intro h; cases h
  | some a =>
    cases hb : srcOf σ R[j] with
    | none => intro h; cases h
    | some b =>
      intro hab
      have mi := src_mem hp hxi ha
      have mj := src_mem hp hxj hb
      cases a with
      | none =>
        cases b with
        | none => cases hab
        | some k' =>
          obtain ⟨hk', fj⟩ := mj
          exact hst _ (List.getElem_mem hk') x fj mi
      | some k =>
        obtain ⟨hk, fi⟩ := mi
        cases b with
        | none => exact hst _ (List.getElem_mem hk) x fi mj
        | some k' =>
          obtain ⟨hk', fj⟩ := mj
          simp only [apart, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true,
            List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.map_some,
            Option.getD_some] at hab
          obtain ⟨hkk, hex | hex⟩ := hab
          · exact hsep k k' hk hk' hkk hex x fi fj
          · exact hsep k' k hk' hk (Ne.symm hkk) hex x fj fi

/-! ## Input bounds from the signature's fields -/

/-- Input bound `e = (r, k, bound)` (the word at `entry r + k` is at most `bound`) follows from the
    signature: the word is a field `int(ty)` of a capability based at `r`, and the signature's
    constraint implies `0 ≤ ty ≤ bound` (decided by the Presburger procedure). -/
def sigInputOk (σ : Sig) (e : Nat × Word × Nat) : Bool :=
  σ.entryCaps.any fun c =>
    match bytesOf c with
    | some b =>
      (σ.inRegs.any fun (r, x) => r.val == e.1 && x == b.base) &&
        b.fields.any fun f => !f.byte && !f.w4 && f.off == e.2.1.toNat &&
          Query.decide ⟨[σ.pre, .not (.and (cLe (.lit 0) f.ty) (cLe f.ty (.lit e.2.2)))], .ff⟩
    | none => false

theorem sigInput_ok {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig}
    {e : Nat × Word × Nat} (h : sigInputOk σ e = true) (hp : σ.Pre T ι F s) :
    (loadVal .ld s.mem (regN s e.1 + e.2.1)).toNat ≤ e.2.2 := by
  obtain ⟨hregs, hpre, hcaps, _, _, _⟩ := hp
  simp only [sigInputOk, List.any_eq_true] at h
  obtain ⟨c, hc, hcb⟩ := h
  cases hb : bytesOf c with
  | none => rw [hb] at hcb; cases hcb
  | some b =>
    rw [hb] at hcb
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcb
    obtain ⟨⟨⟨r, x⟩, hrx, hr, hx⟩, f, hf, ⟨⟨hbyte, hw4⟩, hoff⟩, hdec⟩ := hcb
    simp only at hr hx
    obtain ⟨hg, hk⟩ := bytesOf_some hb
    have hv := hcaps c hc (by rw [Constr.holds, hg]; rfl)
    rw [hk] at hv
    obtain ⟨_, _, _, hfs, _⟩ := hv
    have hfh := hfs f hf
    unfold Cap.Field.holds at hfh
    simp only [hbyte, hw4, Bool.false_eq_true, ↓reduceIte] at hfh
    obtain ⟨_, _, hint⟩ := hfh
    -- the bound, from the signature's constraint
    have hbd : 0 ≤ f.ty.eval ι ∧ f.ty.eval ι ≤ (e.2.2 : Int) := by
      apply Classical.byContradiction; intro hn
      have := Query.decide_sound hdec ι (by
        intro p hp'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl
        · exact hpre
        · rw [not_ev, and_ev, le_ev, le_ev]; simpa using hn)
      simp [Constr.holds, Constr.eval] at this
    -- the field's address is the input's
    have hreg := hregs (r, x) hrx
    unfold HasInt at hreg
    simp only at hreg
    subst hx
    have hrN : regN s e.1 = s.reg r := by unfold regN; rw [← hr]; simp [r.isLt]
    have haddr : BitVec.ofInt 64 (b.base.eval ι + (f.off : Int)) = regN s e.1 + e.2.1 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, BitVec.toNat_add, hrN]
      have := (s.reg r).isLt
      have := e.2.1.isLt
      omega
    unfold HasInt at hint
    rw [show loadVal .ld s.mem (regN s e.1 + e.2.1) = read64 s.mem (regN s e.1 + e.2.1) from rfl,
      ← haddr]
    have := (read64 s.mem (BitVec.ofInt 64 (b.base.eval ι + (f.off : Int)))).isLt
    omega

theorem sigInputs_ok {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig} {B : Inputs}
    (h : B.all (sigInputOk σ) = true) (hp : σ.Pre T ι F s) : InputsOk B s :=
  fun e he => sigInput_ok (List.all_eq_true.1 h e he) hp

/-! ## Safe and equivalent: the shared-graph checkers with two type checks -/

/-- **The straight-line checker under the signatures.** Both functions meet their signatures
    (the type checker's theorem), the shared-graph check accepts, and its regions follow from
    the left signature: then both runs exist and finish, meet their signatures (memory safety),
    and agree on the observation. -/
theorem dag_equiv_of_sig {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : TokEnv} {σL σR : Sig}
    {C : DagCert} (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (hck : dagCheck cL DL eL cR DR eR C = true) (hreg : sigRegionsOk σL C.regions = true)
    (s : State) (a : Val × TokFp) (b : Val × TokFp) (heL : Entry DL eL s)
    (hpL : σL.Pre T a.1 a.2 s) (heR : Entry DR eR (s.setPc eR)) (hpR : σR.Pre T b.1 b.2 (s.setPc eR)) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPc eR) sR) ∧
    (∀ sL, Run cL DL s sL → (σL.spec T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPc eR) sR → (σR.spec T).Done b (s.setPc eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPc eR) sR → (⟨C.outs, C.zone⟩ : Obs).Eq s sL sR) :=
  equiv_of_meets hL hR (dag_sound hck) s a b heL hpL heR hpR (sigRegions_ok hreg hpL)

/-- **The normalizing checker under the signatures**: as `dag_equiv_of_sig`, with rewrite
    rules (valid) and input bounds that follow from the left signature's fields. -/
theorem dagN_equiv_of_sig {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : TokEnv} {σL σR : Sig}
    {C : DagCertN} (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (hrules : ∀ r ∈ C.rules, r.Valid) (hck : dagCheckN cL DL eL cR DR eR C = true)
    (hreg : sigRegionsOk σL C.regions = true) (hin : C.inputs.all (sigInputOk σL) = true)
    (s : State) (a : Val × TokFp) (b : Val × TokFp) (heL : Entry DL eL s)
    (hpL : σL.Pre T a.1 a.2 s) (heR : Entry DR eR (s.setPc eR)) (hpR : σR.Pre T b.1 b.2 (s.setPc eR)) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPc eR) sR) ∧
    (∀ sL, Run cL DL s sL → (σL.spec T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPc eR) sR → (σR.spec T).Done b (s.setPc eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPc eR) sR → (⟨C.outs, C.zone⟩ : Obs).Eq s sL sR) :=
  equiv_of_meets hL hR (dagN_sound hrules hck) s a b heL hpL heR hpR
    ⟨sigRegions_ok hreg hpL, sigInputs_ok hin hpL⟩

/-- As `dagN_equiv_of_sig`, on every input of the left function: the right signature asks no
    more than the left one (`sigWeaker`). -/
theorem dagN_equiv_of_sig_left {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : TokEnv}
    {σL σR : Sig} {C : DagCertN} (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (hrules : ∀ r ∈ C.rules, r.Valid) (hck : dagCheckN cL DL eL cR DR eR C = true)
    (hreg : sigRegionsOk σL C.regions = true) (hin : C.inputs.all (sigInputOk σL) = true)
    (hw : sigWeaker σL σR = true)
    (s : State) (a : Val × TokFp) (heL : Entry DL eL s) (hpL : σL.Pre T a.1 a.2 s)
    (heR : Entry DR eR (s.setPc eR)) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPc eR) sR) ∧
    (∀ sL, Run cL DL s sL → (σL.spec T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPc eR) sR → (σR.spec T).Done a (s.setPc eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPc eR) sR → (⟨C.outs, C.zone⟩ : Obs).Eq s sL sR) :=
  dagN_equiv_of_sig hL hR hrules hck hreg hin s a a heL hpL heR (sigWeaker_sound hw hpL eR)

/-! ## From the type checker's verdicts

The same theorems with the two functions' type checks (`f.check c = true`, leaf functions with
total signatures) in place of `Meets`, as relcheck states them. -/

/-- **Safe and equivalent, straight-line code with rewrite rules.** -/
theorem dagN_equiv_of_typed {cL cR : Code} {fL fR : Fn} {T : TokEnv} {C : DagCertN}
    (hcL : fL.check cL = true) (hcR : fR.check cR = true) (hnL : fL.callees = [])
    (hnR : fR.callees = []) (hpL' : fL.sig.isPartial = false) (hpR' : fR.sig.isPartial = false)
    (hrules : ∀ r ∈ C.rules, r.Valid)
    (hck : dagCheckN cL [(fL.entry, 4 * fL.size)] fL.entry cR [(fR.entry, 4 * fR.size)] fR.entry C = true)
    (hreg : sigRegionsOk fL.sig C.regions = true) (hin : C.inputs.all (sigInputOk fL.sig) = true)
    (s : State) (a b : Val × TokFp) (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s)
    (hpL : fL.sig.Pre T a.1 a.2 s) (heR : Entry [(fR.entry, 4 * fR.size)] fR.entry (s.setPc fR.entry))
    (hpR : fR.sig.Pre T b.1 b.2 (s.setPc fR.entry)) :
    (∃ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL ∧ Run cR [(fR.entry, 4 * fR.size)] (s.setPc fR.entry) sR) ∧
    (∀ sL, Run cL [(fL.entry, 4 * fL.size)] s sL → (fL.sig.spec T).Done a s sL) ∧
    (∀ sR, Run cR [(fR.entry, 4 * fR.size)] (s.setPc fR.entry) sR →
      (fR.sig.spec T).Done b (s.setPc fR.entry) sR) ∧
    (∀ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL → Run cR [(fR.entry, 4 * fR.size)] (s.setPc fR.entry) sR →
      (⟨C.outs, C.zone⟩ : Obs).Eq s sL sR) :=
  dagN_equiv_of_sig (Fn.check_sound_leaf fL cL T hcL hnL hpL') (Fn.check_sound_leaf fR cR T hcR hnR hpR')
    hrules hck hreg hin s a b heL hpL heR hpR

/-- **Safe and equivalent, plain straight-line code.** -/
theorem dag_equiv_of_typed {cL cR : Code} {fL fR : Fn} {T : TokEnv} {C : DagCert}
    (hcL : fL.check cL = true) (hcR : fR.check cR = true) (hnL : fL.callees = [])
    (hnR : fR.callees = []) (hpL' : fL.sig.isPartial = false) (hpR' : fR.sig.isPartial = false)
    (hck : dagCheck cL [(fL.entry, 4 * fL.size)] fL.entry cR [(fR.entry, 4 * fR.size)] fR.entry C = true)
    (hreg : sigRegionsOk fL.sig C.regions = true)
    (s : State) (a b : Val × TokFp) (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s)
    (hpL : fL.sig.Pre T a.1 a.2 s) (heR : Entry [(fR.entry, 4 * fR.size)] fR.entry (s.setPc fR.entry))
    (hpR : fR.sig.Pre T b.1 b.2 (s.setPc fR.entry)) :
    (∃ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL ∧ Run cR [(fR.entry, 4 * fR.size)] (s.setPc fR.entry) sR) ∧
    (∀ sL, Run cL [(fL.entry, 4 * fL.size)] s sL → (fL.sig.spec T).Done a s sL) ∧
    (∀ sR, Run cR [(fR.entry, 4 * fR.size)] (s.setPc fR.entry) sR →
      (fR.sig.spec T).Done b (s.setPc fR.entry) sR) ∧
    (∀ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL → Run cR [(fR.entry, 4 * fR.size)] (s.setPc fR.entry) sR →
      (⟨C.outs, C.zone⟩ : Obs).Eq s sL sR) :=
  dag_equiv_of_sig (Fn.check_sound_leaf fL cL T hcL hnL hpL') (Fn.check_sound_leaf fR cR T hcR hnR hpR')
    hck hreg s a b heL hpL heR hpR

/-- Bind a DAG input window to a typed capability on each side. The
entry signatures identify the pointer registers, and the region pair
supplies bytes at the two independently evaluated bases. -/
theorem pairedReadWindow {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val}
    {s t : State} {bL bR : BytesCap} {r : Reg} {size : Nat}
    (inputL : Sig.RegsHave valL s sigL.inRegs) (inputR : Sig.RegsHave valR t sigR.inRegs)
    (regL : (r, bL.base) ∈ sigL.inRegs) (regR : (r, bR.base) ∈ sigR.inRegs)
    (selectedL : byteCapAt sigL pair.left = some bL) (selectedR : byteCapAt sigR pair.right = some bR)
    (paired : pair.Holds sigL sigR valL valR s.mem t.mem) (within : size ≤ (bL.region valL).size) :
    BytesAgree s.mem t.mem (regN s r.val) (regN t r.val) size := by
  have reg (state : State) : regN state r.val = state.reg r := by
    unfold regN
    simp [r.isLt]
  rw [reg s, reg t]
  exact RegionPair.readWindow selectedL selectedR (inputL _ regL) (inputR _ regR) paired within

end NoCompiler.Rel.DagSig
