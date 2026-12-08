import NoCompiler.Typed.Checker.Soundness.MemStore

/-
Lemma 5 (loads).
-/
namespace NoCompiler.Typed

variable {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val}

/-- A held capability gains a field that holds (under its guard) in the current memory. -/
theorem Inv.addField {S : STy} {s : State} {ι : Val} {F : TokFp} (hI : Inv f T P s0 ι0 S s ι F)
    {c : HCap} (hc : c ∈ S.caps) {b : BytesCap} (hk : c.cap.kind = .bytes b) {fd : Field}
    (hfd : c.cap.guard.eval ι = true → Cap.Field.holds ι s.mem b fd) :
    Inv f T P s0 ι0 { S with caps := S.caps.map fun d =>
      if d.id == c.id then { d with cap := { d.cap with kind := .bytes { b with fields := fd :: b.fields } } }
      else d } s ι F := by
  let upd : HCap → HCap := fun d => if d.id == c.id then
    { d with cap := { d.cap with kind := .bytes { b with fields := fd :: b.fields } } } else d
  have hupd : ∀ d ∈ S.caps, (upd d).id = d.id ∧ (upd d).cap.exclusive = d.cap.exclusive ∧
      (∀ x, (upd d).cap.fp ι F x → d.cap.fp ι F x) := by
    intro d hd
    by_cases hdc : d.id = c.id
    · have : d = c := eq_of_id_eq hI.ids hd hc hdc
      subst this
      simp only [upd, hdc, beq_self_eq_true, ite_true]
      refine ⟨by simp, by simp [Cap.exclusive, hk], fun x => ?_⟩
      simp [Cap.fp, Cap.regions, hk, BytesCap.region]
    · simp [upd, hdc]
  have hr := Generic.Typed.FpRefines.map hupd
  refine ⟨hI.facts, hI.regs, hI.prot, ?_, hI.sep.refine hr, hI.stack.refine hr, hI.perm.refine hr,
    Generic.Typed.nodup_map_ids (fun d hd => (hupd d hd).1) hI.ids, hI.sp, hI.live, hI.depth,
    hI.slots, hI.stackW, hI.spAl, hI.stackLe⟩
  intro d' hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
  by_cases hdc : d.id = c.id
  · have : d = c := eq_of_id_eq hI.ids hd hc hdc
    subst this
    simp only [upd, hdc, beq_self_eq_true, ite_true]
    have hv := hI.valid d hd
    unfold Cap.valid at hv ⊢
    intro hg
    have hv := hv hg
    rw [hk] at hv
    obtain ⟨h0, h1, h2, hf, hu⟩ := hv
    exact ⟨h0, h1, h2, List.forall_mem_cons.2 ⟨hfd hg, hf⟩, by simpa [BytesCap.region] using hu⟩
  · simp only [upd, hdc, beq_iff_eq, ite_false]
    exact hI.valid d hd

/-- `addByte` keeps the invariant when the new byte field holds. -/
theorem Fn.addByte_inv {S : STy} {s : State} {ι : Val} {F : TokFp} (hI : Inv f T P s0 ι0 S s ι F)
    {op : LdOp} {c : HCap} (hc : c ∈ S.caps) {a : IExpr} {x : Var}
    (hfield : ∀ b k, op = .lbu → c.cap.kind = .bytes b → Fn.constOff a b.base = some k →
      Cap.Field.holds ι s.mem b { off := k, ty := .var x, byte := true }) :
    Inv f T P s0 ι0 (Fn.addByte S op c a x) s ι F := by
  unfold Fn.addByte
  split
  · rename_i b hk
    split
    · split
      · rename_i k hko
        exact hI.addField hc hk (fun _ => hfield b k rfl hk hko)
      · exact hI
    · exact hI
  · exact hI

/-- A byte field found by `byteAt` is the byte at the address. -/
theorem byteAt_sound {S : STy} {s : State} {ι : Val} {F : TokFp} (hI : Inv f T P s0 ι0 S s ι F)
    {a t : IExpr} (h : Fn.byteAt S a = some t) {A : Word} (hA : (A.toNat : Int) = a.eval ι) :
    HasInt ι (read8 s.mem A) t := by
  unfold Fn.byteAt at h
  obtain ⟨c, hc, hct⟩ := List.exists_of_findSome?_eq_some h
  split at hct
  · rename_i b hg hk
    cases hko : Fn.constOff a b.base with
    | none => simp [hko] at hct
    | some k =>
      simp only [hko, Option.bind_some, Option.map_eq_some_iff] at hct
      obtain ⟨g, hgf, rfl⟩ := hct
      have hgm := List.mem_of_find?_eq_some hgf
      have hgp := List.find?_some hgf
      simp only [Bool.and_eq_true, beq_iff_eq] at hgp
      have hv := hI.valid c hc
      unfold Cap.valid at hv
      have hv := hv (by rw [hg]; rfl)
      rw [hk] at hv
      obtain ⟨h0, h1, h2, hf, -⟩ := hv
      have hfd := hf g hgm
      unfold Cap.Field.holds at hfd
      rw [if_pos hgp.2] at hfd
      obtain ⟨k1, k2⟩ := hfd
      have hco := constOff_sound hko ι
      have hw : BitVec.ofInt 64 (b.base.eval ι + g.off) = A := by
        apply BitVec.eq_of_toNat_eq
        have := toNat_ofInt_of (a := b.base.eval ι + g.off) (by omega) (by omega)
        omega
      rw [hw] at k2
      unfold HasInt read8
      have hb := (s.mem A).isLt
      simp only [readLE, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), ← k2]
  · cases hct

/-- `constLE` reads the bytes at the address. -/
theorem constLE_sound {S : STy} {s : State} {ι : Val} {F : TokFp} (hI : Inv f T P s0 ι0 S s ι F)
    (n : Nat) {a : IExpr} {v : Nat} (A : Word) (h : Fn.constLE S a n = some v)
    (hA : (A.toNat : Int) = a.eval ι) (hfit : A.toNat + n ≤ 2 ^ 64) : readLE s.mem A n = v := by
  induction n generalizing a v A with
  | zero => simp only [Fn.constLE, Option.some.injEq] at h; subst h; rfl
  | succ n ihn =>
    unfold Fn.constLE at h
    split at h
    · rename_i t ht
      split at h
      · rename_i c hc
        split at h
        · rename_i hb
          cases hr : Fn.constLE S (a.add (.lit 1)) n with
          | none => simp [hr] at h
          | some r =>
            simp only [hr, Option.map_some, Option.some.injEq] at h
            subst h
            have hbyte := byteAt_sound hI ht hA
            have htc : t.eval ι = c := by
              have := congrArg (Lin.eval ι) hc
              rw [IExpr.eval_toLin] at this
              simpa [Lin.eval, Lin.evalT] using this
            have ih : readLE s.mem (A + 1) n = r := by
              cases n with
              | zero => simp only [Fn.constLE, Option.some.injEq] at hr; subst hr; rfl
              | succ k =>
                have hfA : A.toNat + 1 < 2 ^ 64 := by omega
                have hA1 : ((A + 1).toNat : Int) = (a.add (.lit 1)).eval ι := by
                  have h1 : (1 : Word).toNat = 1 := rfl
                  rw [BitVec.toNat_add, h1]
                  simp only [IExpr.eval_add, IExpr.eval_lit]
                  rw [Nat.mod_eq_of_lt hfA]
                  omega
                have hfit1 : (A + 1).toNat + (k + 1) ≤ 2 ^ 64 := by
                  have h1 : (1 : Word).toNat = 1 := rfl
                  rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt hfA]
                  omega
                exact ihn (A + 1) hr hA1 hfit1
            simp only [readLE]
            rw [ih]
            unfold HasInt read8 at hbyte
            have hm := (s.mem A).isLt
            simp only [readLE, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat] at hbyte
            rw [Nat.mod_eq_of_lt (by omega), htc] at hbyte
            omega
        · cases h
      · cases h
    · cases h

/-- A load of the constant bytes `v` has the value `constExt op v`. -/
theorem constLoad_hasInt (ι : Val) (op : LdOp) (m : Word → Byte) (A : Word) (v : Nat)
    (hop1 : op ≠ .lbu) (hop2 : op ≠ .ld) (hr : readLE m A op.width = v) :
    HasInt ι (loadVal op m A) (.lit (Fn.constExt op v)) := by
  have hlt := Shared.readLE_lt m A op.width
  rw [hr] at hlt
  have signed : ∀ k, 0 < k → k ≤ 64 → v < 2 ^ k →
      (BitVec.ofNat k v).toInt = if 2 ^ (k - 1) ≤ v then (v : Int) - 2 ^ k else v := by
    intro k hk0 hk hv
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    split <;> split <;> push_cast <;> omega
  cases op
  case lb =>
    simp only [LdOp.width] at hlt hr
    have e := signed 8 (by decide) (by decide) (by simpa using hlt)
    have h := hasInt_signExtend (by decide) ι (BitVec.ofNat 8 v)
    rw [e] at h
    simp only [loadVal, hr]
    unfold HasInt at h ⊢
    simp only [IExpr.eval_lit, Fn.constExt, LdOp.width] at h ⊢
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow] at h ⊢
    by_cases hc : 128 ≤ v <;> simp only [hc, ↓reduceIte] at h ⊢ <;> omega
  case lh =>
    simp only [LdOp.width] at hlt hr
    have e := signed 16 (by decide) (by decide) (by simpa using hlt)
    have h := hasInt_signExtend (by decide) ι (BitVec.ofNat 16 v)
    rw [e] at h
    simp only [loadVal, hr]
    unfold HasInt at h ⊢
    simp only [IExpr.eval_lit, Fn.constExt, LdOp.width] at h ⊢
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow] at h ⊢
    by_cases hc : 32768 ≤ v <;> simp only [hc, ↓reduceIte] at h ⊢ <;> omega
  case lw =>
    simp only [LdOp.width] at hlt hr
    have e := signed 32 (by decide) (by decide) (by simpa using hlt)
    have h := hasInt_signExtend (by decide) ι (BitVec.ofNat 32 v)
    rw [e] at h
    simp only [loadVal, hr]
    unfold HasInt at h ⊢
    simp only [IExpr.eval_lit, Fn.constExt, LdOp.width] at h ⊢
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow] at h ⊢
    by_cases hc : 2147483648 ≤ v <;> simp only [hc, ↓reduceIte] at h ⊢ <;> omega
  case lhu | lwu =>
    simp only [LdOp.width] at hlt hr
    unfold HasInt
    simp only [loadVal, read16, read32, hr, BitVec.toNat_ofNat, IExpr.eval_lit, Fn.constExt]
    omega
  case lbu => exact absurd rfl hop1
  case ld => exact absurd rfl hop2

/-- `constLoad` reads the bytes at the address. -/
theorem constLoad_sound {S : STy} {s : State} {ι : Val} {F : TokFp} (hI : Inv f T P s0 ι0 S s ι F)
    (n : Nat) {a : IExpr} {v : Nat} (A : Word) (h : Fn.constLoad S a n = some v)
    (hA : (A.toNat : Int) = a.eval ι) (hfit : A.toNat + n ≤ 2 ^ 64) : readLE s.mem A n = v := by
  unfold Fn.constLoad at h
  split at h
  · rename_i v' hv
    cases h
    exact constLE_sound hI n A hv hA hfit
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc
    · rename_i b _ _
      obtain ⟨g, -, hg⟩ := List.exists_of_findSome?_eq_some hc
      split at hg
      · split at hg
        · rename_i v'' hv''
          split at hg
          · rename_i he
            cases hg
            have he := STy.ent_sound he hI.hyps
            simp only [Constr.holds, Constr.eval, decide_eq_true_eq] at he
            exact constLE_sound hI n A hv'' (hA.trans he) hfit
          · cases hg
        · cases hg
      · cases hg
    · cases hc

/-- Lemma 5, at an address `A` with expression `a0`: the access is aligned and readable, and the
    type after the load describes the state after it. -/
theorem Fn.loadE_sound (hprot : ∀ x ∈ f.protectedVars, x < f.fresh) {S S' : STy} {s : State}
    {ι : Val} {F : TokFp} (hI : Inv f T P s0 ι0 S s ι F) {A : Word} {a0 : IExpr}
    (hA0 : HasInt ι A a0) (hm : a0.maxVar ≤ S.maxVar) {op : LdOp} {rd : Reg}
    (hl : f.loadE S op rd a0 = some S') (hrd : rd ≠ 2) (pc : Word) :
    aligned A op.width ∧ P.canRead A op.width ∧
      ∃ ι', (∀ y : Nat, y < f.fresh → ι' y = ι y) ∧
        Inv f T P s0 ι0 S' ((s.setReg rd (loadVal op s.mem A)).setPc pc) ι' F := by
  unfold Fn.loadE at hl
  cases ha : f.addrE S a0 op.width false with
  | none => simp [ha] at hl
  | some r =>
    obtain ⟨S1, a, c⟩ := r
    simp only [ha, Option.bind_eq_bind, Option.bind_some] at hl
    obtain ⟨ι1, g0, hI1, hA, hcm, hcin, -, -⟩ := f.addrE_sound hprot hI hA0 hm ha
    obtain ⟨b, hk, -, hg, h0, h1, h2, hf, hlo, hhi, hAt, hal⟩ :=
      inCap_sound hcin hI1.hyps (hI1.valid c hcm) hA (LdOp.width_pos op)
    have hfp := access_fp (F := F) hk hg h0 h1 h2 (A := A) (w := op.width) (by omega) (by omega)
    have haligned : aligned A op.width := by
      unfold aligned
      have : (A.toNat : Int) % (op.width : Int) = 0 := by rw [hAt]; exact hal
      omega
    refine ⟨haligned, fun i hi => (hI1.perm c hcm _ (hfp i hi)).1, ?_⟩
    split at hl
    · -- a field: the word at a word field, or the byte at a byte field
      rename_i t ht
      simp only [Option.pure_def, Option.some.injEq] at hl; subst hl
      refine ⟨ι1, g0, hI1.exact hrd ?_ _⟩
      split at ht
      · rename_i b' hk'
        rw [hk] at hk'; cases hk'
        cases hko : Fn.constOff a b.base with
        | none => simp [hko] at ht
        | some k =>
          simp only [hko, Option.bind_some, Option.map_eq_some_iff] at ht
          obtain ⟨fd, hfd, rfl⟩ := ht
          have hfm := List.mem_of_find?_eq_some hfd
          have hfo := List.find?_some hfd
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hfo
          have hco := constOff_sound hko ι1
          have hfh := hf fd hfm
          unfold Cap.Field.holds at hfh
          rw [if_neg (by simp [hfo.1.2]), if_neg (by simp [hfo.2])] at hfh
          obtain ⟨-, -, k3⟩ := hfh
          have hw : BitVec.ofInt 64 (b.base.eval ι1 + fd.off) = A := by
            apply BitVec.eq_of_toNat_eq
            have := toNat_ofInt_of (a := b.base.eval ι1 + fd.off) (by omega) (by omega)
            omega
          rw [hw] at k3
          simpa [loadVal] using k3
      · -- `lw`: a 4-byte field, or constant bytes
        rename_i b' hk'
        rw [hk] at hk'; cases hk'
        cases hfd4 : ((Fn.constOff a b.base).bind fun k =>
            (b.fields.find? (fun g => g.off == k && !g.byte && g.w4)).map (·.ty)) with
        | some t' =>
          rw [hfd4] at ht
          simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at ht; subst ht
          cases hko : Fn.constOff a b.base with
          | none => simp [hko] at hfd4
          | some k =>
            simp only [hko, Option.bind_some, Option.map_eq_some_iff] at hfd4
            obtain ⟨fd, hfd, rfl⟩ := hfd4
            have hfm := List.mem_of_find?_eq_some hfd
            have hfo := List.find?_some hfd
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hfo
            have hco := constOff_sound hko ι1
            have hw : A = BitVec.ofInt 64 (b.base.eval ι1 + fd.off) := by
              apply BitVec.eq_of_toNat_eq
              have := toNat_ofInt_of (a := b.base.eval ι1 + fd.off) (by omega) (by omega)
              omega
            have hl := Generic.Typed.fieldHolds_load (k := 8) (w := 64) (acc := { bytes := 4, align := 4, signed := true })
              (by decide) rfl (hf fd hfm) hw
              (by simp [Generic.Typed.fieldWidth, hfo.1.2, hfo.2]) (Or.inr hfo.1.2) (fun _ => ⟨rfl, by decide⟩)
            exact hl
        | none =>
          rw [hfd4] at ht
          simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at ht
          obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 ht
          have hread := constLoad_sound hI1 LdOp.lw.width (A) hv hAt (by omega)
          exact constLoad_hasInt ι1 .lw s.mem (A) v (by decide) (by decide) hread
      · simpa [loadVal] using byteAt_sound hI1 ht hAt
      · cases ht
      · rename_i op' _ _ hlbu hld _ _
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 ht
        have hread := constLoad_sound hI1 op'.width (A) hv hAt (by omega)
        exact constLoad_hasInt ι1 op' s.mem (A) v hlbu hld hread
    · -- a fresh value; after `lbu` from a read-only capability, also a byte field
      simp only [Option.pure_def, Option.some.injEq] at hl; subst hl
      obtain ⟨g1, g2, g3⟩ := setFrom_fresh hprot S1 ι1 [ldInt op (loadVal op s.mem (A))]
      have hx := setFrom_at (ι := ι1) (x := f.freshAt S1)
        (vs := [ldInt op (loadVal op s.mem (A))]) 0 (by simp)
      simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some] at hx
      have hW := hI1.write (e := some (.var (f.freshAt S1))) hrd g1 g2
        (fun e' he' _ => by simp only [Option.some.injEq] at he'; subst he'; exact ldInt_hasInt _ op _ _ hx)
        (ldRange_sound _ op s.mem _ _ hx) pc
      refine ⟨_, fun y hy => (g3 y hy).trans (g0 y hy), ?_⟩
      have hcm' : c ∈ ((S1.setReg rd (some (.var (f.freshAt S1)))).addFacts
          (ldRange (f.freshAt S1) op)).caps := by
        unfold STy.addFacts STy.setReg; split <;> exact hcm
      refine Fn.addByte_inv hW hcm' (fun b' k hop hk' hko => ?_)
      subst hop
      rw [hk] at hk'; cases hk'
      have hco := constOff_sound hko ι1
      have hbm : b.base.maxVar ≤ S1.maxVar := by
        have := STy.le_maxVar_cap hcm
        simp only [STy.capMaxVar, hk] at this; omega
      have hlm : b.len.maxVar ≤ S1.maxVar := by
        have := STy.le_maxVar_cap hcm
        simp only [STy.capMaxVar, hk] at this; omega
      have eb : b.base.eval (setFrom ι1 (f.freshAt S1) [ldInt .lbu (loadVal .lbu s.mem (A))]) =
          b.base.eval ι1 := IExpr.eval_congr_max (fun y hy => g1 y (by omega))
      have el : b.len.eval (setFrom ι1 (f.freshAt S1) [ldInt .lbu (loadVal .lbu s.mem (A))]) =
          b.len.eval ι1 := IExpr.eval_congr_max (fun y hy => g1 y (by omega))
      unfold Cap.Field.holds
      simp only [ite_true, IExpr.eval_var, eb, el, State.setPc_mem, State.setReg_mem]
      have hw1 : LdOp.width .lbu = 1 := rfl
      rw [hw1] at hhi
      refine ⟨by omega, ?_⟩
      have hw : BitVec.ofInt 64 (b.base.eval ι1 + (k : Nat)) = A := by
        apply BitVec.eq_of_toNat_eq
        have := toNat_ofInt_of (a := b.base.eval ι1 + k) (by omega) (by omega)
        omega
      rw [hw, hx]
      have hb := (s.mem (A)).isLt
      simp [ldInt, loadVal, read8, readLE, Nat.mod_eq_of_lt (show (s.mem (A)).toNat < 2 ^ 64 by omega)]

end NoCompiler.Typed
