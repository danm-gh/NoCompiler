import NoCompiler.Armv7em.Sound.Step
import NoCompiler.Generic.Affine
import NoCompiler.Generic.Transfer

namespace NoCompiler.Armv7em

open NoCompiler.Shared NoCompiler.Typed

namespace Lower

private theorem knownTypedReg_sound {f : Fn} {E : Env32} {S : Ty} {ι : Val}
    {m : MState 32 Reg Aux} (h : Holds f E S (unview m) ι) :
    ∀ r v, knownTypedReg S r = some v → m.reg r = v := by
  intro r v hv
  cases r with
  | none => simp [knownTypedReg, typedReg] at hv
  | some r =>
    by_cases hr : r = Reg4.pc
    · simp [knownTypedReg, typedReg, hr] at hv
    cases he : S.reg r with
    | none => simp [knownTypedReg, typedReg, hr, he] at hv
    | some e =>
      rcases e with ⟨c, terms⟩
      cases terms <;> simp [knownTypedReg, typedReg, hr, he] at hv
      subst v
      have htyped : HasIntW 32 ι (m.reg (some r)) (.lit c) := by
        simpa [unview, State.reg, hr, HasInt32, HasIntW, IExpr.lit] using
          h.regs (r, ⟨c, []⟩) (lookup_mem he)
      exact htyped.word_eq (HasIntW.ofInt c)

theorem affine_sound {f : Fn} {E : Env32} {S : Ty} {ι : Val} {pc : Addr32}
    {m : MState 32 Reg Aux} {e : VExp 32 Reg} {v : IExpr}
    (h : Holds f E S (unview m) ι) (hpc : m.pc = pc) (hev : affine S pc e = some v) :
    HasInt32 ι (e.eval m) v := by
  cases hknown : Generic.Known.eval (knownTypedReg S) pc (fun _ => none) e with
  | some word =>
    simp [affine, hknown] at hev
    subst v
    rw [Generic.Known.eval_sound (s := m) (knownTypedReg_sound h) hpc (by simp) hknown]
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

private theorem loadSlot_sound {f : Fn} {E : Env32} {S : Ty} {ι : Val}
    {m : MState 32 Reg Aux} {ea : IExpr} {a : Addr32} {acc : Shared.Access} {e : IExpr}
    (sf : StructFacts f) (h : Holds f E S (unview m) ι) (ha : HasInt32 ι a ea)
    (hc : f.loadSlot S ea acc.bytes = some e) :
    HasInt32 ι (Shared.loadVal m.mem acc a) e := by
  by_cases hw : acc.bytes = 4
  · cases hs : f.stackOffset? S ea 4 4 with
    | none => simp [Fn.loadSlot, hw, hs] at hc
    | some c =>
      simp [Fn.loadSlot, hw, hs] at hc
      have heq := (stackOffset_sound sf h ha hs).1
      have hslot := h.slots4 (c, e) (lookup_mem hc)
      obtain ⟨n, al, sign⟩ := acc
      change n = 4 at hw
      subst n
      cases sign <;> simpa [heq, Shared.loadVal, read32, unview] using hslot.2.2.2
  · simp [Fn.loadSlot, hw] at hc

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
    · simp [Fn.loadTransfer, Fn.loadAt, hea, hd] at hc
    by_cases hck : f.memAccessOk S ea acc.bytes acc.align false = true
    · have ha := affine_sound h hpc hea
      have ⟨halign, hperm⟩ := memAccessOk_sound sf he hpre h ha hw hal hck
      let a := addr.eval m
      let v := Shared.loadVal m.mem acc a
      have hdest : dest ≠ Reg4.pc := fun e => hd (.inl e)
      have hs : unview (m.setReg (some dest) v) = (unview m).setReg dest v := by
        simp [unview, MState.setReg, State.setReg, hdest]
      have hrun : MOp.step sem m (.load (some dest) acc addr) =
          (.ok (m.setReg (some dest) v), [.rd a acc.bytes]) := by
        simp [MOp.step, a, v, show (addr.eval m).toNat % acc.align = 0 from halign]
      have hp : ∀ e ∈ [.rd a acc.bytes],
          Ev.allowedBy ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) e := by
        simpa [Ev.allowedBy] using hperm
      cases hslot : f.loadSlot S ea acc.bytes with
      | none =>
        simp [Fn.loadTransfer, Fn.loadAt, hea, hd, hck, hslot] at hc
        subst S'
        obtain ⟨hnext, hlow⟩ := h.writeFresh_sound sf hdest (Nat.le_refl _)
          (Generic.loadVal_bound m.mem a acc)
        exact ⟨_, _, _, hrun, hs.symm ▸ hnext,
          fun n hn => hlow n (Nat.lt_of_lt_of_le hn (Nat.le_max_left ..)), hp⟩
      | some e =>
        simp [Fn.loadTransfer, Fn.loadAt, hea, hd, hck, hslot] at hc
        subst S'
        have hv : HasInt32 ι v e := loadSlot_sound sf h ha hslot
        exact ⟨_, _, ι, hrun, hs.symm ▸ h.setReg_expr hdest hv, fun _ _ => rfl, hp⟩
    · simp [Fn.loadTransfer, Fn.loadAt, hea, hd, hck] at hc

end Lower
namespace Fn.ValueFlow

def HoldsFrom (f : Fn) (E : Env32) (entryVal : Val) (q : ValueFlow)
    (m : MState 32 Lower.Reg Lower.Aux) : Prop :=
  m.pc = q.pc ∧ m.reg none = q.scratch ∧ (∀ p ∈ q.ty.regs, p.1 ≠ Reg4.pc) ∧
  ∃ ι, Holds f E q.ty (Lower.unview m) ι ∧ ∀ x < f.fresh, ι x = entryVal x

private theorem known_reg {m : MState 32 Lower.Reg Lower.Aux} {q : ValueFlow}
    (hs : m.reg none = q.scratch) :
    ∀ r v, q.reg r = some v → m.reg r = v := by
  intro r v hv
  cases r with
  | none => simpa [reg, hs] using hv
  | some r => simp [reg] at hv

private theorem assign_noPc {f : Fn} {S S' : Ty} {pc : Addr32} {dest : Reg4}
    {e : VExp 32 Lower.Reg} (hn : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc)
    (hc : f.assignTransfer S pc dest e = some S') :
    ∀ p ∈ S'.regs, p.1 ≠ Reg4.pc := by
  by_cases hd : dest = Reg4.pc
  · simp [Fn.assignTransfer, hd] at hc
  cases hv : Lower.affine S pc e <;> simp [Fn.assignTransfer, hd, hv] at hc <;> subst S'
  · exact Ty.writeFresh_noPc hn hd
  · exact Ty.setReg_noPc hn hd

private theorem assignFreshWord {f : Fn} {E : Env32} {entryVal : Val} {q : ValueFlow}
    {m : MState 32 Lower.Reg Lower.Aux} {bound : Nat} (sf : StructFacts f)
    (h : HoldsFrom f E entryVal q m) (r : Reg4) (v : Word32) (hr : r ≠ Reg4.pc) (hv : v.toNat < bound) :
    HoldsFrom f E entryVal { q with ty := Fn.writeFresh q.ty r (max f.fresh (q.ty.maxVar + 1)) bound }
      (m.setReg (some r) v) := by
  obtain ⟨hpc, hs, hn, ι, h, hl⟩ := h
  obtain ⟨hv, hlow⟩ := h.writeFresh_sound sf hr (Nat.le_refl _) hv
  let ι' : Val := fun y => if y == max f.fresh (q.ty.maxVar + 1) then Int.ofNat v.toNat else ι y
  refine ⟨hpc, ?_, Ty.writeFresh_noPc hn hr, ι', ?_, ?_⟩
  · simpa [MState.setReg] using hs
  · simpa [Lower.unview, MState.setReg, State.setReg, hr, ι'] using hv
  · intro x hx
    exact (hlow x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..))).trans (hl x hx)

private theorem writeUnknowns_sound {f : Fn} {E : Env32} {entryVal : Val}
    {q : ValueFlow} {m : MState 32 Lower.Reg Lower.Aux} (sf : StructFacts f)
    {ds : List Lower.Reg} {ty : Ty} (values : List Word32)
    (h : HoldsFrom f E entryVal q m) (hc : writeUnknowns f q.ty ds = some ty) :
    HoldsFrom f E entryVal { q with ty } (m.setRegs ds values) := by
  induction ds generalizing q m values with
  | nil =>
    cases hc
    exact h
  | cons r ds ih =>
    cases r with
    | none => cases hc
    | some rd =>
      by_cases hr : rd = Reg4.pc
      · simp [writeUnknowns, hr] at hc
      have hc' : writeUnknowns f (Fn.writeFresh q.ty rd (max f.fresh (q.ty.maxVar + 1)) (2 ^ 32))
          ds = some ty := by simpa [writeUnknowns, hr] using hc
      let q' : ValueFlow := { q with ty := Fn.writeFresh q.ty rd (max f.fresh (q.ty.maxVar + 1)) (2 ^ 32) }
      cases values with
      | nil =>
        have he : m.setReg (some rd) (m.reg (some rd)) = m := by
          have he' : (fun r => if r = some rd then m.reg (some rd) else m.reg r) = m.reg := by
            funext r'
            by_cases hr' : r' = some rd <;> simp [hr']
          simp only [MState.setReg, he']
        have hnext := assignFreshWord sf h rd (m.reg (some rd)) hr (m.reg (some rd)).isLt
        rw [he] at hnext
        simpa [MState.setRegs] using ih (q := q') [] hnext hc'
      | cons v vs =>
        exact ih (q := q') vs (assignFreshWord sf h rd v hr v.isLt) hc'

private theorem setRegsAuxFlags (m : MState 32 Lower.Reg Lower.Aux) (ds : List Lower.Reg)
    (vs : List Word32) :
    (m.setRegs ds vs).aux = m.aux ∧ (m.setRegs ds vs).flags = m.flags := by
  induction ds generalizing m vs with
  | nil => cases vs <;> exact ⟨rfl, rfl⟩
  | cons r ds ih =>
    cases vs with
    | nil => exact ⟨rfl, rfl⟩
    | cons v vs => exact ih (m.setReg r v) vs

private theorem setQFrom {f : Fn} {E : Env32} {entryVal : Val} {q : ValueFlow}
    {m : MState 32 Lower.Reg Lower.Aux} (h : HoldsFrom f E entryVal q m) (Q : Bool) :
    HoldsFrom f E entryVal q { m with flags := { m.flags with q := Q } } := by
  obtain ⟨hp, hs, hn, ι, h, hl⟩ := h
  exact ⟨hp, hs, hn, ι, ⟨h.live, h.it, h.prot, h.regs, h.facts, h.flags, h.slots4, h.frame⟩, hl⟩

private theorem store_noPc {f : Fn} {S S' : Ty} {pc : Addr32}
    {acc : Shared.Access} {addr value : VExp 32 Lower.Reg}
    (hn : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc)
    (hc : f.storeTransfer S pc acc addr value = some S') :
    ∀ p ∈ S'.regs, p.1 ≠ Reg4.pc := by
  cases he : Lower.affine S pc addr with
  | none => simp [Fn.storeTransfer, he] at hc
  | some ea =>
    by_cases hk : f.memAccessOk S ea acc.bytes acc.align true = true <;>
      simp [Fn.storeTransfer, Fn.storeAt, he, hk] at hc
    subst S'
    unfold Fn.storeUpdate
    split <;> try exact hn
    split <;> try exact hn
    split <;> try exact hn
    split <;> exact hn

private theorem load_noPc {f : Fn} {S S' : Ty} {pc : Addr32} {dest : Reg4}
    {acc : Shared.Access} {addr : VExp 32 Lower.Reg}
    (hn : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc)
    (hc : f.loadTransfer S pc dest acc addr = some S') :
    ∀ p ∈ S'.regs, p.1 ≠ Reg4.pc := by
  cases he : Lower.affine S pc addr with
  | none => simp [Fn.loadTransfer, he] at hc
  | some ea =>
    by_cases hd : dest = Reg4.pc ∨ dest = Reg4.sp
    · simp [Fn.loadTransfer, Fn.loadAt, he, hd] at hc
    have hp : dest ≠ Reg4.pc := fun e => hd (.inl e)
    by_cases hk : f.memAccessOk S ea acc.bytes acc.align false = true <;>
      simp [Fn.loadTransfer, Fn.loadAt, he, hd, hk] at hc
    cases hslot : f.loadSlot S ea acc.bytes <;> simp only [hslot, Option.some.injEq] at hc <;> subst S'
    · exact Ty.writeFresh_noPc hn hp
    · exact Ty.setReg_noPc hn hp

private theorem guardGoal_eval {f : Fn} {E : Env32} {q : ValueFlow}
    {m : MState 32 Lower.Reg Lower.Aux} {ι : Val} {c : CExp 32 Lower.Reg} {p : Constr}
    (h : Holds f E q.ty (Lower.unview m) ι) (hp : m.pc = q.pc)
    (hc : q.guardGoal c = some p) (hs : p.holds ι) : c.eval m = true := by
  unfold guardGoal at hc
  split at hc
  next e mask zero =>
    by_cases ht : mask = 3#32 ∧ zero = 0#32 <;> simp [ht] at hc
    obtain ⟨rfl, rfl⟩ := ht
    obtain ⟨a, ha, rfl⟩ := hc
    have hv := Lower.affine_sound h hp ha
    have hd : a.eval ι % 4 = 0 := by
      simpa [Constr.holds, Constr.eval] using hs
    rw [hasInt32_iff, show (2 : Int) ^ 32 = 4294967296 from rfl] at hv
    have hw : (e.eval m).toNat % 4 = 0 := by omega
    have heq : (e.eval m) &&& 3#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (3#32).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact hw
    simp [CExp.eval, VExp.eval, BinOp.eval, heq]
  next e zero =>
    by_cases hz : zero = 0#32 <;> simp [hz] at hc
    subst zero
    obtain ⟨a, ha, rfl⟩ := hc
    have hv := Lower.affine_sound h hp ha
    have hnon : (e.eval m) ≠ 0#32 := by
      intro he
      rw [he, hasInt32_iff] at hv
      have hz : a.eval ι % (2 ^ 32 : Int) = 0 := by simpa using hv.symm
      simp [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_lit] at hs
      exact hs hz
    simp [CExp.eval, VExp.eval, hnon]
  next => cases hc


private theorem addWithCarry_comm (x y : Word32) (c : Bool) :
    addWithCarry x y c = addWithCarry y x c := by
  unfold addWithCarry
  have h1 : x.toNat + y.toNat + (if c then 1 else 0) = y.toNat + x.toNat + (if c then 1 else 0) := by omega
  have h2 : x.toInt + y.toInt + Int.ofNat (if c then 1 else 0) = y.toInt + x.toInt + Int.ofNat (if c then 1 else 0) := by omega
  dsimp only
  rw [h1, h2]

private theorem flagsTransfer_sound {f : Fn} {E : Env32} {q : ValueFlow}
    {m : MState 32 Lower.Reg Lower.Aux} {ι : Val} {fe : FlagExp 32 Lower.Reg} {fl : Flags32}
    (h : Holds f E q.ty (Lower.unview m) ι) (hp : m.pc = q.pc)
    (hf : q.flagsTransfer fe = some fl) :
    FlagsHold fl (Lower.unview { m with flags := fe.eval m }) ι := by
  unfold flagsTransfer at hf
  split at hf
  next a b =>
    cases ha : Lower.affine q.ty q.pc a <;> cases hb : Lower.affine q.ty q.pc b <;>
      simp [ha, hb] at hf
    subst fl
    exact ⟨_, _, Lower.affine_sound h hp ha, Lower.affine_sound h hp hb,
      by simp [Lower.unview, FlagExp.eval, CExp.eval, VExp.eval, Lower.addWithCarry_flags]⟩
  next b a _ =>
    cases ha : Lower.affine q.ty q.pc a <;> cases hb : Lower.affine q.ty q.pc b <;>
      simp [ha, hb] at hf
    subst fl
    refine ⟨_, _, Lower.affine_sound h hp ha, Lower.affine_sound h hp hb, ?_⟩
    simp only [Lower.unview, FlagExp.eval, CExp.eval, VExp.eval,
      Lower.addWithCarry_flags]
    rw [addWithCarry_comm (~~~(b.eval m)) (a.eval m) true]
    simp
  next a b _ =>
    cases ha : Lower.affine q.ty q.pc a <;> simp [ha] at hf
    subst fl
    exact ⟨_, ~~~b, Lower.affine_sound h hp ha, (by simp [HasInt32, BitVec.toNat_not]),
      by simp [Lower.unview, FlagExp.eval, CExp.eval, VExp.eval, Lower.addWithCarry_flags]⟩
  next a b =>
    cases ha : Lower.affine q.ty q.pc a <;> cases hb : Lower.affine q.ty q.pc b <;>
      simp [ha, hb] at hf
    subst fl
    exact ⟨_, _, Lower.affine_sound h hp ha, Lower.affine_sound h hp hb,
      by simp [Lower.unview, FlagExp.eval, CExp.eval, VExp.eval, Lower.addWithCarry_flags]⟩
  next => cases hf

theorem sound {f : Fn} {E : Env32} {D : Dom32} {entryVal : Val}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0) :
    Generic.Transfer.Sound (transfer f) Lower.sem ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0)
      (HoldsFrom f E entryVal) := by
  constructor
  · intro q q' op m hc hm
    obtain ⟨hpc, hs, hn, ι, h, hl⟩ := hm
    cases op <;> try simp [transfer, step] at hc
    case setReg dest e =>
      cases dest with
      | none =>
        cases hv : Generic.Known.eval q.reg q.pc flag e <;> simp [transfer, step, hv] at hc
        subst q'
        have he := Generic.Known.eval_sound (known_reg hs) hpc (by simp [flag]) hv
        refine ⟨m.setReg none (e.eval m), [], rfl, ⟨hpc, ?_, hn, ι, ?_, hl⟩, by simp⟩
        · simpa [MState.setReg] using he
        · simpa [Lower.unview, MState.setReg] using h
      | some dest =>
        cases hv : f.assignTransfer q.ty q.pc dest e <;> simp [transfer, step, hv] at hc
        subst q'
        obtain ⟨m', ι', hrun, hnext, hlow⟩ := Lower.assignTransfer_sound sf h hpc hv
        have hm' : m.setReg (some dest) (e.eval m) = m' := by
          simpa [MOp.step] using hrun
        subst m'
        refine ⟨_, [], hrun, ⟨hpc, ?_, assign_noPc hn hv, ι', hnext, ?_⟩, by simp⟩
        · simpa [MState.setReg] using hs
        · intro x hx
          exact (hlow x hx).trans (hl x hx)
    case setPc e =>
      cases hv : Generic.Known.eval q.reg q.pc flag e <;> simp [transfer, step, hv] at hc
      subst q'
      have he := Generic.Known.eval_sound (known_reg hs) hpc (by simp [flag]) hv
      refine ⟨{ m with pc := e.eval m }, [], rfl, ⟨he, hs, hn, ι, ?_, hl⟩, by simp⟩
      have hty : { q.ty with it := m.aux.1 } = q.ty := by
        rw [show m.aux.1 = q.ty.it from h.it]
      have hnext := h.setPc_it hn (e.eval m) m.aux.1
      rw [hty] at hnext
      exact hnext
    case setFlags fe =>
      subst q'
      refine ⟨{ m with flags := fe.eval m }, [], rfl, ⟨hpc, hs, hn, ι, ?_, hl⟩, by simp⟩
      exact ⟨h.live, h.it, h.prot, h.regs, h.facts, fun fl hf => flagsTransfer_sound h hpc hf,
        h.slots4, h.frame⟩
    case store acc addr value =>
      by_cases hw : 0 < acc.bytes <;> by_cases ha : 0 < acc.align <;>
        simp [transfer, step, hw, ha] at hc
      obtain ⟨ty, ht, rfl⟩ := hc
      obtain ⟨m', es, hr, h', hperm⟩ := Lower.storeTransfer_sound sf he hpre h hpc hw ha ht
      let bytes := Shared.writeLE m.mem (addr.eval m) (value.eval m).toNat acc.bytes
      have hm : m' = { m with mem := bytes } := by
        dsimp only [bytes]
        by_cases hal : (addr.eval m).toNat % acc.align = 0 <;>
          simp [MOp.step, hal] at hr
        exact hr.1.symm
      subst m'
      exact ⟨_, es, hr, ⟨hpc, hs, store_noPc hn ht, ι, h', hl⟩, hperm⟩
    case load dest acc addr =>
      cases dest with
      | none => simp [transfer, step] at hc
      | some dest =>
        by_cases hw : 0 < acc.bytes <;> by_cases ha : 0 < acc.align <;>
          simp [transfer, step, hw, ha] at hc
        obtain ⟨ty, ht, rfl⟩ := hc
        obtain ⟨m', es, ι', hr, h', hlow, hperm⟩ := Lower.loadTransfer_sound sf he hpre h hpc hw ha ht
        have hm : m' = m.setReg (some dest) (Shared.loadVal m.mem acc (addr.eval m)) := by
          by_cases hal : (addr.eval m).toNat % acc.align = 0 <;>
            simp [MOp.step, hal] at hr
          exact hr.1.symm
        subst m'
        exact ⟨_, es, hr, ⟨hpc, by simpa [MState.setReg] using hs, load_noPc hn ht, ι',
          h', fun x hx => (hlow x hx).trans (hl x hx)⟩, hperm⟩
    case guard c =>
      obtain ⟨hc, rfl⟩ := hc
      have heval : c.eval m = true := by
        unfold checkGuard at hc
        split at hc
        next ht => exact Generic.Known.cond_sound (known_reg hs) hpc (by simp [flag]) ht
        next =>
          cases hg : q.guardGoal c with
          | none => simp [hg] at hc
          | some p =>
            have hent : ent (f.hypsOf q.ty) p = true := by simpa [hg] using hc
            exact guardGoal_eval h hpc hg (ent_sound hent ι (baseFacts_hold sf he rfl hpre h))
      exact ⟨m, [], by simp [MOp.step, heval], ⟨hpc, hs, hn, ι, h, hl⟩, by simp⟩
    case «opaque» op ds srcs =>
      cases op
      case boundedData bound operation =>
        cases ds with
        | nil => simp [transfer, step] at hc
        | cons r rest =>
          cases rest with
          | cons _ _ => simp [transfer, step] at hc
          | nil =>
            cases r with
            | none => simp [transfer, step] at hc
            | some rd =>
              by_cases hr : rd = Reg4.pc <;> simp [transfer, step, hr] at hc
              subst q'
              let output := operation (srcs.map m.reg) m.flags
              let t := m.setReg (some rd) output.1.val
              have ht := assignFreshWord sf
                (q := q) (entryVal := entryVal) ⟨hpc, hs, hn, ι, h, hl⟩ rd output.1.val hr output.1.property
              have hnext := setQFrom ht output.2
              exact ⟨{ t with flags := { m.flags with q := output.2 } }, [], rfl, hnext, by simp⟩
      case data operation =>
        cases hwrite : writeUnknowns f q.ty ds <;> simp [transfer, step, hwrite] at hc
        subst q'
        let outputs := operation (srcs.map m.reg) m.flags
        let t := m.setRegs ds outputs.1
        have ht : HoldsFrom f E entryVal { q with ty := _ } t :=
          writeUnknowns_sound sf outputs.1 ⟨hpc, hs, hn, ι, h, hl⟩ hwrite
        have ⟨haux, hflags⟩ := setRegsAuxFlags m ds outputs.1
        have hnext := setQFrom ht outputs.2.q
        refine ⟨{ t with flags := { m.flags with q := outputs.2.q }, aux := m.aux }, [], ?_, ?_, by simp⟩
        · rfl
        · rw [← haux, ← hflags]
          exact hnext
      case itActive =>
        cases ds with
        | nil => simp [transfer, step] at hc
        | cons r rs =>
          cases r <;> cases rs <;> cases srcs <;> simp [transfer, step] at hc
          subst q'
          have hit : m.aux.1 = q.ty.it := h.it
          let word := if q.ty.it.toNat &&& 15 = 0 then 0#32 else 1#32
          refine ⟨m.setReg none word, [], ?_, ⟨hpc, by simp [MState.setReg, word], hn, ι, ?_, hl⟩, by simp⟩
          · simp [MOp.step, Lower.sem, MState.setRegs, MState.setReg, hit, word]
          · simpa [Lower.unview, MState.setReg] using h
      case advanceIT =>
        cases ds <;> cases srcs <;> simp [transfer, step] at hc
        subst q'
        let it := Lower.Flow.advance q.ty.it
        have hit : m.aux.1 = q.ty.it := h.it
        refine ⟨{ m with aux := (it, m.aux.2) }, [], ?_, ⟨hpc, hs, hn, ι, ?_, hl⟩, by simp⟩
        · simp [MOp.step, Lower.sem, MState.setRegs, it, Lower.Flow.advance, hit]
        · exact h.setPc_it hn m.pc it
      all_goals simp [transfer, step] at hc
  · intro q c m hm
    have hpc := hm.1
    have hs := hm.2.1
    by_cases hc : q.test c = some (!c.eval m)
    · have he := Generic.Known.cond_sound (known_reg hs) hpc (by simp [flag]) hc
      cases hb : c.eval m <;> simp [hb] at he
    · exact ⟨q, by simp [transfer, hc], hm⟩

theorem checkExecuted_sound {f : Fn} {E : Env32} {D : Dom32} {S : Ty} {s : State}
    {ι : Val} {prof : Profile} {i : Instr} {width : Nat} {ops body : List Lower.Op}
    {pc : Addr32} {post : ValueFlow → Bool}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (hpc : s.pc = pc)
    (hn : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc)
    (htake : s.inITBlock = true → condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true)
    (hprof : prof.allowsFeature i.feature = true)
    (hl : Lower.lower i = some ops)
    (hb : Lower.takenBody width ops = some body)
    (hc : check f S pc body post = true) :
    let P := ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0)
    ∃ s' q ι', InstrOk prof P i s ∧ exec prof i s = some s' ∧ s'.pc = q.pc ∧
      Holds f E q.ty s' ι' ∧ (∀ x < f.fresh, ι' x = ι x) ∧ post q = true := by
  let P := ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0)
  have hi : HoldsFrom f E ι ⟨S, pc, 0⟩ (Lower.view s) :=
    ⟨hpc, rfl, hn, ι, Lower.unview_view s ▸ h, fun _ _ => rfl⟩
  obtain ⟨m, es, q, hrun, hm, hp, hperm⟩ := Generic.Transfer.check_sound
    (sound sf he hpre) hi hc
  have hskip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = false := by
    cases hs : s.inITBlock
    · rfl
    · simp [htake hs]
  have hrun' : MOp.run Lower.sem ops (Lower.view s) =
      (.ok (m.setReg none 0), es) := by
    rw [Lower.takenBody_run hb hskip, hrun]
    simp [seqR]
  have hmu : Lower.unview (m.setReg none 0) = Lower.unview m := by
    simp [Lower.unview, MState.setReg]
  have hlp : (Lower.isa prof).lower i = some ops := by
    simp [Lower.isa, Lower.lowerFor, hprof, hl]
  have hx := (Lower.isa prof).exec_of_run_ok (i := i) (s := s) hlp (congrArg Prod.fst hrun')
  change exec prof i s = some (Lower.unview (m.setReg none 0)) at hx
  rw [hmu] at hx
  have hnf : (MOp.run Lower.sem ops (Lower.view s)).1 ≠ .fault := by
    simp [hrun']
  have hok := ((Lower.isa prof).lower_access i ops s P hlp hnf).mpr
    (by
      change ∀ e ∈ (MOp.run Lower.sem ops (Lower.view s)).2, e.allowedBy P
      simpa [hrun'] using hperm)
  obtain ⟨hpc', _, _, ι', h', hlow⟩ := hm
  exact ⟨Lower.unview m, q, ι', hok, hx, hpc', h', hlow, hp⟩

end Fn.ValueFlow

end NoCompiler.Armv7em
