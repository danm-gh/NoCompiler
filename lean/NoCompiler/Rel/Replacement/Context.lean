import NoCompiler.Core.RelComposition
import NoCompiler.Rel.Replacement.Composition.Congr

/-!
The context checker for whole-program replacement (docs/implementation/replacement-notes.md §5): a Bool check of a
per-pc table of agreeing sets over the shared code, and its soundness as a `Core.RelSim`.

The machine of either program is an ISA with an `IsaLowering` and its code map:
`Ctx.step code P s t` — the instruction at the pc is allowed by `P` and steps `s` to `t`.
The two programs share the instructions at the covered pcs (`C.cov`); everywhere else (replaced
regions, dead code) they may differ.

`Cert` gives, for every pc, the agreeing registers/flags `C.agr p` the two states must have
there (memory agrees outside a zone `Z`). `RowsOk` says that every covered pc `p` passes `rowOk`:
the two programs have the same instruction `i` at `p`, its lowering gives an agreeing set `a`
after `i` (`postList`, `Rel.ReplaceCongr`), and every static successor `q` of `i`
(`succList`) is a valid point (covered, a region entry, or outside both programs' domains,
with the two domains agreeing at `q`) and `C.agr q ⊆ a`.

`RowsOk` comes from one Bool check over a list of the covered pcs (`ctxOk`, `rowsOk_of_ctxOk`)
or, for large programs, segment by segment (Rel/ReplaceCtxSeg.lean).

`relSim`: with `RowsOk`, the shared code is matched step by step (`run_congr`), and segments at
region entries are the hypothesis `hreg` (what a region checker supplies through
`RegionRefines`). The other hypotheses are
* `hmiss`: the shared instructions load no byte of `Z` (from a typed bound),
* `hG`: a left-side invariant `G` that `hmiss` uses is preserved by shared steps.
-/
namespace NoCompiler.Rel.Replace
open NoCompiler.Shared NoCompiler.Core

variable {w : Nat} {R X A : Type} [DecidableEq R]

/-! ## Static successors of a lowered instruction -/

/-- The value of a pc-relative constant expression at pc `p`. -/
def cpc (p : BitVec w) : VExp w R → Option (BitVec w)
  | .lit v => some v
  | .pc => some p
  | .bin op a b =>
    match cpc p a, cpc p b with
    | some x, some y => some (op.eval x y)
    | _, _ => none
  | _ => none

omit [DecidableEq R] in
theorem cpc_eval {s : MState w R A} : ∀ (e : VExp w R) {v : BitVec w}, cpc s.pc e = some v →
    e.eval s = v
  | .lit _, _, h => by simpa [cpc, VExp.eval] using h
  | .pc, _, h => by simpa [cpc, VExp.eval] using h
  | .bin op a b, v, h => by
    simp only [cpc] at h
    split at h
    · next x y ha hb =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [VExp.eval, cpc_eval a ha, cpc_eval b hb]
    · cases h
  | .reg _, _, h => by simp [cpc] at h
  | .not _, _, h => by simp [cpc] at h
  | .flag _, _, h => by simp [cpc] at h

def mapAll (f : BitVec w → Option (BitVec w)) : List (BitVec w) → Option (List (BitVec w))
  | [] => some []
  | p :: ps =>
    match f p, mapAll f ps with
    | some q, some qs => some (q :: qs)
    | _, _ => none

theorem mapAll_mem {f : BitVec w → Option (BitVec w)} :
    ∀ {ps qs : List (BitVec w)} {p : BitVec w}, mapAll f ps = some qs → p ∈ ps →
      ∃ q, f p = some q ∧ q ∈ qs
  | [], _, _, _, hp => by cases hp
  | p' :: ps, qs, p, h, hp => by
    simp only [mapAll] at h
    split at h
    · next q qs' hq hqs =>
      simp only [Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hp with e | hp
      · subst e; exact ⟨q, hq, List.mem_cons_self⟩
      · obtain ⟨q', h1, h2⟩ := mapAll_mem hqs hp
        exact ⟨q', h1, List.mem_cons_of_mem _ h2⟩
    · cases h

mutual
/-- The pcs possible after a micro-operation, from the pcs `ps` possible before. -/
def succOp (ps : List (BitVec w)) : MOp w R X → Option (List (BitVec w))
  | .setPc t => mapAll (cpc · t) ps
  | .branch _ t => (mapAll (cpc · t) ps).map (ps ++ ·)
  | .ite _ t e =>
    match succList ps t, succList ps e with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | _ => some ps

def succList (ps : List (BitVec w)) : List (MOp w R X) → Option (List (BitVec w))
  | [] => some ps
  | op :: ops =>
    match succOp ps op with
    | some q => succList q ops
    | none => none
end

theorem MState.setRegs_pc : ∀ (ds : List R) (vs : List (BitVec w)) (s : MState w R A),
    (s.setRegs ds vs).pc = s.pc := by
  intro ds
  induction ds with
  | nil => intro vs s; cases vs <;> rfl
  | cons d ds ih =>
    intro vs s
    cases vs with
    | nil => rfl
    | cons v vs => simp only [MState.setRegs]; rw [ih]; rfl

section
variable (I : OpSem w R X A)

mutual
theorem exec1_pc : ∀ (op : MOp w R X) {ps qs : List (BitVec w)} {s m : MState w R A},
    succOp ps op = some qs → s.pc ∈ ps → (MOp.exec1 I s op).1 = .ok m → m.pc ∈ qs
  | .setReg d e, ps, qs, s, m, hs, hp, hm => by
    simp only [succOp, Option.some.injEq] at hs; subst hs
    simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm
    exact hp
  | .load d acc ae, ps, qs, s, m, hs, hp, hm => by
    simp only [succOp, Option.some.injEq] at hs; subst hs
    simp only [MOp.exec1, MOp.step] at hm
    split at hm
    · simp only [Out.ok.injEq] at hm; subst hm; exact hp
    · cases hm
  | .store acc ae ve, ps, qs, s, m, hs, hp, hm => by
    simp only [succOp, Option.some.injEq] at hs; subst hs
    simp only [MOp.exec1, MOp.step] at hm
    split at hm
    · simp only [Out.ok.injEq] at hm; subst hm; exact hp
    · cases hm
  | .setFlags f, ps, qs, s, m, hs, hp, hm => by
    simp only [succOp, Option.some.injEq] at hs; subst hs
    simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm
    exact hp
  | .setPc t, ps, qs, s, m, hs, hp, hm => by
    simp only [succOp] at hs
    simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm
    obtain ⟨q, hq, hqs⟩ := mapAll_mem hs hp
    simpa [cpc_eval t hq] using hqs
  | .branch c t, ps, qs, s, m, hs, hp, hm => by
    simp only [succOp] at hs
    cases hma : mapAll (cpc · t) ps with
    | none => rw [hma] at hs; cases hs
    | some qs' =>
      rw [hma] at hs
      simp only [Option.map_some, Option.some.injEq] at hs; subst hs
      simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm
      split
      · obtain ⟨q, hq, hqs⟩ := mapAll_mem hma hp
        exact List.mem_append_right _ (by simpa [cpc_eval t hq] using hqs)
      · exact List.mem_append_left _ hp
  | .guard c, ps, qs, s, m, hs, hp, hm => by
    simp only [succOp, Option.some.injEq] at hs; subst hs
    simp only [MOp.exec1, MOp.step] at hm
    split at hm
    · simp only [Out.ok.injEq] at hm; subst hm; exact hp
    · cases hm
  | .opaque x ds srcs, ps, qs, s, m, hs, hp, hm => by
    simp only [succOp, Option.some.injEq] at hs; subst hs
    simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm
    show (s.setRegs ds _).pc ∈ ps
    rw [MState.setRegs_pc]; exact hp
  | .sys, _, _, _, _, _, _, hm => by simp [MOp.exec1, MOp.step] at hm
  | .ite c t e, ps, qs, s, m, hs, hp, hm => by
    simp only [succOp] at hs
    split at hs
    · next a b ha hb =>
      simp only [Option.some.injEq] at hs; subst hs
      simp only [MOp.exec1] at hm
      split at hm
      · exact List.mem_append_left _ (run_pc t ha hp hm)
      · exact List.mem_append_right _ (run_pc e hb hp hm)
    · cases hs

theorem run_pc : ∀ (ops : List (MOp w R X)) {ps qs : List (BitVec w)} {s m : MState w R A},
    succList ps ops = some qs → s.pc ∈ ps → (MOp.run I ops s).1 = .ok m → m.pc ∈ qs
  | [], ps, qs, s, m, hs, hp, hm => by
    simp only [succList, Option.some.injEq] at hs; subst hs
    simp only [MOp.run_nil, Out.ok.injEq] at hm; subst hm
    exact hp
  | op :: ops, ps, qs, s, m, hs, hp, hm => by
    simp only [succList] at hs
    split at hs
    · next q hq =>
      rw [MOp.run_cons] at hm
      rcases hx : MOp.exec1 I s op with ⟨o, es⟩
      rw [hx] at hm
      cases o with
      | ok s1 =>
        simp only [seqR] at hm
        have h1 := exec1_pc op hq hp (by rw [hx])
        exact run_pc ops hs h1 hm
      | fault => simp [seqR] at hm
      | trap _ => simp [seqR] at hm
    · cases hs
end

end

/-! ## Known register values of the left program

A table may record, at a pc, register values the left program is known to hold there (the
return address at a region entry, set by the calling instruction). The row check proves them
from the lowered instruction by a forward analysis of known values (`kvList`): a register write
of a pc-relative constant while the pc is known, everything else kills what it writes. -/

/-- The pc is `p` whenever `pk = some p`. -/
def PcIs (pk : Option (BitVec w)) (s : MState w R A) : Prop := ∀ p, pk = some p → s.pc = p

/-- The known values `K` hold in `s`. -/
def KHolds (K : List (R × BitVec w)) (s : MState w R A) : Prop := ∀ rv ∈ K, s.reg rv.1 = rv.2

/-- Each register of `K` holds one of its listed values in `s`. -/
def KIn (K : List (R × List (BitVec w))) (s : MState w R A) : Prop := ∀ rv ∈ K, s.reg rv.1 ∈ rv.2

def kill (ds : List R) (K : List (R × BitVec w)) : List (R × BitVec w) :=
  K.filter fun rv => !decide (rv.1 ∈ ds)

/-- A pc-relative constant, with the pc known. -/
def cpcO (pk : Option (BitVec w)) (e : VExp w R) : Option (BitVec w) := pk.bind (cpc · e)

mutual
/-- Known pc and values after a micro-operation. -/
def kvOp (pk : Option (BitVec w)) (K : List (R × BitVec w)) :
    MOp w R X → Option (BitVec w) × List (R × BitVec w)
  | .setReg d e =>
    (pk, match cpcO pk e with
      | some v => (d, v) :: kill [d] K
      | none => kill [d] K)
  | .load d _ _ => (pk, kill [d] K)
  | .setPc t => (cpcO pk t, K)
  | .branch _ _ => (none, K)
  | .opaque _ ds _ => (pk, kill ds K)
  | .ite _ t e =>
    match kvList pk K t, kvList pk K e with
    | (p1, K1), (p2, K2) => (if p1 = p2 then p1 else none, K1.filter fun rv => decide (rv ∈ K2))
  | .store .. | .setFlags _ | .guard _ | .sys => (pk, K)

/-- Known pc and values after a list of micro-operations. -/
def kvList (pk : Option (BitVec w)) (K : List (R × BitVec w)) :
    List (MOp w R X) → Option (BitVec w) × List (R × BitVec w)
  | [] => (pk, K)
  | op :: ops =>
    match kvOp pk K op with
    | (p1, K1) => kvList p1 K1 ops
end

omit [DecidableEq R] in
theorem cpcO_eval {pk : Option (BitVec w)} {s : MState w R A} (hp : PcIs pk s) {e : VExp w R}
    {v : BitVec w} (h : cpcO pk e = some v) : e.eval s = v := by
  cases pk with
  | none => cases h
  | some p =>
    have := hp p rfl
    simp only [cpcO, Option.bind_some] at h
    exact cpc_eval (s := s) e (this ▸ h)

theorem kill_holds {K : List (R × BitVec w)} {ds : List R} {s t : MState w R A}
    (hk : KHolds K s) (hr : ∀ r, r ∉ ds → t.reg r = s.reg r) : KHolds (kill ds K) t := by
  intro rv hrv
  simp only [kill, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hrv
  rw [hr _ hrv.2]
  exact hk rv hrv.1

theorem MState.setReg_reg (s : MState w R A) (d r : R) (v : BitVec w) :
    (s.setReg d v).reg r = if r = d then v else s.reg r := rfl

theorem MState.setReg_reg_ne (s : MState w R A) {d r : R} (v : BitVec w) (h : r ≠ d) :
    (s.setReg d v).reg r = s.reg r := by simp [MState.setReg, h]

theorem MState.setRegs_reg : ∀ (ds : List R) (vs : List (BitVec w)) (s : MState w R A) (r : R),
    r ∉ ds → (s.setRegs ds vs).reg r = s.reg r := by
  intro ds
  induction ds with
  | nil => intro vs s r _; cases vs <;> rfl
  | cons d ds ih =>
    intro vs s r hr
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [MState.setRegs]
      rw [ih vs _ r (fun h => hr (List.mem_cons_of_mem _ h)),
        MState.setReg_reg_ne _ _ (fun e => hr (by simp [e]))]

section
variable (I : OpSem w R X A)

mutual
theorem exec1_kv : ∀ (op : MOp w R X) {pk : Option (BitVec w)} {K : List (R × BitVec w)}
    {s m : MState w R A}, PcIs pk s → KHolds K s → (MOp.exec1 I s op).1 = .ok m →
      PcIs (kvOp pk K op).1 m ∧ KHolds (kvOp pk K op).2 m
  | .setReg d e, pk, K, s, m, hp, hk, hm => by
    simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm
    have hkill : KHolds (kill [d] K) (s.setReg d (e.eval s)) :=
      kill_holds hk fun r hr => MState.setReg_reg_ne _ _ (fun e => hr (by simp [e]))
    refine ⟨fun p hpk => hp p hpk, ?_⟩
    simp only [kvOp]
    split
    · next v hv =>
      intro rv hrv
      rcases List.mem_cons.mp hrv with e' | hrv
      · subst e'
        simp only [MState.setReg_reg, ite_true]
        exact cpcO_eval hp hv
      · exact hkill rv hrv
    · exact hkill
  | .load d acc ae, pk, K, s, m, hp, hk, hm => by
    simp only [MOp.exec1, MOp.step] at hm
    split at hm
    · simp only [Out.ok.injEq] at hm; subst hm
      exact ⟨fun p hpk => hp p hpk,
        kill_holds hk fun r hr => MState.setReg_reg_ne _ _ (fun e => hr (by simp [e]))⟩
    · cases hm
  | .store acc ae ve, pk, K, s, m, hp, hk, hm => by
    simp only [MOp.exec1, MOp.step] at hm
    split at hm
    · simp only [Out.ok.injEq] at hm; subst hm
      exact ⟨fun p hpk => hp p hpk, fun rv hrv => hk rv hrv⟩
    · cases hm
  | .setFlags f, pk, K, s, m, hp, hk, hm => by
    simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm
    exact ⟨fun p hpk => hp p hpk, fun rv hrv => hk rv hrv⟩
  | .setPc t, pk, K, s, m, hp, hk, hm => by
    simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm
    exact ⟨fun p hpk => cpcO_eval hp hpk, fun rv hrv => hk rv hrv⟩
  | .branch c t, pk, K, s, m, hp, hk, hm => by
    simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm
    simp only [kvOp]
    refine ⟨fun p hpk => (by cases hpk), fun rv hrv => ?_⟩
    split <;> exact hk rv hrv
  | .guard c, pk, K, s, m, hp, hk, hm => by
    simp only [MOp.exec1, MOp.step] at hm
    split at hm
    · simp only [Out.ok.injEq] at hm; subst hm
      exact ⟨hp, hk⟩
    · cases hm
  | .opaque x ds srcs, pk, K, s, m, hp, hk, hm => by
    simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm
    refine ⟨fun p hpk => ?_, kill_holds hk fun r hr => MState.setRegs_reg ds _ s r hr⟩
    show (s.setRegs ds _).pc = p
    rw [MState.setRegs_pc]; exact hp p hpk
  | .sys, _, _, _, _, _, _, hm => by simp [MOp.exec1, MOp.step] at hm
  | .ite c t e, pk, K, s, m, hp, hk, hm => by
    simp only [kvOp]
    rcases ht : kvList pk K t with ⟨p1, K1⟩
    rcases he : kvList pk K e with ⟨p2, K2⟩
    simp only [MOp.exec1] at hm
    split at hm
    · have ih := run_kv t hp hk hm
      rw [ht] at ih
      refine ⟨fun p hpk => ?_, fun rv hrv => ih.2 rv (List.mem_filter.mp hrv).1⟩
      split at hpk
      · exact ih.1 p hpk
      · cases hpk
    · have ih := run_kv e hp hk hm
      rw [he] at ih
      refine ⟨fun p hpk => ?_, fun rv hrv => ih.2 rv (by
        simpa using (List.mem_filter.mp hrv).2)⟩
      split at hpk
      · next h12 => exact ih.1 p (h12 ▸ hpk)
      · cases hpk

theorem run_kv : ∀ (ops : List (MOp w R X)) {pk : Option (BitVec w)} {K : List (R × BitVec w)}
    {s m : MState w R A}, PcIs pk s → KHolds K s → (MOp.run I ops s).1 = .ok m →
      PcIs (kvList pk K ops).1 m ∧ KHolds (kvList pk K ops).2 m
  | [], pk, K, s, m, hp, hk, hm => by
    simp only [MOp.run_nil, Out.ok.injEq] at hm; subst hm
    exact ⟨hp, hk⟩
  | op :: ops, pk, K, s, m, hp, hk, hm => by
    simp only [kvList]
    rcases hk1 : kvOp pk K op with ⟨p1, K1⟩
    rw [MOp.run_cons] at hm
    rcases hx : MOp.exec1 I s op with ⟨o, es⟩
    rw [hx] at hm
    cases o with
    | ok s1 =>
      simp only [seqR] at hm
      have h1 := exec1_kv op hp hk (by rw [hx])
      rw [hk1] at h1
      exact run_kv ops h1.1 h1.2 hm
    | fault => simp [seqR] at hm
    | trap _ => simp [seqR] at hm
end

end

/-! ## The ISA-local state of a run

When the opaque operations and stores leave the ISA-local state alone (RV64: the `x0` slot, the
trace and the exit status), an ordinary run does too. -/

section
variable (I : OpSem w R X A) (hop : ∀ x vs f a, (I.opSem x vs f a).2.2 = a)
  (hst : ∀ a addr n, I.storeAux a addr n = a)
include hop hst

mutual
theorem exec1_aux : ∀ (op : MOp w R X) {s m : MState w R A},
    (MOp.exec1 I s op).1 = .ok m → m.aux = s.aux
  | .setReg _ _, s, m, hm => by
    simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm; rfl
  | .load _ _ _, s, m, hm => by
    simp only [MOp.exec1, MOp.step] at hm
    split at hm
    · simp only [Out.ok.injEq] at hm; subst hm; rfl
    · cases hm
  | .store _ _ _, s, m, hm => by
    simp only [MOp.exec1, MOp.step] at hm
    split at hm
    · simp only [Out.ok.injEq] at hm; subst hm; exact hst _ _ _
    · cases hm
  | .setFlags _, s, m, hm => by
    simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm; rfl
  | .setPc _, s, m, hm => by
    simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm; rfl
  | .branch _ _, s, m, hm => by
    simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm; split <;> rfl
  | .guard _, s, m, hm => by
    simp only [MOp.exec1, MOp.step] at hm
    split at hm
    · simp only [Out.ok.injEq] at hm; subst hm; rfl
    · cases hm
  | .opaque _ _ _, s, m, hm => by
    simp only [MOp.exec1, MOp.step, Out.ok.injEq] at hm; subst hm; exact hop _ _ _ _
  | .sys, _, _, hm => by simp [MOp.exec1, MOp.step] at hm
  | .ite c t e, s, m, hm => by
    simp only [MOp.exec1] at hm
    split at hm
    · exact run_aux t hm
    · exact run_aux e hm

theorem run_aux : ∀ (ops : List (MOp w R X)) {s m : MState w R A},
    (MOp.run I ops s).1 = .ok m → m.aux = s.aux
  | [], s, m, hm => by
    simp only [MOp.run_nil, Out.ok.injEq] at hm; subst hm; rfl
  | op :: ops, s, m, hm => by
    rw [MOp.run_cons] at hm
    rcases hx : MOp.exec1 I s op with ⟨o, es⟩
    rw [hx] at hm
    cases o with
    | ok s1 =>
      simp only [seqR] at hm
      rw [run_aux ops hm, exec1_aux op (by rw [hx])]
    | fault => simp [seqR] at hm
    | trap _ => simp [seqR] at hm
end

end

/-! ## The machine and the certificate -/

namespace Ctx
variable (L : IsaLowering w)
attribute [local instance] IsaLowering.decR

def pcOf (s : L.State) : BitVec w := (L.view s).pc

/-- One step of a program with code map `code`, under the permission `P`. -/
def step (code : BitVec w → Option L.Instr) (P : Perm w) (s t : L.State) : Prop :=
  ∃ i, code (pcOf L s) = some i ∧ L.InstrOk P i s ∧ L.exec i s = some t

variable {L}

theorem step_det {code : BitVec w → Option L.Instr} {P : Perm w} {s t t' : L.State}
    (h : step L code P s t) (h' : step L code P s t') : t = t' := by
  obtain ⟨i, hc, _, he⟩ := h
  obtain ⟨i', hc', _, he'⟩ := h'
  rw [hc] at hc'
  cases hc'
  rw [he] at he'
  exact Option.some.inj he'

/-- The running domain of a program: the pc in its domain and the ISA-local state live. -/
def inX (dom : BitVec w → Bool) (live : L.A → Bool) (s : L.State) : Prop :=
  dom (pcOf L s) = true ∧ live (L.view s).aux = true

/-- The context certificate. -/
structure Cert (L : IsaLowering w) where
  /-- The covered (shared) pcs. A function, so that a large table can answer it by a search
      tree (Rel/ReplaceCtxSeg.lean) instead of a list search. -/
  cov : BitVec w → Bool
  /-- The agreeing registers and flags required at each pc. -/
  agr : BitVec w → Ab L.R
  /-- Region entries (their segments come from the region checker). -/
  entry : BitVec w → Bool
  domL : BitVec w → Bool
  domR : BitVec w → Bool
  /-- Declared returns: covered pcs whose instruction has a dynamic target (e.g. `ret`), which a
      left invariant shows leaves both programs (`relSim`'s `hret`). -/
  ret : BitVec w → Bool := fun _ => false
  /-- What must agree after a declared return (covers the agreeing set of every exit pc). -/
  out : Ab L.R := (fun _ => false, fun _ => false)
  /-- Declared targets of a dynamic jump or call at a covered pc (a jump table, the function
      pointers it may hold), which a left invariant shows contain the actual target
      (`relSim`'s `hjt`). Empty: none declared. -/
  jt : BitVec w → List (BitVec w) := fun _ => []
  /-- Results each opaque operation is guaranteed to give (`relSim`'s `har`, a per-ISA fact):
      with at least as many as destinations, the destinations agree after it. Default 0. -/
  ar : L.X → Nat := fun _ => 0
  /-- Known values of the left program's registers at a pc (the return address at a region
      entry), proved by the rows (`kvList`). Default: none. -/
  kv : BitVec w → List (L.R × BitVec w) := fun _ => []
  /-- Registers of the left program known to hold one of several values at a pc (the return
      address at a region entry called from several sites), proved by the rows from the known
      values (`kvList`) of each predecessor. Default: none. -/
  kvIn : BitVec w → List (L.R × List (BitVec w)) := fun _ => []

variable (C : Cert L)

/-- `K ⊆ K'`. -/
def kvSub (K K' : List (L.R × BitVec w)) : Bool := K.all fun rv => decide (rv ∈ K')

/-- Every register of `Kin` has, among the exact known values `K`, one of its allowed values. -/
def kinSub (Kin : List (L.R × List (BitVec w))) (K : List (L.R × BitVec w)) : Bool :=
  Kin.all fun rv => K.any fun rv' => decide (rv'.1 = rv.1) && decide (rv'.2 ∈ rv.2)

/-- `a ⊆ b`, over the register list `regs`. -/
def subAb (regs : List L.R) (a b : Ab L.R) : Bool :=
  regs.all (fun r => !a.1 r || b.1 r) &&
    [FlagBit.n, .z, .c, .v, .q].all (fun f => !a.2 f || b.2 f)

theorem subAb_sound {regs : List L.R} (hregs : ∀ r, r ∈ regs) {a b : Ab L.R}
    (h : subAb regs a b = true) : (∀ r, a.1 r = true → b.1 r = true) ∧
      (∀ f, a.2 f = true → b.2 f = true) := by
  simp only [subAb, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun r hr => ?_, fun f hf => ?_⟩
  · rcases h.1 r (hregs r) with e | e
    · rw [hr] at e; cases e
    · exact e
  · have := h.2 f (by cases f <;> simp)
    rcases this with e | e
    · rw [hf] at e; cases e
    · exact e

/-- A valid point: covered, a region entry, or outside the left domain; the two domains agree. -/
def okPt (q : BitVec w) : Bool :=
  (C.cov q || C.entry q || !C.domL q) && (C.domL q == C.domR q)

/-- The check of one covered pc. -/
def rowOk [DecidableEq L.Instr] (codeL codeR : BitVec w → Option L.Instr) (regs : List L.R) (p : BitVec w) : Bool :=
  C.domL p && C.domR p &&
  match codeL p, codeR p with
  | some i, some j =>
    decide (i = j) &&
    match L.lower i with
    | some ops =>
      let K := (kvList (some p) (C.kv p) ops).2
      match postList C.ar true (C.agr p).1 (C.agr p).2 ops, succList [p] ops with
      | some a, some ss => ss.all fun q => okPt C q && subAb regs (C.agr q) a && kvSub (C.kv q) K &&
        kinSub (C.kvIn q) K
      | some a, none =>
        (C.ret p && subAb regs C.out a) ||
          (!(C.jt p).isEmpty && (C.jt p).all fun q =>
            okPt C q && subAb regs (C.agr q) a && kvSub (C.kv q) K && kinSub (C.kvIn q) K)
      | _, _ => false
    | none => false
  | _, _ => false

/-- Every covered pc passes `rowOk`. -/
def RowsOk [DecidableEq L.Instr] (codeL codeR : BitVec w → Option L.Instr) (regs : List L.R) : Prop :=
  ∀ p, C.cov p = true → rowOk C codeL codeR regs p = true

/-- **The context check** over a list `ps` of the covered pcs (small tables). -/
def ctxOk [DecidableEq L.Instr] (ps : List (BitVec w)) (codeL codeR : BitVec w → Option L.Instr)
    (regs : List L.R) : Bool :=
  ps.all (rowOk C codeL codeR regs)

/-- A passing row: both programs in their domains, the same instruction, which has a lowering. -/
theorem rowOk_code [DecidableEq L.Instr] {codeL codeR : BitVec w → Option L.Instr} {regs : List L.R}
    {p : BitVec w} (h : rowOk C codeL codeR regs p = true) :
    C.domL p = true ∧ C.domR p = true ∧
      ∃ i, codeL p = some i ∧ codeR p = some i ∧ ∃ ops, L.lower i = some ops := by
  simp only [rowOk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h
  · next i j hi hj =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨e, h⟩ := h
    subst e
    split at h
    · next ops hl => exact ⟨i, hi, hj, ops, hl⟩
    · cases h
  · cases h

theorem rowsOk_of_ctxOk [DecidableEq L.Instr] {ps : List (BitVec w)}
    {codeL codeR : BitVec w → Option L.Instr} {regs : List L.R}
    (h : ctxOk C ps codeL codeR regs = true) (hc : ∀ q, C.cov q = true → q ∈ ps) :
    RowsOk C codeL codeR regs :=
  fun p hp => List.all_eq_true.mp h p (hc p hp)

/-- The facts of a compared point of a running left state: a valid point, and the known values
    hold there inside the left program. (A stopped state, e.g. after an exit inside a region,
    need not be a valid point.) -/
def Pt (live : L.A → Bool) (l : L.State) : Prop :=
  live (L.view l).aux = true → okPt C (pcOf L l) = true ∧
    (C.domL (pcOf L l) = true →
      KHolds (C.kv (pcOf L l)) (L.view l) ∧ KIn (C.kvIn (pcOf L l)) (L.view l))

/-- The relation between the two runs at compared points. -/
def Inv (live : L.A → Bool) (G : L.State → Prop) (Z : BitVec w → Prop) (l r : L.State) : Prop :=
  G l ∧ MAgree (C.agr (pcOf L l)).1 (C.agr (pcOf L l)).2 Z (L.view l) (L.view r) ∧ Pt C live l

theorem kvSub_sound {K K' : List (L.R × BitVec w)} (h : kvSub K K' = true) {s : MState w L.R L.A}
    (hk : KHolds K' s) : KHolds K s :=
  fun rv hrv => hk rv (by simpa using List.all_eq_true.mp h rv hrv)

theorem kinSub_sound {Kin : List (L.R × List (BitVec w))} {K : List (L.R × BitVec w)}
    (h : kinSub Kin K = true) {s : MState w L.R L.A} (hk : KHolds K s) : KIn Kin s := by
  intro rv hrv
  obtain ⟨rv', hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h rv hrv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  rw [← he.1, hk rv' hm]
  exact he.2

/-- `Pt` at a valid point with no known values declared. -/
theorem pt_of {live : L.A → Bool} {l : L.State} (ok : okPt C (pcOf L l) = true)
    (h : C.kv (pcOf L l) = []) (h' : C.kvIn (pcOf L l) = []) : Pt C live l :=
  fun _ => ⟨ok, fun _ => ⟨(fun rv hrv => by rw [h] at hrv; cases hrv),
    (fun rv hrv => by rw [h'] at hrv; cases hrv)⟩⟩

end Ctx

/-! ## Soundness -/

namespace Ctx
variable {L : IsaLowering w}
attribute [local instance] IsaLowering.decR

/-- The run of a successful step is `ok` with the next state. -/
theorem run_ok_of_exec {i : L.Instr} {ops} {s t : L.State} (hl : L.lower i = some ops)
    (he : L.exec i s = some t) : (MOp.run L.I ops (L.view s)).1 = .ok (L.view t) := by
  have h := L.lower_exact i ops s hl
  rw [he] at h
  simp only [Option.map_some] at h
  revert h
  cases MOp.run L.I ops (L.view s) |>.1 with
  | ok m => intro h; simp only [Out.toOption, Option.some.injEq] at h; rw [h]
  | fault => intro h; simp [Out.toOption] at h
  | trap _ => intro h; simp [Out.toOption] at h

variable [DecidableEq L.Instr] (C : Cert L) {codeL codeR : BitVec w → Option L.Instr}
  {regs : List L.R} {P : Perm w} {live : L.A → Bool} {G : L.State → Prop} {Z : BitVec w → Prop}

omit [DecidableEq L.Instr] in
/-- Related states are both in their programs or both out. -/
theorem inX_iff {V : L.R → Bool} {F : FlagBit → Bool} {l r : L.State}
    (ag : MAgree V F Z (L.view l) (L.view r)) (ok : okPt C (pcOf L l) = true) :
    inX C.domL live l ↔ inX C.domR live r := by
  simp only [okPt, Bool.and_eq_true, beq_iff_eq] at ok
  simp only [inX, pcOf] at ok ⊢
  rw [← ag.pc, ← ag.aux, ok.2]

/-- **Soundness of the context check**, for any pair of step relations that are the lowered
    machine's (`step`) at covered pcs (`hsL`, `hsR`): e.g. an ISA machine that also steps through
    system calls, which the covered code does not contain. With `RowsOk`, the two programs' runs
    are a `RelSim` for `Inv`: the shared pcs are matched instruction by instruction, region
    entries by `hreg`. -/
theorem relSimOn {stepL stepR : L.State → L.State → Prop} {hand : BitVec w → Bool}
    (hok : RowsOk C codeL codeR regs) (hregs : ∀ r, r ∈ regs)
    (hsL : ∀ s t, C.cov (pcOf L s) = true → inX C.domL live s → hand (pcOf L s) = false →
      (stepL s t ↔ step L codeL P s t))
    (hsR : ∀ s t, C.cov (pcOf L s) = true → inX C.domR live s → hand (pcOf L s) = false →
      (stepR s t ↔ step L codeR P s t))
    (hmiss : ∀ l i ops, G l → C.cov (pcOf L l) = true → inX C.domL live l →
      codeL (pcOf L l) = some i → L.lower i = some ops →
      ∀ e ∈ (MOp.run L.I ops (L.view l)).2, MissesRd Z e)
    (hG : ∀ l l', G l → C.cov (pcOf L l) = true → inX C.domL live l → stepL l l' → G l')
    (hret : ∀ l l', G l → C.cov (pcOf L l) = true → inX C.domL live l → C.ret (pcOf L l) = true →
      stepL l l' → C.domL (pcOf L l') = false ∧ C.domR (pcOf L l') = false ∧
        (∀ r, (C.agr (pcOf L l')).1 r = true → C.out.1 r = true) ∧
        (∀ f, (C.agr (pcOf L l')).2 f = true → C.out.2 f = true))
    (hjt : ∀ l l', G l → C.cov (pcOf L l) = true → inX C.domL live l →
      (C.jt (pcOf L l)).isEmpty = false → stepL l l' → pcOf L l' ∈ C.jt (pcOf L l))
    (hreg : ∀ l r, Inv C live G Z l r → C.cov (pcOf L l) = false → C.entry (pcOf L l) = true →
      inX C.domL live l → ∃ DL DR : L.State → Prop, DL l ∧ (∀ u, DL u → inX C.domL live u) ∧
        (∀ u, DR u → inX C.domR live u) ∧
        ∀ l', Run stepL DL l l' → ∃ r', Run stepR DR r r' ∧ Inv C live G Z l' r')
    (hsys : ∀ l r l', Inv C live G Z l r → C.cov (pcOf L l) = true → hand (pcOf L l) = true →
      inX C.domL live l → stepL l l' → ∃ r', stepR r r' ∧ ¬ stepR r r ∧
        MAgree (C.agr (pcOf L l')).1 (C.agr (pcOf L l')).2 Z (L.view l') (L.view r') ∧ Pt C live l')
    (har : ∀ x vs f a, C.ar x ≤ (L.I.opSem x vs f a).1.length := by intros; exact Nat.zero_le _) :
    RelSim stepL stepR (inX C.domL live) (inX C.domR live) (Inv C live G Z) (Inv C live G Z) where
  dom := fun l r ⟨_, ag, pt⟩ => by
    by_cases hl : live (L.view l).aux = true
    · exact inX_iff C ag (pt hl).1
    · have hr : ¬ live (L.view r).aux = true := by rw [← ag.aux]; exact hl
      exact ⟨fun h => absurd h.2 hl, fun h => absurd h.2 hr⟩
  final := fun _ _ h _ => h
  seg := by
    intro l r inv hin
    obtain ⟨g, ag, pt⟩ := inv
    obtain ⟨ok, kv⟩ := pt hin.2
    cases hp : C.cov (pcOf L l)
    case true =>
      have hinR : inX C.domR live r := (inX_iff C ag ok).mp hin
      cases hh : hand (pcOf L l)
      case true =>
        -- a handoff to the environment (a system call): `hsys`
        refine ⟨(· = l), fun u => u = r ∧ ¬ stepR r r, rfl, fun u e => e ▸ hin,
          fun u ⟨e, _⟩ => e ▸ hinR, fun l' run => ?_⟩
        have hs := (Core.Run.single run).1
        obtain ⟨r', hst, hself, ag', pt'⟩ := hsys l r l' ⟨g, ag, pt⟩ hp hh hin hs
        refine ⟨r', .step ⟨rfl, hself⟩ hst (.done ?_), hG l l' g hp hin hs, ag', pt'⟩
        rintro ⟨e, _⟩
        subst e
        exact hself hst
      -- a shared instruction: one step on each side
      have row := hok _ hp
      have kv' := kv
      generalize hpp : pcOf L l = p at row hp ag ok kv'
      have hpr : pcOf L r = p := by rw [← hpp]; exact ag.pc.symm
      simp only [rowOk, Bool.and_eq_true] at row
      obtain ⟨⟨hdL, _⟩, row⟩ := row
      split at row
      · next i j hci hcj =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at row
        obtain ⟨eij, row⟩ := row
        subst eij
        split at row
        · next ops hl =>
          -- the right step and the agreement after it, common to every kind of row
          have hkv : KHolds (C.kv p) (L.view l) := (kv' hdL).1
          have key : ∀ l', stepL l l' → step L codeL P l l' ∧ ∃ t', step L codeR P r t' ∧
              (∀ a, postList C.ar true (C.agr p).1 (C.agr p).2 ops = some a →
                MAgree a.1 a.2 Z (L.view l') (L.view t')) ∧
              KHolds (kvList (some p) (C.kv p) ops).2 (L.view l') ∧
              (MOp.run L.I ops (L.view l)).1 = .ok (L.view l') := by
            intro l' hs
            have hs' := (hsL l l' (hpp ▸ hp) hin (hpp ▸ hh)).mp hs
            refine ⟨hs', ?_⟩
            obtain ⟨i', hci', hok', he⟩ := hs'
            rw [hpp, hci] at hci'
            cases hci'
            have miss := hmiss l i ops g (hpp ▸ hp) hin (hpp ▸ hci) hl
            have hrun := run_ok_of_exec hl he
            have hk := (run_kv L.I ops (pk := some p) (fun q e => by
              cases e; exact hpp) hkv hrun).2
            cases hpost : postList C.ar true (C.agr p).1 (C.agr p).2 ops with
            | none => simp [hpost] at row
            | some a =>
              obtain ⟨ev, res⟩ := Lowered.exec_congr L C.ar har hl hpost ag miss
              rcases res with ⟨hn, _⟩ | ⟨s', t', hs', ht', ag'⟩
              · rw [he] at hn; cases hn
              rw [he] at hs'
              cases hs'
              refine ⟨t', ⟨i, by rw [hpr]; exact hcj,
                (Lowered.instrOk_congr L P hl ev hrun (run_ok_of_exec hl ht')).mp hok', ht'⟩,
                fun a' ha' => ?_, hk, hrun⟩
              cases ha'
              exact ag'
          -- the one-step segment, given the relation after the step
          have one : (∀ l', stepL l l' → ∀ t', step L codeR P r t' →
              (∀ a, postList C.ar true (C.agr p).1 (C.agr p).2 ops = some a →
                MAgree a.1 a.2 Z (L.view l') (L.view t')) →
              KHolds (kvList (some p) (C.kv p) ops).2 (L.view l') →
              (MOp.run L.I ops (L.view l)).1 = .ok (L.view l') → Inv C live G Z l' t') →
              ∃ DL DR : L.State → Prop, DL l ∧ (∀ u, DL u → inX C.domL live u) ∧
                (∀ u, DR u → inX C.domR live u) ∧
                ∀ l', Run stepL DL l l' → ∃ r', Run stepR DR r r' ∧ Inv C live G Z l' r' := by
            intro post
            refine ⟨(· = l), fun u => u = r ∧ ¬ stepR r r, rfl,
              fun u e => e ▸ hin, fun u ⟨e, _⟩ => e ▸ hinR, fun l' run => ?_⟩
            have hs := (Core.Run.single run).1
            obtain ⟨_, t', hst, ag', hk, hrun⟩ := key l' hs
            have hcovR : C.cov (pcOf L r) = true := by rw [hpr]; exact hp
            have hhR : hand (pcOf L r) = false := by rw [hpr, ← hpp]; exact hh
            have hsR' := (hsR r t' hcovR hinR hhR).mpr hst
            refine ⟨t', ?_, post l' hs t' hst ag' hk hrun⟩
            by_cases hself : stepR r r
            · have : t' = r := step_det hst ((hsR r r hcovR hinR hhR).mp hself)
              subst this
              exact .done (fun h => h.2 hself)
            · refine .step ⟨rfl, hself⟩ hsR' (.done ?_)
              rintro ⟨e, _⟩
              subst e
              exact hself hsR'
          split at row
          · next a ss hpost hsucc =>
            apply one
            intro l' hs t' _ ag' hk hrun
            have hpc' : pcOf L l' ∈ ss :=
              run_pc L.I ops hsucc (by
                show (L.view l).pc ∈ [p]
                rw [← hpp]; exact List.mem_singleton_self _) hrun
            have chk := List.all_eq_true.mp row _ hpc'
            simp only [Bool.and_eq_true] at chk
            obtain ⟨⟨⟨okq, subq⟩, kvq⟩, kinq⟩ := chk
            obtain ⟨sr, sf⟩ := subAb_sound hregs subq
            exact ⟨hG l l' g (hpp ▸ hp) hin hs, (ag' a hpost).mono sr sf,
              fun _ => ⟨okq, fun _ => ⟨kvSub_sound kvq hk, kinSub_sound kinq hk⟩⟩⟩
          · next a hpost hsucc =>
            -- a declared return (`hret`) or a declared target set (`hjt`)
            simp only [Bool.or_eq_true, Bool.and_eq_true] at row
            apply one
            intro l' hs t' _ ag' hk _
            have g' := hG l l' g (hpp ▸ hp) hin hs
            rcases row with ⟨hretp, subo⟩ | ⟨hne, hall⟩
            · obtain ⟨hdl, hdr, hsr, hsf⟩ := hret l l' g (hpp ▸ hp) hin (hpp ▸ hretp) hs
              obtain ⟨sr, sf⟩ := subAb_sound hregs subo
              exact ⟨g', ((ag' a hpost).mono sr sf).mono hsr hsf,
                fun _ => ⟨by simp [okPt, hdl, hdr], fun h => by rw [hdl] at h; cases h⟩⟩
            · have hmem := hjt l l' g (hpp ▸ hp) hin (by rw [hpp]; simpa using hne) hs
              rw [hpp] at hmem
              have chk := List.all_eq_true.mp hall _ hmem
              simp only [Bool.and_eq_true] at chk
              obtain ⟨⟨⟨okq, subq⟩, kvq⟩, kinq⟩ := chk
              obtain ⟨sr, sf⟩ := subAb_sound hregs subq
              exact ⟨g', (ag' a hpost).mono sr sf,
                fun _ => ⟨okq, fun _ => ⟨kvSub_sound kvq hk, kinSub_sound kinq hk⟩⟩⟩
          · cases row
        · cases row
      · cases row
    case false =>
      -- a region entry
      have hent : C.entry (pcOf L l) = true := by
        simp only [okPt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
        rcases ok.1 with (h | h) | h
        · rw [hp] at h; cases h
        · exact h
        · rw [hin.1] at h; cases h
      exact hreg l r ⟨g, ag, pt⟩ hp hent hin

/-- **The known values along one covered step** (unary, from the rows): from a covered pc whose
    known values hold, a step that is not a declared return, and that lands in the declared
    targets when there are some, reaches a pc whose known values and value sets hold. -/
theorem kv_step (hok : RowsOk C codeL codeR regs) {l l' : L.State} (hp : C.cov (pcOf L l) = true)
    (hkv : KHolds (C.kv (pcOf L l)) (L.view l)) (hs : step L codeL P l l')
    (hret : C.ret (pcOf L l) = false)
    (hjt : (C.jt (pcOf L l)).isEmpty = false → pcOf L l' ∈ C.jt (pcOf L l)) :
    KHolds (C.kv (pcOf L l')) (L.view l') ∧ KIn (C.kvIn (pcOf L l')) (L.view l') := by
  have row := hok _ hp
  obtain ⟨i0, hci0, _, he⟩ := hs
  generalize hpp : pcOf L l = p at row hkv hret hjt hci0
  simp only [rowOk, Bool.and_eq_true] at row
  obtain ⟨_, row⟩ := row
  split at row
  · next i j hci hcj =>
    rw [hci0] at hci
    cases hci
    simp only [Bool.and_eq_true, decide_eq_true_eq] at row
    obtain ⟨_, row⟩ := row
    split at row
    · next ops hl =>
      have hrun := run_ok_of_exec hl he
      have hk := (run_kv L.I ops (pk := some p) (fun q e => by cases e; exact hpp) hkv hrun).2
      split at row
      · next a ss _ hsucc =>
        have hpc' : pcOf L l' ∈ ss :=
          run_pc L.I ops hsucc (by
            show (L.view l).pc ∈ [p]
            rw [← hpp]; exact List.mem_singleton_self _) hrun
        have chk := List.all_eq_true.mp row _ hpc'
        simp only [Bool.and_eq_true] at chk
        exact ⟨kvSub_sound chk.1.2 hk, kinSub_sound chk.2 hk⟩
      · next a _ _ =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at row
        rcases row with ⟨hretp, _⟩ | ⟨hne, hall⟩
        · rw [hret] at hretp; cases hretp
        · have hmem := hjt (by simpa using hne)
          have chk := List.all_eq_true.mp hall _ hmem
          simp only [Bool.and_eq_true] at chk
          exact ⟨kvSub_sound chk.1.2 hk, kinSub_sound chk.2 hk⟩
      · cases row
    · cases row
  · cases row

/-- **Soundness of the context check** on the lowered machines (`relSimOn` with `step`). -/
theorem relSim (hok : RowsOk C codeL codeR regs) (hregs : ∀ r, r ∈ regs)
    (hmiss : ∀ l i ops, G l → C.cov (pcOf L l) = true → codeL (pcOf L l) = some i → L.lower i = some ops →
      ∀ e ∈ (MOp.run L.I ops (L.view l)).2, MissesRd Z e)
    (hG : ∀ l l', G l → C.cov (pcOf L l) = true → step L codeL P l l' → G l')
    (hret : ∀ l l', G l → C.cov (pcOf L l) = true → C.ret (pcOf L l) = true →
      step L codeL P l l' → C.domL (pcOf L l') = false ∧ C.domR (pcOf L l') = false ∧
        (∀ r, (C.agr (pcOf L l')).1 r = true → C.out.1 r = true) ∧
        (∀ f, (C.agr (pcOf L l')).2 f = true → C.out.2 f = true))
    (hjt : ∀ l l', G l → C.cov (pcOf L l) = true → (C.jt (pcOf L l)).isEmpty = false →
      step L codeL P l l' → pcOf L l' ∈ C.jt (pcOf L l))
    (hreg : ∀ l r, Inv C live G Z l r → C.cov (pcOf L l) = false → C.entry (pcOf L l) = true →
      inX C.domL live l → ∃ DL DR : L.State → Prop, DL l ∧ (∀ u, DL u → inX C.domL live u) ∧
        (∀ u, DR u → inX C.domR live u) ∧
        ∀ l', Run (step L codeL P) DL l l' → ∃ r', Run (step L codeR P) DR r r' ∧ Inv C live G Z l' r')
    (har : ∀ x vs f a, C.ar x ≤ (L.I.opSem x vs f a).1.length := by intros; exact Nat.zero_le _) :
    RelSim (step L codeL P) (step L codeR P) (inX C.domL live) (inX C.domR live)
      (Inv C live G Z) (Inv C live G Z) :=
  relSimOn C (hand := fun _ => false) hok hregs (fun _ _ _ _ _ => Iff.rfl)
    (fun _ _ _ _ _ => Iff.rfl)
    (fun l i ops g c _ => hmiss l i ops g c) (fun l l' g c _ => hG l l' g c)
    (fun l l' g c _ => hret l l' g c) (fun l l' g c _ => hjt l l' g c) hreg
    (fun _ _ _ _ _ h => by cases h) har

/-- **The context theorem.** Every finished left run from related states is matched by a
    finished right run, the two final states related by `Inv` (agreeing on `C.agr` at the final
    pc, memory outside `Z`). -/
theorem match_run (hok : RowsOk C codeL codeR regs) (hregs : ∀ r, r ∈ regs)
    (hmiss : ∀ l i ops, G l → C.cov (pcOf L l) = true → codeL (pcOf L l) = some i → L.lower i = some ops →
      ∀ e ∈ (MOp.run L.I ops (L.view l)).2, MissesRd Z e)
    (hG : ∀ l l', G l → C.cov (pcOf L l) = true → step L codeL P l l' → G l')
    (hret : ∀ l l', G l → C.cov (pcOf L l) = true → C.ret (pcOf L l) = true →
      step L codeL P l l' → C.domL (pcOf L l') = false ∧ C.domR (pcOf L l') = false ∧
        (∀ r, (C.agr (pcOf L l')).1 r = true → C.out.1 r = true) ∧
        (∀ f, (C.agr (pcOf L l')).2 f = true → C.out.2 f = true))
    (hjt : ∀ l l', G l → C.cov (pcOf L l) = true → (C.jt (pcOf L l)).isEmpty = false →
      step L codeL P l l' → pcOf L l' ∈ C.jt (pcOf L l))
    (hreg : ∀ l r, Inv C live G Z l r → C.cov (pcOf L l) = false → C.entry (pcOf L l) = true →
      inX C.domL live l → ∃ DL DR : L.State → Prop, DL l ∧ (∀ u, DL u → inX C.domL live u) ∧
        (∀ u, DR u → inX C.domR live u) ∧
        ∀ l', Run (step L codeL P) DL l l' → ∃ r', Run (step L codeR P) DR r r' ∧ Inv C live G Z l' r')
    {l r f : L.State} (inv : Inv C live G Z l r) (run : Run (step L codeL P) (inX C.domL live) l f)
    (har : ∀ x vs f a, C.ar x ≤ (L.I.opSem x vs f a).1.length := by intros; exact Nat.zero_le _) :
    ∃ g, Run (step L codeR P) (inX C.domR live) r g ∧ Inv C live G Z f g :=
  (relSim C hok hregs hmiss hG hret hjt hreg har).match_finished_run inv run

omit [DecidableEq L.Instr] in
/-- **Regions through `RegionRefines`.** The region-entry hypothesis `hreg` of `relSim` from a
    region checker's theorem for each entry pc `e`: the region domains `DL e`, `DR e` inside the
    two programs' domains, holding the left state at `e`; `RegionRefines` for a contract `c e`
    whose precondition the context gives (`hRin`) and whose postcondition gives the context back
    (`hRout`); and the left region run total from the entry (`htot`, the original's typed
    totality). -/
theorem hreg_of_regionRefines {stepL stepR : L.State → L.State → Prop} (DL DR : BitVec w → L.State → Prop) (c : BitVec w → RegionContract L.State)
    (href : ∀ e, C.entry e = true →
      RegionRefines stepL stepR (DL e) (DR e) (c e))
    (hDL : ∀ l, C.entry (pcOf L l) = true → inX C.domL live l → DL (pcOf L l) l)
    (subL : ∀ e u, C.entry e = true → DL e u → inX C.domL live u)
    (subR : ∀ e u, C.entry e = true → DR e u → inX C.domR live u)
    (hRin : ∀ l r, Inv C live G Z l r → C.entry (pcOf L l) = true → (c (pcOf L l)).Rin l r)
    (hRout : ∀ l r l' r', Inv C live G Z l r → C.entry (pcOf L l) = true → (c (pcOf L l)).Rout l r l' r' →
      Inv C live G Z l' r')
    (htot : ∀ l r, Inv C live G Z l r → C.entry (pcOf L l) = true →
      Exec stepL (DL (pcOf L l)) (fun _ => True) l) :
    ∀ l r, Inv C live G Z l r → C.cov (pcOf L l) = false → C.entry (pcOf L l) = true →
      inX C.domL live l → ∃ DL' DR' : L.State → Prop, DL' l ∧ (∀ u, DL' u → inX C.domL live u) ∧
        (∀ u, DR' u → inX C.domR live u) ∧
        ∀ l', Run stepL DL' l l' → ∃ r', Run stepR DR' r r' ∧ Inv C live G Z l' r' := by
  intro l r inv _ hent hin
  refine ⟨DL (pcOf L l), DR (pcOf L l), hDL l hent hin, fun u hu => subL _ u hent hu, fun u hu => subR _ u hent hu,
    fun l' run => ?_⟩
  obtain ⟨r', hr', hout⟩ :=
    (href _ hent).matchRun (hRin l r inv hent) (htot l r inv hent) l' run
  exact ⟨r', hr', hRout l r l' r' inv hent hout⟩

end Ctx

end NoCompiler.Rel.Replace
