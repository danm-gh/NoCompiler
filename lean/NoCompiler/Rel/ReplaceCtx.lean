import NoCompiler.Core.RelComposition
import NoCompiler.Rel.ReplaceCongr

/-!
The context checker for whole-program replacement (docs/rel/replacement.md §5): a Bool check of a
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

variable (C : Cert L)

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
      match postList C.ar true (C.agr p).1 (C.agr p).2 ops, succList [p] ops with
      | some a, some ss => ss.all fun q => okPt C q && subAb regs (C.agr q) a
      | some a, none =>
        (C.ret p && subAb regs C.out a) ||
          (!(C.jt p).isEmpty && (C.jt p).all fun q => okPt C q && subAb regs (C.agr q) a)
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

theorem rowsOk_of_ctxOk [DecidableEq L.Instr] {ps : List (BitVec w)}
    {codeL codeR : BitVec w → Option L.Instr} {regs : List L.R}
    (h : ctxOk C ps codeL codeR regs = true) (hc : ∀ q, C.cov q = true → q ∈ ps) :
    RowsOk C codeL codeR regs :=
  fun p hp => List.all_eq_true.mp h p (hc p hp)

/-- The relation between the two runs at compared points. -/
def Inv (G : L.State → Prop) (Z : BitVec w → Prop) (l r : L.State) : Prop :=
  G l ∧ MAgree (C.agr (pcOf L l)).1 (C.agr (pcOf L l)).2 Z (L.view l) (L.view r) ∧
    okPt C (pcOf L l) = true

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

/-- **Soundness of the context check.** With `ctxOk`, the two programs' runs are a `RelSim`
    for `Inv`: the shared pcs are matched instruction by instruction, region entries by `hreg`. -/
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
    (hreg : ∀ l r, Inv C G Z l r → C.cov (pcOf L l) = false → C.entry (pcOf L l) = true →
      inX C.domL live l → ∃ DL DR : L.State → Prop, DL l ∧ (∀ u, DL u → inX C.domL live u) ∧
        (∀ u, DR u → inX C.domR live u) ∧
        ∀ l', Run (step L codeL P) DL l l' → ∃ r', Run (step L codeR P) DR r r' ∧ Inv C G Z l' r')
    (har : ∀ x vs f a, C.ar x ≤ (L.I.opSem x vs f a).1.length := by intros; exact Nat.zero_le _) :
    RelSim (step L codeL P) (step L codeR P) (inX C.domL live) (inX C.domR live)
      (Inv C G Z) (Inv C G Z) where
  dom := by
    rintro l r ⟨_, ag, ok⟩
    simp only [okPt, Bool.and_eq_true, beq_iff_eq] at ok
    simp only [inX, pcOf] at ok ⊢
    rw [← ag.pc, ← ag.aux, ok.2]
  final := fun _ _ h _ => h
  seg := by
    intro l r inv hin
    obtain ⟨g, ag, ok⟩ := inv
    cases hp : C.cov (pcOf L l)
    case true =>
      -- a shared instruction: one step on each side
      have row := hok _ hp
      generalize hpp : pcOf L l = p at row hp ag ok
      have hpr : pcOf L r = p := by rw [← hpp]; exact ag.pc.symm
      simp only [rowOk, Bool.and_eq_true] at row
      obtain ⟨⟨_, hdR⟩, row⟩ := row
      split at row
      · next i j hci hcj =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at row
        obtain ⟨eij, row⟩ := row
        subst eij
        split at row
        · next ops hl =>
          split at row
          · next a ss hpost hsucc =>
            refine ⟨(· = l), fun u => u = r ∧ ¬ step L codeR P r r, rfl,
              fun u e => e ▸ hin, fun u ⟨e, _⟩ => ?_, fun l' run => ?_⟩
            · subst e
              exact ⟨by rw [hpr]; exact hdR, by rw [← ag.aux]; exact hin.2⟩
            · obtain ⟨i', hci', hok', he⟩ := (Core.Run.single run).1
              rw [hpp, hci] at hci'
              cases hci'
              have miss := hmiss l i ops g (hpp ▸ hp) (hpp ▸ hci) hl
              obtain ⟨ev, res⟩ := Lowered.exec_congr L C.ar har hl hpost ag miss
              rcases res with ⟨hn, _⟩ | ⟨s', t', hs', ht', ag'⟩
              · rw [he] at hn; cases hn
              rw [he] at hs'
              cases hs'
              have hsR : step L codeR P r t' :=
                ⟨i, by rw [hpr]; exact hcj,
                  (Lowered.instrOk_congr L P hl ev (by
                      show (MOp.run L.I ops (L.view l)).1 ≠ .fault
                      rw [run_ok_of_exec hl he]; nofun) (by
                      show (MOp.run L.I ops (L.view r)).1 ≠ .fault
                      rw [run_ok_of_exec hl ht']; nofun)).mp hok', ht'⟩
              have hpc' : pcOf L l' ∈ ss :=
                run_pc L.I ops hsucc (by
                  show (L.view l).pc ∈ [p]
                  rw [← hpp]; exact List.mem_singleton_self _) (run_ok_of_exec hl he)
              have chk := List.all_eq_true.mp row _ hpc'
              simp only [Bool.and_eq_true] at chk
              obtain ⟨okq, subq⟩ := chk
              obtain ⟨sr, sf⟩ := subAb_sound hregs subq
              refine ⟨t', ?_, hG l l' g (hpp ▸ hp) ⟨i, hpp ▸ hci, hok', he⟩, ag'.mono sr sf, okq⟩
              by_cases hself : step L codeR P r r
              · have : t' = r := step_det hsR hself
                subst this
                exact .done (fun h => h.2 hself)
              · refine .step ⟨rfl, hself⟩ hsR (.done ?_)
                rintro ⟨e, _⟩
                subst e
                exact hself hsR
          · next a hpost hsucc =>
            -- a declared return: the target leaves both programs (`hret`)
            simp only [Bool.or_eq_true, Bool.and_eq_true] at row
            refine ⟨(· = l), fun u => u = r ∧ ¬ step L codeR P r r, rfl,
              fun u e => e ▸ hin, fun u ⟨e, _⟩ => ?_, fun l' run => ?_⟩
            · subst e
              exact ⟨by rw [hpr]; exact hdR, by rw [← ag.aux]; exact hin.2⟩
            · obtain ⟨i', hci', hok', he⟩ := (Core.Run.single run).1
              rw [hpp, hci] at hci'
              cases hci'
              have miss := hmiss l i ops g (hpp ▸ hp) (hpp ▸ hci) hl
              obtain ⟨ev, res⟩ := Lowered.exec_congr L C.ar har hl hpost ag miss
              rcases res with ⟨hn, _⟩ | ⟨s', t', hs', ht', ag'⟩
              · rw [he] at hn; cases hn
              rw [he] at hs'
              cases hs'
              have hsR : step L codeR P r t' :=
                ⟨i, by rw [hpr]; exact hcj,
                  (Lowered.instrOk_congr L P hl ev (by
                      show (MOp.run L.I ops (L.view l)).1 ≠ .fault
                      rw [run_ok_of_exec hl he]; nofun) (by
                      show (MOp.run L.I ops (L.view r)).1 ≠ .fault
                      rw [run_ok_of_exec hl ht']; nofun)).mp hok', ht'⟩
              have hst : step L codeL P l l' := ⟨i, hpp ▸ hci, hok', he⟩
              have hinv : MAgree (C.agr (pcOf L l')).1 (C.agr (pcOf L l')).2 Z (L.view l')
                  (L.view t') ∧ okPt C (pcOf L l') = true := by
                rcases row with ⟨hretp, subo⟩ | ⟨hne, hall⟩
                · -- a declared return
                  obtain ⟨hdl, hdr, hsr, hsf⟩ := hret l l' g (hpp ▸ hp) (hpp ▸ hretp) hst
                  obtain ⟨sr, sf⟩ := subAb_sound hregs subo
                  exact ⟨(ag'.mono sr sf).mono hsr hsf, by simp [okPt, hdl, hdr]⟩
                · -- a declared target set
                  have hmem := hjt l l' g (hpp ▸ hp) (by rw [hpp]; simpa using hne) hst
                  rw [hpp] at hmem
                  have chk := List.all_eq_true.mp hall _ hmem
                  simp only [Bool.and_eq_true] at chk
                  obtain ⟨okq, subq⟩ := chk
                  obtain ⟨sr, sf⟩ := subAb_sound hregs subq
                  exact ⟨ag'.mono sr sf, okq⟩
              refine ⟨t', ?_, hG l l' g (hpp ▸ hp) hst, hinv.1, hinv.2⟩
              by_cases hself : step L codeR P r r
              · have : t' = r := step_det hsR hself
                subst this
                exact .done (fun h => h.2 hself)
              · refine .step ⟨rfl, hself⟩ hsR (.done ?_)
                rintro ⟨e, _⟩
                subst e
                exact hself hsR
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
      exact hreg l r ⟨g, ag, ok⟩ hp hent hin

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
    (hreg : ∀ l r, Inv C G Z l r → C.cov (pcOf L l) = false → C.entry (pcOf L l) = true →
      inX C.domL live l → ∃ DL DR : L.State → Prop, DL l ∧ (∀ u, DL u → inX C.domL live u) ∧
        (∀ u, DR u → inX C.domR live u) ∧
        ∀ l', Run (step L codeL P) DL l l' → ∃ r', Run (step L codeR P) DR r r' ∧ Inv C G Z l' r')
    {l r f : L.State} (inv : Inv C G Z l r) (run : Run (step L codeL P) (inX C.domL live) l f)
    (har : ∀ x vs f a, C.ar x ≤ (L.I.opSem x vs f a).1.length := by intros; exact Nat.zero_le _) :
    ∃ g, Run (step L codeR P) (inX C.domR live) r g ∧ Inv C G Z f g :=
  (relSim C hok hregs hmiss hG hret hjt hreg har).match_finished_run inv run

omit [DecidableEq L.Instr] in
/-- **Regions through `RegionRefines`.** The region-entry hypothesis `hreg` of `relSim` from a
    region checker's theorem for each entry pc `e`: the region domains `DL e`, `DR e` inside the
    two programs' domains, holding the left state at `e`; `RegionRefines` for a contract `c e`
    whose precondition the context gives (`hRin`) and whose postcondition gives the context back
    (`hRout`); and the left region run total from the entry (`htot`, the original's typed
    totality). -/
theorem hreg_of_regionRefines (DL DR : BitVec w → L.State → Prop) (c : BitVec w → RegionContract L.State)
    (href : ∀ e, C.entry e = true →
      RegionRefines (step L codeL P) (step L codeR P) (DL e) (DR e) (c e))
    (hDL : ∀ l, C.entry (pcOf L l) = true → inX C.domL live l → DL (pcOf L l) l)
    (subL : ∀ e u, C.entry e = true → DL e u → inX C.domL live u)
    (subR : ∀ e u, C.entry e = true → DR e u → inX C.domR live u)
    (hRin : ∀ l r, Inv C G Z l r → C.entry (pcOf L l) = true → (c (pcOf L l)).Rin l r)
    (hRout : ∀ l r l' r', Inv C G Z l r → C.entry (pcOf L l) = true → (c (pcOf L l)).Rout l r l' r' →
      Inv C G Z l' r')
    (htot : ∀ l r, Inv C G Z l r → C.entry (pcOf L l) = true →
      Exec (step L codeL P) (DL (pcOf L l)) (fun _ => True) l) :
    ∀ l r, Inv C G Z l r → C.cov (pcOf L l) = false → C.entry (pcOf L l) = true →
      inX C.domL live l → ∃ DL' DR' : L.State → Prop, DL' l ∧ (∀ u, DL' u → inX C.domL live u) ∧
        (∀ u, DR' u → inX C.domR live u) ∧
        ∀ l', Run (step L codeL P) DL' l l' → ∃ r', Run (step L codeR P) DR' r r' ∧ Inv C G Z l' r' := by
  intro l r inv _ hent hin
  refine ⟨DL (pcOf L l), DR (pcOf L l), hDL l hent hin, fun u hu => subL _ u hent hu, fun u hu => subR _ u hent hu,
    fun l' run => ?_⟩
  obtain ⟨r', hr', hout⟩ :=
    (href _ hent).matchRun (hRin l r inv hent) (htot l r inv hent) l' run
  exact ⟨r', hr', hRout l r l' r' inv hent hout⟩

end Ctx

end NoCompiler.Rel.Replace
