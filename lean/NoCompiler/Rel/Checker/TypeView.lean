import NoCompiler.Rel.Checker.SigPre

/-!
# What a typed checker's point type says, independent of the instruction set

docs/implementation/relational-checker.md The relational checker uses facts from the typed checkers' types at
program points (unary facts at cuts, assume points). Each typed checker has its own point type
(RV64 `STy`, AArch64 `A64.Ty`, Thumb-2 `Armv7em.Ty`); what the relational checker reads from them
is the same: registers that hold `int(e)`, the Presburger facts over the type's variables, which
entry register holds which variable, and the byte capabilities held (bounds, and separation of the
exclusive ones). `TyView` is that common part.

* `TyView.entails side V t`: one Presburger query (`Query.decide`) refuting `¬ t` together with
  what `V` says. `t` is a Rel term over `var r` (the entry registers) and `hv side r` (the
  registers at the point).
* `TyView.Holds V w h ι`: the semantic content of `V` for entry registers `w`, current registers
  `h`, and the type's valuation `ι`.
* `TyView.entails_sound`: if the view holds, an entailed fact is true in `viewEnv side w h m`.

Each typed checker proves `Holds` for the view of its type from its own point invariant; the
entailment check and its soundness exist once, here. (The RV64 `styEntails` in `Rel/Point.lean`
is the same query for `STy`.)
-/
namespace NoCompiler.Rel
open NoCompiler.Typed

/-- `w : int(e)` at width `n`: the word is `e` modulo `2^n` (`HasInt` is width 64). -/
def HasIntW (n : Nat) (ι : Val) (w : Word) (e : IExpr) : Prop :=
  (w.toNat : Int) % 2 ^ n = e.eval ι % 2 ^ n

theorem hasIntW_64 {ι : Val} {w : Word} {e : IExpr} : HasIntW 64 ι w e ↔ HasInt ι w e := Iff.rfl

/-- The ISA-independent content of a point type. Registers use the relational checker's numbering. -/
structure TyView where
  /-- The register width: `int(e)` is `e` modulo `2^width`, capabilities lie below `2^width`.
      64 for RV64 and AArch64, 32 for Thumb-2 (whose registers the relational checker holds
      zero-extended). -/
  width : Nat := 64
  /-- Register `r` holds `int(e)`: its value is `e` modulo `2^width`. -/
  regs : List (Nat × IExpr) := []
  /-- Constraints over the type's variables. -/
  facts : List Constr := []
  /-- Entry register `r` holds variable `x` (its entry value is `x`). -/
  ent : List (Nat × Var) := []
  /-- Byte capabilities held: an identifier, whether it is exclusive, its bytes. -/
  caps : List (Nat × Bool × BytesCap) := []

namespace TyView

/-- What `V` says, as constraints over the atoms of the encoding `K` and `V`'s variables (shifted
    above them). -/
def hyps (side : Bool) (V : TyView) (K : Tables) : List Constr :=
  let n := K.size
  let regs := V.regs.filterMap fun (r, e) =>
    (K.A.idxOf? (Tm.hv side r)).map fun j => .dvd (2 ^ V.width) ((IExpr.var j).sub (IExpr.shift n e))
  let ent := V.ent.filterMap fun (r, x) =>
    (K.A.idxOf? (Tm.var r)).map fun j => cLe (IExpr.var j) (IExpr.var (x + n))
  let ent' := V.ent.filterMap fun (r, x) =>
    (K.A.idxOf? (Tm.var r)).map fun j => cLe (IExpr.var (x + n)) (IExpr.var j)
  let bounds := V.caps.flatMap fun c =>
    [cLe (.lit 0) (IExpr.shift n c.2.2.base), cLe (.lit 0) (IExpr.shift n c.2.2.len),
      cLe ((IExpr.shift n c.2.2.base).add (IExpr.shift n c.2.2.len)) (.lit (2 ^ V.width))]
  let seps := V.caps.flatMap fun c => V.caps.filterMap fun d =>
    if c.1 != d.1 && c.2.1 then some (disjC n c.2.2 d.2.2) else none
  V.facts.map (Constr.shift n) ++ regs ++ ent ++ ent' ++ bounds ++ seps

/-- `V` entails `t`. -/
def entails (side : Bool) (V : TyView) (t : Tm) : Bool :=
  let l := litOf (norm t)
  let L := [(l.1, !l.2)]
  let K := tables L
  Query.decide ⟨ranges K ++ exts K ++ L.flatMap (fun q => encF K q.1 q.2) ++ V.hyps side K, .ff⟩

/-- The semantic content of `V`: entry registers `w`, registers at the point `h`, valuation `ι`. -/
structure Holds (V : TyView) (w h : Nat → Word) (ι : Val) : Prop where
  facts : ∀ c ∈ V.facts, c.holds ι
  regs : ∀ p ∈ V.regs, HasIntW V.width ι (h p.1) p.2
  ent : ∀ p ∈ V.ent, ι p.2 = ((w p.1).toNat : Int)
  caps : ∀ c ∈ V.caps, 0 ≤ c.2.2.base.eval ι ∧ 0 ≤ c.2.2.len.eval ι ∧
    c.2.2.base.eval ι + c.2.2.len.eval ι ≤ 2 ^ V.width
  sep : ∀ c ∈ V.caps, ∀ d ∈ V.caps, c.1 ≠ d.1 → c.2.1 = true →
    c.2.2.len.eval ι ≤ 0 ∨ d.2.2.len.eval ι ≤ 0 ∨
      c.2.2.base.eval ι + c.2.2.len.eval ι ≤ d.2.2.base.eval ι ∨
      d.2.2.base.eval ι + d.2.2.len.eval ι ≤ c.2.2.base.eval ι

end TyView

/-- The valuation of a unary fact: `var r` is the entry register `w r`, `hv side r` the register
    `h r` at the point (the other side's `hv` is `0`), the memory `m`. -/
def viewEnv (side : Bool) (w h : Nat → Word) (m : Mem) : Env :=
  ⟨w, fun b r => if b = side then h r else 0, fun _ => m, fun _ _ _ _ => 0⟩

namespace TyView

theorem hyps_holds {V : TyView} {w h : Nat → Word} {ι : Val} (side : Bool) (m : Mem)
    (hV : V.Holds w h ι) (K : Tables) :
    ∀ p ∈ V.hyps side K, p.holds (ival (viewEnv side w h m) K ι) := by
  have hsh : ∀ c : Constr, (Constr.shift (K.size) c).holds
      (ival (viewEnv side w h m) K ι) ↔ c.holds ι := by
    intro c; unfold Constr.holds; rw [Constr.eval_shift, ival_shift]
  have hsE : ∀ e : IExpr, (IExpr.shift (K.size) e).eval
      (ival (viewEnv side w h m) K ι) = e.eval ι := by
    intro e; rw [IExpr.eval_shift, ival_shift]
  have hvx : ∀ x, ival (viewEnv side w h m) K ι (x + K.size) = ι x := fun x => by
    have := congrFun (ival_shift (viewEnv side w h m) K ι) x; simpa using this
  intro p hp
  simp only [hyps, List.mem_append, List.mem_map, List.mem_filterMap, List.mem_flatMap] at hp
  rcases hp with ((((⟨c, hc, rfl⟩ | ⟨⟨r, e⟩, hre, hpe⟩) | ⟨⟨r, x⟩, hrx, hpe⟩) | ⟨⟨r, x⟩, hrx, hpe⟩) |
    ⟨c, hc, hpc⟩) | ⟨c, hc, d, hd, hpd⟩
  · exact (hsh c).2 (hV.facts c hc)
  · cases hj : K.A.idxOf? (Tm.hv side r) with
    | none => rw [hj] at hpe; cases hpe
    | some j =>
      rw [hj] at hpe; cases hpe
      have hv : ival (viewEnv side w h m) K ι j = ((h r).toNat : Int) := by
        simp only [ival, idx_lt hj, ite_true, idx_get hj, Tm.W, Tm.eval, viewEnv]; simp [NoCompiler.Rel.V.W]
      have := hV.regs (r, e) hre
      unfold HasIntW at this
      unfold Constr.holds Constr.eval; rw [decide_eq_true_iff]
      rw [IExpr.eval_sub, IExpr.eval_var, hv, hsE]
      push_cast
      rw [Int.sub_emod, this, Int.sub_self, Int.zero_emod]
  · cases hj : K.A.idxOf? (Tm.var r) with
    | none => rw [hj] at hpe; cases hpe
    | some j =>
      rw [hj] at hpe; cases hpe
      have hv : ival (viewEnv side w h m) K ι j = ((w r).toNat : Int) := by
        simp only [ival, idx_lt hj, ite_true, idx_get hj, Tm.W_var, viewEnv]
      rw [le_ev, IExpr.eval_var, IExpr.eval_var, hv, hvx, hV.ent (r, x) hrx]; exact Int.le_refl _
  · cases hj : K.A.idxOf? (Tm.var r) with
    | none => rw [hj] at hpe; cases hpe
    | some j =>
      rw [hj] at hpe; cases hpe
      have hv : ival (viewEnv side w h m) K ι j = ((w r).toNat : Int) := by
        simp only [ival, idx_lt hj, ite_true, idx_get hj, Tm.W_var, viewEnv]
      rw [le_ev, IExpr.eval_var, IExpr.eval_var, hv, hvx, hV.ent (r, x) hrx]; exact Int.le_refl _
  · obtain ⟨h1, h2, h3⟩ := hV.caps c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl | rfl
    · rw [le_ev, IExpr.eval_lit, hsE]; exact h1
    · rw [le_ev, IExpr.eval_lit, hsE]; exact h2
    · rw [le_ev, IExpr.eval_add, IExpr.eval_lit, hsE, hsE]; exact h3
  · revert hpd
    split
    · rename_i hcd
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcd
      simp only [Option.some.injEq]
      intro hpd; subst hpd
      have hdis := hV.sep c hc d hd hcd.1 hcd.2
      unfold disjC Constr.holds
      simp only [Constr.eval, Bool.or_eq_true]
      rw [← Constr.holds, ← Constr.holds, ← Constr.holds, ← Constr.holds, le_ev, le_ev, le_ev,
        le_ev]
      simp only [IExpr.eval_add, IExpr.eval_lit, hsE]
      omega
    · simp

theorem entails_sound {V : TyView} {side : Bool} {t : Tm} (hent : V.entails side t = true)
    {w h : Nat → Word} {ι : Val} (hV : V.Holds w h ι) (m : Mem) :
    t.B (viewEnv side w h m) = true := by
  unfold entails at hent
  apply Classical.byContradiction; intro hf
  have hl := litOf_B (viewEnv side w h m) (norm t)
  rw [norm_B] at hl
  have := Query.decide_sound hent
    (ival (viewEnv side w h m) (tables [((litOf (norm t)).1, !(litOf (norm t)).2)]) ι)
    (by
      intro p hp'
      rcases List.mem_append.1 hp' with hp' | hp'
      · rcases List.mem_append.1 hp' with hp' | hp'
        · rcases List.mem_append.1 hp' with hp' | hp'
          · exact ranges_holds _ _ p hp'
          · exact exts_holds _ _ p hp'
        · obtain ⟨q, hq, hp'⟩ := List.mem_flatMap.1 hp'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          refine encF_holds _ _ _ _ ?_ p hp'
          simp only; revert hl hf; cases t.B (viewEnv side w h m) <;>
            cases (litOf (norm t)).1.B (viewEnv side w h m) <;> cases (litOf (norm t)).2 <;> simp
      · exact hyps_holds side m hV _ p hp')
  simp [Constr.holds, Constr.eval] at this

/-- Every fact of a list is entailed. -/
def entailsAll (side : Bool) (V : TyView) (fs : List Tm) : Bool := fs.all (V.entails side)

theorem entailsAll_sound {V : TyView} {side : Bool} {fs : List Tm}
    (hent : V.entailsAll side fs = true) {w h : Nat → Word} {ι : Val} (hV : V.Holds w h ι)
    (m : Mem) : ∀ t ∈ fs, t.B (viewEnv side w h m) = true := fun t ht =>
  entails_sound (List.all_eq_true.1 hent t ht) hV m

end TyView
end NoCompiler.Rel

/-! ## Candidate facts (inference, untrusted) -/

namespace NoCompiler.Rel

/-- The bytes `[base, base + len)` do not wrap. -/
def nowrapT (base len : Tm) : Tm :=
  .ite (.br .beq len (.lit 0)) (.blit true)
    (.bnot (.br .bltu (.rop .add (.rop .add base len) (.lit (-1))) base))

/-- Two byte ranges are disjoint. -/
def disjRangeT (b l b' l' : Tm) : Tm :=
  .ite (.br .beq l (.lit 0)) (.blit true) (.ite (.br .beq l' (.lit 0)) (.blit true)
    (.ite (.br .bltu (.rop .add (.rop .add b l) (.lit (-1))) b') (.blit true)
      (.br .bltu (.rop .add (.rop .add b' l') (.lit (-1))) b)))

end NoCompiler.Rel

namespace NoCompiler.Rel.TyView
open NoCompiler.Typed

/-- A view expression as a term at the point: each variable by a register that holds exactly it
    there, else by the entry register bound to it. -/
def exprTm (side : Bool) (V : TyView) (e : IExpr) : Option Tm := do
  let ts ← e.terms.mapM fun (k, v) => do
    let a ← match V.regs.find? (fun q => q.2 == IExpr.var v) with
      | some q => some (Tm.hv side q.1)
      | none => (V.ent.find? (·.2 == v)).map fun q => Tm.var q.1
    pure (Tm.rop .mul (.lit (BitVec.ofInt 64 k)) a)
  pure (ts.foldl (fun acc t => .rop .add acc t) (.lit (BitVec.ofInt 64 e.const)))

/-- The address facts of a view (milestone 3, aliasing): each typed register equal to its
    expression over the other registers and the entry registers (`x0 = δ + 8n − 8·x2`), and for
    the byte capabilities that they do not wrap and that an exclusive one misses each other one.
    With them the checker's disjointness test (`disjLits`, a load through a store) is decided
    for addresses inside different capabilities. -/
def addrCands (side : Bool) (V : TyView) : List Tm :=
  let links := V.regs.filterMap fun (r, e) =>
    if e.terms.length == 1 && e.const == 0 && (e.terms.head?.map (·.1)) == some 1 then none
    else (exprTm side V e).map fun t => Tm.br .beq (.hv side r) t
  let bs := V.caps.filterMap fun (i, ex, b) =>
    match exprTm side V b.base, exprTm side V b.len with
    | some x, some y => some (i, ex, x, y)
    | _, _ => none
  let nowrap := bs.map fun (_, _, b, l) => nowrapT b l
  let seps := bs.flatMap fun (i, ex, b, l) => bs.filterMap fun (j, _, b', l') =>
    if i != j && ex then some (disjRangeT b l b' l') else none
  links ++ nowrap ++ seps

/-- The candidate unary facts at a point whose type has view `V` (Rel/InferTyped.lean's
    `uniCands`, for any typed checker): for each typed register the least power-of-two bound and
    the alignment the type entails, and its order against the other typed registers and the
    entry registers; the address facts (`addrCands`). Each kept when `V` entails it. -/
def cands (side : Bool) (V : TyView) : List Tm :=
  let cur := (V.regs.map (·.1)).eraseDups.map (Tm.hv side)
  let ent := (V.ent.map (·.1)).eraseDups.map Tm.var
  let atoms := cur ++ ent
  let bounds := cur.flatMap fun x =>
    let le := fun (j : Nat) => Tm.bnot (.br .bltu (.lit (BitVec.ofNat 64 (2 ^ j))) x)
    (((List.range 64).find? fun j => V.entails side (le j)).map le).toList
  let rels := cur.flatMap fun x => atoms.flatMap fun y =>
    if x == y then [] else [Tm.br .bltu x y, .bnot (.br .bltu y x)]
  let align := cur.filterMap fun x =>
    [3, 2, 1].findSome? fun j =>
      let t := Tm.br .beq (.rop .and x (.lit (BitVec.ofNat 64 (2 ^ j - 1)))) (.lit 0)
      if V.entails side t then some t else none
  bounds ++ align ++ (rels ++ addrCands side V).filter (V.entails side)

end NoCompiler.Rel.TyView
