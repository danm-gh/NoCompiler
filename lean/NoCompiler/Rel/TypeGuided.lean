import NoCompiler.Rel.TypeView
import NoCompiler.Rel.Gen.Sound

/-!
# Typed unary facts at cuts, for the generic relational checker

docs/rel/type-guided.md §2. A certificate's cuts may carry unary facts (`Cut.uniL`, `Cut.uniR`)
over the registers at the cut (`hv side r`) and the entry registers (`var r`). The generic
checker assumes them at the start of the cut's segment through its cut-facts hook
(`Gen.checkWithChecks … (cutFacts := uniFactsG)`); `Gen.checkWith_sound_withCutFacts` then asks
that they hold on the actual cut states, which are reachable from the entries.

* `substHvG`, `Cut.uniFactsG`: the facts written over the cut state's terms. Unlike RV64's
  `substHv`, register 0 is an ordinary register (`Gen.get`), so it fits every `Gen.Mach`.
* `UniFromG`: the facts hold at every reachable state at the cut's pc. A typed checker gives
  this (its point invariant at reachable states, `TyView.entails_sound`).
* `cutFactsSound_of_uniFrom`: `UniFromG` discharges the hook's premise, for any machine.
-/
namespace NoCompiler.Rel.Gen
open NoCompiler.Rel

/-- Write a side's registers at the cut (`hv`) as the cut state's terms for them. -/
def substHvG (σL σR : Side) : Tm → Tm
  | .hv s r =>
    if r < 32 then
      let t := get (if s then σR else σL) r
      if t.isW then t else .hv s r
    else .hv s r
  | .rop op a b => .rop op (substHvG σL σR a) (substHvG σL σR b)
  | .rwop op a b => .rwop op (substHvG σL σR a) (substHvG σL σR b)
  | .uop op a => .uop op (substHvG σL σR a)
  | .sh op a n => .sh op (substHvG σL σR a) n
  | .shw op a n => .shw op (substHvG σL σR a) n
  | .ld op m a => .ld op (substHvG σL σR m) (substHvG σL σR a)
  | .b2w c => .b2w (substHvG σL σR c)
  | .br op a b => .br op (substHvG σL σR a) (substHvG σL σR b)
  | .bnot c => .bnot (substHvG σL σR c)
  | .ite c a b => .ite (substHvG σL σR c) (substHvG σL σR a) (substHvG σL σR b)
  | .st w m a v => .st w (substHvG σL σR m) (substHvG σL σR a) (substHvG σL σR v)
  | .uf k a b c => .uf k (substHvG σL σR a) (substHvG σL σR b) (substHvG σL σR c)
  | t => t

/-- The unary facts assumed at the start of the cut's segment (any instruction set). -/
def _root_.NoCompiler.Rel.Cut.uniFactsG (C : Cut) : List Tm :=
  ((if C.retL then [] else C.uniL.filter (uniOk false)) ++ C.uniR.filter (uniOk true)).map
    (substHvG (cutSide false C.pcLo C.regsL C.slotsL C.mem)
      (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory))

section
variable {Img DomT : Type} {M : Mach Img DomT}

theorem substHvG_eval {ra : Nat} {σL σR : Side} {ρ : Env} {uL uR : M.S}
    (hL : Rep M ra ρ σL uL) (hR : Rep M ra ρ σR uR) (hhL : ∀ r, ρ.h false r = regN (M := M) uL r)
    (hhR : ∀ r, ρ.h true r = regN (M := M) uR r) : ∀ f, (substHvG σL σR f).eval ρ = f.eval ρ := by
  intro f
  induction f with
  | hv b r =>
    by_cases hr : r < 32
    · cases b
      · by_cases hw : (get σL r).isW = true
        · simp only [substHvG, hr, ite_true, Bool.false_eq_true, ite_false, hw]
          rw [Tm.eval_of_isW hw]; simp only [Tm.eval, hhL, regN, hr, ite_true]
          rw [hL.get hr]
        · simp [substHvG, hr, hw]
      · by_cases hw : (get σR r).isW = true
        · simp only [substHvG, hr, ite_true, hw]
          rw [Tm.eval_of_isW hw]; simp only [Tm.eval, hhR, regN, hr, ite_true]
          rw [hR.get hr]
        · simp [substHvG, hr, hw]
    · simp [substHvG, hr]
  | var | lit | blit | mvar => rfl
  | _ => simp_all [substHvG, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

/-- The cuts' unary facts hold at every reachable state at the cut's pc, in the valuation where
    `var r` is the (left) entry register and `hv side r` the state's register. -/
def UniFromG (X : Cert) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT) (s t : M.S) : Prop :=
  ∀ C ∈ X.cuts,
    (C.retL = false → ∀ u, Core.Steps (M.step cL) (M.inD DL) s u → M.pc u = C.pcL → M.live u →
      ∀ f ∈ C.uniL, uniOk false f = true →
        f.B (viewEnv false (M.reg s) (regN (M := M) u) (M.mem s)) = true) ∧
    (∀ v, Core.Steps (M.step cR) (M.inD DR) t v → M.pc v = C.pcR → M.live v →
      ∀ f ∈ C.uniR, uniOk true f = true →
        f.B (viewEnv true (M.reg s) (regN (M := M) v) (M.mem s)) = true)

/-- `UniFromG` discharges the cut-facts premise of `Gen.checkWith_sound_withCutFacts` for
    `cutFacts := Cut.uniFactsG`. -/
theorem cutFactsSound_of_uniFrom {I : Isa Img DomT} {X : Cert} {cL : Img} {DL : DomT} {cR : Img}
    {DR : DomT} {s t : M.S} {rightMem : Mem} (huni : UniFromG (M := M) X cL DL cR DR s t) :
    ∀ C ∈ X.cuts, ∀ env u v,
      Ctx (M := M) I env s DL DR X.entryMemR rightMem →
      Core.Steps (M.step cL) (M.inD DL) s u →
      Core.Steps (M.step cR) (M.inD DR) t v →
      Rep M I.ra env (cutSide false C.pcLo C.regsL C.slotsL C.mem) u →
      Rep M I.ra env (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory) v →
      (∀ r, env.h false r = regN (M := M) u r) → (∀ r, env.h true r = regN (M := M) v r) →
      ∀ f ∈ C.uniFactsG, f.B env = true := by
  intro C hC env u v hctx hsu hsv hu hv hhL hhR f hf
  unfold Cut.uniFactsG at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  rw [Tm.B, substHvG_eval hu hv hhL hhR, ← Tm.B]
  rcases List.mem_append.1 hg with hg | hg
  · split at hg
    · cases hg
    · rename_i hret
      obtain ⟨hg, hok⟩ := List.mem_filter.1 hg
      have hpc : M.pc u = C.pcL := by
        have := hu.1; simp [cutSide, Cut.pcLo, hret] at this; exact this
      have h := (huni C hC).1 (by simpa using hret) u hsu hpc hu.2.1 g hg hok
      rw [Tm.B, uni_eval (ρ' := viewEnv false (M.reg s) (regN (M := M) u) (M.mem s))
        (fun i hi => by simp [viewEnv, hctx.regs i hi]) (fun r => by simp [viewEnv, hhL r]) g hok,
        ← Tm.B]
      exact h
  · obtain ⟨hg, hok⟩ := List.mem_filter.1 hg
    have hpc : M.pc v = C.pcR := by have := hv.1; simpa [cutSide] using this
    have h := (huni C hC).2 v hsv hpc hv.2.1 g hg hok
    rw [Tm.B, uni_eval (ρ' := viewEnv true (M.reg s) (regN (M := M) v) (M.mem s))
      (fun i hi => by simp [viewEnv, hctx.regs i hi]) (fun r => by simp [viewEnv, hhR r]) g hok,
      ← Tm.B]
    exact h

end
end NoCompiler.Rel.Gen

/-! ## The checker with typed cut facts -/

namespace NoCompiler.Rel.Gen
open NoCompiler.Rel

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool)

/-- `checkWith`, with each cut's unary facts (`Cut.uniFactsG`) assumed at the start of its
    segment. With no unary facts it checks exactly what `checkWith` checks. -/
def checkWithU (keep : List Reg) (cL : Img) (DL : DomT) (eL : Word) (cR : Img) (DR : DomT)
    (eR : Word) (X : Cert) : Bool :=
  checkWithChecks I dec (defaultChecks I dec keep X) (fun _ _ path => path) cL DL cR DR X
    (entrySide eL) (X.rightEntry eR) Cut.uniFactsG
end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {keep : List Reg}
  {dec : Path → Tm → Option Bool} {cL cR : Img} {DL DR : DomT} {eL eR : Word} {X : Cert}

/-- **Soundness with typed cut facts.** As `checkWith_sound`, with the cuts' unary facts holding
    on the runs (`UniFromG`, given by the typed checkers). -/
theorem checkWithU_sound (hI : Sym M I) (hdec : DecSound dec)
    (hck : checkWithU I dec keep cL DL eL cR DR eR X = true) (s sL sR : M.S)
    (hpc : M.pc s = eL) (hlive : M.live s) (hretL : ¬ M.inDom DL (M.retPc (M.reg s I.ra)))
    (hretR : ¬ M.inDom DR (M.retPc (M.reg s I.ra))) (hretOk : M.retOk (M.reg s I.ra))
    (hpre : Pre X s) (huni : UniFromG (M := M) X cL DL cR DR s (M.setPc s eR))
    (hrL : Core.Run (M.step cL) (M.inD DL) s sL)
    (hrR : Core.Run (M.step cR) (M.inD DR) (M.setPc s eR) sR)
    (hxinit : M.xinit s) (heR : M.pcValid eR) :
    Final keep I X.outs X.zone s sL sR := by
  have era : (entryEnv s).w I.ra = M.reg s I.ra := by simp [entryEnv, regN, hI.ra_lt]
  have hctx : Ctx I (entryEnv s) s DL DR X.entryMemR (M.mem (M.setPc s eR)) :=
    ⟨by rw [era]; exact hretL, by rw [era]; exact hretR, by rw [era]; exact hretOk,
      fun i hi => by simp [entryEnv, regN, hi], rfl, fun _ => ⟨rfl, (M.setPc_mem s eR).symm⟩⟩
  have hR : Rep M I.ra (entryEnv s) (X.rightEntry eR) (M.setPc s eR) := by
    have e : entryEnv (M := M) (M.setPc s eR) = entryEnv s := by
      have : regN (M := M) (M.setPc s eR) = regN s := by funext r; simp [regN, M.setPc_reg, M.setPc_xw]
      simp only [entryEnv, this, M.setPc_mem]
    have := entrySide_rep I.ra (M.setPc s eR) eR (M.setPc_pc s eR heR) ((M.setPc_live s eR).2 hlive)
      ((M.setPc_xinit s eR).2 hxinit)
    rw [e] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1,
      M.setPc_mem s eR, this.2.2.2.2.2⟩
  obtain ⟨pc, liveL, liveR, regs, mem, xiL, xiR⟩ :=
    checkWith_sound_withCutFacts (Inv := fun _ => True) (checks := defaultChecks I dec keep X)
      hI hdec hck (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hctx
      (entrySide_rep I.ra s eL hpc hlive hxinit) hR rfl rfl (factsPath_holds hpre) trivial
      (fun _ _ _ _ _ _ _ path checked ctx left right pcL pcR => by
        obtain ⟨cutOk, rest⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨regs, memory⟩ := Bool.and_eq_true_iff.mp rest
        exact final_obs hI hdec path cutOk regs memory ctx left right pcL pcR)
      (cutFactsSound_of_uniFrom huni) hrL hrR
  exact ⟨pc, liveL, liveR, regs, fun x hx => mem x hx (congrFun (M.setPc_mem s eR).symm x), xiL, xiR⟩

end
end NoCompiler.Rel.Gen
