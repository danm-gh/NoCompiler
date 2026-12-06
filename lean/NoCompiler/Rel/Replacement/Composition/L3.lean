import NoCompiler.Rel.Replacement.Composition.Safe

/-!
The joint L3 statement of a replacement from the shared pieces (P1-A item 8; docs/implementation/replacement-notes.md
§5, §6), generic over `IsaLowering`.

- `replaces_of_relSim`: a relational simulation of the permission-checked machines
  (`Ctx.relSim`, possibly with regions and calls through `Core.RelSim.ofCalls`), related entries,
  the original total on the hardware, and both sides memory safe give `Safe.Replaces`: total
  refinement of the unrestricted machines, and the candidate memory safe and fault free.
- `replaces_of_ctx`: the same from the context checker's hypotheses directly (`Ctx.RowsOk`, the
  load bound `hmiss`, the left invariant `hG`, the regions `hreg`).

Where each hypothesis comes from (the statement audit's categories): `RowsOk` from the segmented
or list table (Bool, `decide`); `hmiss`, `hG`, the original's totality and `MemSafe` of the
original from its typed certificate; `hreg` from the region checkers (`RegionRefines`,
`RelContract`); `MemSafe` of the candidate from its typed certificate; the related entries from
the environment (L4: `Coupled`).
-/
namespace NoCompiler.Rel.Replace.Safe
open NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace
open NoCompiler.Rel.Replace.Ctx (pcOf)

variable {w : Nat} {L : IsaLowering w}
attribute [local instance] IsaLowering.decR

/-- The permission-checked machine is deterministic. -/
theorem det_step (code : BitVec w → Option L.Instr) (P : Perm w) (inD : L.State → Prop) :
    Det (Ctx.step L code P) inD :=
  fun _ _ _ _ h h' => Ctx.step_det h h'

/-- **The joint L3 theorem from a relational simulation.** -/
theorem replaces_of_relSim {codeL codeR : BitVec w → Option L.Instr} {P : Perm w}
    {inL inR : L.State → Prop} {Inv obs : L.State → L.State → Prop} {l0 r0 : L.State}
    (sim : RelSim (Ctx.step L codeL P) (Ctx.step L codeR P) inL inR Inv obs)
    (inv : Inv l0 r0)
    (totL : Exec (stepU L codeL) inL (fun _ => True) l0)
    (safeL : MemSafe L codeL P inL l0) (safeR : MemSafe L codeR P inR r0) :
    Replaces L codeL codeR P inL inR obs l0 r0 := by
  have tr : TotalRefine (Ctx.step L codeL P) (Ctx.step L codeR P) inL inR obs l0 r0 :=
    sim.totalRefine (det_step codeR P inR) inv (exec_P_of_U totL safeL)
  have tu := totalRefine_of_safe safeL safeR tr
  exact ⟨tu, safeR, faultFree_of_exec (tu.2 totL)⟩

/-- **The joint L3 theorem from the context checker** (`Ctx.relSim`'s hypotheses). -/
theorem replaces_of_ctx [DecidableEq L.Instr] (C : Ctx.Cert L)
    {codeL codeR : BitVec w → Option L.Instr} {regs : List L.R} {P : Perm w}
    {live : L.A → Bool} {G : L.State → Prop} {Z : BitVec w → Prop} {l0 r0 : L.State}
    (hok : Ctx.RowsOk C codeL codeR regs) (hregs : ∀ r, r ∈ regs)
    (hmiss : ∀ l i ops, G l → C.cov (pcOf L l) = true → codeL (pcOf L l) = some i →
      L.lower i = some ops → ∀ e ∈ (MOp.run L.I ops (L.view l)).2, MissesRd Z e)
    (hG : ∀ l l', G l → C.cov (pcOf L l) = true → Ctx.step L codeL P l l' → G l')
    (hret : ∀ l l', G l → C.cov (pcOf L l) = true → C.ret (pcOf L l) = true →
      Ctx.step L codeL P l l' → C.domL (pcOf L l') = false ∧ C.domR (pcOf L l') = false ∧
        (∀ r, (C.agr (pcOf L l')).1 r = true → C.out.1 r = true) ∧
        (∀ f, (C.agr (pcOf L l')).2 f = true → C.out.2 f = true))
    (hjt : ∀ l l', G l → C.cov (pcOf L l) = true → (C.jt (pcOf L l)).isEmpty = false →
      Ctx.step L codeL P l l' → pcOf L l' ∈ C.jt (pcOf L l))
    (hreg : ∀ l r, Ctx.Inv C live G Z l r → C.cov (pcOf L l) = false → C.entry (pcOf L l) = true →
      Ctx.inX C.domL live l → ∃ DL DR : L.State → Prop, DL l ∧
        (∀ u, DL u → Ctx.inX C.domL live u) ∧ (∀ u, DR u → Ctx.inX C.domR live u) ∧
        ∀ l', Run (Ctx.step L codeL P) DL l l' →
          ∃ r', Run (Ctx.step L codeR P) DR r r' ∧ Ctx.Inv C live G Z l' r')
    (har : ∀ x vs f a, C.ar x ≤ (L.I.opSem x vs f a).1.length)
    (inv : Ctx.Inv C live G Z l0 r0)
    (totL : Exec (stepU L codeL) (Ctx.inX C.domL live) (fun _ => True) l0)
    (safeL : MemSafe L codeL P (Ctx.inX C.domL live) l0)
    (safeR : MemSafe L codeR P (Ctx.inX C.domR live) r0) :
    Replaces L codeL codeR P (Ctx.inX C.domL live) (Ctx.inX C.domR live) (Ctx.Inv C live G Z) l0 r0 :=
  replaces_of_relSim (Ctx.relSim C hok hregs hmiss hG hret hjt hreg har) inv totL safeL safeR

/-! ### Descriptive names

`contextualReplacement`: the replaced code refines the original in its context (L3): every run
of the original from `l0` is matched by the candidate's from `r0`, and the candidate is memory
safe and fault free. -/

/-- **Contextual replacement (L3)** = `replaces_of_relSim`. -/
theorem contextualReplacement : type_of% @replaces_of_relSim := @replaces_of_relSim

/-- **Contextual replacement (L3) from the context checker** = `replaces_of_ctx`. -/
theorem contextualReplacement_of_ctx : type_of% @replaces_of_ctx := @replaces_of_ctx

end NoCompiler.Rel.Replace.Safe
