import RelTests.PersonL4
import NoCompiler.Rel.ReplaceMixedCfi

/-!
H-cfi's static part for person (candidate B2) **discharged by a scan of the original's image**
(docs/implementation/replacement-notes.md §15). The text segment (0x5974c bytes at file offset 0x7241c, vaddr
0x8341c) is walked leaf by leaf through the tree embedding of person-orig.elf (`walkT`,
`chkLeaf`), in eight chunks: every 2-aligned pc of the text has no static successor (fall-through,
`jal` or branch target) in requant's region `[0x8dbf4, 0x8dc80)` (`scan_strict`, entry 0). With
`cfiHyp_of_scan`, `CfiHyp` reduces to H-dyn (`DynHyp`: dynamic jumps and `ecall` outside the
region do not land strictly inside it), and the start state is not in the region.

`person_l4_dyn` and `person_prefix_dyn` are `person_l4` and `person_prefix` with H-cfi replaced by
H-dyn.
-/
namespace RelTests.PersonCfi
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf RelTests.PersonL4
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)
open RelTests.Requant.R

/-- requant's region. -/
abbrev D : Dom := [(0x8dbf4, 140)]

theorem regD : regionDL fnL [] = D := by decide +kernel

theorem entryL : fnL.entry = 0x8dbf4 := by decide +kernel

section
set_option maxRecDepth 100000
theorem walk_0 : walkT (chkLeaf 0x8341c 0x7241c 0x5974c 1000336 D 0 0x7241c 0x80000) 0x7241c 0x80000 17 origTree 0 0 = true := by
  decide +kernel
theorem walk_1 : walkT (chkLeaf 0x8341c 0x7241c 0x5974c 1000336 D 0 0x80000 0x8c000) 0x80000 0x8c000 17 origTree 0 0 = true := by
  decide +kernel
theorem walk_2 : walkT (chkLeaf 0x8341c 0x7241c 0x5974c 1000336 D 0 0x8c000 0x98000) 0x8c000 0x98000 17 origTree 0 0 = true := by
  decide +kernel
theorem walk_3 : walkT (chkLeaf 0x8341c 0x7241c 0x5974c 1000336 D 0 0x98000 0xa4000) 0x98000 0xa4000 17 origTree 0 0 = true := by
  decide +kernel
theorem walk_4 : walkT (chkLeaf 0x8341c 0x7241c 0x5974c 1000336 D 0 0xa4000 0xb0000) 0xa4000 0xb0000 17 origTree 0 0 = true := by
  decide +kernel
theorem walk_5 : walkT (chkLeaf 0x8341c 0x7241c 0x5974c 1000336 D 0 0xb0000 0xbc000) 0xb0000 0xbc000 17 origTree 0 0 = true := by
  decide +kernel
theorem walk_6 : walkT (chkLeaf 0x8341c 0x7241c 0x5974c 1000336 D 0 0xbc000 0xc8000) 0xbc000 0xc8000 17 origTree 0 0 = true := by
  decide +kernel
theorem walk_7 : walkT (chkLeaf 0x8341c 0x7241c 0x5974c 1000336 D 0 0xc8000 0xcbb68) 0xc8000 0xcbb68 17 origTree 0 0 = true := by
  decide +kernel
end

theorem walks (x : Nat) (h1 : 0x7241c ≤ x) (h2 : x < 0x7241c + 0x5974c) : ∃ lo hi, lo ≤ x ∧ x < hi ∧
    walkT (chkLeaf 0x8341c 0x7241c 0x5974c 1000336 D 0 lo hi) lo hi 17 origTree 0 0 = true := by
  by_cases h0 : x < 0x80000
  · exact ⟨_, _, (by omega : 0x7241c ≤ x), h0, walk_0⟩
  by_cases h1 : x < 0x8c000
  · exact ⟨_, _, (by omega : 0x80000 ≤ x), h1, walk_1⟩
  by_cases h2 : x < 0x98000
  · exact ⟨_, _, (by omega : 0x8c000 ≤ x), h2, walk_2⟩
  by_cases h3 : x < 0xa4000
  · exact ⟨_, _, (by omega : 0x98000 ≤ x), h3, walk_3⟩
  by_cases h4 : x < 0xb0000
  · exact ⟨_, _, (by omega : 0xa4000 ≤ x), h4, walk_4⟩
  by_cases h5 : x < 0xbc000
  · exact ⟨_, _, (by omega : 0xb0000 ≤ x), h5, walk_5⟩
  by_cases h6 : x < 0xc8000
  · exact ⟨_, _, (by omega : 0xbc000 ≤ x), h6, walk_6⟩
  · exact ⟨_, _, (by omega : 0xc8000 ≤ x), (by omega : x < 0xcbb68), walk_7⟩

theorem getL_tree : getL = treeGet 17 origTree 0x7241c 0x5974c 1000336 := by
  funext j; rfl

/-- **The strict scan**: no static successor of any pc of the original's image lies in the
    region at all (person calls requant only by `auipc`+`jalr`). It serves H-cfi here and H-entry
    (J, `Rel/ReplaceMixedEntry`). -/
theorem scan_strict (pc : Word) : cfiOk imgL.fetch (regionDL fnL []) 0 pc = true := by
  rw [regD, fetchL, getL_tree]
  exact cfiOk_of_walks (by decide) (by decide) (by decide) (by decide) (by decide) walks pc

/-- The scan: no static successor of any pc of the original's image lies strictly inside the
    region. -/
theorem scan (pc : Word) : cfiOk imgL.fetch (regionDL fnL []) fnL.entry pc = true :=
  cfiOk_strict _ (by rw [regD]; decide) (scan_strict pc)

/-- The start state is not in the region. -/
theorem atEntry0 (inL : Linux.Input) (chL : LinuxRV64.Choice) (fp : NoCompiler.Reg → Word) :
    AtEntry (regionDL fnL []) fnL.entry (initM elfL inL chL fp) := by
  intro _ h
  rw [regD] at h
  have hn : ¬ D.mem elfL.entry := by decide +kernel
  exact absurd h hn

/-- **person L4, candidate B2, with H-cfi discharged but for H-dyn.** -/
theorem person_l4_dyn (E : SysEnv) {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hterm : TermS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hdyn : DynHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)
    (hentry : EntryHypM E imgL fullDom (initM elfL inL chL fp) fnL T)
    (hmiss : MissHypM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) Z)
    (hsys : SysHypM E imgL imgR fullDom (initM elfL inL chL fp) Z) :
    Loaded imgL (initM elfL inL chL fp) ∧ Loaded imgR (initM elfR inR chR fp) ∧
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP fullDom) (inP fullDom)
      (InvM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry Z)
      (initM elfL inL chL fp) (initM elfR inR chR fp) :=
  person_l4 E h aux fp T hsafe hterm (cfiHyp_of_scan scan (atEntry0 inL chL fp) hdyn) hentry hmiss
    hsys

/-- **person, prefixes, candidate B2, with H-cfi discharged but for H-dyn.** -/
theorem person_prefix_dyn (E : SysEnv) {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hdyn : DynHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)
    (hentry : EntryHypM E imgL fullDom (initM elfL inL chL fp) fnL T)
    (hmiss : MissHypM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) Z)
    (hsys : SysHypM E imgL imgR fullDom (initM elfL inL chL fp) Z)
    {x : RV64Mixed.State} (hx : Core.Steps (stepM E imgR) (inP fullDom) (initM elfR inR chR fp) x) :
    ∃ l r, ReachedM E imgL fullDom (initM elfL inL chL fp) l ∧
      Core.Steps (stepM E imgR) (inP fullDom) x r ∧ AgM Z l r :=
  person_prefix E h aux fp T hsafe (cfiHyp_of_scan scan (atEntry0 inL chL fp) hdyn) hentry hmiss
    hsys hx

#print axioms person_l4_dyn
#print axioms person_prefix_dyn

end RelTests.PersonCfi
