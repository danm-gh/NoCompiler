import Unzip.Prog.Defs
import Unzip.Equiv

/-!
# The context's agreement as the region's relation

At crc32's loop region the context relates two states that agree on everything but x9, x10 and
the bytes of the zone `Z` (`MAgree (dec x9x10)` on the lowered views, whose `aux` is the rest of
the state with the bytes erased). Such a pair is the region's cut relation (`Code.Cut`) with
base the left state; at the region's exit `Code.Exit` gives the agreement back.
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Shared NoCompiler.Rel.Replace NoCompiler.Unzip NoCompiler.Unzip.Code
open NoCompiler.A64.Lower (Slot view)

/-- Every flag. -/
def allF : FlagBit → Bool := fun _ => true

theorem dec_gpr (j : BitVec 5) : (dec x9x10).1 (.gpr j) = (j != 9#5 && j != 10#5) := by
  unfold dec x9x10
  revert j
  decide

theorem nzcv_inj {p q : Arm64.PState} (h : ∀ f, (A64.Lower.nzcv p).get f = (A64.Lower.nzcv q).get f) :
    p = q := by
  have hn := h .n; have hz := h .z; have hc := h .c; have hv := h .v
  cases p; cases q
  simp_all [A64.Lower.nzcv, Flags.get]

theorem eq_of_view {s t : Arm64.State} (h : view s = view t) : s = t := by
  rw [← A64.Lower.unview_view s, ← A64.Lower.unview_view t, h]

/-- **The agreement is the cut relation's form**: the right state is the left one with its own
    x9, x10 and memory. -/
theorem eq_of_agree {Z : Word → Prop} {l r : Arm64.State}
    (ag : MAgree (dec x9x10).1 allF Z (view l) (view r)) :
    r = St { l with mem := r.mem } l.pc l.pstate (rg l 8#5) (rg r 9#5) (rg r 10#5) (rg l 19#5)
      (rg l 20#5) := by
  have hfl : l.pstate = r.pstate := nzcv_inj fun f => ag.flag f rfl
  have hsp : l.sp = r.sp := ag.reg .sp rfl
  have hreg : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → l.regs.regs j = r.regs.regs j := by
    intro j h9 h10
    have := ag.reg (.gpr j) (by rw [dec_gpr]; simp [h9, h10])
    simpa [view, Arm64.RegFile.read] using this
  apply eq_of_view
  have haux := congrArg (fun s : Arm64.State => ({ s with mem := A64.Lower.eraseBytes r.mem } : Arm64.State)) ag.aux
  simp only [view] at haux ⊢
  have hpc : l.pc = r.pc := ag.pc
  congr 1
  · funext x
    cases x with
    | gpr j =>
      simp only [St, setFl, setR, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, rg]
      by_cases h20 : j = 20#5
      · subst h20; simp [hreg 20#5 (by decide) (by decide)]
      by_cases h19 : j = 19#5
      · subst h19; simp [hreg 19#5 (by decide) (by decide)]
      by_cases h10 : j = 10#5
      · subst h10; simp
      by_cases h9 : j = 9#5
      · subst h9; simp
      by_cases h8 : j = 8#5
      · subst h8; simp [hreg 8#5 (by decide) (by decide)]
      simp [h20, h19, h10, h9, h8, hreg j h9 h10]
    | sp => simpa [St, setFl, setR, Arm64.State.setPC] using hsp.symm
    | _ => rfl
  · simp [St, setFl, setR, Arm64.State.setPC, hfl]
  · simp [St, setFl, setR, Arm64.State.setPC, hpc]
  · exact haux.symm

end NoCompiler.Unzip.Prog
