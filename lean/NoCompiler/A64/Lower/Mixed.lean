import NoCompiler.A64.Lower.Vector

namespace NoCompiler.A64.Lower

open Shared

def mixed (op : MixedOp) : List Op :=
  [.setReg .scratch (read op.source),
   .opaque (.mixed op) (.scratch :: (writeSlot op.destination).toList) [.scratch],
   .guard (.eq (.reg .scratch) (.lit 1#64)),
   .setReg .scratch (.lit 0),
   .setPc nextPc]

private theorem mixed_exec (op : MixedOp) (s : Arm64.State) :
    let input := s.readReg64 op.source
    let out := op.eval s input
    MOp.exec1 sem ((view s).setReg .scratch input)
      (.opaque (.mixed op) (.scratch :: (writeSlot op.destination).toList) [.scratch]) =
      (.ok ((view (mixedResult op s out)).setReg .scratch (if out.status = .Running then 1 else 0)), []) := by
  dsimp only
  let input := s.readReg64 op.source
  let out := op.eval s input
  let t := vectorResult s out
  let ok : Word := if out.status = .Running then 1 else 0
  let v := out.readReg64 op.destination
  have hcomm (r : Arm64.Reg) (x : Word) :
      vectorResult (s.writeReg64 r x) out = t.writeReg64 r x := by
    cases r <;> simp [t, vectorResult, Arm64.State.writeReg64]
  have ht : view (mixedResult op s out) = put (view t) op.destination v := by
    rw [mixedResult, hcomm, put_view]
  let m := (view s).setReg .scratch (s.readReg64 op.source)
  have ha : m.aux = (view s).aux := rfl
  have hf : m.flags = (view s).flags := rfl
  have hr : m.reg .scratch = s.readReg64 op.source := by simp [m, MState.setReg]
  have he : op.eval { (view s).aux with
      pstate := ⟨(view s).flags.n, (view s).flags.z, (view s).flags.c, (view s).flags.v⟩ }
        (s.readReg64 op.source) = out := rfl
  simp only [m] at ha hf hr
  simp only [MOp.exec1, MOp.step, List.map_cons, List.map_nil, sem, List.headD_cons, ha, hf, hr, he]
  change _ = (Out.ok ((view (mixedResult op s out)).setReg .scratch ok), [])
  rw [ht]
  rw [← put_scratch]
  cases h : writeSlot op.destination <;> simp only [h, Option.toList, put, MState.setRegs,
    Option.elim_some, Option.elim_none]
  all_goals
    simp only [MState.setReg, Prod.mk.injEq, Out.ok.injEq, MState.mk.injEq, and_true]
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    funext r
    by_cases hd : r = .scratch <;> simp [hd, t, vectorResult, view] <;> rfl

theorem run_mixed (op : MixedOp) (s : Arm64.State) (hs : s.status = .Running) :
    MOp.run sem (mixed op) (view s) =
      if (A64.exec op.val s).status = .Running then (.ok (view (A64.exec op.val s)), []) else (.fault, []) := by
  simp only [mixed, MOp.run_cons _ (.setReg _ _), MOp.exec1, MOp.step, eval_read, seqR]
  rw [MOp.run_cons, mixed_exec]
  have hp (o : Arm64.State) :
      seqR (.ok ((view (mixedResult op s o)).setReg .scratch (if o.status = .Running then 1 else 0)), [])
        (MOp.run sem [.guard (.eq (.reg .scratch) (.lit 1#64)), .setReg .scratch (.lit 0), .setPc nextPc]) =
      if o.status = .Running then (.ok (view (mixedResult op s o).advancePC), []) else (.fault, []) := by
    by_cases h : o.status = .Running
    · simp only [h, ↓reduceIte, seqR, List.nil_append]
      have hx := run_vector_done (mixedResult op s o) true
      simp only [↓reduceIte] at hx
      rw [hx]
    · simp only [h, ↓reduceIte, seqR, List.nil_append]
      have hx := run_vector_done (mixedResult op s o) false
      simp only [Bool.false_eq_true, ↓reduceIte] at hx
      rw [hx]
  rw [hp, mixed_result op s hs]
  by_cases h : (op.eval s (s.readReg64 op.source)).status = .Running <;>
    simp [h, mixedResult, vectorResult, Arm64.State.advancePC]

theorem mixed_perm (op : MixedOp) (s : Arm64.State) (P : Perm) : InstrOk P op.val s := by
  rcases op with ⟨i, h⟩
  cases i <;> simp only [mixedVector] at h <;> try contradiction
  all_goals exact True.intro

end NoCompiler.A64.Lower
