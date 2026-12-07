import NoCompiler.Shared.MOp
import NoCompiler.Rel.Replacement.Composition.Congr

/-!
# Micro-operations without a load read no memory

`hasLoad ops` says whether a lowered instruction has a load. Without one, every access of its run
is a write (`run_noLoad`), so it misses any zone for reading: H-miss (no data read of crc32's
bytes) is an obligation only at the instructions that load.
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Shared NoCompiler.Rel.Replace

variable {w : Nat} {R X A : Type} [DecidableEq R]

mutual
def hasLoadOp : MOp w R X → Bool
  | .load .. => true
  | .ite _ t e => hasLoad t || hasLoad e
  | _ => false

def hasLoad : List (MOp w R X) → Bool
  | [] => false
  | op :: ops => hasLoadOp op || hasLoad ops
end

/-- A write access. -/
def IsWr : Ev w → Prop
  | .wr .. => True
  | .rd .. => False

theorem seqR_wr {r : Out w R A × List (Ev w)} {k : MState w R A → Out w R A × List (Ev w)}
    (h1 : ∀ e ∈ r.2, IsWr e) (h2 : ∀ s, ∀ e ∈ (k s).2, IsWr e) : ∀ e ∈ (seqR r k).2, IsWr e := by
  rcases r with ⟨o, es⟩
  cases o with
  | ok s =>
    intro e he
    simp only [seqR, List.mem_append] at he
    rcases he with he | he
    · exact h1 e he
    · exact h2 s e he
  | fault => exact h1
  | trap s => exact h1

mutual
theorem exec1_noLoad (I : OpSem w R X A) :
    ∀ (op : MOp w R X) (s : MState w R A), hasLoadOp op = false → ∀ e ∈ (MOp.exec1 I s op).2, IsWr e
  | .ite c t e, s, h => by
    simp only [hasLoadOp, Bool.or_eq_false_iff] at h
    simp only [MOp.exec1]
    split
    · exact run_noLoad I t s h.1
    · exact run_noLoad I e s h.2
  | .load .., _, h => by simp [hasLoadOp] at h
  | .store acc a v, s, _ => by
    simp only [MOp.exec1, MOp.step]
    split <;> intro e he <;> simp at he <;> subst he <;> trivial
  | .setReg .., _, _ => by simp [MOp.exec1, MOp.step]
  | .setFlags .., _, _ => by simp [MOp.exec1, MOp.step]
  | .setPc .., _, _ => by simp [MOp.exec1, MOp.step]
  | .branch .., _, _ => by simp [MOp.exec1, MOp.step]
  | .guard .., _, _ => by simp [MOp.exec1, MOp.step]
  | .opaque .., _, _ => by simp [MOp.exec1, MOp.step]
  | .sys, _, _ => by simp [MOp.exec1, MOp.step]

theorem run_noLoad (I : OpSem w R X A) :
    ∀ (ops : List (MOp w R X)) (s : MState w R A), hasLoad ops = false →
      ∀ e ∈ (MOp.run I ops s).2, IsWr e
  | [], s, _ => by simp
  | op :: ops, s, h => by
    simp only [hasLoad, Bool.or_eq_false_iff] at h
    rw [MOp.run_cons]
    exact seqR_wr (exec1_noLoad I op s h.1) (fun s' => run_noLoad I ops s' h.2)
end

theorem missesRd_noLoad (I : OpSem w R X A) {ops : List (MOp w R X)} {s : MState w R A}
    (h : hasLoad ops = false) (Z : BitVec w → Prop) : ∀ e ∈ (MOp.run I ops s).2, MissesRd Z e := by
  intro e he
  have := run_noLoad I ops s h e he
  cases e with
  | wr => trivial
  | rd => cases this

end NoCompiler.Unzip.Prog
