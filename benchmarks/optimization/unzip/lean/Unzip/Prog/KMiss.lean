import Unzip.Prog.Cert

/-!
# H-miss decided at the loads from an `adrp` page

At a load `ldr …, [xB, #off]` where the rows prove `xB = page` (`C.kv`, an `adrp` before it), the
address is `page + off`: the kernel checks that it and the bytes after it miss crc32's
(`kmissOk`), and `kmiss_sound` proves the load's read events miss `Zc`. H-miss remains only at the
other loads.
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Shared NoCompiler.Rel.Replace NoCompiler.A64.Lower

attribute [local instance] IsaLowering.decR

/-- `n` bytes from `a` miss crc32's (no wrap-around). -/
def missZc (a : Word) (n : Nat) : Bool :=
  decide (a.toNat + n ≤ 0x21cb0c) || decide (0x21cc30 ≤ a.toNat ∧ a.toNat + n ≤ 2 ^ 64)

def kbase : Arm64.AddrMode → Option (BitVec 5 × Word)
  | .Offset (.gpr b) off => some (b, off)
  | .UnscaledOffset (.gpr b) off => some (b, off)
  | _ => none

/-- The load at `q` reads from a known page plus an offset, outside crc32's bytes. -/
def kmissOk (q : Word) : Bool :=
  match cWL q with
  | some (.ldr _ sz _ _ addr) =>
    match kbase addr with
    | some (b, off) =>
      match (C.kv q).lookup (.gpr b) with
      | some v => decide (b ≠ 31#5) && missZc (v + off) sz.bytes
      | none => false
    | none => false
  | _ => false

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      have : a = k := by simpa using hk
      subst this; cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- The read events of a `ldr`: one, at its address. -/
theorem ldr_events {w : Arm64.RegWidth} {size : Arm64.MemWidth} {signed : Bool} {rt : Arm64.Reg}
    {addr : Arm64.AddrMode} {ops : List Op} (h : lower (.ldr w size signed rt addr) = some ops)
    (s : Arm64.State) : ∀ e ∈ (MOp.run sem ops (view s)).2, e = .rd (A64.ea s addr) size.bytes := by
  have hops : ops = running ++ load w size signed rt addr := by
    simp [lower, mixedOp?, mixedVector, memoryBody] at h
    exact h.symm
  subst hops
  rw [running_run]
  split
  · rw [run_load]
    split <;> simp
  · simp

/-- crc32's bytes (`Rel.Zc`). -/
abbrev Zk (a : Word) : Prop := 0x21cb0c ≤ a.toNat ∧ a.toNat < 0x21cc30

theorem missZc_sound {a : Word} {n : Nat} (h : missZc a n = true) : ∀ i < n, ¬ Zk (a + BitVec.ofNat 64 i) := by
  intro i hi hz
  simp only [missZc, Bool.or_eq_true, decide_eq_true_eq] at h
  have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rcases h with h | h <;> omega
  simp only [Zk, e] at hz
  omega

/-- **H-miss at a load from a known page.** -/
theorem kmiss_sound {l : Arm64.State} {i : Arm64.Instr} {ops : List Op}
    (hk : KHolds (C.kv l.pc) (view l)) (h : kmissOk l.pc = true) (hi : cWL l.pc = some i)
    (hl : lower i = some ops) : ∀ e ∈ (MOp.run sem ops (view l)).2, MissesRd Zk e := by
  unfold kmissOk at h
  rw [hi] at h
  cases i
  case ldr w sz signed rt addr =>
    cases hb : kbase addr with
    | none => simp only [hb] at h; cases h
    | some bo =>
      obtain ⟨b, off⟩ := bo
      cases hv : (C.kv l.pc).lookup (.gpr b) with
      | none => simp only [hb, hv] at h; cases h
      | some v =>
        simp only [hb, hv, Bool.and_eq_true, decide_eq_true_eq] at h
        have hreg : (view l).reg (.gpr b) = v := hk _ (lookup_mem hv)
        have hrd : l.readReg64 (.gpr b) = v := by
          simp only [Arm64.State.readReg64, beq_iff_eq, h.1, ite_false]
          exact hreg
        have hea : A64.ea l addr = v + off := by
          unfold kbase at hb
          split at hb <;> cases hb <;> simp [A64.ea, Arm64.evalAddrMode, hrd]
        intro e he
        rw [ldr_events hl l e he, hea]
        exact missZc_sound h.2
  all_goals simp at h

end NoCompiler.Unzip.Prog
