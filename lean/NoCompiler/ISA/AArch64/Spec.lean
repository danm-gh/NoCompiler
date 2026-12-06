import NoCompiler.ISA.AArch64.Machine

/-
Function specifications for AArch64 under AAPCS64 (the counterpart of NoCompiler/Spec.lean).

`VerifiedImg c D entry spec`: called at `entry` with a return address (x30) outside its code
`D`, a 16-byte aligned sp, the memory it may touch mapped with the matching hardware
permission and none of it writable over the code image, and the precondition, every execution

* stays inside `D` until it returns to the entry x30, never faults, and terminates;
* touches only `reads`, `writes` and the `stack` bytes below sp;
* returns with sp, x19 to x29 and the low 64 bits of v8 to v15 as they were (AAPCS64's
  callee-saved state), and the postcondition.

The calling convention is Linux AAPCS64: x18 is a temporary (not preserved), as are x16/x17,
x30 and the flags. On platforms where x18 is reserved (Android, Fuchsia, Windows, Darwin) these
results say nothing about x18. The environment assumed: one thread, no signal handlers and no
other writer of the memory a function holds, which is what makes the stack relative to the entry
sp and the run's memory frame meaningful (docs/isa/trust.md).

Part of the trusted base of an AArch64 result.
-/
namespace NoCompiler.A64

/-- The general-purpose registers a callee gives back unchanged: x19 to x29, and sp (31). -/
def preservedRegs : List Reg := [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31]

/-- AAPCS64's callee-saved state: `preservedRegs`, and the low halves of v8 to v15. -/
def Preserved (s s' : Arm64.State) : Prop :=
  (∀ r ∈ preservedRegs, reg s' r = reg s r) ∧
  ∀ i : Nat, 8 ≤ i → i < 16 →
    (s'.vregs.read (BitVec.ofNat 5 i)).truncate 64 = (s.vregs.read (BitVec.ofNat 5 i)).truncate 64

structure Spec (α : Type) where
  pre : α → Arm64.State → Prop
  /-- On return: the entry state, the state at the return address. -/
  post : α → Arm64.State → Arm64.State → Prop
  reads : α → Arm64.State → List Region := fun _ _ => []
  writes : α → Arm64.State → List Region := fun _ _ => []
  /-- Bytes of stack below the entry sp the function may use. -/
  stack : Nat := 0
  /-- If the function may end the process instead of returning (RISC-V's `onExit`). -/
  mayExit : Prop := True

namespace Spec
variable {α : Type}

def stackRegion (s : Arm64.State) (n : Nat) : Region := ⟨reg s Reg.sp - BitVec.ofNat 64 n, n⟩

def perm (sp : Spec α) (a : α) (s : Arm64.State) : Perm :=
  { rd := sp.reads a s, wr := sp.writes a s ++ [stackRegion s sp.stack] }

/-- How a run of the function ends, seen from its entry state `s`: it returns to x30 with the
    callee-saved state and the postcondition, or it ended the process (`exit`; RISC-V's
    `onExit`), if `mayExit` allows it (a typed signature: `σ.exits`); a run that ends the
    process promises nothing more. -/
def Done (sp : Spec α) (a : α) (s s' : Arm64.State) : Prop :=
  (s'.status = .Running ∧ s'.pc = reg s Reg.x30 ∧ Preserved s s' ∧ sp.post a s s') ∨
    (sp.mayExit ∧ ∃ code, s'.status = .Exited code)

end Spec

/-- The memory a permission allows is mapped with the hardware permission it needs: readable
    bytes readable, writable bytes writable (upstream's `canRead`/`canWrite`, one byte each).
    An assumption about the environment: the loader and the caller map what they lend. -/
def Mapped (P : Perm) (m : Arm64.Memory) : Prop :=
  (∀ x, P.readable x → m.canRead x 1 = true) ∧ (∀ x, P.writable x → m.canWrite x 1 = true)

/-- No byte the permission lets a run write lies in the code image (RISC-V's `Protected`,
    NoCompiler/Adequacy.lean): the instructions a proof executes from `c` cannot be overwritten
    by the run. An assumption about the caller and the loader (W^X: the text is not lent
    writable); no proof uses it yet, it is there so that a result does not claim more than the
    machine (which fetches from memory) does. -/
def Protected (c : Code) (P : Perm) : Prop := ∀ x, P.writable x → ¬ c.mem x

/-- The conditions under which a function may be entered. -/
structure Entry (D : Dom) (entry : Word) (s : Arm64.State) : Prop where
  pc : s.pc = entry
  live : s.status = .Running
  ret : ¬ D.mem (reg s Reg.x30)
  retAligned : aligned (reg s Reg.x30) 4
  sp : aligned (reg s Reg.sp) 16

/-- What a run did to the memory: the bytes the permission does not let it write are as they
    were, every byte keeps its permission, and none became lazily freed (stores clear
    `lazyFree`, nothing sets it). What a caller relies on across a call. -/
def Frame (P : Perm) (m m' : Arm64.Memory) : Prop :=
  (∀ x, ¬ P.writable x → m'.read8 x = m.read8 x) ∧ (∀ a, m'.perm a = m.perm a) ∧
    (∀ a, m'.isLazyFree a = true → m.isLazyFree a = true)

/-- `VerifiedImg`, and every run's memory as `Frame` says: the form a callee's guarantee takes. -/
def VerifiedImgF {α : Type} (c : Code) (D : Dom) (entry : Word) (sp : Spec α) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → Mapped (sp.perm a s) s.mem →
    Protected c (sp.perm a s) → Exec c (sp.perm a s) D (fun s' => sp.Done a s s' ∧ Frame (sp.perm a s) s.mem s'.mem) s

def VerifiedImg {α : Type} (c : Code) (D : Dom) (entry : Word) (sp : Spec α) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → Mapped (sp.perm a s) s.mem →
    Protected c (sp.perm a s) → Exec c (sp.perm a s) D (sp.Done a s) s

/-- `VerifiedImgF` without termination (a `partial` function): every prefix of every run is
    safe, and where a run returns the exit conditions and the frame hold. -/
def VerifiedImgFP {α : Type} (c : Code) (D : Dom) (entry : Word) (sp : Spec α) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → Mapped (sp.perm a s) s.mem →
    Protected c (sp.perm a s) → ExecP c (sp.perm a s) D (fun s' => sp.Done a s s' ∧ Frame (sp.perm a s) s.mem s'.mem) s

theorem VerifiedImgF.partial {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    (h : VerifiedImgF c D entry sp) : VerifiedImgFP c D entry sp :=
  fun a s he hp hm hc => Core.ReachP.of_reach (h a s he hp hm hc)

theorem VerifiedImgF.verified {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    (h : VerifiedImgF c D entry sp) : VerifiedImg c D entry sp :=
  fun a s he hp hm hc => Core.Exec.mono (fun _ h => h.1) (h a s he hp hm hc)

end NoCompiler.A64
