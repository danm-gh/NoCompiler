import NoCompiler.ISA.Armv7EM.Machine

/-
Function specifications for ARMv7E-M under AAPCS32 (counterpart of A64/Spec.lean and Spec.lean).

AAPCS32 calling convention assumptions (part of the trusted base):
* Callee-saved core registers: `r4..r11` (v1..v8, with r9 as standard callee-saved v6 matching
  clang's `Tag_ABI_PCS_R9_use = 0`) and `sp` (`r13`).
* Caller-saved / volatile registers: `r0..r3`, `r12` (ip), `lr` (`r14`), APSR (`N, Z, C, V, Q`).
* Stack alignment at public interface: 8-byte aligned (`aligned32 (s.reg sp) 8`), matching AAPCS32
  and `Tag_ABI_align_preserved = 1`.
* Thumb interworking return address in `lr`: bit 0 MUST be 1 (`lr.getLsbD 0 = true`), not an
  `EXC_RETURN` (`lr < 0xF0000000`), and the return PC `lr &&& ~1` MUST lie outside `D`.
* Entry `itState = 0` (cannot enter a public function mid-IT block).
* Single-threaded, no interrupts/exceptions/MMIO, no other writer of held memory.
-/
namespace NoCompiler.Armv7em

/-- AAPCS32 callee-saved core registers: r4..r11 and sp (r13). -/
def preservedRegs : List Reg4 :=
  [Reg4.r4, Reg4.r5, Reg4.r6, Reg4.r7, Reg4.r8, Reg4.r9, Reg4.r10, Reg4.r11, Reg4.sp]

/-- Callee-saved core registers match between entry `s` and return `s'`. -/
def Preserved (s s' : State) : Prop :=
  ∀ r ∈ preservedRegs, s'.reg r = s.reg r

/-- The 2-byte-aligned Thumb return PC encoded in `lr`. -/
def returnPc (lrVal : Word32) : Addr32 := lrVal &&& 0xFFFFFFFE#32

structure Spec (α : Type) where
  pre : α → State → Prop
  post : α → State → State → Prop
  reads : α → State → List Region32 := fun _ _ => []
  writes : α → State → List Region32 := fun _ _ => []
  /-- Bytes of stack below entry `sp` the function and its callees may use. -/
  stack : Nat := 0

namespace Spec
variable {α : Type}

def stackRegion (s : State) (n : Nat) : Region32 :=
  ⟨s.reg Reg4.sp - BitVec.ofNat 32 n, n⟩

def perm (sp : Spec α) (a : α) (s : State) : Perm32 :=
  { rd := sp.reads a s, wr := sp.writes a s ++ [stackRegion s sp.stack] }

/-- On return: running, `pc = lr & ~1`, `itState = 0`, AAPCS32 callee-saved registers preserved,
    and postcondition holds. -/
def Done (sp : Spec α) (a : α) (s s' : State) : Prop :=
  s'.halted = false ∧ s'.pc = returnPc (s.reg Reg4.lr) ∧ s'.itState = 0#8 ∧
    Preserved s s' ∧ sp.post a s s'

end Spec

/-- Entry preconditions for an AAPCS32 ARMv7E-M function at `entry` in code domain `D`. -/
structure Entry (D : Dom32) (entry : Addr32) (s : State) : Prop where
  pc : s.pc = entry
  pcEven : entry.getLsbD 0 = false
  live : s.halted = false
  itClear : s.itState = 0#8
  lrThumb : (s.reg Reg4.lr).getLsbD 0 = true
  lrNotExc : (s.reg Reg4.lr).toNat < 0xF0000000
  retOutside : ¬ D.mem (returnPc (s.reg Reg4.lr))
  spAligned : aligned32 (s.reg Reg4.sp) 8

/-- Memory frame: bytes not writable under `P` are unchanged. -/
def Frame (P : Perm32) (m m' : Addr32 → Byte) : Prop :=
  ∀ x, ¬ P.writable x → m' x = m x

/-- Total specification with memory frame under architectural profile `prof`. -/
def VerifiedImgF {α : Type} (prof : Profile) (c : Code) (D : Dom32) (entry : Addr32)
    (sp : Spec α) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → Protected c (sp.perm a s) →
    Exec prof c (sp.perm a s) D (fun s' => sp.Done a s s' ∧ Frame (sp.perm a s) s.mem s'.mem) s

/-- Total specification without explicit frame conjunct. -/
def VerifiedImg {α : Type} (prof : Profile) (c : Code) (D : Dom32) (entry : Addr32)
    (sp : Spec α) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → Protected c (sp.perm a s) →
    Exec prof c (sp.perm a s) D (sp.Done a s) s

/-- Partial specification (every finite prefix is safe; if it returns, `Done` and `Frame` hold). -/
def VerifiedImgFP {α : Type} (prof : Profile) (c : Code) (D : Dom32) (entry : Addr32)
    (sp : Spec α) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → Protected c (sp.perm a s) →
    ExecP prof c (sp.perm a s) D (fun s' => sp.Done a s s' ∧ Frame (sp.perm a s) s.mem s'.mem) s

theorem VerifiedImgF.partial {α : Type} {prof : Profile} {c : Code} {D : Dom32} {entry : Addr32}
    {sp : Spec α} (h : VerifiedImgF prof c D entry sp) : VerifiedImgFP prof c D entry sp :=
  fun a s he hp hpr => Core.ReachP.of_reach (h a s he hp hpr)

theorem VerifiedImgF.verified {α : Type} {prof : Profile} {c : Code} {D : Dom32} {entry : Addr32}
    {sp : Spec α} (h : VerifiedImgF prof c D entry sp) : VerifiedImg prof c D entry sp :=
  fun a s he hp hpr => Core.Exec.mono (fun _ h => h.1) (h a s he hp hpr)

end NoCompiler.Armv7em
