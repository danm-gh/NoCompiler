import Arm64.Trusted.ISA.Eval
import NoCompiler.Step
import NoCompiler.Typed.Lang

/-
The environment of `svc #0` on AArch64: what a system call does (docs/isa/environment.md,
docs/typed/decisions.md A64-24).

The ISA hands `svc #0` to the kernel, so upstream's semantics leaves it to a handler
(`Arm64.execInstWithSvc svc`). nocompiler's machine takes the handler as a contract
(`SysContract`): the calls it admits, each by its number in x8 (`SysCall`), with

* the buffer it may read or write (a pointer and a length register),
* what it returns in x0 (a constraint on the result and the length),
* whether it ends the process;

and a handler relation (`step`, the kernel's choices left open) that keeps to them (`sound`):
a returning call changes x0 and the bytes of a buffer it writes, nothing else the proofs read
(the other general registers, sp, the vector registers, the flags, the memory permissions), and
continues at pc + 4. A call outside the contract has no step, so no result is about a run that
makes one.

The machine uses `sysEnv`, the Linux AArch64 user-space model (`linux`, the counterpart of
RISC-V's NoCompiler/Env.lean, decision I31). It admits four calls, asm-generic numbers, number in
x8, arguments in x0 to x5, result in x0:

* read(fd, buf, n), 63: writes at most the n bytes at buf; an error −e with 1 ≤ e ≤ 4095, or a
  count 0 ≤ r ≤ min(n, 0x7ffff000) (Linux MAX_RW_COUNT).
* write(fd, buf, n), 64: reads at most the n bytes at buf; an error, or a count as for read,
  with r ≥ 1 when n ≥ 1 (Linux returns no zero-length write for a nonzero request on pipes,
  terminals, sockets and regular files).
* exit(code), 93, and exit_group(code), 94: the process ends with status x0.

What is not modelled: which bytes a write emits and a read stores (a read leaves its buffer
any bytes), file descriptors, signals (no handler runs), other threads or processes writing
this process's memory. A firmware contract (another kernel, a hypervisor call table) is a
second `SysContract`; the checker's rule and its proof take any contract.

Part of the trusted base of an AArch64 result that makes system calls (docs/isa/trust.md).
-/
namespace NoCompiler.A64
open NoCompiler.Typed

/-- General register `i` (x0 to x30). -/
def xr (s : Arm64.State) (i : Nat) : Word := s.regs.read (BitVec.ofNat 5 i)

/-- One system call of a contract. -/
structure SysCall where
  /-- Its number, in x8. -/
  num : Word
  /-- Its buffer: `some (p, n, w)` is the `x_n` bytes at `x_p`, written by the call when `w`,
      read when not. -/
  buf : Option (Nat × Nat × Bool) := none
  /-- What it returns in x0: a constraint on the result (variable 0, x0 read as an integer
      modulo 2^64) and the buffer's length (variable 1). -/
  res : Constr := .tt
  /-- It ends the process, with status x0. -/
  exits : Bool := false

namespace SysCall
variable (c : SysCall)

/-- The buffer's length at `s` (0 without a buffer). -/
def len (s : Arm64.State) : Nat :=
  match c.buf with
  | some (_, n, _) => (xr s n).toNat
  | none => 0

/-- `x` is a byte of the buffer at `s`. -/
def inBuf (s : Arm64.State) (x : Word) : Prop :=
  match c.buf with
  | some (p, _, _) => (x - xr s p).toNat < c.len s
  | none => False

/-- The call writes its buffer. -/
def writes : Bool :=
  match c.buf with
  | some (_, _, w) => w
  | none => false

/-- What a call may do, from the state at the `svc` to the state after it. -/
def Allowed (s s' : Arm64.State) : Prop :=
  if c.exits then s' = s.setStatus (.Exited (xr s 0))
  else
    s'.status = .Running ∧ s'.pc = s.pc + 4#64 ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      s'.pstate = s.pstate ∧
      (∃ r : Int, s'.regs = s.regs.write 0#5 (BitVec.ofInt 64 r) ∧
        c.res.eval (fun v => if v = 0 then r else (c.len s : Int)) = true) ∧
      (∀ x, ¬ (c.writes = true ∧ c.inBuf s x) → s'.mem.read8 x = s.mem.read8 x) ∧
      (∀ a, s'.mem.perm a = s.mem.perm a) ∧
      (∀ a, s'.mem.isLazyFree a = true → s.mem.isLazyFree a = true)

/-- The call's accesses lie in the permission: a written buffer writable, a read one readable. -/
def Ok (P : Perm) (s : Arm64.State) : Prop :=
  ∀ x, c.inBuf s x → if c.writes then P.writable x else P.readable x

end SysCall

/-- A system-call contract: the calls, by distinct numbers, and the handler, which keeps to
    them. -/
structure SysContract where
  calls : List SysCall
  nodup : (calls.map (·.num)).Nodup
  /-- The handler: the states `svc #0` may lead to. -/
  step : Arm64.State → Arm64.State → Prop
  sound : ∀ s s', step s s' → ∃ c ∈ calls, xr s 8 = c.num ∧ c.Allowed s s'
  /-- A call of the contract, made by a running process, has an outcome. -/
  total : ∀ s, s.status = .Running → (∃ c ∈ calls, xr s 8 = c.num) → ∃ s', step s s'

/-- The call at `s` is one of the contract's and its accesses lie in `P`. -/
def SysContract.Ok (K : SysContract) (P : Perm) (s : Arm64.State) : Prop :=
  ∃ c ∈ K.calls, xr s 8 = c.num ∧ c.Ok P s

/-! ### Linux AArch64 -/

/-- A read's (`write = false`) or write's result: an error −e with 1 ≤ e ≤ 4095, or a count
    0 ≤ r ≤ min(n, 0x7ffff000), at least 1 for a write of n ≥ 1 bytes. -/
def linuxRW (write : Bool) : Constr :=
  let r := IExpr.var 0
  let n := IExpr.var 1
  .or (.and (.le (.lit (-4095)) r) (.le r (.lit (-1))))
    (.and (.le (.lit 0) r) (.and (.le r n) (.and (.le r (.lit 0x7ffff000))
      (if write then .or (.not (.le (.lit 1) n)) (.le (.lit 1) r) else .tt))))

def linuxCalls : List SysCall :=
  [{ num := 63, buf := some (1, 2, true), res := linuxRW false },
   { num := 64, buf := some (1, 2, false), res := linuxRW true },
   { num := 93, exits := true },
   { num := 94, exits := true }]

/-- Linux AArch64 user space: a call does what its entry in `linuxCalls` allows. -/
def linux : SysContract where
  calls := linuxCalls
  nodup := by decide
  step s s' := ∃ c ∈ linuxCalls, xr s 8 = c.num ∧ c.Allowed s s'
  sound _ _ h := h
  total s hrun := by
    rintro ⟨c, hc, hn⟩
    by_cases hx : c.exits = true
    · exact ⟨_, c, hc, hn, by unfold SysCall.Allowed; rw [if_pos hx]⟩
    · refine ⟨{ s with regs := s.regs.write 0#5 (BitVec.ofInt 64 (-1)), pc := s.pc + 4#64 }, c, hc, hn, ?_⟩
      unfold SysCall.Allowed
      rw [if_neg hx]
      refine ⟨hrun, rfl, rfl, rfl, rfl, ⟨-1, rfl, ?_⟩, fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩
      simp only [linuxCalls, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simp_all [linuxRW, Constr.eval, IExpr.eval_lit, IExpr.eval_var]

/-- The handler of the machine (`A64.Step`'s `svc`). -/
def sysEnv : SysContract := linux

end NoCompiler.A64
