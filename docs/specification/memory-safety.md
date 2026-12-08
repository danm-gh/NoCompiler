# Memory safety: what a safety theorem says

Every safety result is one statement, `VerifiedImg`, about a function in a code image: entered as its specification allows, every run stays inside the memory the specification grants, never faults, and ends as the specification promises. A function the type checker accepts, an unsafe function proved by hand and an assumed contract all state this same thing for the specification a signature means (⟦σ⟧). This page defines it for RV64; AArch64 and ARMv7E-M (Thumb-2) have the same shape over their own machine models ([isa.md](../implementation/isa.md)).

```mermaid
flowchart LR
  sig["signature σ (#: annotations)"] -->|"⟦σ⟧"| spec["Spec"]
  spec --> vi["VerifiedImg c D entry spec = Meets"]
  step["Step c P (permission-checked)"] --> exec["Reach / Exec"]
  exec --> vi
  vi -->|"adequacy: Code.Loaded, Protected"| hw["every HwStep run is safe, ends in Done, terminates"]
  env["system-call model"] --> step
```

## The machine and two step relations

- `HwStep` is the machine: fetch the instruction word at `pc` from memory, decode it, execute it, or hand a system call to the environment model. It checks no permission.
- `Step c P` is what proofs and checkers reason about: the instruction comes from the code image `c` (not from memory), and every load, store and system-call buffer must lie in the permission `P`.

A misaligned access, a jump to a misaligned address, an undecodable word and an unmodelled system call have no successor in either relation, so "never gets stuck" means "never faults".

A permission `Perm` is two lists of regions, read-only and read-write. A region is `size` bytes from `base`, wrapping at 2^64. `P.canRead a n` says each of the `n` bytes from `a` is readable (not necessarily all in one region); `canWrite` likewise.

## Reach and Exec

`Reach c P D Q s`: every execution from `s` reaches a state satisfying `Q`; until it does, it stays in the code region `D`, takes only `Step c P` steps and never gets stuck. It is inductive, so every execution is finite: termination is part of the claim. Where the environment chooses (how many bytes a `write` takes, what a `read` returns), every choice must reach `Q`.

`Exec c P D Q s` is `Reach` stopped at the first state that leaves `D` or has exited. Seen from inside a function, that state is its return.

The partial versions `ReachP` / `ExecP` say the same for every finite prefix, without termination.

The program logic (`Reach.mono`, `Reach.bind`, `Reach.trans`, `Reach.loop` with an invariant and a decreasing measure, …) is proved from these definitions, not trusted.

## Spec and VerifiedImg

```lean
structure Spec (α : Type) where
  pre    : α → State → Prop                 -- on entry
  post   : α → State → State → Prop         -- entry state, state at the return address
  onExit : α → State → State → Prop := ...  -- if it may end the process; False by default
  reads  : α → State → List Region := []    -- memory it may read
  writes : α → State → List Region := []    -- memory it may read and write
  stack  : Nat := 0                         -- bytes below the entry sp it may use

def VerifiedImg (c : Code) (D : Dom) (entry : Word) (sp : Spec α) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → Exec c (sp.perm a s) D (sp.Done a s) s
```

`α` holds the logical arguments; regions may depend on them and on the entry state. The permission `sp.perm a s` grants `reads` for reading and `writes` plus `[sp - stack, sp)` for both.

`Entry D entry s`: `pc` is at the entry, the process has not exited, the return address is outside `D` and aligned, and `sp` is 16-byte aligned. `D` is the code of the function and of everything it calls; a return address outside `D` is what makes "leaving `D`" mean "returning".

`sp.Done a s s'` holds when either the function returned (`pc` at the entry return address, callee-saved registers as on entry — `Preserved` — and `post`), or the process exited and `onExit` holds.

`VerifiedImgP` is the partial version (every prefix is safe; a run that finishes satisfies `Done`).

## What follows from VerifiedImg

- **Frame** (`VerifiedImg.frame`): memory the permission does not let the function write is unchanged at the end.
- **Calls** (`VerifiedImg.call`): a caller with region `D` and permission `P` may call a verified function whose region lies in `D` and whose permission is below `P`, and continue from every way the callee can end. A caller uses the callee's specification, never its code.
- **Hardware adequacy** (`VerifiedImg.hw`): if memory holds the image on entry (`Code.Loaded`) and nothing the function may write overlaps the code (`Protected`), every `HwStep` run from an entry state can always step while inside `D` and every step is allowed by the permission (`Exec.hw_safe`), satisfies `Done` when it leaves `D` or exits (`Exec.hw_final`), and cannot stay in `D` forever (`Exec.hw_terminates`). `VerifiedImgP.hw` gives the first two for every finite run.

"Memory safety" is therefore three separate claims — permission safety, fault freedom, and (for total results) termination — all about the Lean machine model. That the model matches the processor is a tested assumption ([trust.md](../trust.md)).

## ⟦σ⟧: a signature as a Spec

The type language ([syntax.md](../reference/syntax.md)) has index expressions with Presburger constraints, integers `int(e)`, byte capabilities `e ↦ bytes[n] ro|rw` with fields, opaque tokens and guarded capabilities, and signatures with `in`, `borrow`, `take`, `where`, `out`, `give` and `stack`. ⟦σ⟧ turns a signature `σ` into `σ.spec T : Spec (Val × TokFp)`: the logical argument is a valuation of the index variables plus a footprint per token, and `T` gives each token's invariant (`TokDef`), which may depend only on the bytes of its footprint.

- `pre`: the registers are as `in` says, the entry constraint holds, every borrowed and taken capability is valid, and the writable capabilities, tokens and stack do not overlap.
- Permission: each capability's region (read-only for `ro`, writable for `rw` and for tokens), plus the stack.
- `post`: the `out` registers have their types under an extension of the entry valuation and the exit constraint holds; borrowed capabilities (with exit fields) and given ones are valid and separated; every byte of a given capability or returned token comes from the `take` capabilities and borrowed tokens.
- A run that ends the process promises nothing more.

`Meets c D entry T σ := VerifiedImg c D entry (σ.spec T)`, and `MeetsP` is the partial version. AArch64 and ARMv7E-M have `Meets`, `MeetsFP` (partial, frame included) and `MeetsFA` (with calls to external callees, under the hypothesis that those callees meet their signatures).

Nothing enforces a specification at run time. The theorem is conditional: callers discharge callee preconditions (the checker does so at each call), and the preconditions of the outermost function are the assumptions of the whole result.

## The system-call model

The ISA does not say what a system call does, so the environment model states it as a relation: every choice the kernel may make is left open, and a proof must hold for all of them. It is part of the trusted base.

| Number | Call | Outcomes |
| --- | --- | --- |
| 64 | `write(fd, buf, n)` | `0 ≤ r ≤ min(n, 0x7ffff000)` bytes written, `r ≥ 1` when `n ≥ 1`; or an error `−e`, `1 ≤ e ≤ 4095` |
| 63 | `read(fd, buf, n)` | any bytes, at most `min(n, 0x7ffff000)`, stored at `buf`; `r = 0` is end of file; or an error |
| 93, 94 | `exit`, `exit_group` | the process ends |

Any other number has no step, so no proof about code that makes one succeeds. `write` needs `buf[0, n)` readable and `read` needs it writable, so an overrun through a system call is a violation like one through a store. The type checker checks `ecall`/`svc` like a call against one signature per number (the number register must be a known constant).

| | RV64 | AArch64 |
| --- | --- | --- |
| Number, arguments, result | `a7`; `a0`–`a5`; `a0` | `x8`; `x0`–`x5`; `x0` (`svc #0`) |
| After the call | other registers kept, `pc + 4` | other registers, sp, vector registers and flags kept, `pc + 4` |
| Event trace | `write fd bytes`, `read fd bytes`, `exit code` | none: results say nothing about what is written or read |
| Contract | fixed | `SysContract`, Linux is one instance; adequacy assumes the kernel keeps to it (`HandlerOk`) |

A RISC-V specification can state what a function adds to the trace. A short write is a possible outcome, so a printing function must loop, and `r ≥ 1` is what makes the loop terminate. ARMv7E-M (bare metal) has no system-call model: system instructions are refused.

Assumptions about the kernel: the calling convention above; `MAX_RW_COUNT` is 0x7ffff000; a `write` of `n ≥ 1` bytes never returns 0; one thread, no signal handler, no other writer of the process's memory; only these calls exist. Not modelled: `mmap`, `brk` (allocation is an unsafe contract), files, signals, threads, the vDSO.

AArch64 specifics: on return sp, x19–x29 and the low 64 bits of v8–v15 are as on entry (AAPCS64); x16–x18 are clobbered by calls. The model faults on misalignment only where the architecture always does (sp-based accesses with misaligned sp, atomics, exclusives, acquire/release); ordinary unaligned `ldr`/`str` succeed, as on Normal memory with alignment checking off, so on targets with the MMU off or on Device memory results hold only for code whose accesses are aligned. Link with `ld.lld --no-relax` so the image keeps the `adrp`/`add` pairs that were checked.
