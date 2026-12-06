# Execution: the machine and the step relations

Every guarantee is a statement about runs of a step relation over the Lean machine model. This
page defines the RV64 relations; AArch64 (`A64.Step`, `HwStepUp`) and ARMv7E-M (`Armv7em.Step`)
have the same shape ([isa/armv7em.md](../implementation/isa/armv7em.md), [trust.md](../trust.md#trusted-aarch64)).
The system-call model is in [specification/environment.md](environment.md). What the results built on
these relations claim is in [memory-safety.md](memory-safety.md) and [equivalence.md](equivalence.md).

## Two step relations

- `HwStep` is the machine: fetch the 32-bit word at `pc` from memory, decode it
  (`lean/isa/rv64/NoCompiler/Isa.lean`), execute it (`lean/isa/rv64/NoCompiler/Machine.lean`), or hand an
  `ecall` to the environment model (`lean/NoCompiler/Env.lean`, [environment.md](environment.md)).
  It checks no permission.
- `Step c P` is what proofs and the checker reason about. The instruction comes from the
  code image `c` (the `.text` words), not from memory, and every load, store and syscall
  buffer must lie in the permission `P`.

A misaligned access, a jump to an address that is not a multiple of 4, an undecodable
word and an unmodelled syscall have no successor in either relation.

## Permissions are byte by byte

A `Perm` is two lists of regions: `rd` (read only) and `wr` (read and write). A region is
`size` bytes from `base`, wrapping at 2^64. `P.canRead a n` says that every one of the `n`
bytes from `a` is readable; `P.canWrite a n` says the same for writing. The bytes need not
lie in one region, so a capability returned by `give` may span two regions of the
receiver's permission (design note, decision 10). `Perm.canRead_of_covers` and
`Perm.canWrite_of_covers` give the one-region case.

## Reach and Exec

`Reach c P D Q s` says that every execution from `s` reaches a state satisfying `Q`. Until
it does, the execution stays inside the code region `D`, takes only `Step c P` steps and
never gets stuck. It is inductive, so every execution is finite: termination is part of
the claim. Where the environment chooses (how many bytes a `write` takes, what a `read`
returns), every choice must reach `Q`.

`Exec c P D Q s` is `Reach` stopped at the first state that leaves `D` or has exited. Seen
from inside a function, that first state is its return.

The program logic is proved from these definitions, not trusted: `Reach.mono`,
`Reach.bind`, `Reach.trans`, `Reach.inv`, `Reach.loop` (an invariant and a decreasing
measure), `Reach.exec_step` and `Reach.sys_step`.
