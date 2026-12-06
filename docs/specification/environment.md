# The environment model

What a system call does. The ISA does not say, so `lean/NoCompiler/Env.lean` (RISC-V) and
`lean/NoCompiler/A64/Env.lean` (AArch64) state it as a relation: every choice the kernel may make
is left open, and a proof must hold for all of them. Both are part of the trusted base
([trust.md](../trust.md)).

## The calls

| Number | Call | Outcomes |
| --- | --- | --- |
| 64 | `write(fd, buf, n)` | `0 ≤ r ≤ min(n, 0x7ffff000)` bytes written, `r ≥ 1` when `n ≥ 1`; or an error `−e`, `1 ≤ e ≤ 4095` |
| 63 | `read(fd, buf, n)` | any bytes, at most `min(n, 0x7ffff000)`, stored at `buf`; `r = 0` is end of file; or an error |
| 93, 94 | `exit`, `exit_group` | the process ends |

Any other number has no step, so no proof about code that makes one succeeds. `write` needs
`buf[0, n)` readable and `read` needs it writable, so an overrun through a syscall is a
memory-safety violation like one through a store.

| | RISC-V | AArch64 |
| --- | --- | --- |
| Number, arguments, result | `a7`; `a0`–`a5`; `a0` | `x8`; `x0`–`x5`; `x0` (`svc #0` only) |
| After the call | every other register kept, `pc + 4` | every other register, sp, vector registers and flags kept, `pc + 4` |
| Event trace | yes: `write fd bytes`, `read fd bytes`, `exit code` (fd is the low 32 bits) | no: results say nothing about what is written or read |
| Contract | fixed | `SysContract`; Linux is one instance (`sysEnv := linux`) and the adequacy theorems assume the kernel keeps to it (`HandlerOk`) |

A specification can state what a function adds to the RISC-V trace, for example that the bytes
of every `write` to fd 1 form a message. A short write is a possible outcome, so a printing
function must loop, and `r ≥ 1` is what makes that loop terminate.

## Assumptions about the kernel

- the calling convention above;
- `MAX_RW_COUNT` is 0x7ffff000 (4 KiB pages);
- a `write` of `n ≥ 1` bytes never returns 0 (true for pipes, terminals, sockets and regular
  files; a device driver could differ);
- one thread, no signal handler, no other writer of this process's memory;
- only the four calls above exist.

Not modelled: `mmap`, `brk` (allocation is an unsafe contract), named files, signals, threads,
the vDSO.

## In the type system

An `ecall`/`svc` is checked like a call against one signature per number: the number register
must be a known constant 63, 64, 93 or 94; `write` borrows its buffer `ro` and `read` `rw`; the
result is an error or a count as above; `exit` does not return.

## AArch64 specifics

- Calling convention AAPCS64: on return sp, x19–x29 and the low 64 bits of v8–v15 are as on
  entry and control is at the entry x30 (`A64.Preserved`). x16, x17 and x18 are clobbered by
  calls.
- Alignment: the model faults on misalignment only where the architecture always does (sp-based
  accesses with misaligned sp, atomics, exclusives, acquire/release). Ordinary unaligned
  `ldr`/`str` succeed, as on Normal memory with `SCTLR_ELx.A = 0`. On targets with the MMU off
  or on Device memory, results hold only for code whose accesses are aligned.
- Link with `ld.lld --no-relax` so the image keeps the `adrp`/`add :lo12:` pairs that were
  checked.
