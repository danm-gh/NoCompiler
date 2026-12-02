# The environment model

`ecall` hands control to the Linux kernel, and the ISA says nothing about
what happens next. `lean/NoCompiler/Env.lean` says what nocompiler assumes happens, for
the four syscalls it admits. It is a relation, not a function: the
kernel's choices are left open, and a proof has to hold for every one of
them. It is part of the trusted base ([trust.md](trust.md)).

## Calling convention

The RISC-V Linux convention: number in `a7`, arguments in `a0` to `a5`,
result in `a0`. Every other register is preserved and execution continues
at `pc + 4`.

## The syscalls

| Number | Call | Outcomes |
| --- | --- | --- |
| 64 | `write(fd, buf, n)` | `r` bytes accepted, `0 <= r <= min(n, 0x7ffff000)`, and `r >= 1` when `n >= 1`; event `write (fd & 0xffffffff) (first r bytes of buf)`. Or an error `-e`, `1 <= e <= 4095`, no event. |
| 63 | `read(fd, buf, n)` | any byte string `ds` with `length ds <= min(n, 0x7ffff000)` stored at `buf`; event `read (fd & 0xffffffff) ds`; `a0 = length ds` (0 is end of file). Or an error, no event. |
| 93, 94 | `exit(code)`, `exit_group(code)` | the process ends with status `code`; event `exit code`. |

The fd in an event is the register's low 32 bits, as Linux reads `unsigned int fd` (user decision 2026-11-22 (6)).

Any other syscall number has no successor, so no proof about code that makes
one goes through.

The permission side: `write` needs `buf[0, n)` readable and `read` needs it
writable (`SysOk` in `lean/NoCompiler/Step.lean`). That is what makes a buffer
overrun through a syscall a memory-safety violation, like one through a
store.

## Events

The state carries `trace`, the list of events so far. A specification
states what a function adds to it, for example that the bytes of every
`write` to fd 1, concatenated, are the message, or that an error was
returned. A short write is one of the outcomes, so a function that prints a
buffer has to loop until it is all written, and its proof has to show that
the loop terminates. That is what `r >= 1` gives.

## Assumptions

Each of these is an assumption about the kernel, not something proved:

- the calling convention above;
- `MAX_RW_COUNT` of 0x7ffff000 on 4 KiB pages;
- a `write` with `n >= 1` never returns 0. Linux does not for pipes,
  terminals, sockets or regular files; a device driver could;
- no signal handler runs, there is one thread, and no other process writes
  this process's memory;
- the four numbers above are the only syscalls.

## In the type system

The design note's syscall rule ("システムコール") checks an `ecall` like a call, against one
signature per syscall number. `a7` must be the constant 63, 64, 93 or 94. `write` borrows
its buffer `ro`, `read` borrows it `rw`, and the result is `a0: int(r)` with
`−4095 ≤ r ≤ n` and `r ≤ 0x7ffff000`. Every other register is preserved, and `exit` does not
return. The note says these signatures should follow from `Env.lean`, but that has not
been checked yet.

## Not modelled yet

`mmap`, `brk` and other memory management (so allocation is an unsafe contract, not
something a safe function does through a syscall), files as named objects (a file descriptor is only a stream of
bytes in and out), signals, threads, and the vDSO.

## AArch64 (`lean/NoCompiler/A64`; decisions: docs/typed/decisions.md, A64-1 to A64-24)

- Semantics: the ISA layer of google-deepmind/code-verification `arm64-semantics`, vendored
  unmodified in `lean/Arm64/Trusted/ISA/` (`scripts/arm64/check-vendor.sh`). `A64.exec` is
  `execInstWithSvc noSyscalls` (upstream's fail-closed handler); `svc #0` steps by `Step.svc`
  under the system-call model below.
- System calls (`lean/NoCompiler/A64/Env.lean`, decision A64-24): the Linux AArch64 user-space
  ABI, the counterpart of the RISC-V model above. Number in x8, arguments in x0 to x5, result
  in x0, every other general register, sp, the vector registers and the flags kept, control at
  pc + 4. The same four calls with the asm-generic numbers: read 63, write 64, exit 93,
  exit_group 94, with the same results (an error −e with 1 ≤ e ≤ 4095, or a count
  0 ≤ r ≤ min(n, 0x7ffff000), r ≥ 1 for a write of n ≥ 1 bytes). read may leave any bytes in
  its buffer and changes no other byte; write changes no byte. exit and exit_group end the
  process (`Spec.Done`'s exit branch). Any other number, a number that is not a known constant
  at the `svc`, or `svc #imm` with imm ≠ 0 has no step. The model is one instance of a
  contract (`SysContract`: calls by number, each with its buffer registers, whether it writes
  them, its result constraint and whether it ends the process; a handler relation that keeps to
  them); a firmware environment (another kernel, a hypervisor or secure-monitor call table) is
  a second instance. Unlike the RISC-V model, no event trace is kept: the AArch64 results say
  nothing about what a write emits or a read stores. The adequacy theorems assume the
  machine's handler keeps to the contract (`Adequacy.HandlerOk`).
- Calling convention: AAPCS64. On return sp, x19–x29 and the low 64 bits of v8–v15 are as on
  entry and control is at the entry x30 (`A64.Preserved`, `A64/Spec.lean`). x18 (the platform
  register) and x16/x17 (the intra-procedure-call registers a linker veneer may clobber) are
  not in `preservedRegs`: a checked function may use them, and a caller may not rely on them
  across a call (the call rule treats them as clobbered).
- Alignment (audit B-14): the upstream evaluator faults on misalignment only where the
  architecture always does (sp-based accesses with a misaligned sp, atomics, `ldar`/`stlr`,
  exclusives). Ordinary `ldr`/`str` at an unaligned address do not fault in the model, as on
  Normal memory with `SCTLR_ELx.A = 0`. With the MMU off, or on Device memory, an unaligned
  access faults on hardware; a result for such a target holds only for code whose accesses are
  aligned. The checker does not check natural alignment of `ldr`/`str` yet; a target that needs
  it should state it (an `align` condition on capabilities, as RISC-V's `align` corpus does).
- Linking: `ld.lld --no-relax`, so the image keeps the `adrp`/`add :lo12:` pairs the checker
  read (ld.lld otherwise rewrites them to `nop`/`adr`).
