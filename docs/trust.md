# What a result depends on

An RV64 function guarantee uses `VerifiedImg` (total) or `VerifiedImgP` (partial) for its signature’s meaning ⟦σ⟧
([specification/memory-safety.md](specification/memory-safety.md)). What it trusts depends on where it comes from, which the ledger records:

| Source | Trusts |
| --- | --- |
| **Checked** by the Rust checker | the checker's implementation and rules, plus any assumed contracts or lemmas |
| **Proved** with Lean | the trusted base below; inspect the theorem, its hypotheses and its axioms. Relational results may cover only finished runs. In the default native mode the proof also trusts Lean's compiled evaluation ([Proof modes](#proof-modes)) |
| **Proved by hand** in Lean | the trusted base below |
| **Assumed** (unsafe contract) | nothing is checked; every caller's guarantee is conditional on it |

## Proof modes

The checkers' verdicts become theorems by evaluating a Boolean checker on generated data
(`Fn.check f code = true`, `Rel.checkVH … = true`, the ELF binding checks). Two modes:

| Mode | Selected by | The check runs as | Axioms accepted |
| --- | --- | --- | --- |
| **Native** (default) | nothing | `native_decide` / `bv_decide` (`set_option nocompiler.native true` for the library tactics) | `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and the per-call `*._native.native_decide.ax_*` / `*._native.bv_decide.ax_*` |
| **Kernel-only** (high assurance) | `--kernel-only` on any command, or `NOCOMPILER_KERNEL_ONLY=1` | kernel reduction (`decide +kernel`, `nocompiler_check` / `nocompiler_kernel` part by part, `nocompiler.split`) | the standard three only |

Native mode trusts, beyond the kernel, the Lean compiler and runtime: the compiled code of the
checker and its data must compute what the kernel's definitions compute. It is minutes instead of
tens of minutes and gigabytes on large checks. Kernel-only trusts the kernel alone. Both refuse
`sorryAx` and any user axiom, and every result lists the axioms its theorem uses (`axioms`; the
report's `proof.trust` is `native` when any beyond the standard three appears).

Native evaluation is only sound for definitions whose compiled code is their definition. A check
run by `native_decide` must not reach a non-core `@[implemented_by]` or `@[extern]` definition (the
certificate search in `Rel/Certificate/Infer.lean` and `refutesSMT` in `Rel/Checker/Smt.lean` have
one; the checkers do not use them). The library tactics refuse such a goal before evaluating it
(`lean/NoCompiler/Tactic/NativeGuard.lean`), and `TypedTests/NativeGuard.lean` checks every
checker the tools evaluate natively (typed `Fn.check`/`Prog.check` for RV64, AArch64, ARMv7E-M;
relational `check`/`checkV`/`checkVH`, `Gen.checkWithZoneChecks`, the DAG checkers). `@[csimp]`
replacements outside core would bypass that walk; the library has none.

## What a safety result claims

"Memory safety" is three separate claims. A result states which it gives; none of them alone is
"the program is safe on the processor".

- **Permission safety.** Every load, store and system-call buffer of every reached step lies in
  the permission of the signature's meaning ⟦σ⟧ (`Step c P`; for the machine, the second half of
  `Exec.hw_safe`). Memory the function may not write is unchanged (`VerifiedImg.frame`).
- **Fault freedom.** While inside the function, every reached state has a successor: no misaligned
  access, undecodable word, unaligned jump or unmodelled system call (`Reach`/`Exec` never get
  stuck; the first half of `Exec.hw_safe`). Partial results (`VerifiedImgP`, `MeetsFP`) give it
  for every finite prefix; total results (`VerifiedImg`, `Meets`) add termination.
- **Hardware-model adequacy.** Both claims are theorems about the Lean machine model (`HwStep`
  on RV64, `HwStepUp` on AArch64, `Armv7em.Step` on Thumb-2). That the model matches the
  processor is tested (QEMU, Sail, LLVM, upstream differential tests), not proved. Loading the
  image (`Code.Loaded`) and W^X (`Protected`) are hypotheses.

## Trusted (RISC-V)

| What | Where | How it is checked |
| --- | --- | --- |
| Lean 4 kernel | `lean/lean-toolchain` | Kernel-only proofs admit `propext`, `Classical.choice`, `Quot.sound`; the proof drivers check `#print axioms`. The default native mode also admits the compiler's axioms and trusts the Lean compiler ([Proof modes](#proof-modes)). |
| Instruction decoding | `lean/isa/rv64/NoCompiler/Isa.lean` | `decode_encode` (proved); a Rust mirror compared with llvm-mc over a word sweep (`crates/nocompiler-rv/tests/decode.rs`) and with the Lean decoder (`tests/semantics.rs`). |
| Instruction semantics | `lean/isa/rv64/NoCompiler/Machine.lean` | Tested, not proved: random programs on the Lean semantics, qemu-riscv64 and the Sail emulator (`tests/semantics.rs`, `tests/sail.rs`). |
| Shared memory definitions | `lean/isa/shared/NoCompiler/Shared/Mem.lean` (`readLE`, `writeLE`, `Region`, `Perm`, `Dom`; also used by ARMv7E-M) | By reading: little-endian bytes, wrapping at 2^w; regions and permissions byte by byte. |
| Shared capability meaning | `lean/NoCompiler/Shared/Cap.lean` (`TokDefW`, `CapW.regions/fp/fieldHolds/valid/Separated`, `SigW.pool/readRegions/writeRegions`, and `Typed.Cap.exclusive`, `Borrow.exitCap`, `Sig.entryCaps/exitCaps/fresh`), at `w = 64, k = 8` for RV64/AArch64 (`Typed/Sem`) and `w = 32, k = 4` for ARMv7E-M (`Armv7em/Sem`) | By reading, as part of ⟦σ⟧: the same D1–D5 text as before, with the address width and field word size as parameters. |
| The machine step `HwStep` | `lean/NoCompiler/Step.lean` | By reading: fetch, decode, execute, or hand `ecall` to the environment. |
| The environment model | `lean/NoCompiler/Env.lean` | By reading; assumptions in [environment.md](specification/environment.md). |
| Result definitions | `Reach`, `Exec`, `ReachP`, `ExecP`, `Perm`, `Spec`, `Entry`, `VerifiedImg`, `VerifiedImgP`, `Preserved` | By reading [specification/memory-safety.md](specification/memory-safety.md). |
| The meaning of a signature | `lean/NoCompiler/Typed/Lang.lean`, `Typed/Sem.lean` (`Meets`), `Typed/SemPartial.lean` (`MeetsP`) | By reading against the design note and D1–D5 of the soundness proof. |
| Token definitions | `TokDef` values of an unsafe module | By reading: each is a claim about what the token's memory holds. |
| Assumed contracts | the ledger | Each is a hypothesis of every result depending on it. |
| The Rust checker, for checker-only results | `crates/nocompiler-typed` | Unit tests (the Presburger procedure against brute force), the corpus `tests/typed/corpus/`, `tests/object.rs`, and `tests/exec.rs` (accepted functions run on a permission-enforcing interpreter). |
| The image is in memory and nothing writable overlaps it | `Code.Loaded`, `Protected` | Hypotheses of `VerifiedImg.hw`. |
| The hardware implements RV64IM + Zba + Zbb | | Outside nocompiler. |

## Trusted (AArch64)

An AArch64 result is `A64.Meets`, `MeetsFP` for a `partial` function (every prefix of every run
is safe), or `MeetsFA` for a function with calls, from `Prog.check_sound`
(`lean/NoCompiler/A64/Sound/Prog.lean`) under the hypothesis that external callees meet their
signatures.

| What | Where | How it is checked |
| --- | --- | --- |
| Lean 4 kernel | as above | as above |
| Decoding and semantics | `lean/isa/aarch64/Arm64/Trusted/ISA/*.lean`: six files of google-deepmind/code-verification, vendored unmodified (`scripts/arm64/check-vendor.sh`) | Upstream's decode/encode proof and differential tests against LLVM, Unicorn and Sail (not re-run here). |
| The extension layer (dot product) | `lean/isa/aarch64/NoCompiler/A64/Ext/` | By reading against the Arm ARM; tested against QEMU and LLVM ([implementation/isa/aarch64.md](implementation/isa/aarch64.md)). |
| The step relation | `lean/NoCompiler/A64/Machine.lean` (`Step`, `InstrOk`, `access`, `Step.ext`) | By reading: the instruction comes from the image, its accesses lie in the permission, only listed instructions step, a faulting step is not a step. SIMD/FP data processing is `pure` (lemmas `*_mem` in `Sound/SimdStep.lean`). |
| The machine of the adequacy theorems | `lean/NoCompiler/A64/Adequacy.lean` (`HwStepUp`, `HwStep`, `Code.LoadedA`) | `HwStepUp` is upstream's `Arm64.Step` without hooks; `scripts/arm64/upstream-step/check.sh` proves them equal against a pinned upstream. |
| Result definitions | `Core/Reach.lean`, `A64/Spec.lean`, `A64/Sem.lean`, `Lib.Ok` | By reading. |
| External callees meet their signatures | `hE : Lib.Ok code T ext` | An assumption. Each domain is the callee's ELF symbol range; no theorem is written for a caller of an external with unknown size. |
| The meaning of a signature | `A64/Sem.lean` with `Typed/Lang.lean`, `Typed/Sem.lean` | By reading. |
| Memory is mapped with the needed permission | `Mapped` | Assumption about the loader and caller. |
| Nothing writable lies in the code image (W^X) | `Protected` | Assumption about the loader and caller. |
| The system-call model | `A64/Env.lean`, `Step.svc` | By reading against the Linux AArch64 ABI ([environment.md](specification/environment.md)); the adequacy theorems assume the kernel keeps to it (`HandlerOk`). |
| The environment | assumed | One thread, no signal handlers, no other writer of held memory, no MMIO. Linux AAPCS64: x16, x17, x18, x30 and the flags are not preserved, so results say nothing about x18 as a platform register. |

The soundness of the AArch64 checker (`A64.Fn.check_sound`) and the adequacy theorems
(`Exec.hw_safe`, `hw_final`, `hw_terminates`, `VerifiedImg.hw`) are proved. Checker-only AArch64
verdicts trust `crates/nocompiler-typed/src/a64`.

## Not trusted

- Compilers and assemblers: results are about the instructions in the image.
- Annotations and whoever wrote them: the checker re-checks them, so a wrong one causes rejection.
- The Presburger certificate search (`Typed/Search.lean`): its output is checked by
  `Cert.check`, which is proved sound.
- The program logic and adequacy theorems: proved from the definitions.
- The binary analysis toolkit: nothing it computes is an input to a guarantee.

## RV64 partial correctness

`Typed.Fn.check_soundP` proves `Typed.MeetsP`. The correspondence in `Typed/SemPartial.lean`
identifies RV64's `ReachP` and `ExecP` with the generic Core judgments using a PC in the
function domain and `exit = none` as the live-state test. `Final` includes an exit while
the PC is still in the domain. RV64 keeps its own `Spec.Done` return and process-exit cases
and derives its bytewise memory frame through `VerifiedImgP.frame`. AArch64's
`MeetsFP` includes the frame in its postcondition and takes `Mapped` and `Protected`
as premises.

`VerifiedImgP.hw` specializes the partial adequacy lemmas to the signature. Given entry,
its precondition, a loaded and protected code image, and a 4-byte-aligned code base, every
live state reached by a finite `HwRun` can take a modeled hardware step, and every
`HwStep` from there respects the permission. If the run reaches a final state, the
signature's `Done` holds. A run can continue indefinitely. This is a theorem about the
repository's memory-fetching RV64 model. The loader, actual memory mappings, platform
behavior and fidelity to physical hardware remain outside the theorem.

## Known gaps

- Checker-only results trust the Rust implementation.
- The link between the ELF file and the process image is an assumption (`Code.Loaded`).
- The RISC-V semantics are tested against Sail, not proved equal to it.
- RV64 partial proofs are exported for leaf functions. The Lean theorem `Fn.check_soundP` also supports calls when their required `MeetsP` hypotheses hold.
- AArch64: no exceptions, interrupts or MMIO. The checker does not check natural alignment of
  `ldr`/`str` (see [environment.md](specification/environment.md)).
- There is no automated axiom audit over every declaration.
