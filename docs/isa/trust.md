# What a result depends on

A guarantee about a function is `VerifiedImg` of its signature's meaning ⟦σ⟧
([spec.md](spec.md)). Believing it about a binary running on a machine means trusting what
this page lists as trusted. The list depends on where the guarantee comes from, which the
ledger records:

- **Checked by the Rust checker.** Acceptance trusts the implementation and the typing rules
  it applies. A checker-only result can carry assumed contracts or lemmas.
- **Proved with Lean.** Inspect the generated theorem, its hypotheses and its axioms. For typed
  safety, the Lean checker's soundness theorem turns acceptance into a statement about the
  linked image in the model. Relational results can cover agreement only for finished runs.
  Native proof paths can depend on Lean's compiled evaluation. [CLI results](../typed/cli.md)
- **Proved by hand in Lean.** The guarantee is a kernel-checked theorem.
- **Assumed.** An unsafe contract taken as a hypothesis. The guarantee of everything that
  calls it is conditional on it.

## Trusted

| What | Where | How it is checked |
| --- | --- | --- |
| The Lean 4 kernel (v4.35.0) | `lean/lean-toolchain` | Widely used and small. Kernel-only proof paths admit `propext`, `Classical.choice` and `Quot.sound`. The proof drivers inspect `#print axioms` on selected theorems. Native relational paths can admit axioms arising from compiled evaluation. The automated audit over every declaration was deleted with the old tree and has not been rebuilt yet. |
| Instruction decoding | `lean/NoCompiler/Isa.lean` | `decode_encode` proves the decoder and encoder agree. `crates/nocompiler-rv/tests/decode.rs` compares a Rust mirror of the decoder with llvm-mc on every 32-bit word of a sweep (230005 words on 2026-11-23, all profile words decoded identically); `tests/semantics.rs` checks the Lean decoder against the mirror (3600 words, 0 differences). |
| Instruction semantics | `lean/NoCompiler/Machine.lean` | Differential tests: random programs run on the Lean semantics (`lean/NoCompiler/Run.lean`) and on qemu-riscv64 (`crates/nocompiler-rv/tests/semantics.rs`) and the Sail RISC-V emulator (`tests/sail.rs`, `SAIL_RISCV_SIM`); final registers and memory compared (48 programs each, all equal, 2026-11-23). Tested, not proved. |
| The machine step `HwStep` | `lean/NoCompiler/Step.lean` | By reading: fetch from memory, decode, execute, or hand `ecall` to the environment. |
| The environment model | `lean/NoCompiler/Env.lean` | By reading against the Linux syscall ABI. Its assumptions are listed in [environment.md](environment.md). |
| The definitions a result is stated with | `Reach`, `Exec`, `Perm` (byte by byte, decision 10), `Spec`, `Entry`, `VerifiedImg`, `Preserved` | By reading [spec.md](spec.md) and the files. |
| The meaning of a signature | `lean/NoCompiler/Typed/Lang.lean`, `lean/NoCompiler/Typed/Sem.lean` (`Meets`) | By reading against the design note's "署名の意味" and D1–D5 of the soundness proof. What a checked or proved function guarantees is exactly what these files say. |
| The token definitions an unsafe module declares | `TokDef` values | By reading: each one is a claim about what the token's memory holds. |
| Assumed unsafe contracts and external code | the ledger | Each assumed contract is a hypothesis of every result that depends on it. |
| The Rust checker, for functions only it has checked | `crates/nocompiler-typed`, including its Presburger procedure | Its unit tests (the procedure against brute force on random small systems), the shared corpus `tests/typed/corpus/` (expected verdicts, one negative case per rule), `tests/object.rs` (checked text = assembled object), and `tests/exec.rs`: every accepted function run on a permission-enforcing interpreter from random entry states that satisfy its signature (finds holes, cannot exclude them). The Lean checker provides a separate route to evidence. |
| That memory holds the image on entry, and nothing writable overlaps the code | `Code.Loaded`, `Protected` | Hypotheses of `VerifiedImg.hw`. The loader maps `.text` read-only and executable. |
| The hardware or emulator implementing RV64IM, Zba and Zbb as the specification says | | Outside nocompiler. |

## AArch64

An AArch64 result is `NoCompiler.A64.Meets` (`lean/NoCompiler/A64/Sem.lean`), `MeetsFP` for a
`partial` function (no termination: every prefix of every run is safe, `Core.ExecP`), or for a
function with calls `NoCompiler.A64.MeetsFA` (`MeetsF`, `Meets` with the memory frame, or
`MeetsFP` when `partial`) on its domain, from the program's
theorem (`Prog.check_sound`, `lean/NoCompiler/A64/Sound/Prog.lean`) under the hypothesis that the
external callees (the module's `ext`) meet their signatures with the frame. What it rests on:

| What | Where | How it is checked |
| --- | --- | --- |
| The Lean 4 kernel | as above | as above |
| Instruction decoding and semantics | `lean/Arm64/Trusted/ISA/{Syntax,Decode,Memory,State,Float,Eval}.lean`: six files of google-deepmind/code-verification at a pinned commit, unmodified (`scripts/arm64/check-vendor.sh`) | Upstream's: a kernel-checked decode/encode round trip and differential tests against LLVM, Unicorn and the Sail Armv9.4-A model (upstream `Arm64/TESTING.md`). Not re-run here. |
| The extension layer: instructions upstream does not have (today dot product, `SDOT`/`UDOT`, FEAT_DotProd) | `lean/NoCompiler/A64/Ext/{Dot,Instr}.lean` (103 lines, about 50 without comments), decoded only where upstream's `Arm64.decode` returns `none` (`decodeAll` in `Machine.lean`) | By reading against the Arm ARM pseudocode, and `crates/nocompiler-typed/tests/a64_dotprod.rs`: the semantics against QEMU 11 (`-cpu max`, `-cpu cortex-a76`) on 1920 cases covering every encoding variant, the decoder against llvm-mc (every variant, and every single-bit flip of their words against LLVM's disassembler), and three deliberately wrong semantics that the comparison must catch. Design: docs/isa/a64-extensions.md. |
| The step relation | `lean/NoCompiler/A64/Machine.lean` (`Step`, `InstrOk`, `access`; for the extension layer `decodeAll`, `extAt`, `extAccess`, `ExtOk`, `Step.ext`) | By reading: the instruction comes from the image, its accesses (`access`: the bytes a load reads or a store writes) lie in the permission, only listed instructions step, and a step that raises an exception is not a step. An extension instruction steps under the same conditions (`Step.ext`); dot product is `pure` in `extAccess` (its execution writes one vector register and the pc: `Ext.exec_fields`), the only change to the step relation the dot product rule needed. The SIMD/FP data-processing classes are `pure` (checked by reading upstream's `execInstWithSvc`: none writes memory; the Lean lemmas `*_mem` in `Sound/SimdStep.lean` prove it for each class), except two encodings upstream's decoder reads although they are unallocated (no step). SIMD/FP loads and stores (`ldrSimd`/`strSimd`, `ldpSimd`/`stpSimd`, and `simdLdSt1Multi`, i.e. `ld1`/`st1` of one to four whole registers) read or write the contiguous bytes upstream checks with `canRead`/`canWrite` (`nregs · 8` or `nregs · 16` from the base register for `ld1`/`st1`). Rationale for each extension: docs/typed/decisions.md, A64-3 and A64-17. |
| The machine the adequacy theorems are about | `lean/NoCompiler/A64/Adequacy.lean` (`fetchMem`, `HwStepUp` between the BEGIN/END upstream-step markers; `fetchExt`, `HwStep`, `Code.LoadedA`) | `HwStepUp` is upstream's `Arm64.Step` without hooks, restated so that upstream's Linux syscall model stays out of the trusted base. `scripts/arm64/upstream-step/check.sh` proves the restatement equivalent to upstream's `Step` against a pinned upstream checkout (outside the build; re-run with `check-vendor.sh` when upstream is updated). `HwStep` is `HwStepUp` except on a word of the extension layer, where it executes the extension's instruction (upstream's machine would halt there). |
| The definitions a result is stated with | `lean/NoCompiler/Core/Reach.lean` (`Reach`, `Exec`), `lean/NoCompiler/A64/Spec.lean` (`Spec`, `Entry`, `Preserved` for AAPCS64, `Mapped`, `VerifiedImg`, `Frame`, `VerifiedImgF`), `lean/NoCompiler/A64/Sem.lean` (`MeetsF`, `MeetsFP`, `MeetsFA`), `Core.ReachP`/`Core.ExecP`, `VerifiedImgFP`, `Lib.Ok` (`Sound/Prog.lean`) | By reading. |
| That the external callees meet their signatures with the frame | `hE : Lib.Ok code T ext` in a program's theorem | An assumption about the functions declared by signature only (`unsafe`/`extern`). Each entry's domain must be exactly the callee's code range in the image: a range that is too short makes `Lib.Ok` false (the run leaves the domain before it returns) and the theorem vacuous, one too long puts other code in it. The exporter takes the range from the ELF symbol's size and writes no theorem for a caller of an external whose size is unknown (it used to fall back to 4 bytes). |
| The meaning of a signature | `lean/NoCompiler/A64/Sem.lean`, with `Typed/Lang.lean` and `Typed/Sem.lean`'s capabilities | By reading: the RISC-V meaning, registers read through `A64.reg`. |
| That the memory a function may touch is mapped with the needed hardware permission | `Mapped`, a hypothesis of `VerifiedImg` | An assumption about the loader and the caller. |
| That nothing the function may write lies in the code image | `Protected c P`, a hypothesis of `VerifiedImg`/`VerifiedImgF`/`VerifiedImgFP` (RISC-V's `Protected`) | An assumption about the loader and the caller (W^X). `Step` fetches from the image `c`, not from memory; without this hypothesis a caller could lend a writable range over the text and the result would describe the old instructions. No proof uses it yet; a callee's is derived from the caller's (`P_g ≤ P_f`). |
| The system-call model | `lean/NoCompiler/A64/Env.lean` (`SysCall`, `SysCall.Allowed`, `SysContract`, `linux`, `sysEnv`), and `Step.svc` in `Machine.lean` | By reading, against the Linux AArch64 syscall ABI (number in x8, arguments in x0–x5, result in x0, every other register kept, pc + 4) and the asm-generic table: read 63 (writes at most its n buffer bytes; an error −e with 1 ≤ e ≤ 4095 or a count 0 ≤ r ≤ min(n, 0x7ffff000)), write 64 (reads its buffer; as read, with r ≥ 1 for n ≥ 1), exit 93 and exit_group 94 (the process ends). Any other call, or `svc #imm` with imm ≠ 0, has no step. The handler is a contract (`SysContract`): the checker's rule and its proof hold for any contract whose handler keeps to its calls; the machine uses `sysEnv := linux`. The adequacy theorems need the machine's handler to keep to it (`Adequacy.HandlerOk`): that is the assumption about the kernel. Not modelled: what bytes a write emits or a read stores, file descriptors, signals. `Spec.Done` has an exit branch (a run that ends the process promises nothing more, RISC-V's `onExit`), and `InD` needs the process running. Design: docs/typed/decisions.md, A64-24. |
| The environment | none (assumed) | One thread, no signal handlers, no other writer of the memory a function holds, no MMIO. These make the stack relative to the entry sp (`Spec.stackRegion`: a function may use `[sp₀ − stack, sp₀)` whatever its current sp; AAPCS64 has no red zone, so this is only sound without signals) and the run's memory frame meaningful. The calling convention is Linux AAPCS64: x16, x17, x18, x30 and the flags are not preserved (on Android, Fuchsia, Windows and Darwin x18 is a platform register; the results say nothing about it there). |

The Lean kernel checks the AArch64 checker's soundness proofs
(`lean/NoCompiler/A64/Check.lean`, `Sound/*`, `A64.Fn.check_sound`).
An AArch64 checker-only verdict still trusts the Rust checker in `crates/nocompiler-typed/src/a64`.

The adequacy theorems (`Exec.hw_safe`, `Exec.hw_final`, `Exec.hw_terminates`, `VerifiedImg.hw`
in `A64/Adequacy.lean`) carry a result to the machine that fetches from memory, for every SVC
handler that keeps to the system-call contract (`HandlerOk`), under `Code.LoadedA` (the image is in memory, executable) and `Protected`. They are
proved, not trusted; what is trusted is the machine's definition above.

Known gaps: no model of exceptions, interrupts or MMIO. `svc #0` steps only by `Step.svc` under
the system-call contract; `A64.exec` still hands upstream the fail-closed handler `noSyscalls`,
so `exec` of `svc` is never a step.

## Not trusted

- **Compilers and the assembler.** Results are about the instructions in the image.
- **Whoever or whatever wrote the code, the annotations or the proof.** Signatures, loop
  invariants and other annotations are hints the checker re-checks. A wrong annotation
  makes checking fail, not succeed.
- **The certificate search for Presburger entailment** (`lean/NoCompiler/Typed/Search.lean`).
  Its output is checked by `Cert.check`, proved sound (`Cert.check_sound`,
  `Query.check_sound`). Incompleteness only makes the checker reject more programs.
- **The program logic and the adequacy theorems** (`Reach.*`, `VerifiedImg.frame`,
  `VerifiedImg.call`, `Exec.hw_*`). They are proved from the definitions.
- **The binary analysis toolkit and decompiler** (`crates/nocompiler-*` apart from the
  typed checker). Nothing they compute is an input to a guarantee.

## Known gaps

- Checker-only paths trust the Rust implementation. Coverage of the Lean proof paths depends
  on the supported instruction and contract features and the theorem requested.
- The link between the ELF file and the process image is an assumption, `Code.Loaded`.
- The semantics are tested against the Sail model, not proved equal to it.
- RISC-V: `partial` functions have no meaning yet. Only the total version of ⟦σ⟧ is defined.
  (AArch64 has it: `MeetsFP`/`MeetsFA`.)
