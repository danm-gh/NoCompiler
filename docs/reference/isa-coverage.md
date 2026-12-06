# ISA coverage and end-to-end gaps

Snapshot: main through #153/#154, with the verified call-frame follow-up
`refactor/typed-linked-points` at `781d9fac`. Coverage below means a path
exists for the stated model and inputs. It does not imply coverage of all
instructions, platforms, or programs. Rust equivalence inference proposes
certificates. Lean checks the certificates and establishes the theorem.

| Stage | RV64 | AArch64 | ARMv7E-M / Thumb-2 |
|---|---|---|---|
| Decode and lowering | RV64IM + Zba/Zbb, `RV64.Lower.isa`. Separate `RV64MixedLower` and RV64C image binding exist; the regular typed and equivalence routes use RV64 instruction words. | Upstream Arm64 decoder plus local extensions, `A64.Lower.isaAll`. Scalar and modeled NEON paths use the common lowering. | Mixed 16/32-bit decode and `Armv7em.Lower.isa`, with base and DSP profiles. FP and system instructions have no modeled instruction step. |
| Typed checking, Rust | Typed assembly parser, checker, export and multi-file `safe link`. | Typed assembly parser, checker and export. The cross-file `safe link` CLI is RV64-only. | **Missing Rust checker and assembly-to-record route** (E, large). |
| Typed checking, Lean | `Typed.Fn.check` / `Prog.check`; total soundness and separate partial soundness. Linked point invariants in the follow-up. | `A64.Fn.check` / `Prog.check`; total and partial soundness. Linked point invariants in the follow-up. | `Armv7em.Fn.check` / `Prog.check` on Lean point records; soundness and linked point invariants, including the M4/M7 call fixtures in the follow-up. |
| Equivalence inference, Rust / Lean | Rust is the default proposer; `--infer lean` also works. Rust-candidate preparation can use typed cut facts. **Lean typed-cut proposer parity** (G/I, medium). | Lean is the default; `--infer rust` proposes candidates for the implemented integer leaf profile. **Broader Rust proposal coverage and parity** (G/I, medium). | Lean `Armv7em.Rel.infer` via `equiv prove`. **Rust proposer and Lean typed-cut inference** (G/I with H, large and medium respectively). |
| Equivalence checking and proof | Shared `Rel.Gen` via `Rel.Lowered`; path, DAG and loop-free BV routes. Standalone `equiv check` is the Rust linked-range checker. | Shared `Rel.Gen` via `A64.Rel`; path and eligible DAG routes, with Lean certificate proof. | Shared `Rel.Gen` via `Armv7em.Rel`; path certificates and Lean proof. The separate RV64 linked-range `equiv check/infer` interface does not provide Thumb parity (H/G, medium if needed). |
| ELF and L2, file-to-code binding | ELF64 and `rvBind`; RV64C binding is separate. Linked ELF pairs through `verify`. | ELF64 and `a64Bind`. Linked ELF pairs through `verify`. | ELF32 `EM_ARM` and `thumbBind`; linked `ET_EXEC`, Thumb bit handled separately from the address, code bound as halfwords. Linked ELF pairs through `verify`. |
| L3, replacement in context | Lean context and whole-program replacement results, including in-place refinement. | Lean context and whole-program replacement results, including the checked AArch64 main fixture. | Generic context simulation instantiated in `RelTests.ReplaceCtxThumb`. **Compose a checked replacement with a complete firmware execution** (D/H, large). |
| L4, startup to observable execution | Static Linux `ET_EXEC` model and coupled entry choices; `L4Main` and `L4InPlace` Lean fixtures under their stated assumptions. | Static Linux `ET_EXEC` model and coupled entry choices; `L4MainA64.l4` from distinct modeled handoffs, with legality and coupling premises. | **Missing reset-vector-to-state deployment model and L4 firmware composition** (D with H, medium for a checked startup slice, large for L4). ELF binding and the reset-function proofs start at supplied states. |
| CLI | `safe check/link/prove/image-proof`, object skeleton/annotation checking, `compile`, `equiv check/infer/prove`, `verify` (typed L1 or ELF L2). | `safe check/prove/image-proof`, object skeleton/annotation checking, `equiv prove`, `verify` on ELF pairs (L2). **Typed replacement CLI beyond ELF binding** (D with A, medium). | `safe check` on a Lean `Fn` plus image for proof, `safe image-proof`, `equiv prove`, `verify` on ELF pairs (L2). **Assembly/compile frontend and RV64-style export/standalone safety proof route** (E/H, large). |

For ELF64 `ET_DYN`, L2 binds bytes under relocation assumptions. The L4
Linux fixtures use static images. `verify --in-place` on supported ELF64
pairs checks agreement outside the replacement as part of the ELF proof.
The CLI does not select a whole-program L3 or startup-to-outcome L4 proof.

Implementation references: [ISA layers](../implementation/layered-soundness.md),
[Thumb model](../implementation/isa/armv7em.md), [typed CLI](cli.md),
[relational CLI and proposers](../specification/equivalence.md),
[ELF binding](../deployment/elf-image.md),
[entry models](../deployment/elf-entry.md),
[RV64 L4](../../lean/RelTests/L4InPlace.lean),
[AArch64 L4](../../lean/RelTests/L4MainA64.lean),
[Thumb L3 context](../../lean/RelTests/ReplaceCtxThumb.lean), and
[Thumb call-frame fixtures](../../lean/RelTests/Armv7emTyped.lean).

## Development priority

1. **D + H, medium** — connect a static Thumb ELF32 reset vector to an
   explicit Cortex-M entry state and the existing L2 binding. Use the
   board's vector base and memory contract. This is the first missing
   boundary between a firmware ELF and the checked Thumb run.
2. **D + H, large** — compose that state with a checked reset/startup
   path and a concrete replacement fixture. State any memory setup,
   termination and observable-output premises in the theorem.
3. **D + A, medium to large** — expose the existing AArch64 typed
   replacement and Linux-startup composition through a repeatable
   certificate/CLI path. Keep the coupled handoff and syscall premises
   visible in its result.
