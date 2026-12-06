# AArch64 extension layer

The trusted AArch64 semantics are six files of google-deepmind/code-verification, vendored
unmodified in `lean/isa/aarch64/Arm64/Trusted/ISA/`. They cover Armv8.0-A and a few later features. The
extension layer adds instructions upstream lacks, currently dot product (`SDOT`/`UDOT`,
FEAT_DotProd), without modifying upstream. It is part of the trusted base ([trust.md](../../trust.md)).

## Layout

| File | Contents | Trusted |
| --- | --- | --- |
| `lean/isa/aarch64/NoCompiler/A64/Ext/Dot.lean` | dot product: `Dot.Instr`, `Dot.decode`, `Dot.exec` | yes |
| `lean/isa/aarch64/NoCompiler/A64/Ext/Instr.lean` | `Ext.Instr` (one constructor per family), `Ext.decode`, `Ext.exec` | yes |
| `lean/NoCompiler/A64/Machine.lean` | `decodeAll`, `extAt`, `extAccess`, `ExtOk`, `Step.ext` | yes |
| `lean/NoCompiler/A64/Adequacy.lean` | `fetchExt`, `HwStep` | yes |
| `lean/NoCompiler/A64/Ext/Lemmas.lean` | decoder exclusivity, `Ext.exec_fields`, `Step.upstream`/`Step.extension` | no (proved) |

A family file uses only upstream's types (`Arm64.State`, `advancePC`).

## Rules

- **Decode only where upstream has nothing.** `decodeAll w` is `Arm64.decode w` when that is
  `some`, else the extension's decoder. No word upstream decodes changes meaning.
- **A second `Step` constructor.** `Step.ext` steps an extension instruction under the same
  conditions as upstream ones; the upstream constructor and the checker's proofs over
  `Arm64.Instr` are unchanged.
  ```lean
  | ext {s} {i : Ext.Instr} :
      s.status = .Running → extAt c s.pc = some i → ExtOk P i s →
      (Ext.exec i s).status = .Running → Step c P s (Ext.exec i s)
  ```
- **Access and checker rule.** `extAccess` gives each instruction's memory access; dot product
  is `.pure`. The checker treats it like other SIMD instructions: the written vector register is
  untyped and marked if it is in v8–v15 (`ext_sound`). A family without an access does not step,
  so code using it is rejected.
- **The machine.** `HwStep` is upstream's step (`HwStepUp`) except on an extension word, where it
  runs the extension's execution.
- Assemble with `-march=armv8.2-a+dotprod` (`safe prove` does).

To add a family: `Ext/<Family>.lean`, a constructor of `Ext.Instr`, one line each in
`Ext.decode`, `Ext.exec` and `extAccess`, and a differential test. Families must decode disjoint
encodings. SVE also needs a decision on where its extra registers live.

## Dot product

`SDOT`/`UDOT` `Vd.2s/4s, Vn.8b/16b, Vm.8b/16b` and by element `Vm.4b[i]`. Each 32-bit lane `e`
of `Vd` gets `Σ_{k<4} Vn.B[4e+k] · Vm.B[j+k]` added modulo 2^32, with signed (SDOT) or unsigned
(UDOT) bytes, `j = 4e` (vector) or `4i` (by element). The 64-bit form zeroes the upper half of
`Vd`. Only `size = 10` is decoded.

## Tests

`crates/nocompiler-typed/tests/a64_dotprod.rs`:

- **Semantics against QEMU** (`-cpu max` and `-cpu cortex-a76`): all 480 variants on random and
  edge-case register states; `Ext.exec` must give the same 32 vector registers.
- **Decoder against LLVM**: every variant decodes by the extension only and prints LLVM's text;
  every single-bit flip of those words decodes as dot product exactly when LLVM says so.
- **Mutation check**: three deliberately wrong semantics must each disagree with QEMU.
