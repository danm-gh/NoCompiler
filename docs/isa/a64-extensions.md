# AArch64 extension layer

The AArch64 instruction set nocompiler trusts is google-deepmind/code-verification's
arm64-semantics, six files vendored unmodified in `lean/Arm64/Trusted/ISA/`
(`scripts/arm64/check-vendor.sh` checks them byte for byte against a pinned commit). Upstream
covers Armv8.0-A plus a few later features. Cortex-A class hardware from the A55/A76 on
(Raspberry Pi 5, Jetson) has more, and some of it matters for the code nocompiler is meant to
check: int8 neural-network kernels are built on the dot product instructions (`SDOT`/`UDOT`,
FEAT_DotProd, Armv8.2-A).

The extension layer adds such instructions without touching upstream's files. It is part of
the trusted base (docs/isa/trust.md), so it is kept small, follows the Arm ARM pseudocode, and is
tested against an independent implementation.

## Layout

| File | Contents | Trusted |
| --- | --- | --- |
| `lean/NoCompiler/A64/Ext/Dot.lean` | Dot product: syntax (`Dot.Instr`), decoder (`Dot.decode`), execution (`Dot.exec`) | yes |
| `lean/NoCompiler/A64/Ext/Instr.lean` | The layer: `Ext.Instr` (one constructor per family), `Ext.decode`, `Ext.exec` | yes |
| `lean/NoCompiler/A64/Machine.lean` | `decodeAll`, `extAt`, `extAccess`, `ExtOk`, the `Step.ext` constructor | yes |
| `lean/NoCompiler/A64/Adequacy.lean` | `fetchExt`, `HwStep` (upstream's machine `HwStepUp`, or the extension's execution) | yes (the machine's definition) |
| `lean/NoCompiler/A64/Ext/Lemmas.lean` | Exclusivity of the two decoders, what an extension instruction leaves alone, `Step.upstream`/`Step.extension` | no (proved) |

A family file is written in upstream's terms only (`Arm64.State`, its vector register file,
`advancePC`); it imports `Arm64.Trusted.ISA.State` and nothing of nocompiler's.

## Design

**Decoding only where upstream has nothing.** `decodeAll w` is `Arm64.decode w` when that is
`some`, and the extension's decoder only when upstream returns `none`. So no word upstream
decodes changes meaning, and upstream's results (its decode/encode round trip, its differential
tests) still hold for every word they cover. If a later upstream release decodes a word the
extension also decodes, upstream wins and the extension's case becomes dead; the differential
test (below) notices, because the extension's decoder must then still agree with LLVM.

**Two constructors of `Step` rather than one sum.** The combined instruction is
`Arm64.Instr ⊕ Ext.Instr` (`decodeAll`), but `A64.Step` keeps its upstream constructor unchanged
(`instrAt`, `access`, `InstrOk`, `exec` over `Arm64.Instr`) and gets a second one:

```lean
| ext {s} {i : Ext.Instr} :
    s.status = .Running → extAt c s.pc = some i → ExtOk P i s →
    (Ext.exec i s).status = .Running → Step c P s (Ext.exec i s)
```

The alternative, a single constructor over the sum, would change the type of `instrAt`,
`access` and `exec`, and with them every rule and proof of the checker (`A64/Check.lean`,
`A64/Sound/*`, several thousand lines that match on `Arm64.Instr`). With two constructors those
are unchanged: a proof that builds a step uses `Step.exec` as before, and a proof that takes a
step apart gets one more case, closed by `Step.upstream` (where the image has an upstream
instruction, a step is that instruction's: the extension's `extAt` is `none` there). In this
change that was three lemmas of `Sound/Call.lean` (`Step.mono`, `Step.of_le`, `step_det`) and
the adequacy proofs.

**In the profile with a checker rule.** `extAccess` gives every extension instruction's access,
as `access` does for upstream's. A family enters the profile by giving its access here and by
rules in the checker; nothing else in the trusted base changes. Dot product is `.pure` (it
touches no memory). The checker's rule (`Fn.extSuccs`, `Fn.extRule`; `Fn.instr` tries the
extension's decoding where upstream's is `none`) is the default SIMD rule: the vector register
it writes is not typed, and marked when it is one of v8 to v15; general registers, flags and
memory stay (`ext_sound` in `Sound/Main.lean`, from `Ext.exec_fields`). Until a family has its
access, it is `.none` and its instructions do not step: the type checker rejects code that
contains one, which is sound. The proofs that do not depend on the profile already handle any
access: the frame lemma of the adequacy proof uses `Ext.exec_fields`, not `ExtOk`. clang's
assembler accepts dot product only with `-march=armv8.2-a+dotprod` (no directive turns it on in
LLVM 15), so `safe prove` and the tests assemble AArch64 files with that flag; every other
instruction assembles to the same word.

**The machine.** The adequacy theorems are about `A64.HwStep`: upstream's `Arm64.Step` without
hooks (`HwStepUp`, proved equal to upstream's by `scripts/arm64/upstream-step/check.sh`) where
the fetched word is not an extension instruction, and the extension's execution where it is.
On such a word upstream's machine halts (`Arm64.decode` is `none`); the extended machine is the
hardware that has the feature.

**Adding a family (SVE, …).** A new file `Ext/<Family>.lean` with syntax, decoder and execution;
a constructor of `Ext.Instr` and one line each in `Ext.decode` and `Ext.exec`; a line of
`extAccess`; a differential test. Families must decode disjoint encodings (each is checked
against LLVM). SVE also adds state (Z and P registers, beyond `Arm64.State`); that needs a
decision on where the extra state lives (a wrapper around `Arm64.State`, or Z registers that
extend the V registers), which is left to that family.

## Dot product

`SDOT`/`UDOT` (vector) `Vd.2s/4s, Vn.8b/16b, Vm.8b/16b` and (by element)
`Vd.2s/4s, Vn.8b/16b, Vm.4b[i]`. Each 32-bit lane `e` of `Vd` gets
`Σ_{k<4} Vn.B[4e+k] · Vm.B[j+k]` added, modulo 2^32, with the bytes signed (SDOT) or unsigned
(UDOT) and `j = 4e` (vector) or `4·i` (by element). For the 64-bit form the upper 64 bits of `Vd`
become zero (`V[d] = result` with `datasize` 64). The by-element form's `Vm` is `M:Rm` (any of
v0 to v31) and its index `H:L`. Only `size = 10` is allocated; every other word is left to
upstream.

## How it is checked

`crates/nocompiler-typed/tests/a64_dotprod.rs`:

- **Semantics against QEMU.** 480 variants (signed/unsigned, `.2s`/`.4s`, vector and by-element
  with index 0 to 3, register numbers 0 to 31 with 31 and aliased registers forced), each on 4
  random states of all 32 vector registers (random bytes, all `0x80`, all `0x7f`, all ones,
  lanes just below 2^32 and 2^31 so the sums wrap). QEMU 11 user mode
  (`qemu-aarch64-static -cpu max` and `-cpu cortex-a76`, which agree) runs a static program that
  loads the registers, executes the instruction and writes the registers out; the Lean
  `Ext.exec`, evaluated by the `a64exec` driver, must give the same 32 registers.
- **Decoder against LLVM.** Every variant's text, encoded by llvm-mc: upstream's decoder must not
  decode it, the extension's must, and print the same text. Every single-bit flip of those words
  (14862 words), disassembled by LLVM: a word LLVM reads as `sdot`/`udot` must decode to the same
  text; any other word, an instruction or undefined, must not decode as dot product.
- **Mutation check.** Three wrong semantics in the driver (signedness flipped, the wrong bytes of
  `Vm`, the upper half kept) each disagree with QEMU.
