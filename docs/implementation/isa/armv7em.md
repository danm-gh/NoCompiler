# ARMv7E-M / Thumb-2 (Cortex-M4/M7): experimental

The Thumb-2 back end is **experimental**; it is not on par with RV64 and AArch64.

| | Status |
|---|---|
| Machine model (`lean/isa/armv7em`, `lean/NoCompiler/Armv7em`) | integer + DSP subset, below |
| Typed checker and its soundness (`Armv7em.Fn.check_sound`, `Prog.check_sound`, `Fn.check_sound_hw`) | Lean, proved |
| Relational checker (`Armv7em.Rel.check_sound`, on the shared `Rel.Gen`) | Lean, proved |
| CLI: `safe check`, `safe prove --image … --export-lean …`, `equiv check/prove` (function, program and deployment scope) | supported (tests: `thumb_safe_check_accept_reject_and_prove`, `thumb_safe_link_exports_kernel_point_certificates`, `thumb_equiv_prove_elf32_and_asm` in `crates/nocompiler-cli/tests/verification.rs`) |
| Rust typed checker (`crates/nocompiler-typed/src/thumb`) | supported; its verdict is a checker result, the Lean checker gives the proof |
| Compilation from C/C++ or Rust | not supported |
| Floating point (FPU, `vfp`/`fpv5`) | not supported: decodes to `fpUnsupported`, no step |

What is proved is stated over `Armv7em.Step prof c P` (fetch from the code image, decode,
permission check, `exec`) for `Profile.base` (ARMv7-M) or `Profile.withDsp` (ARMv7E-M).
Cortex-M4 and Cortex-M7 share the model. `TypedTests/Armv7emSoundnessAudit.lean` checks that
these theorems depend on `propext`, `Classical.choice` and `Quot.sound` only.

## The model against the processor

`crates/nocompiler-typed/tests/armv7em_semantics.rs` runs random Thumb-2 programs (64 by
default, `NOCOMPILER_ARMV7EM_SEM_PROGRAMS`) under `qemu-arm -cpu cortex-m4` and
`-cpu cortex-m7`, and under `Armv7em.exec` in Lean, and compares the scratch buffer, r0–r12,
sp, lr, the stack area and APSR's N Z C V Q bits. Operands are biased to 0, ±1, the signed
and unsigned extremes and halfword pairs. The programs cover 16- and 32-bit encodings,
flag-setting forms, every immediate shift, register shifts, modified immediates, IT blocks
(with flag-setting 16-bit forms in them, which then do not set flags), conditional branches,
`cbz`/`cbnz`, multiplies and long multiplies, divides (`INT_MIN / -1` included), bit-field,
saturate, extend, reverse and count instructions, the DSP instructions the model has
(`smulxy`, `smlaxy`, `smuad[x]`, `smlad[x]`, `qadd`, `qsub`, `qdadd`, `qdsub`,
`sadd16`/`ssub16`/`uadd16`/`usub16`), loads and stores of every width in offset, register,
pre- and post-indexed modes, `ldrd`/`strd`, `ldm`/`stm`, `push`/`pop`, literal-pool loads
and `adr`. It needs qemu ≥ 8 (7.2's user mode cannot run M-profile CPUs).

It found one disagreement, fixed with regression theorems in
`TypedTests/Armv7emModelRegressions.lean`: `MOVS.W Rd, Rm` inside an IT block sets the
flags on the processor, and the model (and, copying it, the typed checker's and the
relational checker's symbolic steps) left them unchanged.

An independent audit of the model ([`docs/audit/thumb2-isa.md`](../../audit/thumb2-isa.md),
with a status table mapping each finding to its fix; the harness stays on the
`audit/thumb2-isa` branch: a spec review, an exhaustive 16-bit and sampled 32-bit decoder comparison with
`llvm-objdump`, and 1,041 qemu tests) found the same bug (C1) and four more, fixed with
regression theorems in the same file:

- C2: SP bits [1:0] are always 0 (B1.4.1), and the processor clears them on a write. The
  model refuses such a write instead (no step; `spWriteGuard`), and the typed checker accepts
  a write to SP only of a value its solver shows to be a multiple of 4 (`Fn.spGuard`).
- C3: `B<c>` (T1, T3) anywhere in an IT block is UNPREDICTABLE; it was accepted in the last
  slot when the condition failed.
- C4: `ThumbExpandImm` with `imm12<11:10> = 00`, `imm12<9:8> ≠ 00` and `imm12<7:0> = 0` is
  UNPREDICTABLE; it decoded (13 instructions).
- C5: the 16-bit `ADD (register)` with `Rd = PC` (`ADD PC, PC` is UNPREDICTABLE, `ADD PC, Rm`
  is not in the model) decoded, and was skipped in a false IT slot whatever its position.

## Not in the model

These have no step. The typed theorems (`Meets`) prove that a checked program never
reaches one. The relational theorems are partial equivalences: they say nothing about an
input on which either run reaches one (or does not finish), while the processor would go on.

- RRX (as an instruction and as a shifted operand), TEQ, ADC/SBC with an immediate;
- the DSP instructions not listed above (`sel`, `ssat16`, `smlald`, `smmul`, `uqadd8`, …);
  the model has no APSR.GE state, so `sadd16` and its kin do not record GE;
- division by zero (the processor returns 0 when `CCR.DIV_0_TRP` is clear);
- unaligned loads and stores (allowed by the processor for `ldr`/`str` words and halfwords);
- one-register `ldm`/`stm` (T2) and other UNPREDICTABLE encodings;
- floating point, system instructions (`mrs`, `msr`, `cps`, `svc`, barriers, …), exceptions
  and `EXC_RETURN`;
- a write to SP of a value with bits [1:0] set (the processor clears them; audit C2);
- `MOV PC, Rm` to an odd address (the processor clears bit 0; audit M1); `ADD PC, Rm`,
  `MOV.W SP, Rm`, `ADD`/`SUB` with `Rn = SP` and a register, `LDRD`/`STRD` with SP writeback,
  `LDRD` (literal), `LDMDB`/`STMDB` (audit M4).

Also from the audit, not fixed: `condHolds 0xF` is false where ConditionPassed is true (N1;
unreachable, IT and `B<c>` refuse that condition); APSR.GE is not modeled (N2; unobservable
while `SEL` and `MRS` are refused).

## 32-bit values in the shared 64-bit checker

`Rel.Gen` works on 64-bit words. The ARMv7E-M instance (`Armv7em.Rel.mach`) embeds
registers, PCs and addresses with `zeroExtend 64` and the 32-bit memory as zero above
`2^32` (`embedMem`); every register value and address the symbolic step computes is masked
back to 32 bits (`zx32T`), and loads and stores are aligned, so no access straddles `2^32`.
`Armv7em.Rel.check_sound` states the result back in 32 bits. Its entry condition
(`RelEntry.spNoWrap`) asks that the compared-out stack zone not wrap below address 0.

`lean/RelTests/Armv7emWrap/` tests the wrap on small hand-assembled pairs, evaluating the
checker in the kernel (`decide +kernel`), a few theorems per module. Accepted pairs are equal
only modulo `2^32`; rejected pairs are ones a 64-bit or unbounded reading would accept or
the processor tells apart:

| Module | Accepted | Rejected |
|---|---|---|
| `AddConst` | `0xFFFFFFFF + 1` vs `0` | `0xFFFFFFFF + 1` vs `0xFFFFFFFF` |
| `AddSym` | `x + 1` vs `x - 0xFFFFFFFF` | `x + 1` vs `x + 0xFFFFFFFF` |
| `Shl` | `0x80000000 << 1` vs `0` | `(x << 1) >> 1` vs `x` |
| `SignedCmp` | `x <s y` vs `y >s x` | `x <s y` vs `x <u y` |
| `Extend` | sign-extended byte `0x80` vs `0xFFFFFF80`; zero-extended vs `0x80`; `asr #32` vs `asr #31` | sign- vs zero-extended `0x80`; `asr #31` vs `lsr #31` |
| `Carry` | `C` of `adds` vs `(x + y) mod 2^32 <u x` | `C` of `adds` vs constant 0 (64-bit: never carries) |
| `Addr` | store at `0xFFFFFFFC + 4` vs store at `0`; the same for a load | that store vs no store (a store at `2^32` would be invisible); vs a store at `0xFFFFFFFC`; the load vs a load at `4` |
| `Zone` | an 8-byte zone at `sp = 8` passes `spNoWrap` | an 8-byte zone at `sp = 4` (across address 0) fails `RelEntry` |

The relational symbolic step (`Armv7em.Rel.stepExec`) has no case for `adc`/`sbc`,
register-amount shifts, the extend instructions (`sxtb`, `uxth`, …), bit-field, saturate,
`clz`, `rev`, long multiplies, divides, `bl`/`blx` and the DSP instructions: a path that
reaches one is stuck, so a pair using them is rejected (incomplete, not unsound). Loaded
values are opaque terms to its arithmetic. The tests therefore extend constants and shifted
registers.

## What relational equivalence means: ABI-level function equivalence

`Armv7em.Rel.PartialEquiv` (from `Armv7em.Rel.check_sound`) and its total form
(`equiv_of_meets`, `equiv_of_exec`) compare two **functions** called under AAPCS32, entered
in the same state (the right side at its own entry PC) and observed when each returns to the
caller (`pc = lr & ~1` outside both code domains). `Obs.Eq` compares:

- `pc` and `halted`, and `itState = 0` on both sides;
- the result registers the certificate names (`outs`) and the callee-saved `r4`–`r11`, `sp`;
- every memory byte outside the dead stack zone `[sp - zone, sp)` below the entry `sp`.

It does not compare:

- the APSR flags N, Z, C, V and Q (and APSR.GE, which is not modeled): `Spec.lean` takes
  APSR as caller-saved, so a caller cannot rely on its value after a call;
- caller-saved registers not in `outs` (`r0`–`r3`, `r12`, `lr`);
- the stack bytes in the zone;
- intermediate states: the order, number and values of individual memory accesses. The
  model has no I/O: no MMIO, no interrupts or exceptions, no other bus master, so memory
  is plain RAM observed only at return.

Partial equivalence says nothing about an input on which either side has no step or does
not return; the total form needs `Meets` (typed safety and termination) on both sides.

This is the right notion for replacing one compiled function by another behind its symbol.
It is not enough, and a result from this checker must not be used, when:

- the compared code is not a whole AAPCS32 function but an arbitrary region whose
  successor reads the flags: an inlined fragment followed by a conditional branch, an IT
  block or `adc`/`sbc`; a helper with a flag-returning convention (e.g. the RTABI
  comparison helpers `__aeabi_cfcmple`/`__aeabi_cdcmple`, which return their result in
  APSR); or code after which `mrs` reads APSR (Q as a sticky saturation flag, GE). Then
  N/Z/C/V, Q or GE must be part of `Obs`;
- the caller relies on stack bytes below its `sp` (inside the zone) surviving the call;
- memory the function touches is device memory, is shared with an interrupt handler or
  another core, or is read by DMA during the call: then the access trace is observable.

Examples on linked Cortex-M4/M7 images: [`docs/specification/equivalence.md`](../../specification/equivalence.md)
(ARMv7E-M Thumb-2 section).

## Open follow-ups

These are audits still to be done. Each says what holds today and what does not.

### ELF bytes and the deployment model (#73)

Today: `nocompiler safe image-proof` accepts only a linked `ET_EXEC` ARM ELF on the Thumb
path (a relocatable object or shared object is refused). It reads the ARM attributes
through `nocompiler-format`, picks the one file-backed executable section containing the
halfword-aligned range, and emits the halfwords as a Lean `Code` image together with its
`binds` facts (`Code.Binds`, checked by the kernel). Every theorem is about that `Code`
image: the hardware corollary `Fn.check_sound_hw` assumes `c.Loaded s0.mem`, i.e. that the
image's halfwords are in memory at its addresses.

Not guaranteed: that those halfwords are the bytes the ELF loads at those addresses. The
section and range selection is Rust code outside the proof; a wrong section, offset or
address there would give a valid theorem about the wrong bytes, which `Loaded` would then
fail to describe. There is no Lean ELF32 parser and no Cortex-M deployment model: no
vector table, reset handler or `PT_LOAD` to flash/RAM mapping (and no relocation of `.data`
from its load address). The start address is required to be halfword-aligned and inside
the section, not to be a symbol or instruction boundary. The plan is to reuse #73's checked
loader (`lean/NoCompiler/Deployment/ELF.lean`: `parseElfWith` with a 32-bit page-rule and
address-limit profile, `codeCheck` / `codeCheck_loaded` for halfword fetches) so that `Loaded`
follows from a kernel-checked equation between the raw ELF bytes and the image, as
`Elf.ParsedFor` does for RV64 and AArch64; plus a bare-metal handoff (`Entry` from the
vector table's initial SP and reset PC) in place of the Linux one.

### The dead stack zone and pointers passed in

Today: `Obs.Eq` skips the bytes `[sp - zone, sp)` below the entry `sp`, and
`RelEntry.spNoWrap` keeps that range from wrapping below 0. In the typed contract,
`Sig32.Pre` requires every capability's footprint to be disjoint from the signature's stack
region `[sp - σ.stack, sp)` and `σ.stack ≤ sp`.

Not guaranteed: that no pointer argument and no capability points into the relational
zone. The relational precondition says nothing about capabilities, and `equiv_of_meets`
does not relate `o.zone` to either side's `σ.stack`. If a caller passed a pointer into
`[sp - zone, sp)` and read the bytes there after the call, two functions that wrote
different values there would still be "equivalent". AAPCS32 treats memory below `sp` as
unallocated (and on M-profile, exception entry may overwrite it at any time), so no
conforming caller does this, but the checker does not enforce it. The fix belongs in the
shared relational layer, consistently with RV64 and AArch64: require, in the relational
entry or in `equiv_of_meets`, that `o.zone ≤ σ.stack` on both sides (so the zone is
inside the region `Sig32.Pre` keeps capabilities out of), or that every pointer in an
argument register and every capability footprint is outside the zone. The RV64 zone with a
separate right-side entry memory (`Cert.entryMemR`, in progress on `person-rv64-proof`)
needs the same condition.

### Address wraparound and the allocation no-wrap invariant

`Region32.mem` is modular: a region `⟨base, size⟩` with `base + size > 2^32` wraps past
`0xFFFFFFFF` to 0. That is right for the machine, but allocations, stack frames and image
segments should satisfy `base + size ≤ 2^32`.

Holds today:

- typed capabilities: `capValid32` requires `0 ≤ base`, `0 ≤ len` and `base + len ≤ 2^32`;
- the typed stack region: `Sig32.Pre` requires `σ.stack ≤ sp`;
- the relational zone: `RelEntry.spNoWrap` requires `zone ≤ sp`;
- the checked code domain: `Fn.structOk` requires `entry + byteSize < 0xF0000000`, and
  callees' entries below `0xF0000000`;
- the image-proof range: `end ≤ 2^32`;
- relational symbolic addresses are masked to 32 bits (`zx32T`) and accesses are aligned,
  so none straddles `2^32` (tested by `RelTests/Armv7emWrap/Addr.lean`).

Not checked yet:

- `Core.CallContract` for Thumb (`checkStack32`, `checkLoans32`, `coversRegion32`): the
  callee's stack `⟨sp - stackBytes, stackBytes⟩` and the loans are compared with modular
  `Region32.covers`, without `stackBytes ≤ sp` or `base + size ≤ 2^32`;
- `Perm32` regions in general and `Dom32` code domains given to the relational checker
  (`RelEntry` does not bound them);
- the image-proof path beyond `end ≤ 2^32` (no segment model, previous item);
- the same audit for RV64 (`Region`, 64-bit) and AArch64.

The plan is the shared allocation invariant `base + size ≤ 2^w` in `Shared/Cap` and in
deployment well-formedness (not in `Region.mem`), proved once and used by every
region-building path above.
