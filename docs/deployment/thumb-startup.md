# Bare-Metal ARMv7E-M (ELF32) Startup Model Design Note

This document specifies an L4 bare-metal deployment model for ARMv7E-M (Cortex-M4/M7) ELF32 `ET_EXEC` images, bridging raw ELF32 files to hardware execution (`Armv7em.HwStep` / `HwRun`) from processor reset. It is the bare-metal counterpart of the static Linux ELF64 deployment layer (`docs/deployment/elf-entry.md`, `Deployment/Linux.lean`) and builds directly on the existing ISA-free ELF image layer (`Deployment/Image.lean`), Thumb-2 code binding (`Deployment/BindThumb.lean`), and hardware adequacy (`Armv7em/Adequacy.lean`).

## 1. Motivation and Current Boundary

Today, ARMv7E-M verification reaches **level L2** (image byte binding) and **hardware adequacy from a function entry**:

- `Deployment.Image.parse` (`lean/NoCompiler/Deployment/Image.lean`) parses little-endian ELF32 `ET_EXEC` headers and `PT_LOAD` segments.
- `Deployment.Image.thumbBind_loaded` (`lean/NoCompiler/Deployment/BindThumb.lean`) proves `c.Loaded m ∧ c.base.getLsbD 0 = false` from `Image.Holds img 0 m` and the kernel-checked `thumbBind img L c = true`.
- `Armv7em.VerifiedImg.hw` / `Armv7em.Fn.check_sound_hw` (`lean/NoCompiler/Armv7em/Adequacy.lean`, `Sound/Main.lean`) lift a checked function (or multi-function `Prog.check` program) to `HwRun` over RAM halfword fetches, given:
  1. `Entry D entry s0` (valid PC, live, `itState = 0`, valid Thumb return `lr` outside `D`, 8-byte-aligned `sp`),
  2. `Sig32.Pre f.sig T ιp F s0` (signature preconditions, valid/separated capabilities, stack budget),
  3. `c.Loaded s0.mem` (instruction halfwords present in memory), and
  4. `Protected c P` (W^X: writable permissions do not overlap code bytes).

What is missing for **level L4 bare-metal deployment** is the processor-reset step that turns a flashed ELF32 file into `s0`:

1. Reading the Cortex-M **vector table** (initial Main Stack Pointer at `VTOR + 0`, `Reset_Handler | 1` at `VTOR + 4`).
2. Modeling the **Flash vs. SRAM split** (`p_paddr` LMA vs. `p_vaddr` VMA), where Flash holds immutable code and `.data` load images while SRAM holds arbitrary power-on bytes until initialized.
3. Connecting `Reset_Handler`'s **`.data` copy and `.bss` zero-fill** to `main`'s entry state.

## 2. ARMv7-M Hardware Reset Semantics

Per the ARMv7-M Architecture Reference Manual (§B1.5.5 `TakeReset()`, §B1.5.2 Vector Table, §B3.2.5 `VTOR`):

- **Board memory map (`BoardProfile`)**: A target MCU specifies a non-overlapping Flash window `[flashBase, flashBase + flashSize)` (e.g., `0x0800_0000`, 64 KiB in `fixtures/armv7em/link.ld`), an SRAM window `[sramBase, sramBase + sramSize)` (e.g., `0x2000_0000`, 16 KiB), and the reset vector-table base `vtor : Addr32` (typically `flashBase`, or `0x0000_0000` hardware-aliased to `flashBase`; must be 128-byte aligned and `< 0xF000_0000`).
- **Vector table**: The first two little-endian 32-bit words at `vtor`:
  - `mspRaw := read32 mem vtor` — Hardware loads `SP_main := mspRaw &&& 0xFFFFFFFC#32` (4-byte forced alignment by hardware). To satisfy AAPCS §6.2.1.2 and `Armv7em.Entry.spAligned`, the deployment check requires **8-byte alignment** (`mspRaw.toNat % 8 = 0`) and a non-wrapping stack allocation `[msp - stackBudget, msp) ⊆ SRAM` disjoint from `.data`/`.bss`.
  - `resetVec := read32 mem (vtor + 4#32)` — Hardware checks bit 0 (EPSR.T; `resetVec.getLsbD 0 = true`, otherwise immediate UsageFault `INVSTATE`) and branches to `resetPc := resetVec &&& 0xFFFFFFFE#32`. The deployment check additionally requires `resetVec.toNat < 0xF000_0000` (outside the `EXC_RETURN` range) and that `resetPc` lies inside a Flash-resident executable `PT_LOAD` segment.
- **Initial architectural state on reset (`Armv7em.State`)**:
  - `pc := resetVec &&& 0xFFFFFFFE#32`
  - `regs[Reg4.sp] := mspRaw` (with `aligned32 mspRaw 8`)
  - `regs[Reg4.lr] := 0xFFFF_FFFF#32` (hardware reset value per §B1.5.5)
  - `itState := 0#8` (`EPSR.IT = 0`)
  - `halted := false`
  - `regs[r0..r12]`, `flagN/Z/C/V/Q`: **unconstrained** (universally quantified over all values, matching the conservative RV64 handoff in `Deployment/LinuxRV64.lean`).
  - `mem`: equals the flashed ELF32 bytes on Flash addresses (`FlashLoaded`), and is **arbitrary** on SRAM addresses (power-on SRAM contents are undefined).

### Interaction with `Entry.lrNotExc` and Non-Returning `Reset_Handler`

Because hardware sets `LR := 0xFFFF_FFFF` on reset, `Reset_Handler` cannot legally execute `bx lr`. There are two clean ways to compose with `Armv7em`:

1. **Non-returning `Reset_Handler` (standard firmware)**: `Reset_Handler` initializes `.data`/`.bss`, calls `bl main`, and ends in a trap/halt/idle loop (never returning to the reset `LR`). Hardware adequacy uses `Exec.hw_all` (for a finite prefix up to `bl main` or a halt state) or a partial-correctness variant that does not assume `Entry.lrNotExc` / `Entry.retOutside` at `Reset_Handler` itself. Once `Reset_Handler` executes `bl main`, the `bl` instruction overwrites `LR` with `(return_pc ||| 1#32)`, which **does** satisfy `Entry` (`lrThumb`, `lrNotExc`, `retOutside`) for `main`!
2. **Hosted test harness entry**: For ELF32 harnesses where a debugger/runner calls `reset()` as a C function (like `fixtures/armv7em/kernels.c`), the vector-table model is bypassed and `Entry` holds directly at `reset` under the harness's valid `LR`.

## 3. ELF32 `p_paddr` (LMA) vs. `p_vaddr` (VMA) Gap

In `lean/NoCompiler/Deployment/Image.lean`, `Phdr` currently records:

```lean
structure Phdr where
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat
```

It omits `p_paddr` (`Elf32_Phdr` byte offset 12, width 4). On Linux (`Deployment.Linux`), `p_paddr` is ignored because the kernel maps every `PT_LOAD` segment directly at `p_vaddr`. On bare-metal Cortex-M, linker scripts (including `fixtures/armv7em/link.ld`) place `.data` in RAM with its initializers in Flash via `AT > FLASH`:

```ld
.text : { *(.isr_vector) *(.text*) *(.rodata*) } > FLASH
.data : { _sdata = .; *(.data*) _edata = .; } > RAM AT > FLASH
_sidata = LOADADDR(.data);
.bss  : { _sbss = .; *(.bss*) *(COMMON) _ebss = .; } > RAM
```

In the resulting ELF32 `PT_LOAD` program headers:

| Segment | Flags | `p_vaddr` (VMA) | `p_paddr` (LMA) | `p_filesz` | `p_memsz` | Cold-Reset Hardware State |
| --- | --- | --- | --- | --- | --- | --- |
| Vectors + `.text` + `.rodata` | `R X` | `0x0800_0000` | `0x0800_0000` | `N_text` | `N_text` | Flashed at `p_paddr` (`== p_vaddr`) |
| `.data` (+ `.bss`) | `R W` | `0x2000_0000` | `0x0800_0000 + N_text` | `N_data` | `N_data + N_bss` | File bytes flashed at **`p_paddr`** (Flash); SRAM `[p_vaddr, p_vaddr + p_memsz)` is **arbitrary** |
| `.bss` only (if separate `PT_LOAD`) | `R W` | `0x2000_xxxx` | `0x2000_xxxx` | `0` | `N_bss` | No Flash bytes; SRAM `[p_vaddr, p_vaddr + p_memsz)` is **arbitrary** |

### Required ELF32 Extension

Add a `paddr : Nat := 0` field to `Deployment.Image.Phdr` (preserving all existing ELF64/Linux proofs by default value, or parsing `p_paddr` in `parsePhdr` at offset 12 for ELF32 / offset 24 for ELF64) and define a bare-metal Flash-view predicate:

- **Flash LMA disjointness & bounds**: For every `PT_LOAD` segment `p` with `p.filesz > 0`:
  - `[p.paddr, p.paddr + p.filesz) ⊆ [board.flashBase, board.flashBase + board.flashSize)`,
  - all nonempty LMA intervals `[p.paddr, p.paddr + p.filesz)` are pairwise disjoint, and
  - every executable segment (`p.executable`) is XIP in Flash: `p.paddr = p.vaddr`, `p.filesz = p.memsz`, and `!p.writable` (hardware W^X).
- **SRAM VMA disjointness & bounds**: For every writable `PT_LOAD` segment `p` (`p.writable`):
  - `!p.executable` (no self-modifying RAM code in v1),
  - `[p.vaddr, p.vaddr + p.memsz) ⊆ [board.sramBase, board.sramBase + board.sramSize)`,
  - pairwise disjoint from all other writable VMA intervals and from the initial stack `[msp - stackBudget, msp)`.
- **Flash byte binding (`FlashLoaded img board m`)**: For every `PT_LOAD` segment `p` with `p.filesz > 0` and every `i < p.filesz`, `m (BitVec.ofNat 32 (p.paddr + i)) = img.bytes[p.offset + i]`.
  - For XIP executable segments (`p.paddr = p.vaddr`, `p.filesz = p.memsz`), `FlashLoaded` immediately implies `Image.Holds` on executable addresses, so `Deployment.Image.thumbBind_loaded` gives `c.Loaded m` with no duplication!
  - Because `board.flash` and `board.sram` are disjoint, any writable permission `P` contained in `board.sram` automatically satisfies `Protected c P`!

## 4. Modeling `.data` Copy and `.bss` Zero-Fill

There are two ways to handle `.data` / `.bss` initialization:

1. **Recommended (zero extra TCB): verify `Reset_Handler` as ordinary Thumb-2 code.**
   - A standard Cortex-M `Reset_Handler` executes two simple loops before `bl main`:
     - Copy `N_data` bytes (or 4-byte-aligned words) from Flash LMA `_sidata` (`p.paddr`) to SRAM VMA `_sdata` (`p.vaddr`).
     - Zero `N_bss` bytes (or 4-byte-aligned words) from `_sbss` to `_ebss`.
   - As demonstrated in `docs/results/armv7em-cmsis.md` (`arm_copy_q31` and `arm_fill_q31`), `Armv7em.Fn.check` and `Armv7em.Fn.check_sound` already verify the memory safety and termination of compiled Thumb-2 copy and fill loops under `Profile.base`.
   - For functional initialization (proving that after the loops, SRAM `[p.vaddr, p.vaddr + p.filesz)` equals Flash `[p.paddr, p.paddr + p.filesz)` and `[p.vaddr + p.filesz, p.vaddr + p.memsz)` is zero), a small reusable Lean lemma over `HwRun` (or a checked startup template) establishes the post-init memory predicate `SramInitialized img m` before `bl main`.
   - `c.Loaded` is preserved across the entire `Reset_Handler` execution by `Armv7em.Loaded.of_frame` because all writes stay inside SRAM while `c` lies in Flash.
2. **Alternative (bounded-TCB abstraction for `.data`/`.bss`-free or pre-init proofs)**:
   - When a firmware image has no writable `PT_LOAD` segments (`N_data = 0, N_bss = 0`, stack-only kernels), `SramInitialized` holds vacuously at reset and `Reset_Handler` can directly call `main` (or be `main`).
   - When verifying only `main` without modeling the startup stub, `SramInitialized img s_main.mem` is stated as an explicit, audited deployment hypothesis (category `l4-startup-init`) rather than silently assumed.

## 5. Proposed Lean Module Sketch (`Deployment/ThumbStartup.lean`)

```lean
namespace NoCompiler.Deployment.ThumbStartup
open NoCompiler.Armv7em NoCompiler.Deployment.Image

structure BoardProfile where
  flashBase   : Nat
  flashSize   : Nat
  sramBase    : Nat
  sramSize    : Nat
  vtor        : Nat
  stackBudget : Nat
  deriving DecidableEq, Repr

structure VectorTable where
  initialMsp : Addr32
  resetVec   : Word32
  resetPc    : Addr32
  deriving DecidableEq, Repr

/-- Extract and validate the ARMv7-M vector table from the ELF32 Flash LMA image. -/
def checkVectorTable (board : BoardProfile) (img : Image) : Option VectorTable := ...

/-- Decidable bare-metal ELF32 validation: ELF32 LE, EM_ARM (40), ET_EXEC,
    Flash-resident XIP executable segments, SRAM-resident writable segments,
    disjoint Flash/SRAM maps, and valid vector table (8-byte MSP, Thumb bit set,
    resetPc in executable Flash, stack in SRAM disjoint from .data/.bss). -/
def validBareMetal (board : BoardProfile) (img : Image) : Bool := ...

/-- Hardware cold-reset state relation (conservative: r0..r12, flags, and SRAM bytes
    are universally quantified; Flash bytes match the ELF32 LMA payloads). -/
structure Initial (board : BoardProfile) (img : Image) (vt : VectorTable) (s : State) : Prop where
  flashLoaded : FlashLoaded img board s.mem
  pc_eq       : s.pc = vt.resetPc
  sp_eq       : s.reg Reg4.sp = vt.initialMsp
  lr_eq       : s.reg Reg4.lr = 0xFFFF_FFFF#32
  it_zero     : s.itState = 0#8
  live        : s.halted = false

/-- L4 code binding: from validBareMetal + thumbBind + Initial, the code image is Loaded
    and any SRAM-only permission is W^X-protected against modifying code. -/
theorem initial_loaded_and_protected
    {board : BoardProfile} {img : Image} {vt : VectorTable} {c : Code} {s : State} {P : Perm32}
    (hv : validBareMetal board img = true)
    (hvt : checkVectorTable board img = some vt)
    (hbind : thumbBind img c.base.toNat c = true)
    (hinit : Initial board img vt s)
    (hsram : ∀ x, P.writable x → inSram board x) :
    c.Loaded s.mem ∧ Protected c P := ...
```

### End-to-End Composition with Existing Soundness Theorems

1. **Single-entry firmware (`Reset_Handler` calling `main` and callees)**:
   - `parse elfBytes = some img` (`decide +kernel`)
   - `validBareMetal board img = true` & `checkVectorTable board img = some vt` (`decide +kernel`)
   - `thumbBind img base c = true` (`decide +kernel`)
   - `initial_loaded_and_protected` supplies `c.Loaded s0.mem` and `Protected c P`
   - `Armv7em.Prog.check prof c [] fs = true` (`decide +kernel`) + `Fn.check_sound_hw` (`VerifiedImg.hw`) lifts to `HwRun` safety, termination, and postcondition directly over hardware halfword fetches!
   - With `thumb/call-frames` (`Armv7em/Sound/Point.lean`), `reach_closed_program` and `points_of_closed_program` additionally provide call-crossing point invariants across `Reset_Handler -> main -> callees`.
2. **Bare-metal L4 replacement equivalence (future)**:
   - Two ELF32 images `elfL`, `elfR` with identical `BoardProfile`, identical `VectorTable.initialMsp`, and equal Flash LMA bytes outside the replaced function slot `Z` yield coupled reset states (`Initial` with equal `r0..r12`, flags, and SRAM bytes, and equal Flash bytes outside `Z`), mirroring `Deployment.Coupled` (`docs/deployment/coupled.md`).

## 6. Trust Boundary, Statement-Audit Categories, and Non-Goals

### Residual Trust Assumptions (Statement Audit)

| Hypothesis / Assumption | Category | What Must Be Justified Outside Lean |
| --- | --- | --- |
| `BoardProfile` (`flashBase/Size`, `sramBase/Size`, `vtor`, `stackBudget`) | `l4-board-profile` | Matches the target MCU datasheet, linker script, and boot-pin / `VTOR` configuration |
| `FlashLoaded img board s.mem` | `l4-flash-image` | The programmer / bootloader flashed each `PT_LOAD` file payload to its `p_paddr` without corruption |
| `Initial board img vt s` | `l4-reset-handoff` | Hardware reset loads `SP_main` from `vtor`, `PC` from `vtor + 4` with Thumb bit set, `ITSTATE = 0`, single-core sequential execution |
| `SramInitialized img s_main.mem` (only if skipping Phase A `Reset_Handler` verification) | `l4-startup-init` | Startup CRT correctly copied `.data` and zeroed `.bss` before `main` |

All ELF32 header checks, segment disjointness, vector-table alignment/Thumb-bit checks, code byte binding (`thumbBind`), and typed/relational proofs are kernel-checked in Lean (`[propext, Classical.choice, Quot.sound]` only).

### Explicit Non-Goals (v1)

- **Interrupts, NVIC, and `EXC_RETURN`**: Only vector entries 0 (`initial_msp`) and 1 (`Reset_Handler`) are modeled; asynchronous exceptions, stacking/unstacking of exception frames, and `EXC_RETURN` (`0xFFFF_FFF1/9/D`) remain out of scope (and `Armv7em.Machine` faults on `EXC_RETURN`).
- **MPU & privileged/unprivileged mode switches**: Execution is modeled in a single Thread mode with flat 32-bit addressing and W^X enforced statically via `Protected c P` + Flash/SRAM disjointness.
- **MMIO / peripheral registers**: Memory accesses are restricted to Flash (read-only) and SRAM (read-write); volatile MMIO side effects (`0x4000_0000..`, `0xE000_0000..`) are not modeled.
- **FPU (`CPACR`, `FPSCR`, lazy FP stacking)** and **XIP flash caches / wait states**: Soft-float ABI (`-mfloat-abi=soft`) only.
- **Dynamic linking / `ET_DYN` / RAM-executed `.ramfunc` code**: Bare-metal v1 requires `ET_EXEC` with all executable segments XIP in Flash (`p_paddr = p_vaddr`).

## 7. Phased Implementation Plan

1. **Phase 1 — `p_paddr` + `Deployment/ThumbStartup.lean` + Stack-only L4 Fixture**:
   - Add `paddr` to `Deployment.Image.Phdr` (backward-compatible default, parsed from ELF32/ELF64 program headers).
   - Implement `BoardProfile`, `checkVectorTable`, `validBareMetal`, `FlashLoaded`, `Initial`, and `initial_loaded_and_protected`.
   - Add a real Cortex-M4/M7 ELF32 fixture with a 2-word `.isr_vector` section (`initial_msp`, `Reset_Handler | 1`) and negative tests (misaligned MSP, missing Thumb bit on vector 1, `EXC_RETURN` vector 1, overlapping Flash/SRAM, writable executable segment).
2. **Phase 2 — Verified `.data` / `.bss` Startup Stub**:
   - Write a minimal C/assembly `Reset_Handler` performing word-aligned `.data` copy and `.bss` zero-fill before `bl main`, prove its safety/termination with `Armv7em.Prog.check` and functional SRAM initialization, and compose with `Fn.check_sound_hw`.
3. **Phase 3 — CLI Integration (`nocompiler equiv prove --scope deployment`)**:
   - Wire `validBareMetal` + `ThumbStartup.Initial` into `crates/nocompiler-rel/src/deploy.rs` alongside the existing L2 `thumbBind` check, and register the new theorem hypotheses in `docs/audit/statements.toml`.
