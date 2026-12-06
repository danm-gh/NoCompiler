# Coupled `execve` handoffs (L4 entry: RV64 and AArch64 static `ET_EXEC`)

`lean/NoCompiler/Deployment/Coupled.lean`. Plan v4 P0-8: `Legal_L ∧ Legal_R ∧ Coupled ∧ Run_L ⇒ …`.

The loader model is `Deployment/Linux.lean`. The initial memory is built from:

- the ELF's bytes;
- the initial stack: argc, argv and envp pointers, auxv, the strings and `AT_RANDOM`;
- the platform mappings.

`LinuxRV64.initial` adds the registers and the entry pc.

`Coupled inL inR cL cR` says the two processes get:

- the same input: argv, envp and the 16 `AT_RANDOM` bytes;
- the same register file;
- the same layout choice: stack bounds, `sp`, string area, random area, slack bytes and extra
  mappings. This is the equal-layout scope; nothing is claimed for all ASLR choices.
- auxv entries with the same tags in the same order, whose values differ only at tags the ELF
  determines (`AT_PHDR`, `AT_PHNUM`, `AT_ENTRY`: `elfTags`).

`coupled_initial` (in the statement audit, with `Coupled` in category `environment`) concludes
that the two initial RV64 states:

- have equal registers;
- start at their ELF's entry;
- have memories that agree at every address where the two ELF images give the same byte (in
  particular outside both images), except in `AuxValueWord`: the 8-byte value words of the auxv
  entries whose values differ.

`auxValueWord_tag` says those words belong to ELF-determined tags.

The memory part goes through `memory_coupled` and `stackMemory_coupled`. Those rely on the
pointwise congruence of the stack writes (`writeBytes_congr`, `writeLE_congr`) and on the
16-byte layout of the auxiliary vector (`flatMap16_getElem?`, `auxBytes_diff`).

The full L4 theorem composes this entry pair with an L3 result (A's composition, P1-A). The code
images are bound to the files by `Image.rvLinux_loaded`, with no hypothesis for `ET_EXEC`.

Tests: `lean/RelTests/Coupled.lean` uses the RV64 deployment fixtures (code at `0x100078` and
`0x180078`, auxv from each ELF).

- The choices are coupled.
- The AT_ENTRY value word really differs (`0x10` against `0x18`), so the exclusion is needed.
- The two memories agree on argv.
- These choices are not coupled: another argv, other random bytes, another `sp`, an `AT_PAGESZ`
  value that differs.

Negative harness: `lean-coupled-handoffs`.

## AArch64 (`Deployment/CoupledA64.lean`)

`LinuxA64.initial` sets the integer registers, NZCV, `TPIDR_EL0`, the status, `sp`, `pc` and memory, and takes the rest of the machine state from the choice. Each byte of memory carries the page permissions of the ELF, the stack and the mappings (`bytePerm`).

The coupling has two parts:
- `LayoutCoupled` is the ISA-free part of `Coupled`. RV64's `Coupled` extends it with equal registers.
- `CoupledA64` extends it with an equal machine state.

`coupled_initial_a64` concludes that the two initial states:
- are equal except `pc` and memory;
- have `pc` = each ELF's entry;
- have equal bytes under the same condition as on RV64;
- have equal permissions (`rawPerm`) wherever the two ELFs give the same page permissions (`bytePerm_coupled`).

The tests are `lean/RelTests/CoupledA64.lean`, on the AArch64 fixtures:
- the choices are coupled;
- the AT_ENTRY value word differs;
- argv and the stack permissions agree;
- 0x180078 is executable only on the right;
- a different machine state is not coupled.

## First L4 example (`lean/RelTests/L4Main.lean`)

A's typed whole-program `main` (`RelTests.ReplaceMainCtx.replace_main`, L3; `f` and `g` replaced)
is linked into two RV64 `ET_EXEC` files, `examples/deploy/rv64-main_{l,r}.elf`. The linker script
`layout-main.ld` puts `.text` at the certificates' addresses and pads it to the same size in both
files.

`l4_main` combines four results, all checked by the kernel:
- the L2 binding of both files under the Linux model (`rvLinux_loaded`);
- the in-place check: the files differ only in `[0x11150, 0x11164)`;
- `coupled_inplace`;
- `replace_main` at the left process's initial state `sL`.

The hypotheses are:
- the coupled deployment and the same auxv (category `environment`);
- `main`'s entry contract and precondition at `sL` (category `input-contract`).

**Not yet the full L4 theorem.** The L3 theorem starts both machines in one state, because its
agreement includes `mem` equality. The right process starts in `sR`, which equals `sL` except in the
replaced code bytes. The missing step is an L3 whose memory agreement leaves out the replaced bytes.
That holds when neither program loads or stores them; typed accesses stay in the frame and the
capabilities. This is agreed with A in coord.md. Once it is in, `l4_main` concludes
`TotalRefine … sL sR`.

**In place, with untyped shared code (`lean/RelTests/L4InPlace.lean`).** The same two files, with
`main` treated as untyped shared code (`Rel/ReplaceUntypedRV64`), reach `TotalRefine … sL sR`
(`l4_inplace`). The L3 part is `ReplaceInPlaceRV64.refine_inplace`: `wholeRefineZM` with the zone
`[lo, hi)` of the replaced code bytes, its start agreement from `coupled_inplace`
(`agz_inplace`). The results are equal except for memory in `[0x11150, 0x11164)`.
- Discharged by Bool checks: H-jt (no declared targets), H-fp (`noFpB`), H-sys (no `ecall`), and
  H-miss (`main`'s frame loads, from H-sp by `spLoadB`).
- Remaining hypotheses about the original's run from `sL` (category `program-property`):
  - H-total;
  - H-entry: `f`'s and `g`'s preconditions and `sp` alignment;
  - H-sp: `sp` stays in `[0x20000, 2^64 - 4096)`, above the code, at the shared states;
  - H-dyn: `main`'s `ret` lands on a valid point.
