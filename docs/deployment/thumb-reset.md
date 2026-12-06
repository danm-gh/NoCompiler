# Cortex-M startup from linked ELF32

`Deployment.ThumbReset` models a reset handoff for a static ARM ELF32 with
`PT_LOAD` bytes already installed at their virtual addresses. The board
supplies the vector address and an allowed stack interval. The check requires
eight readable vector bytes, an aligned initial stack pointer in that
interval, and a Thumb reset PC in executable memory. `loaded` supplies the
existing L2 code-binding premise for this initial memory.

`Deployment.ThumbStartup` connects that state to ordinary AAPCS32 entry. For
a reset handler that starts with `BL`, `directCallHandoff` derives the return
link from the decoded instruction and preserves the loaded code. The general
`check_sound_after_reset` theorem composes a witnessed startup prefix and ELF
binding with `Fn.check_sound_hw`. The function signature's precondition and
code protection are premises at the reached entry.

`RelTests.ThumbStartup` checks a linked ELF32 vector table and a real `BL`
to a leaf routine. The fixture covers execution from the reset vector to the
leaf's AAPCS32 entry and binding the leaf's instruction bytes.

The virtual-address handoff assumes the loader or board has already placed
the image. Cold-reset firmware with separate Flash load addresses and SRAM
execution addresses needs an additional Flash layout and initialization
proof.

`Deployment.ThumbFlash` supplies that Flash layout. It checks disjoint
Flash/SRAM windows, nonoverlapping file-backed physical load ranges, XIP
executable segments, and the SRAM stack budget. It reads the vectors from the
Flash bytes and keeps SRAM at its power-on values. The reset LR is
`0xffffffff`. The fixture also exercises separate `.data` load and virtual
addresses and uninitialized `.bss`.

`Deployment.ThumbBootPrefix` checks a finite startup prefix with the regular
Thumb instruction access predicate and lifts acceptance to hardware runs for
loaded, protected code. `RelTests.ThumbBootPrefix` checks real code that copies
one initialized word from Flash and clears one BSS word before calling a leaf.
The linked replacement pair changes one byte in the leaf. Under the fixture's
board and power-on seed, both checked hardware traces return with the same PC,
r0, and initialized words. An application with other startup code, memory
ranges or inputs needs its own prefix evidence.

## Typed firmware replacement certificates

A `ThumbFlash.LaunchCertificate` binds a static ELF to a board, code image,
checked closed Thumb program and startup prefix. For a particular power-on
state, `Ready` supplies the successful prefix replay, the reached ABI entry,
the application precondition and protection of the loaded code. The two
sides can have distinct Flash memories.

`ThumbFlash.ReplacementCertificate` checks a common board and that the flashed bytes agree
outside the physical replacement slot and uses the shared related-entry
checker on the two closed program bodies. Its soundness theorem supplies
both hardware startup prefixes and matches each finished candidate body
run with a finished original body run. The observation compares memory
effects against each side's own loaded entry memory.

The linked pair in `RelTests.ThumbTypedReplacement` exercises the complete
typed certificate. It proposes the ABI entry type for the two instructions
in each leaf and checks both proposals using `Prog.check`. Execution of
the reset prefix also establishes the r0 fact used by the shared relation
checker. The kernel-checked `typed_l4` theorem includes both startup
prefixes, a finished candidate execution, and a matching original execution
for every finished candidate execution.

## Replay the certified firmware pair from the CLI

From the repository root, build `RelTests.ThumbTypedReplacement` in the Lean
project, then pass the original and candidate ELF files in that order.

```sh
nocompiler equiv prove --scope deployment \
  lean/RelTests/deployment-fixtures/thumb-init.elf \
  lean/RelTests/deployment-fixtures/thumb-replacement.elf
```

The ISA comes from the ELF header (`verify` and `--thumb-l4` are old spellings). The result is `property: refinement` at `scope: deployment`. This mode covers the shipped Cortex-M fixture and its board and reset model.
The generated Lean module checks both raw input files byte for byte against
the images used by the typed startup and replacement certificate.
`RelCheck.deployed_l4` combines that binding with the two startup runs,
candidate termination and the matching original run for each finished
candidate run. The JSON verdict identifies the proof file and both input
digests. Use `--keep DIR` to choose the parent directory for proof artifacts.

For a different pair, add `--certificate MODULE` (formerly `--thumb-l4-certificate`). Build the module
in the Lean project and expose `MODULE.profile : Armv7em.Profile` and
`MODULE.certificate : ThumbFlash.ReplacementCertificate MODULE.profile left right`
under the indicated namespace. The CLI checks the certificate at the exact
input bytes. Its generated result is conditional on the two checked handoffs,
the related entries, the candidate return address being outside its body, and
the relational entry facts. The proof artifact states those premises.
