# Deployment: from an ELF file to a running process

A function theorem (`VerifiedImg`, `Meets`, `PartialEquiv`) is about a code image and assumes two things about memory: the image is there (`Code.Loaded`) and nothing writable overlaps it (`Protected`). The deployment layer proves those facts from the bytes of a linked ELF file and a model of how the process (Linux `execve`) or the processor (Cortex-M reset) starts, so a theorem can be stated from launch to exit. What a function theorem claims is in [specification/memory-safety.md](specification/memory-safety.md); how replaced regions compose into a whole-program theorem is in [specification/replacement.md](specification/replacement.md).

## Guarantee levels

| Level | Claim | Typical theorem |
|---|---|---|
| L1 | a property of a code image (the words the checker read) | `PartialEquiv`, `Meets` |
| L2 | that code image is what the ELF file delivers at its link-time addresses | `RelCheck.deployed_equiv` |
| L3 | a whole program with replaced regions refines the original, from one shared start state | region theorems composed with the unchanged context |
| L4 | as L3, from two separately launched processes (or reset boards) | `l4_contracts`, `RelCheck.deployed_l4` |

```mermaid
flowchart LR
  F["ELF file bytes"] --> P["Image.parse"]
  P --> I["Image: loads, bytes, permissions"]
  I --> B["bind: code image = file bytes"]
  B --> L["Code.Loaded / Protected"]
  L --> HW["function theorem on the machine (VerifiedImg.hw)"]
  I --> LX["Linux loader model / Cortex-M reset model"]
  LX --> S0["initial state(s)"]
  S0 --> C["Coupled launch: two processes, same input"]
  C --> W["whole-program refinement (L4)"]
  B --> W
```

## The ELF image (ISA-independent)

`Image.parse` reads what an ELF file says about the bytes of a program. It accepts little-endian ELF32 and ELF64 files of type `ET_EXEC` (and `ET_DYN`, for byte binding only). Every `PT_LOAD` must lie in the file, have `p_filesz ≤ p_memsz`, be nonempty, fit the address space and be pairwise disjoint in memory; metadata headers (`PT_DYNAMIC`, `PT_INTERP`, `PT_NOTE`, `PT_PHDR`, `PT_TLS`, the GNU ones and the processor-specific ones) must lie in the file; any other header type, `ET_REL` and `ET_CORE` are rejected. The entry must lie in the file bytes of an executable load.

`Image.byte a` is the byte at link-time address `a`: the file byte behind the load that contains `a`, zero past `p_filesz`, `none` outside every load; the permissions of `a` are that load's flags. The theorems about a successful parse (`parse_byte_file`, `parse_byte_zero`, `parse_perm`, `parse_disjoint`, `parse_entry`, …) say exactly this.

Not modelled at this layer: page rounding, relocation and dynamic linking. `PT_INTERP` and `PT_DYNAMIC` are recorded, not interpreted. For an `ET_DYN` image, relocation may change bytes at run time, so a theorem over it carries the relocation assumption `Holds img 0 m` (statement-audit category `l2-relocation`); only load base 0 is covered.

## Code binding

A code image becomes bytes at a link-time base. Two sources put them in memory (`InMem`): an ELF image together with the loader assumption `Holds img lb m`, or the Linux loader model for `ET_EXEC`, where the binding holds for every input and layout with no hypothesis (`linuxCheck_inMem`). From `InMem`, one lemma per ISA concludes its `Loaded` predicate:

| ISA | Unit | Alignment | Lemma |
|---|---|---|---|
| RV64 | 32-bit words | 4 | `rvBind_loaded`, `rvLinux_loaded` → `Code.Loaded` |
| AArch64 | 32-bit words, executable | 4 | `a64Bind_loaded`, `a64Linux_loaded` → `Code.LoadedA` |
| Thumb-2 | halfwords (a 32-bit instruction is two) | 2; the Thumb bit is not an address bit | `thumbBind_loaded` → `Code.Loaded` |
| RV64C | bytes | 2 | `rvcBind_loaded` |

The binding check (`rvBind`, `thumbBind`, …) is a Boolean that Lean evaluates on the embedded file bytes: by `native_decide` in the default proof mode, by `decide +kernel` under `--kernel-only` ([trust.md](trust.md)). The Rust ELF reader only proposes ranges and symbols; it is not trusted for a proved result. Equivalence of two slices transfers to any two images that hold them (`Rel.PartialEquiv.ofBinds`).

## Function scope on linked files (L2)

```
nocompiler equiv prove LEFT.elf RIGHT.elf --function FUNCTION [--keep DIR]
nocompiler equiv prove LEFT.elf RIGHT.elf --function FUNCTION=0xSTART:0xEND     # stripped files
```

For RV64, AArch64 and Thumb-2 files the relational proof runs on the files' text with the function as domain, and the generated module adds: the file bytes, their parse, the binding of each code image, and `RelCheck.deployed_equiv`: both files parse, each code image is loaded in its memory, and the two code images are `PartialEquiv`. Its only hypotheses are the loader assumptions `Holds img 0 m` (category `l2-relocation`). For `ET_EXEC` files the same binding under the Linux model (`RelCheck.linux_loaded{L,R}`) needs no hypothesis. The JSON verdict gives `status`, `theorem`, `hypotheses`, `axioms`, the images (path, SHA-256, type, text address) and the level-1 verdict. A file carries no signatures, so the level-1 theorem has no typed contract and pairs that need a precondition are rejected.

With `--in-place` (both files `ET_EXEC`, the function at the same address, RV64 or AArch64), the module also proves `RelCheck.in_place`: outside the region `[start, max(end_L, end_R))` the two files deliver the same bytes and page permissions at every address, and the same entry and program headers (`Elf.sameOutside`, one pass over every byte the loader maps). Any change outside the region (data, other code, a segment, a symbol size) is rejected as "not in place". Not claimed: that code outside the region never reads the region; that is a whole-program obligation ([specification/replacement.md](specification/replacement.md)).

## Linux process start

`parseElfWith` interprets a static little-endian ELF64 `ET_EXEC` under a page geometry and user address limit (4 KiB pages; Sv48 for RV64, 48-bit for AArch64). It requires page-disjoint loads, read permission, W^X, a file-backed executable entry and exactly one load covering the program-header table; it rejects an interpreter, dynamic linking, unknown headers and an executable stack. The load map includes the file bytes sharing the first and last page and zeroes the BSS tail, as Linux does.

The initial stack holds argc, the argv and envp pointer tables and strings, the auxiliary vector and the `AT_RANDOM` bytes. Their addresses, the random bytes, extra auxv entries and extra mappings are *choices*: a theorem quantifies over every legal choice (`Target.Covers`). The model checks that the stack objects, the loads and any extra mappings do not overlap and that no extra mapping is writable and executable. On AArch64 the integer registers and NZCV start at zero and `TPIDR_EL0` is cleared (as Linux does); on RV64 only `pc` and `sp` are fixed and the other registers are left as choices.

From such an initial state the deployment adapters supply `Code.Loaded` (`LoadedA`), the mapped permissions and code protection that the hardware adequacy theorems (`VerifiedImg.hw`, `Exec.hw_*`) need. Function-entry conditions (the signature's precondition) still come from the caller's proof; a page mapping grants no object.

What remains an assumption: that the real kernel's `execve` produces a state this model allows (`Target.RepresentsHandoffs`, the target's correspondence proof), including register reset, stack layout and inherited state. Out of scope: PIE and dynamic relocation, TLS, RELRO, signals, threads, `brk`/`mmap`, and the vDSO beyond its mapping. The ELF parser does not read `e_flags`; which instructions are supported is decided by the reachable code itself.

## Coupled launch

Two processes are *coupled* (`Coupled`) when they get the same argv, envp and `AT_RANDOM` bytes, the same registers and the same layout choice (stack bounds, `sp`, string and random areas, extra mappings), and auxv entries with the same tags in the same order whose values differ only at tags the ELF determines (`AT_PHDR`, `AT_PHNUM`, `AT_ENTRY`). This is the equal-layout scope: nothing is claimed across different ASLR choices.

`coupled_initial` (RV64) concludes that the two initial states have equal registers, start at their ELF's entry, and have memories that agree wherever the two ELF images give the same byte, except the value words of the auxv entries that differ. `coupled_initial_a64` says the same for AArch64 and adds equal page permissions wherever the two ELFs give equal permissions. With equal auxv and in-place files, `coupled_inplace` (`_a64`) says the two initial states differ only in the bytes of the replaced region. This is the start agreement that the whole-program replacement theorem consumes ([specification/replacement.md](specification/replacement.md)).

## AArch64 typed replacement from Linux start

A certificate module (`LinuxA64.ReplacementCertificate`) holds the two parsed images, typed program checks for both and a checked L3 replacement theorem. `LinuxA64.composeInPlace` combines it with the two code bindings and `Elf.sameOutside` into a theorem over the two actual Linux initial states; `LinuxA64.checkedHardware` lifts candidate safety and termination to hardware steps under the SVC contract (`A64.Adequacy.HandlerOk`).

```sh
nocompiler equiv prove --scope deployment ORIG.elf CAND.elf --certificate MODULE
```

The command checks that the certificate's images are the exact bytes of the two files. A success has status `verified-l4` and lists the coupled launch, auxv equality and legal handoff premises; its `hardware` entry lists the SVC contract, mapped permissions and code protection.

## Cortex-M reset (ARMv7E-M)

A board profile fixes disjoint Flash and SRAM windows, the vector-table address and a stack budget. At reset the processor loads `sp` from the first vector word and `pc` from the second (Thumb bit set), with `lr = 0xffffffff` and no IT state; the other registers, the flags and all SRAM bytes are arbitrary. The checks require 8-byte-aligned `sp` inside SRAM, a reset `pc` in executable Flash, executable segments executed in place from Flash (`p_paddr = p_vaddr`, not writable), and Flash load ranges that are disjoint. Flash holds the file bytes at their load addresses (`p_paddr`), so `.data` initialisers sit in Flash and SRAM is undefined until start-up code copies them.

```mermaid
flowchart LR
  E["ELF32 file"] --> FL["Flash image at p_paddr"]
  FL --> R["reset: sp, pc from vectors"]
  R --> BP["checked start-up prefix (.data copy, .bss clear)"]
  BP --> EN["AAPCS entry of the application"]
  EN --> FN["Fn.check_sound_hw: safety, termination"]
```

Because code lies in Flash and every writable permission lies in SRAM, `Protected` follows from the layout. A start-up prefix (the reset handler up to its `bl` into the application) is checked with the ordinary Thumb instruction semantics and lifted to hardware runs (`ThumbBootPrefix`); `check_sound_after_reset` composes it with the function theorem at the reached entry, whose precondition remains a premise. Two firmware images with a common board, Flash bytes equal outside the replacement slot and a shared relational check give `ThumbFlash.ReplacementCertificate.sound`: both start-up prefixes run, the candidate body terminates, and each finished candidate run is matched by a finished original run.

```sh
nocompiler equiv prove ORIG.elf CAND.elf [--certificate MODULE] [--keep DIR]
```

The ISA comes from the ELF header. The result is `property: refinement` at `scope: deployment` (`RelCheck.deployed_l4`), conditional on the two checked handoffs, the related entries, the candidate's return address lying outside its body and the relational entry facts. Without `--certificate` it covers the shipped fixture board only; a different pair supplies a module exposing `MODULE.profile` and `MODULE.certificate`.

Not modelled: interrupts, NVIC and `EXC_RETURN`, the MPU and privilege levels, MMIO, the FPU, caches and wait states, code executed from RAM.

## Assumptions, by class

A report lists each remaining hypothesis with one of five kinds; the deployment layer contributes to three of them. The relocation assumption is also tagged `l2-relocation` in the statement audit.

| Kind | Assumption | Discharged by |
|---|---|---|
| `deployment` | the executable bytes are in memory at their link-time addresses (`Holds img 0 m`); both processes are launched coupled, with equal auxv; the real `execve` (or reset, with a board profile matching the device and Flash programmed with the file's load bytes) produces a state the model allows | `Holds` is proved for `ET_EXEC` by the Linux model and assumed for `ET_DYN`; the rest is an assumption about how the programs are run |
| `environment` | the system-call (SVC) handler keeps the system-call contract | assumption ([trust.md](trust.md)) |
| `input-precondition` | the entry function's precondition at the initial state | caller or user |

The other kinds, `original-program-obligation`, `candidate-obligation` and `checked-by-tool`, come from the replacement composition ([specification/replacement.md](specification/replacement.md)). That the processor implements the modelled ISA is part of the trusted base, not a listed hypothesis.

## Reproducing

```sh
examples/deploy/build.sh    # rebuild the deployment example pairs (clang, ld.lld)
examples/deploy/check.sh    # check them, including the rejected variants
```
