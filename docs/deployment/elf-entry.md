# ELF entry and deployment coverage

NoCompiler's current machine theorems consume an image, a permission grant, and a valid entry state. The new deployment modules build the entry state for a static Linux ELF, bind the proof image to its executable bytes, and provide Lean theorems that apply the existing machine guarantees at every legal deployment choice. Both RV64 and AArch64 use the same ELF and Linux stack model.

## Existing code and sources

| Source | Reuse and scope |
| --- | --- |
| NoCompiler `NoCompiler/Spec.lean`, `Adequacy.lean`, and their AArch64 counterparts | `VerifiedImg.hw` already lifts a checked function to the concrete machine given loaded bytes and justified write exclusion. AArch64 also requires permissions in the machine memory and a supervisor-call handler that meets its contract. The new adapters call those theorems and the corresponding `Exec.hw_*` theorems for non-returning process entry. |
| NoCompiler Rust `nocompiler-format/src/elf.rs`, `nocompiler-rv/src/elf.rs`, `skeleton/elf.rs` | Existing extraction can propose code, symbols, and candidate ranges. The general format reader is designed for diagnostics, including truncating oversize `p_filesz` and mapping malformed file ranges as zeros. It cannot itself establish the stricter deployment judgment. The Lean check binds executable bytes to raw ELF bytes; there is no new CLI loader or Rust proof premise. |
| NoCompiler history, commit `e21a7662^`, `lean/LPS/LinuxProcessSem/{StackLayout,Run1}.lean` and `lean/LPS/Bridge/Image.lean` | Adapted the separate string-pointer recursion and NUL-terminated payload, vector serialization and fit checks, and finite image-check/fetch-index proof pattern. Stack and string locations, random bytes, input values, untouched registers and extra aux entries are parameters. This keeps the local Lean entry path independent of the removed LPS model. LPS's MIT notice is included alongside this document. |
| DeepMind `Arm64/Trusted/Process/Loader.lean` | The Apache-2.0 `parseProgramHeader` separates file bytes and zero fill, handles page-correct mapping, and rejects runtime linking and unsupported headers. Its `buildInitialStack` and `loadState` provide a comparison for Linux-specific state and FD policy. We use its failure boundaries as a reference and do not inherit its fixed placement or hard-coded user VA limit. Page-congruent segment starts with disjoint page ranges are supported. [Upstream loader](https://github.com/google-deepmind/code-verification/blob/main/arm64-semantics/Arm64/Trusted/Process/Loader.lean) |
| angr `SimLinux.state_entry` and `StringTableSpec.dump`, CLE `ELF._load_segment` | The pointer/vector/string layout and segment-file/BSS split agree with the selected pieces. `state_entry` supplies a synthetic constant AT_RANDOM and initializes libc data, while `StringTableSpec.dump` concretizes its alignment choice. These are useful differential references, but the Lean model supplies neither as a default proof premise. No angr or CLE code was copied. [SimLinux](https://github.com/angr/angr/blob/master/angr/simos/linux.py), [StringTableSpec](https://github.com/angr/angr/blob/master/angr/tablespecs.py), [CLE ELF](https://github.com/angr/cle/blob/master/cle/backends/elf/elf.py) |
| Linux and ELF ABI | `load_elf_binary`, `elf_map`, `padzero`, and `create_elf_tables` delimit loader and stack behavior. The model keeps loader page permissions separate from verification-level object permissions. [Linux binfmt_elf](https://github.com/torvalds/linux/blob/master/fs/binfmt_elf.c), [System V program headers](https://gabi.xinuos.com/elf/08-pheader.html), [RV64 psABI](https://github.com/riscv-non-isa/riscv-elf-psabi-doc), [AArch64 SysV ABI](https://github.com/ARM-software/abi-aa/blob/main/sysvabi64/sysvabi64.rst) |
| Macaw and KLEE | Macaw's loader-to-memory-and-entry interface and KLEE's explicit symbolic POSIX inputs reinforce the split between container extraction, mapped state, and environment. Their loading and state-building results are engineering references, not Lean hypotheses. [Macaw](https://github.com/GaloisInc/macaw), [KLEE symbolic environment](https://klee-se.org/releases/docs/v2.1/tutorials/using-symbolic/) |

## What the proof covers

- `Target.RepresentsHandoffs` states the external adequacy obligation. Each handoff admitted by the target specification must correspond to a legal model choice. `Target.coveredHandoffs` transfers a checked entry requirement to those handoffs and requires a witness for the input being certified. The caller supplies the correspondence proof for the actual target.
- `Target.Covers` quantifies over every legal layout for the specified logical input. Actual entry PC, native memory, object/stack grants, and observations are independent obligations. A fixed stack restriction is refuted by a second legal layout in the tests.
- `parseElfWith` interprets little-endian ELF64 ET_EXEC program headers. It validates page-disjoint LOAD maps, file and memory bounds, read permissions, W^X, and file-backed executable entry. It rejects interpreter, dynamic linking, unsupported program headers and executable stack. The parser takes page geometry and a VA limit. The native adapters check the image under their declared 4 KiB profiles, with distinct RV64 Sv48 and AArch64 48-bit user address limits. The LOAD map includes the file bytes on the first and last mapped page and zeroes the BSS tail. The parser requires exactly one LOAD containing the start of the program-header table and requires its file range to cover the full table.
- The Linux handoff requires nonempty argv and `Input.ofExecve` normalizes an empty incoming vector to one empty argument. Stack construction uses ABI-width argc, NUL-terminated argv and envp tables and strings, null-terminated auxv, and AT_RANDOM bytes supplied separately for each process. Their addresses are independent placement choices. A comparison can use `Input.SameInvocation` to require matching argv and envp, and add an explicit equality on random bytes when the intended guarantee couples randomness. PHDR, PHENT, PHNUM, PAGESZ, BASE, and ENTRY come from the ELF and load policy. The deployment choice supplies the ordering and extra entries. The model requires distinct tags and the expected values for mandatory entries, and places the random payload between the table and the argument strings. The model disallows aliases among defined stack objects and the LOAD pages. It proves that the initialized machine reads the logical argument count at SP. The shared stack lemmas also expose the bytes of the serialized vectors, argument/environment strings and random payload, and prove that the constructed regions are disjoint.
- The Linux `ready` adapters require `Elf.ParsedFor`, a kernel-checked equation between the selected machine, raw ELF bytes, and the supplied image.
- A handoff can supply additional page mappings, including read-only pages, RX pages and guards. The layout check rejects overlaps with the ELF, stack or other additional mappings and rejects writable executable mappings. If auxv contains AT_SYSINFO_EHDR, the tag must identify the base of an RX mapping with ELF magic. The target-specific correspondence proof must justify the actual locations, bytes and permissions. The static proof adapter grants access only to the main ELF and stack. Initial bytes on extra pages do not establish that those bytes stay valid through execution.
- `codeCheck` checks every supplied instruction word and each byte's executable mapping. The Lean proof derives `Code.Loaded` and AArch64 `Code.LoadedA` regardless of unrelated memory. AArch64 native memory is built with explicit permissions, including read/write stack mappings. Each analyzer grant must separately fit those mappings, and writable grants cannot cover executable bytes. RV64's `State` has no hardware page table. Its adequacy theorem is the existing machine model, with the additional deployment check ensuring all verified grants fit the modeled Linux pages.
- The adapters provide the loaded image, mapped permissions and code protection required by the existing `VerifiedImg.hw` and `Exec.hw_*` theorems. Function ABI entry conditions must come from the caller proof. A page mapping alone provides no object loan. `stackFrameGrantFits` checks a frame grant against the stack bounds, and `Policy` supplies the deployment stack budget independently of logical input.


### Using existing certificates with deployed states

`Core.transportEquiv` applies an existing common-entry certificate to related
concrete entries. The caller proves that every finished run on each side can
be transported to a run of the checked image, and that the checked observation
implies the requested concrete observation. `Core.Run.simulate` discharges run
transport from a step simulation and agreement on the stopping boundary.
AArch64 uses `Core.PartialEquiv` directly. RV64 exposes its existing theorem
through `Rel.PartialEquiv.commonEntry`. Address-bearing observations need an
explicit correspondence proof, including memory outside the excluded frame.
Safety, termination and existence of legal deployments remain separate
obligations of the existing verifier and target.

The RV64 and AArch64 `representsHandoffs` theorems consume `ProjectedHandoff` conditions. Those conditions require a legal layout and agreement on the
loaded image bytes, initialized stack and ambient backing. AArch64 also
requires the projected permission map and canonical memory representation.
RV64 page permissions are separate from its machine state. To apply these
theorems to a specific Linux build, prove that every supported successful
`execve` produces a projection satisfying these conditions. In particular,
`LoadedBytes` states byte agreement as a premise of that proof.

### Architecture handoff assumptions

For native AArch64, Linux v6.12 zeros the saved integer registers in
`start_thread_common`, then `start_thread` sets EL0t, PC and SP. NoCompiler's
`PState` represents only NZCV, which this initialization clears. Linux also
clears `TPIDR_EL0` through `flush_thread`. The initial oracle index is an
internal model counter. [Integer registers and NZCV](https://github.com/torvalds/linux/blob/v6.12/arch/arm64/include/asm/processor.h#L265-L282) · [TLS reset](https://github.com/torvalds/linux/blob/v6.12/arch/arm64/kernel/process.c#L235-L272)

The RV64 adapter sets PC and SP and leaves other modeled integer registers
as choices. This is a conservative model of the native entry and does
not infer further register facts from a probe. [RV64 start_thread](https://github.com/torvalds/linux/blob/v6.12/arch/riscv/kernel/process.c#L130-L152)

The ELF parser checks the machine and mapping layout. It does not assign
instruction support from `e_flags`, including the RV64 compressed or floating
point ABI flags. The machine semantics and checker determine support from
the actual reachable instructions. Native CPU and ABI compatibility remain
part of the deployment contract.

For a nonaligned LOAD with zero file size, Linux v6.12 allocates anonymous
pages from the page-rounded-down virtual address through the rounded-up end.
The fixture tests the zero bytes before and after the nominal region and
the page permissions. [Linux elf_load](https://github.com/torvalds/linux/blob/v6.12/fs/binfmt_elf.c#L369-L415)

### Signature coverage

`checkedPathAtEntry` and `checkedA64PathAtEntry` apply the existing path
checker's soundness theorem after the deployment proves its original
entry conditions. They require a legal placement for the input and
retain the checker's same-state comparison and observation. A certificate
for this shared entry state does not establish that a separate right ELF is
loaded. `Covers` is an implication for intermediate proof obligations. Any
deployment success claim must also produce a legal placement witness, as
`CoversInput` requires. Safety,
termination and relational execution semantics belong to the existing
verifier.

The current [equivalence paper source](../paper/nocompiler-equivalence-paper.tex) describes an earlier boundary where only the path theorem was connected to typed signature soundness. The current Lean tree provides more.

- RV64 path certificates use `sigEntails_sound` and `sigPre_sound` for `Signature.Pre ⇒ Cert.Pre`. The two-signature version proves each fact from at least one signature. `sigWeaker_sound` may establish the right signature from the left while changing entry PC, subject to separately checked ABI entry.
- RV64 normalizing DAG certificates use `DagSig.sigRegions_ok` and `sigInputs_ok` to prove `DagN.PreN` when the corresponding Boolean checks accept, and still require proof of validity for every added rewrite rule. The ordinary DAG bridge checks regions; unsupported certificate facts remain separate proof obligations.
- AArch64's path bridge takes both signature preconditions. `a64PathCoverage` supplies the right one using the existing checked `sigWeaker`. `checkedProgramCoverage` uses `Prog.check_sound_closed` for an internal signature after establishing actual deployment coverage. These compose with existing typed/program and call proofs rather than replacing them.
- For hard-coded address facts, new allocator guarantees, or any other strengthened formula outside these fragment checks, acceptance requires an independent Lean proof of `Target.Covers`; tool-generated guesses do not move that boundary.

## Remaining environment obligations

This is a static, bounded loader interface and machine proof, without a refinement proof for the complete Linux kernel. The target profile's alignment, allowable user addresses and stack storage are deployment contracts. PIE, dynamic relocation, TLS, GNU properties/RELRO, signal delivery, thread creation, `brk`/mmap and allocator transitions are outside the implemented slice. Real loaders may arrange stack strings, VDSO, and more aux entries differently. The profile still needs a proof that actual execve handoffs satisfy this model, including ABI register reset, stack growth, and inherited state. Applying an existing relational certificate to different initial states requires an entry-relation proof in the relational verifier. Deployment supplies its hypotheses. Extending the profile requires establishing coverage for the actual kernel/board, preserving code binding across environment transitions, and proving object ownership for any allocation or capability later consumed by a certified function. The existing Linux syscall semantics remain unchanged: only their modeled calls can support a machine theorem here.

The independent exit tests compare the actual loaded left and right fixtures
using their unary machine theorems. They preserve the exit status and trace
observations for the same argv and envp, with independently chosen stack
addresses and AT_RANDOM bytes. The AArch64 result uses the SVC handler
contract. The relational checker still needs a run correspondence for two
independently loaded ELFs. The RV64 path checker currently treats `ecall`
as unsupported, so the exit fixtures cannot be passed end to end to that
checker.

The four execution fixtures and the LOAD/BSS fixture assemble and link using `bash lean/RelTests/deployment-fixtures/build.sh`. Lean reads their raw linked files and checks the exact code words. The fixtures consume argc and exercise the RV64 or AArch64 exit contract, with each pair using different link addresses. Tests check two legal stack placements, a false fixed-stack predicate, unsupported path and DAG certificate facts, mismatched code bytes, rejected ELF headers and file-backed versus zero-filled BSS bytes. CI checks the ELF files against `deployment-fixtures/SHA256SUMS` before the Lean build. The fixture directory is a Lake input, so changing the ELF bytes invalidates the fixture module and its dependent proofs. After regenerating an ELF, review and re-pin the digest. A cached olean refers to the bytes embedded when it was built.

The RV64 BSS fixture also calls a 32-byte-frame function directly from its ELF entry. DeploymentCheckedCall checks the function with the normal typed checker, derives the actual JAL entry and return address from the linked instruction, and applies the hardware adequacy theorem with the stack grant derived from the deployment policy. It also checks an RV64 relational certificate for that same linked callee at the actual call entry and applies the existing relational soundness theorem. This covers the same-state checker integration.

The RV64 leaf fixtures link `a0 += 2; ret` and `a0 += 1; a0 += 1; ret` at
different addresses. The existing relational checker accepts the two compiled
sequences and rejects a changed addend. The fixture proof binds each sequence
to its own ELF and transports the finished RV64 runs to a common entry for
`Rel.check_sound`. The transport checks the decoded instructions and preserves
the return PC, exit state, trace and return register. It applies with separate
stack addresses and initial memories since these leaf bodies access neither.
The return address and input register must agree under the function entry
contract.

The AArch64 leaf fixtures make the same comparison in `x0` via
`A64.Rel.check_sound`. Each state's code and permissions come from its own
ELF. The call entry supplies the common argument and return address in
`x0` and `x30`. The run projection forwards the return PC, status and
`x0` observation and validates that the leaf instructions do not use
the stack or read or write data memory. The regression constructs finished
runs at different stack addresses with different AT_RANDOM bytes and
checks that changing an addend is rejected.

Both relational results cover the leaf from the function entry through return
in the relational machine semantics. The Linux caller, syscall exit, and a
connection from arbitrary hardware runs remain separate obligations.

`DeploymentMemory` binds separately linked RV64 and AArch64 word-sum,
fixed eight-byte copy and variable-length byte-copy fixtures to their ELF
bytes. The word-sum and variable-length byte-copy proofs combine the
existing typed safety checker on both sides with the existing relational
path checker. Each side has its own data pointers, stack address, loaded
code, permissions and backing memory.

For word sums, the loop certificate carries separate read-only memories.
The checker validates that both loads use the same in-bounds offset from
their respective input bases and adds a load-value equality to the
symbolic path. For variable-length copies, the certificate pairs the
typed source and destination capabilities and tracks the initialized
prefix of each destination. A matched store must stay within each
destination, use the same offset and write the same value. The framed
source remains available at the next cut. There is no initial equality
requirement on the destination bytes.

`rvMemcpyIndependent` and `armMemcpyIndependent` cover length zero as
well as positive lengths permitted by the capability bounds. Each run
returns its own destination pointer, the two final destinations agree
byte for byte, and bytes outside each destination retain their initial
values. `rvSumIndependentHardware` and `armSumIndependentHardware`
compare the returned sum. The two sides use the declared function ABI
and a common return address. The proofs start at function entry in the
ELF-backed machine state. The Linux caller and its process-exit behavior
require separate proofs.
