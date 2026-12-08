# The type checkers

Memory safety of typed assembly is established by two checkers that do the same job with different trust. The **Rust checker** reads assembly, infers a state type at every instruction and reports a verdict quickly. The **Lean checker** re-checks the decoded words of the linked image against that state-type record and is proved sound, so its acceptance is a theorem. A function the Rust checker alone accepts is `checked` (trusts the Rust code); it is `proved` only when the Lean theorem is built and its axioms pass the audit of the selected proof mode ([trust.md](../trust.md)). What a signature means is in [memory-safety.md](../specification/memory-safety.md); the annotation language is in [syntax.md](../reference/syntax.md).

```mermaid
flowchart LR
  S["typed assembly (.s with #: lines)"] --> R["Rust checker"]
  R -->|verdict| C["checked (trusts Rust)"]
  R -->|"export: signatures, point types, certificates (hints)"| L["Lean checker Fn.check / Prog.check"]
  E["linked ELF: code words, symbol addresses"] --> L
  L -->|"evaluated: native_decide or kernel"| T["check = true"]
  T -->|"Fn.check_sound / Prog.check_sound"| M["Meets c D entry T σ (proved)"]
```

## What a check is

A function is checked in one pass over its instructions in a loop-contiguous order. The state type at each point records: an index expression for each register (a fresh variable for an unknown `int`), Presburger facts over the index variables, stack slots, held capabilities with their identities, guards and known fields, and the frame depth. Capability validity (`0 ≤ base`, `0 ≤ len`, `base + len ≤ 2^w`, field positions) is assumed in every query.

- **Structure.** Only the supported instructions occur; the only indirect jump is the return (or a register call whose target is provably one of a listed set); branches stay in the function; calls go to functions with signatures; back edges go to `inv` labels and the control-flow graph is reducible; `sp` moves only by the declared frame; there is no call cycle among safe functions.
- **Joins and loops.** A point's type is the join of its forward in-edges, or, at an annotated `inv`/`join` label, the annotation, which every in-edge must entail (subtyping). A back edge is checked against the loop head under the edge's substitution, and its measure must decrease; `partial` functions skip the measure.
- **Side conditions.** Every obligation is an entailment `facts ⊢ goal` in Presburger arithmetic, decided by the Omega test (Rust) or checked from a cutting-plane certificate (Lean). Running out of budget means "not proved", never "proved".
- **Memory.** A load or store must lie inside a held capability (writable for a store) or the current stack frame, with the required alignment. A store drops the fields it overlaps; fields of other capabilities survive because writable capabilities are separated.
- **Calls.** A callee's `borrow`/`take` clauses are lent from held capabilities (a `take` removes them; fields must match); after the call the caller keeps what was not lent for writing, restores borrowed capabilities with the callee's exit fields, and gains what the callee gives. `give` at return must be covered by distinct held exclusive capabilities.
- **System calls.** The number register must be a known constant (`write`, `read`, `exit`, `exit_group`); the buffer must be covered by a held capability (writable for `read`); the result is a fresh value related as the environment model says.
- **Static data.** In a linked image each data symbol becomes a read-only borrow with its linked address as an entry fact, so `auipc`/`adrp`-formed addresses meet the data capability. Writable symbols must be lent explicitly.
- **Tokens and heap.** Opaque tokens are borrowed unguarded and returned at depth 0; a `heap` capability is a live unit of the heap token, lent only whole, and other heap blocks survive a call.

Edges to untyped points are accepted only when the source facts are contradictory.

## The Lean checker and its soundness

`Fn.check` runs on the decoded code image (the `.text` words), not on the assembly. Each instruction except calls, returns, tail calls and system calls is checked by lowering it to the shared micro-operations and interpreting them with the generic transfer ([soundness.md](soundness.md)); the instruction's execution, its accesses and its successor come from the lowering's correspondence theorem. The soundness theorem:

```lean
theorem Fn.check_sound (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true)
    {D : Dom} (hDf : ∀ k < f.size, D.mem (f.pcOf k))
    (hcall : ∀ p ∈ f.callees, aligned p.1 4 ∧ ∃ Dg, Meets c Dg p.1 T p.2 ∧ Dg.sub D ∧
      ∀ j < f.size, ¬ Dg.mem (f.pcOf j)) :
    Meets c D f.entry T f.sig
```

`D` holds the function's code and its callees' domains; each callee is assumed to meet its own signature. **Theorem D** composes a program: `Prog.check c E fs` checks the functions callee-first with external functions `E`, and `Prog.check_sound` says that if every external meets its signature, every checked function meets its own. `Prog.check_sound_closed` is the case without externals. `partial` functions get the partial meaning (`MeetsP` / `MeetsFP`) from `check_soundP`; theorem D composes total functions only. `VerifiedImg.hw` carries `Meets` to the hardware step when the image is loaded and writable memory does not overlap the code ([memory-safety.md](../specification/memory-safety.md)). AArch64 and ARMv7E-M have the same theorems over their own machines ([isa.md](isa.md)).

### What is trusted

- **Trusted:** the machine model and its step relation, `Spec`/`VerifiedImg`, the type language and its meaning ⟦σ⟧, and the Lean kernel (plus the Lean compiler in the default native mode).
- **Not trusted:** everything given besides the image. The `Fn` record carries the signature (the claim), loops with measures and the state type of every point. A wrong record makes the check fail, never yields a false theorem. Entailments come from an untrusted search whose certificates are checked (`Query.check_sound`); every shortcut the checker takes (normal-form matching, folding, case splits) has its own soundness lemma.

## From Rust to Lean

The Rust checker exports what it inferred as Lean definitions: one `Sig` per signature, one state type per reached instruction, one `Fn` per accepted safe function, and the substitution for every edge into an annotated point. Variables are numbered canonically (a signature's parameters, then its `out` variables, then the function's other variables), so the same signature text gives the same `Sig` in every file and declarations in one file match definitions in another by equality. Everything except the code image is a hint.

Without a linked image only same-section calls can be resolved and the Lean checker rejects any other call. With the linked ELF, entries and callees use linked addresses across files, each data symbol's address becomes an entry fact, each `auipc`/`%pcrel_lo` pair gets the linker's value, and the program is listed callee-first. For a closed program the generated module then proves `prog_meets` from `Prog.check_sound_closed`; a program calling declared-only functions gets `prog_meets_rel`, which assumes the externals meet their signatures (`proved_assuming`). Several files linked into one image are proved as one program.

### Certificates

Running the Presburger search inside the proof would be slow, so the record can instead carry its results: per point, a table of entailments with the hypotheses to keep and a cutting-plane certificate, plus the case-split paths that were taken. The Lean checker then searches nothing: an entailment holds iff its table entry passes the certificate checker on the selected hypotheses, and everything else is false. Soundness (`decideQ_sound`) covers every mode, so `Fn.check_sound` is unchanged. With certificates the proof is split into one theorem per point (or chunks of points) joined by `Fn.check_of_parts`; large files can be replayed chunk by chunk in separate Lean processes:

```sh
python3 lean/scripts/replay_cert_chunks.py Record.lean.certs.lean replay
```

## How the checkers are tested

The Rust Presburger procedure is tested against brute force; every typed corpus program must get its expected verdict and rule from both checkers; the assembled object must contain exactly the checked instructions and data; and every accepted function is run many times from random valid states on an interpreter that enforces the signature's permissions, which must never fault. Benchmarks check annotated C library code (musl, Redox relibc) against compiled objects under QEMU and with closed Lean proofs.
