# The type checkers

The **Rust checker** (`crates/nocompiler-typed`) reads assembly, infers the state type at
every instruction and exports it. The **Lean checker** (`lean/NoCompiler/Typed/Check.lean`)
re-checks the decoded words of the linked image against that export and is proved sound.
A function the Rust checker accepts is `checked` in the ledger, which trusts the Rust checker;
it is `proved` only when the Lean theorem holds with the standard axioms.

## The Rust checker

```
FILE.s ──asm.rs──▶ functions, labels, annotations, data symbols
        ──sig.rs──▶ signatures with numbered variables
        ──check.rs─▶ per safe function: structure (S1–S5), one pass of the typing rules
        ──object.rs▶ (optional) the assembled object's words and data = what was checked
        ──ledger.rs / export.rs ▶ JSON ledger; Lean/JSON export for the Lean checker

nocompiler-typed check FILE.s [--target riscv64|aarch64] [--object FILE.o] [--ledger L.json]
    [--export-lean X.lean] [--export-json X.json] [--image a.out [--prove [--certs] [--lean-dir D]]]
    [--states] [--loops natural|interval]
nocompiler-typed link A.s B.s … [--image L.elf --prove [--export-lean X.lean] [--lean-dir D]]
```

`check` exits 0 iff every safe function passes; `link` checks a whole program. The pass
(check.rs):

- **Structure.** S1: the instruction set is what `isa.rs` (a copy of `Isa.lean`'s) parses; the
  only indirect jump is `jalr zero, 0(ra)`; branches stay in the function; calls go to
  functions with signatures. Loops: back edges go to `inv` labels, the CFG is reducible,
  and a loop-contiguous order τ is checked and exported (`--loops interval`: nested address
  intervals instead). S3: `sp` moves only by the declared frame size. S4: `frame` clauses are
  checked with the signature. S5: no call cycle among safe functions.
- **State type** (D6): each register has an index expression (a fresh variable for `int`);
  facts Ψ; slots Φ; capabilities with identities, guards and fields; frame depth.
  Capability validity facts (D2: `0 ≤ b`, `0 ≤ n`, `b + n ≤ 2^64`, field positions) are added
  to every query.
- **Order.** Points are visited in τ. A point's type is the join of its forward in-edges,
  or, at an `inv`/`join` label, the annotation, against which every in-edge is checked
  (D7, `subtype`). Back edges are checked against the head with the edge's instantiation θ
  and the measure. Loop-head fields and slots the body breaks are dropped by re-running.
- **Queries.** Every side condition is `Ψ ⊢ goal`, decided by `presburger.rs` (lazy DNF and
  the Omega test over checked `i128`; overflow or budget exhaustion means "not proved").
  Syntactically equal expressions skip the solver.

### Rules and their soundness proofs

| Rule (check.rs) | Lean soundness |
| --- | --- |
| arithmetic, `urep`/`srep`, bit operations | `Fn.arith_sound`, `Sound/ArithExt.lean` |
| branches, contradictory edges dropped | `Fn.branch_sound` |
| `find_cap`, `load`, `store`, fields | `Fn.loadE_sound`, `Fn.storeE_sound` |
| `frame_move`, slots | `Sound/Frame.lean` |
| `apply_call`, `match_caps`, `check_rw_disjoint`, exit fields, give/take | `Sound/Call.lean` |
| `ecall` with `syscall_sig` | `Sound/Ecall.lean` |
| `ret`, `tail_call` | `Fn.retOk_sound`, `Fn.tail_step` |
| `subtype` (D7), `build_point`, `back_edge`, measures | `Inv.sub`, `Sound/Rank.lean` |
| static data: implicit `ro` capabilities, `auipc`/`%pcrel_lo` | linked image, `Fn.pinned` |

In the Lean checker, every instruction except calls, returns, tail calls, `ecall` and loads
into `x0` is checked by interpreting its shared lowering (`RV64.Lower.isa`, `Typed/CtlFlow.lean`)
with `Generic.Transfer`. The step's execution, access permissions and successor come from the
lowering's correspondence (`Typed/Sound/CtlFlow.lean`); the rules above give each transfer's type.

After a call both checkers keep a held field proved disjoint from every write loan, and
install the field maps of unconditional borrow postconditions at a constant nonnegative
offset inside the held capability (earlier clauses win). For register calls under
`--image … --prove`, the frontend tracks up to eight base words per register, each resolving
to one annotated linked symbol, and lists all candidates in the callee table.

## The Lean checker

`Fn.check` runs on the decoded code image (`Code`, the `.text` words). `Sound/` proves:

```lean
theorem NoCompiler.Typed.Fn.check_sound (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true)
    {D : Dom} (hDf : ∀ k < f.size, D.mem (f.pcOf k))
    (hcall : ∀ p ∈ f.callees, aligned p.1 4 ∧ ∃ Dg, Meets c Dg p.1 T p.2 ∧ Dg.sub D ∧
      ∀ j < f.size, ¬ Dg.mem (f.pcOf j)) :
    Meets c D f.entry T f.sig
```

`D` holds the function's code and its callees' domains (leaf case: `Fn.check_sound_leaf`).
**Theorem D** (`Prog.lean`, `Sound/Prog.lean`): `Prog.check c E fs` checks `fs` callee-first,
with external functions `E`; `Prog.check_sound` says that if every function in `E` meets its
signature, so does every function in `fs`. `Prog.check_sound_closed` is the case `E = []`.

`Meets` is ⟦σ⟧, total (`Sem.lean`): from every entry satisfying the signature, every run
stays in the function, never faults, accesses only the signature's capabilities and its stack
(byte by byte), terminates, and returns with sp, gp, tp, s0–s11 and ra as on entry, the `out`
registers and exit constraint established, and the borrowed capabilities back with their exit
fields. `partial` functions get `MeetsP` (`SemPartial.lean`) from `Fn.check_soundP`;
theorem D admits total functions only. `VerifiedImg.hw` (`Adequacy.lean`) carries `Meets` to
the machine when the image is loaded and writable memory does not overlap the code.

### Trust base

- **Trusted:** the machine model and `Step`, `Spec`/`VerifiedImg`, `Typed/Lang.lean`,
  `Typed/Sem.lean`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- **Not trusted:** everything given besides the image. `Fn` carries the signature (the
  claim), loops with measures, and the record of state types per instruction (D8). A wrong
  record makes the check fail, never yields a false theorem. Entailments come from an
  untrusted search (`Search.lean`) whose cutting-plane certificates are checked
  (`Query.check_sound`); the shortcuts of `STy.ent` (normal-form matching, folding, case
  splits) each have a soundness lemma in `Sound/Inv.lean`.

### Scope

The Lean checker accepts the following and rejects everything else.

- **Frames** (Lemma 7): prologue `addi sp, sp, -F`, address-taken ranges as `rw`
  capabilities, 8-byte save slots, epilogue.
- **Calls** (Lemma 8): `jal ra, f`; `call f` = `auipc` + `jalr ra` (`auipc` has its exact
  value in the image); `tail f` at depth 0 with the entry's `ra`; other `jalr` calls whose
  target is provably one of the callee table's (`Fn.callReg_step`). Callee `borrow`/`take`
  clauses are lent from held capabilities (`take` removes them); clause fields must match
  held ones (`Fn.fieldsLent`). Each own `give` must be covered at return by a distinct
  held exclusive capability.
- **Syscalls** (Lemma 9, `Ecall.lean`): `a7` a known constant; `exit`/`exit_group` end the run;
  `write`/`read` need a held capability covering the buffer (`rw` for `read`); `a0` is fresh,
  related as in `Env.lean`.
- **Static data**: on the linked image, each data symbol is a `borrow` clause with
  `ℓ_sym = address` in the entry constraint; calls instantiate it from that equation.
- **Arithmetic**: comparisons, min/max, `.uw` forms, division and remainder by
  constants and positive divisors, shifts, masks, single bits, disjoint `or`/`xor`, 0/1 bit
  tables, bit counts; xor then mask gives `x = 0 ⇔ 2^k ∣ a − b` (`Fn.xorZeroFact`).
- **Tokens:** borrowed unguarded, returned at depth 0, lent to a callee clause naming them,
  given by a callee only under a fresh name (`Fn.tokHeldOk`).
- **Heap**: a `heap` capability is a live unit of the `Heap` token, lent only whole
  (`Fn.callHeldOk`); other heap blocks survive a call (`Fn.unitFrame_call`).
- **Edges to untyped points** are accepted only when the source facts entail `ff`.

## Export from Rust to Lean

`check FILE.s --export-lean X.lean` writes module `NoCompiler.Typed.Export.<stem>`;
`--export-json X.json` writes the same content plus slots, frames and queries
(`format: "nocompiler-typed export v0"`, large integers as strings). Everything except the
code image is a hint the Lean checker re-checks. Variables are numbers, numbered
canonically: a signature's parameters first, then its `out` variables, then the function's
other variables, so the same signature text gives the same `Sig` in every file.

- `sig_<name> : Sig` for every signature (safe, unsafe, extern). `pre`/`post` are clause
  conjunctions; `borrow[i].outFields` are the exit fields. Each signature also carries the
  data symbols its function uses: address variable ℓ_sym with range and alignment facts, and
  a `borrow ℓ_sym ↦ bytes[size] ro` clause per read-only symbol. Writable symbols are lent
  explicitly (`@sym`). Partial signatures have `isPartial := true`.
- `ty_<fn>_<w> : STy` per reached word: registers, facts Ψ (capability validity facts
  omitted), capabilities with identity and `origin`, `slots`, `depth`.
- `fn_<name> : Fn` for every safe function the Rust checker accepted: `entry`, `size` (words),
  `regVar` (entry variables of `ra`, `sp`, `gp`, `tp`, `s0`–`s11`), `loops` (head, last in τ,
  `inv` variables, measure; ordered by head position), `tau`, `types := [(w, ty_<fn>_w), …]`,
  `fresh`, `frame`, `callees := [(addr, sig_<g>)]`, `xorBits`.
- `theta_<name>`: θ for every edge into an `inv`/`join` point.
- Where `x = a xor b` and its operands are live, the record adds `2^k ∣ x ⇔ 2^k ∣ a − b`
  for each mask width in `xorBits` (not used in the Rust checker's own queries).

Without `--image`, `entry` is a section offset and only same-section callees are listed;
the Lean checker rejects any other call.

### Linked image

`--image a.out` reads the linked ELF's symbol table:

- `entry` and `callees` use linked addresses, across files;
- `ℓ_sym = address` is added to every signature's `pre`, and ℓ_sym is replaced by its address
  in the point types, so `auipc`'s literal meets the data capability;
- each `auipc`/`%pcrel_lo` pair gets the linker's value; symbols absent from the table (such
  as `.LCPI0_0`) get the address the two words compute;
- the second word of a `call`/`tail` pair gets a type with the temporary holding the target;
- `def prog : List Fn` lists the functions callee-first (S5).

With `--prove`, for a closed program the module also gets `def code` (the linked words),
`chk_<f> : fn_<f>.check code = true`, `prog_checked : Prog.check code [] prog = true` (all
by `decide +kernel`) and `prog_meets` from `Prog.check_sound_closed`. The tool compiles it
with `lake env lean` (in `--lean-dir`, `$NOCOMPILER_LEAN_DIR` or `lean/`) and reads
`#print axioms prog_meets`; only with the standard axioms does the ledger say `proved`.
A function that calls a declared-only function gets `def ext : Env` and
`prog_meets_rel`, which assumes the externals meet their signatures; the ledger then says
`proved_assuming` and lists them. Programs with a partial function are not proved.

### Certificates

`decide +kernel` on `Fn.check` would run the Presburger search in the kernel. The record can
instead carry the search's results:

- `STy.certs : CertMode` per point (`Fn.entryCerts` for the entry).
- `.search` runs the search; `.log` also prints passing certificates (`CERT`), split paths
  (`SPLIT`) and attempted entailments (`ENT`) to stderr (compiled evaluation only).
- `.table t splits oks`: no search. An entailment holds iff an entry
  `(goal, n, keep, certs)` with an equal goal and `n` hypotheses passes `Query.check` on the
  hypotheses selected by `keep`. Case splits follow only the recorded paths in `splits`
  (`splitPath`), and `STy.ent` is attempted only for goals in `oks`; all else is false.
- `minimizeHyps` and `pruneCert` shrink hypotheses and certificates when recorded.

`decideQ_sound` covers every mode, so `Fn.check_sound` is unchanged. `--prove --certs` records
the tables (`certgen.rs`, compiled `lake lean`) and writes `X.lean.certs.lean`: `fnc_<f>`
(same signature and code as `fn_<f>`), one kernel theorem per point joined by
`Fn.check_of_parts`, and `prog_meets` for `progc`. `lean/scripts/certgen.py` does the same.

### Linked programs

`nocompiler-typed link A.s B.s … --image L.elf --prove [--export-lean X.lean]` builds one
module for the whole linked program (`export::to_lean_linked`): each file's record in its own
namespace, `def code` from the linked `.text`, `def prog` with every function callee-first
across files, then certificates, `prog_checked` and `prog_meets`. A callee declared in one
file and defined in another is a single `Prog.check` entry; `Prog.callsOk` compares the two
signature copies by `=`, which canonical numbering makes equal. `link` refuses when a file is
rejected, a callee is defined nowhere, or the calls form a cycle.

## Tests

| test | what it checks |
| --- | --- |
| `cargo test -p nocompiler-typed --lib` | the solver against brute force on random small systems; parser; encoder against llvm-mc |
| `tests/corpus.rs` | every `tests/typed/corpus/**/*.s` gets its `#! expect` verdict and rule |
| `tests/object.rs` | clang's assembly of every corpus file equals the checked instructions and data |
| `tests/exec.rs` | every accepted function runs 300× on an interpreter enforcing the signature's permissions from random valid states, without faults; the same interpreter faults on known rejected functions |
| `tests/link.rs` | `link`: S5 across files, declarations against definitions |
| `lean/scripts/corpus.py` | the Lean checker on the exported corpus; both checkers must agree on every case |
| `lean/TypedTests/` | Lean-side rule tests (`Frame`, `Ecall`, `Static`, `ArithExt`, `Sum` with broken variants) |
| `benchmarks/memory-safety/c-toy/check.sh`, `benchmarks/memory-safety/musl-rv64/check.sh` | trial files against objects compiled from C, run under qemu |
| [`benchmarks/memory-safety/relibc-rv64/`](../../benchmarks/memory-safety/relibc-rv64/README.md) | musl contracts on Redox relibc (Rust) RV64 code: pinned build, image hashes, closed Lean proofs |

### Replaying certificate chunks

`safe check program.s --prove --certs --export-lean Record.lean --image program.elf`
emits `Record.lean.certs.lean` with individual instruction checks and
named chunks of up to 16 checks. The final theorem joins the chunk theorems
without evaluating the instruction checks again. The AArch64 certificate
record references one named, certificate-bearing type per point from an
indexed array. Both the instruction check and edges to that point use the
same entry.

For a large certificate file, use the replay script to check the chunks in
separate Lean processes.

```sh
python3 lean/scripts/replay_cert_chunks.py Record.lean.certs.lean replay
```

The script compiles the shared record once, compiles each chunk against that
record, then checks the final theorem against the resulting modules. Use a
fresh output directory for each replay. With `--emit-only`, the script writes
the modules for an external scheduler. Compile `ProofRecord` first, then the
independent `ProofPart*` modules, and finally `ProofReplay`, with the output
directory on `LEAN_PATH`.

## RV64 partial proofs

`safe check --image FILE.elf --export-lean OUT.lean --prove` can export an audited
`Typed.MeetsP` theorem for each accepted `partial` leaf function. `--certs` uses
recorded certificates. Partial functions with calls and batches mixing accepted
total and partial functions are currently blocked. See [verification results](../reference/cli.md#output)
and [the model assumptions](../trust.md#rv64-partial-correctness).
