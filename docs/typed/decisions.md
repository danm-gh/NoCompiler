# Typed RISC-V: implementation decisions

The spec is `docs/Tab 1.md` (design note v0, "the note") and `docs/健全性の証明.md`
("the proof"). This file records every reading the implementation takes where the two
are silent, ambiguous or disagree, and every place it departs from them. Where the
note and the proof differ, the proof's reading is taken. Numbered I1, I2, ... so code
comments can cite them.

## Scope and trust

- **I1 Solver.** Note decision 5 says the Rust checker uses an existing SMT solver.
  The implementation brief asks for no external solver dependency unless clearly
  justified, so the checker has its own decision procedure for quantifier-free
  Presburger arithmetic (`crates/nocompiler-typed/src/presburger.rs`): DNF of the
  negated goal, divisibility and non-divisibility turned into equations with fresh
  variables, exact equality elimination, and the Omega test (real and dark shadow,
  splinters) for inequalities. Arithmetic is on `i128`; any overflow answers
  "not proved", which is sound (the checker rejects). The procedure is trusted until
  the Lean-verified checker exists; every query is written to the ledger so it can be
  replayed (by `omega` in Lean, later).
- **I2 The checker is trusted.** Until the Lean-verified checker exists, "safe" means
  "accepted by `nocompiler-typed`". The ledger says `checked`, never `proved`, for such
  a function.
- **I3 Structural rules.** The note says "control and stack shape use the current
  R1–R6". The old structured profile (block/loop trees, `.nocompiler.struct`) was
  removed with the old core crate. The typed checker checks the properties the proof
  actually uses, S1–S6, directly on the assembly text:
  - S1: only instructions of the profile (RV64IM + Zba + Zbb, no C); jumps and branches
    go to labels of the same function or to function entries.
  - S2: an edge to a lower address must go to a label annotated with `inv`; for each such
    head L, its loop is the address interval from L to its last back edge; loop intervals
    are properly nested; no edge enters a loop interval except at its head.
  - S3: `sp` is written only by `addi sp, sp, k`; the first such write is the prologue
    `addi sp, sp, -F` with F the declared frame size, a multiple of 16; the depth at each
    point is 0 or F, unique; returns and tail calls happen at depth 0.
  - S4: the frame declaration (I8) lists 8-byte slots at multiples of 8 and address-taken
    ranges; they do not overlap and lie in `[0, F)`.
  - S5: the call graph of the checked file (safe functions) has no cycle.
  - S6: static data is not in v0 of the implementation (I14).

## Syntax (provisional, note decision 6)

- **I4 Where annotations go.** Annotations are assembler comments starting with `#:` so
  the same file goes unchanged to `clang`/`llvm-mc`. Note decision 6 wanted directives
  lowered by the assembler into `.nocompiler.struct`; that needs an assembler of our own
  and is postponed. The checker then compares the assembled object's `.text` with its
  own encoding of the instructions it checked (I15), so what is checked is what runs.
- **I5 ASCII and Unicode.** `↦`/`|->`, `∣`/`|` (divides), `≤`/`<=`, `≥`/`>=`, `≠`/`!=`,
  `∧`/`&&`/`,` in `where`, `∨`/`||`, `¬`/`!`, `⇒`/`=>`, `−`/`-`, `·`/`*`, Greek letters in
  identifiers. `2^64` and other powers of two are literals.

## Signatures and their meaning

- **I6 Exit fields of a borrow.** The proof's Q3 speaks of "the fields of the signature's
  exit side" without giving syntax. A borrow may write `{…} -> {…}`: entry fields, then
  exit fields. Without `->` the exit fields are the entry fields (the same thing comes
  back).
- **I7 Preserved registers.** The note's return rule lists `ra`, `sp`, `s0`–`s11`. The
  Lean `Preserved` (used by `VerifiedImg`) also has `gp` and `tp`. The checker requires
  `gp` and `tp` unchanged too, so ⟦σ⟧ can be stated with the existing `Spec.Done`.
- **I8 Frame declaration.** R6's metadata is replaced by a signature clause
  `frame F slots k1, k2, … addr [o1, l1), …`: the prologue lowers `sp` by F; slots are
  8-byte save slots at offsets from the lowered `sp`; `addr` ranges become `rw`
  capabilities right after the prologue (note, "フレームの能力"). Without the clause the
  function has no frame (F = 0).
- **I9 Exit on `exit`.** "exit で終了した場合は…終了したことだけを言う": `onExit` is
  `True` in the Lean meaning.
- **I10 Tokens in Lean.** A token's footprint is a finite list of regions (not an
  arbitrary set), so that it can be part of a `Perm` (which is lists of regions). Its
  invariant is a predicate on (footprint, memory), with a proof that it depends only on
  the bytes in the footprint (U1). Footprints of entry tokens are parameters of ⟦σ⟧ (chosen
  with the valuation); footprints of returned tokens are existential.
- **I11 Valuation.** Index variables are natural numbers (cheap to compare when the Lean
  kernel evaluates the checker); a valuation is `Nat → Int`. Names are for display only.
  `int` without an index in a signature is sugar for a fresh variable.
- **I12 Capability identity in the checker.** The return check matches each `borrow`
  obligation to the capability that came from that clause at entry (by identity), not to
  any capability with a provably equal range. This is stronger than the proof's
  one-to-one matching and makes Lemma 10's Pool argument immediate.
- **I13 Loop heads.** The head's state: annotated registers take the annotated types;
  registers written anywhere in the loop interval (including caller-saved registers
  clobbered by a call in it) and not annotated become `int`; other registers keep their
  entry expressions. Facts: those of the entry edge plus the annotation's `where`.
  Capabilities: those of the entry edge. Fields and slots that the body may change are
  dropped at the head: the checker first tries with all of them and drops those the back
  edge cannot re-establish, until it is stable (only drops, so it terminates). This only
  affects which programs pass, not soundness: every back edge is still checked against
  the head's type (D7).
- **I14 Static data** (`auipc`/`addi` to a symbol, `ℓ_sym`) is postponed; a function using
  it is rejected for now.
- **I15 Text versus object.** `nocompiler-typed check --object FILE.o` compares the
  object's `.text` words with the encodings of the checked instructions (relocations
  for `jal` to other functions resolved by the object's relocation entries, when present).
- **I16 Join.** Forward joins keep a register's expression when it is syntactically equal
  (after normalisation) on every incoming edge, and a fact when every incoming edge has
  it (facts carry identities). Capabilities are kept when every incoming edge has the
  same capability (identity); fields when equal on all edges. Note decision 2.
- **I17 Syscalls.** `ecall` needs `a7` provably constant and one of 63, 64, 93, 94. The
  signatures are the note's. `93`/`94` have no successor in the checker (the run ends).
  Registers other than `a0` are unchanged.

## Lean side

- **I18 Decision 10** is implemented by redefining `Perm.canRead`/`canWrite` byte by byte
  (`∀ i < n, readable (a + i)`); the old one-region form is kept as a lemma
  (`canRead_of_covers`), so proofs that used it only change the name of the lemma.
- **I19 Total meaning first.** ⟦σ⟧ is `VerifiedImg c D entry (σ.spec Tok)`: the existing
  total judgment. The partial judgment is added only when a `partial` function is needed
  (note decision 1).
  **Partial meaning added (2026-11-23, U, at T's hand-over):** `Typed.MeetsP` (Typed/SemPartial.lean):
  `VerifiedImgP`, every prefix of every run is safe and stops only where the exit conditions
  hold (step-indexed `ReachP`); a total proof is a partial one (`Meets.toP`). `Sig.isPartial`
  (Lang.lean); a partial signature's back edges need no measure (edgeOk); a non-partial function
  calls no partial one (structOk); `Fn.check_soundP` gives `MeetsP`, `Fn.check_sound` needs
  `partial = false`, and theorem D's `Prog.check` admits only non-partial functions for now. The
  run is proved once over a `Runner` (Sound/Runner.lean): `Reach` with the rank for total runs,
  `ReachP` with fuel for partial ones.

## Rust checker (agent U)

- **I20 Access address modulo 2^64.** The memory rule asks `b ≤ a ∧ a + w ≤ b + n ∧ w ∣ a`
  for `a = e_rs + c`. When that fails, the checker retries with `u(a)`, the unsigned
  representative (fresh `x`, `k`, `a = x + 2^64·k`, `0 ≤ x < 2^64`), which is the actual
  address by the proof's Lemma 1. Needed for `bgeu i, n` bounds checks on an index `i`
  about which nothing else is known: `ρ + i` is then only known modulo 2^64. Sound: Lemma 5
  only uses that the word's unsigned value lies in the capability.
- **I21 `call`/`tail` pairs.** clang emits `call f` / `tail f` as `auipc t, %pcrel_hi(f)`
  + `jalr rd, %pcrel_lo(f)(t)` (two words, `R_RISCV_CALL_PLT`). With `-mno-relax` this pair
  is what runs. The checker types the pair as one call (`rd = ra`) or tail call
  (`rd = zero`, `t = t1`) of `f`, with `t` clobbered; the Lean side sees two instructions
  whose combined effect is a jump to `f`'s address after linking. The object comparison
  (I15) checks the pair against the relocation's symbol. Hand-written `jal ra, f` is the
  one-word form.
- **I22 The note's `read_sum` and S2.** As written in the note, `fail:` jumps back to `out:`,
  a backward edge to a label that is not a loop head. S2 (note and proof) forbids it, so the
  checker rejects the literal example (`tests/typed/corpus/note_read_sum.s`, rule `cfg`); with
  the error block before the join it is accepted (`note_read_sum_fwd.s`). S2 is kept: it is
  what Theorem C's termination argument uses.
- **I23 Arithmetic rules beyond the note's table** (all instances of "any register may be
  weakened", so they only widen what passes): constant folding with the reference
  evaluator when every operand is a syntactic constant; `xori rd, rs, -1` is `int(−1 − e)`;
  `andi` with `c = 2^k−1` gives `e = x + 2^k·j` (note), with `c = −2^k` gives
  `x = u(e) − (u(e) mod 2^k)`, with a single bit `c = 2^k` gives `x = 2^k·bit` where `bit` is
  bit k of `e`; `and` with a constant operand is `andi`; `slt[i][u]` give `x ∈ {0,1}` with
  `x = 1 ⇔` the comparison of the representatives; `min[u]`/`max[u]` also give
  `x = u1 ∨ x = u2`; `divu`/`remu` by a constant `c > 0` give `u(e) = c·q + r`;
  `srai` uses `s(e)`; `slliw`, `mulw` by a constant, `addiw` use the 32-bit rule;
  `add.uw`/`shNadd.uw`/`slli.uw`/`zext.h` use zero-extension facts; `clz`/`ctz`/`cpop` give
  `x ≤ 64` (or 32); `lui` is a constant.
- **I24 Contradictory edges.** A branch edge whose facts are contradictory is not followed
  (it is never taken). Sound: no state satisfies the edge's type. Asked as `Ψ ⊢ ¬cond` (so
  the relevance filter applies) with a smaller solver budget: an unanswered query only keeps
  the edge, which costs precision, not soundness.
- **I25 Conditional capabilities.** A guarded capability `ψ ⇒ c` is used where Ψ ⊢ ψ and
  then held unguarded from that point. At a join where guards differ, the guard becomes the
  conjunction (a weaker capability, valid on every edge).
- **I26 Stack default.** A signature without `stack` has `stack 0`.
- **I27 Lending.** A held capability can serve several `ro` clauses of one call; a `rw`
  clause served by the same capability as another clause must be provably disjoint from it
  (note step 3). `take` and token clauses use a capability exclusively. A clause whose
  length is a bare unknown variable takes the length of a held capability with the same
  base (the note: "n は能力の照合から決まる").
- **I28 Loop-head constraints on back edges.** The back-edge check proves θ(fact) for every
  fact of the head that mentions a variable bound at the head, even when the edge inherited
  the fact itself: the inherited one is about the current iteration. (An early version
  skipped them — unsound; regression test `neg_loop_inv_back.s`.)
- **I29 Bitwise operations** (asked for by the musl trial; facts about the operations, not
  about musl): `and`/`or`/`xor` of two values provably in {0, 1} are exact (a four-case
  disjunction); `or`/`xor` with a constant `c` are `u(e) + c` when Ψ proves the other
  operand's bits disjoint from `c`'s (`u(e) < 2^tz(c)`, or `2^bitlen(c) ∣ u(e)`); the fresh
  result `x` of `xor a, b` remembers `(a, b)`, and `andi x, 2^k − 1` then also gives
  `r = 0 ⇔ a ≡ b (mod 2^k)`. Sound: (a xor b) mod 2^k = (a mod 2^k) xor (b mod 2^k), which is
  0 exactly when the two residues are equal.
- **I30 Read-only static data** (replaces I14 for read-only symbols; the note's 静的データ).
  Every label in a read-only data section (`.rodata*`, `.srodata*`, or a `.section` whose
  flags lack `w`) is a data symbol with a variable ℓ_sym (its address after linking, S6) and
  the bytes the source gives (`.quad`, `.word`, `.half`, `.byte`, `.zero`, `.ascii`, …; a
  symbol reference is an unknown byte). Every function implicitly holds
  `ℓ_sym ↦ bytes[size] ro` with a field for each known 8-byte word at a multiple of 8 (when
  the symbol is 8-aligned), and `align ∣ ℓ_sym` (the offset's alignment, capped by the
  section's). `auipc rd, %pcrel_hi(sym)` gives `int(ℓ_sym − L)` and an instruction with
  `%pcrel_lo(label)` (addi, loads, stores) uses the variable `L` of the auipc at `label` as
  its immediate, so the pair yields exactly ℓ_sym whatever the linker's split; `L` has no
  facts. Writable data (`.data`, `.bss`, …) stays unsupported (the note passes it through
  signatures from `_start`): an auipc to it is rejected (`static-data`), as are other
  relocation operators. The object comparison (I15) also compares the data bytes.
  **For ⟦σ⟧ (T):** the meaning must then include, on entry, that each read-only symbol's
  range is readable in the permission, holds its bytes, and is disjoint from every `rw`
  capability and token footprint (P4/P5 extended to the implicit capabilities).
- **I32 Writable static data through signatures** (the note: "書込み可能なデータの能力は
  `_start` の署名に現れ、そこから署名を通して受け渡す"). Every data symbol, read-only or not,
  has its address variable ℓ_sym, written `@sym` in annotations; every function may assume
  `0 ≤ ℓ_sym`, `ℓ_sym + size ≤ 2^64` and `align ∣ ℓ_sym` (S6). `auipc %pcrel_hi(sym)` works for
  writable symbols too, but they have no implicit capability: an access needs one lent by the
  signature, e.g. `borrow @data ↦ bytes[40] rw`, passed on to callees as any other.
  **For ⟦σ⟧ (T):** `@sym` in a signature is the linked address (a constant of the image, not
  a parameter); P4/P5 apply to such capabilities as to any other.
- **I33 Findings of an independent soundness review (2026-11-23), fixed.** Regression cases in
  `tests/typed/corpus/review/`.
  1. *Fields of a lent sub-range.* The call rule checked that a clause's fields exist in the
     held capability with equal values, but not that they lie inside the **lent** length; the
     callee then assumed `k + 8 ≤ n` (D2) and could write outside everything the caller
     held. Now every field the clause names, on entry or exit, needs `Ψ ⊢ k + 8 ≤ θn`.
     **For T:** the proof's Lemma 8 P4 has the same gap ("フィールドは、検査が求める一致と I4
     から" — I4 only covers the held capability's offsets); the check above closes it.
     **T (2026-11-23):** agreed; the Lean call rule has the same check (`Fn.fieldsLent`: each
     clause field is a field of the held capability at the same address with an entailed-equal
     type, and `k + 8 ≤ θn`), and there the proof cannot skip it: the callee's entry condition
     is `Field.holds`, which contains `k + 8 ≤ n`. 健全性の証明 Lemma 8 P4 should cite the check
     rather than I4 (to fix in the proof text with the other call updates).
  2. *`in ra`.* A contract could require `ra` on entry; the call rule compared it before
     `jal` overwrites it. `in` and `out` may not type `zero`, `ra`, `sp` in any signature.
  3. *Directives.* `.pushsection`, `.org`, `.uleb128`, … were ignored; now any directive
     outside a known list is an error. `.p2align`'s fill byte is used in data and refused in
     code; a maximum skip is refused; `.fill` is implemented; `.ascii "a", "b"` is a list.
  4. *Section flags* decide read-only-ness when given (`.rodata` with `"aw"` is writable).
  5. *Mergeable sections.* The linker deduplicates `M` sections piece by piece: a symbol in
     one is usable only if it is exactly one entry-size piece; in `MS` (strings) never.
  **S5 sees one file**: two files that each check (`f: tail g` with `g` declared, and
  `g: tail f`) together recurse forever. Closed by I34.
- **I34 Whole program (`nocompiler-typed link A.s B.s …`).** Theorem D for a program made of
  several files: every safe function declared (signature without body) in one file must be
  defined in exactly one file with the identical signature (as parsed); unsafe/extern
  declarations stay contracts; S5 is checked on the call graph of all files together. A
  program is safe when every file checks and `link` reports no error.
- **I35 More arithmetic** (asked by the musl trial; facts about the operations): the fresh
  result x of `xor a, b` also gets `x = 0 ⇔ 2^64 ∣ a − b` (so `snez` of it is `a ≠ b`);
  `srliw rd, rs, c` and `srlw` by a constant c (mod 32) ≥ 1 give `zext32(e) = 2^c·x + r`,
  `0 ≤ r < 2^c` (the shifted low word is below 2^31, so its sign extension is itself).
  Under P1 an `inv` on a label that heads no loop needs no measure (it is a `join`).
- **I36 P1 adopted (user decision 2026-11-23): natural loops are the default**, in T's τ form.
  The checker computes back edges (to a dominating label), requires the CFG without them to be
  acyclic, takes each head's natural loop, and builds τ per region of the loop-nesting forest
  (inner loops collapsed to their head, topological order with address order among ready
  points, inner loops expanded in place). It then checks the τ conditions itself — every edge
  but a back edge goes up in τ, every loop is a τ-interval, no edge enters an interval except
  at its head — and checks the points in τ order. τ is in the export (export.md). The old
  address-interval rule stays as `--loops interval`; corpus files keep its verdicts in
  `#! expect-interval` lines where they differ. An `inv` on a label that heads no loop is a
  `join`. T updates the proof's S2/Theorem C and the design note.
- **I37 Witness-free facts in the record.** Every fact the Rust checker records mentions only
  variables that some register, slot or field of the state (or the signature, or an
  annotation) also mentions, wherever the rule allows: `u(e) = x` is `2^64 ∣ e − x` (not
  `e = x + 2^64·k`), the 32-bit rule `2^32 ∣ e − x`, a quotient result `0 ≤ e − c·q < c`, a
  remainder result `c ∣ e − r, 0 ≤ r < c`. Equivalent to the earlier forms (the solver
  introduces the quotient itself), and it lets the Lean checker instantiate every variable of
  the next point's type on an edge (its θ is found from registers). Exception left: the
  single-bit `andi` rule still has a fact-only quotient.

- **I38 The `heap` mark (T, 2026-11-23).** In the Lean ⟦σ⟧ the mark `heap` has no meaning
  (Sem.lean does not mention it), so the assumption U1 for `free` (`take p ↦ bytes[n] rw heap`)
  promises that `free` accepts any byte range, which a real allocator does not. Two parts:
  (1) the call rule now lends a `heap` clause only from a held `heap` capability with the same
  base and length (the note's "free が受け取れるのはこの印が付いた全体だけ"); sound, as it only
  rejects more. (2) Open, for the user: give `heap` a meaning in ⟦σ⟧, e.g. "the range is an
  allocation unit of the `Heap` token's invariant" (the token definition would expose its set of
  live units), so that an unsafe allocator's U1 is a true statement. Until then a `heap` clause in
  an unsafe signature is a promise of the ledger's assumption only.
  **Part 2 adopted (user decision 2026-11-23), design (T):**
  * `TokDef.unit : List Region → Region → Prop`, the live allocation units, a function of the
    token's footprint only. The allocator's token is the one named `Heap`.
  * A `heap` byte capability is valid only if its range is a unit of `Heap` (under its guard).
  * Post gains Q5, the unit frame: every unit of `Heap` at entry that misses the Pool and the
    function's stack region is still a unit at exit. So a true allocator contract reads: `malloc`
    gives a fresh unit (it lies in the Pool, the borrowed `Heap`), `free` takes a whole live unit
    (its take clause is valid at entry), and units of others survive both.
  * Caller side: a held heap block not lent to the callee misses the callee's Pool (`Inv.sep`
    with the lent take capabilities and tokens), so the callee's Q5 keeps it valid.
  * Own Q5, by induction over the run, with the token footprint relative to the entry. Two
    call-rule conditions make it go through: a `take` clause is never lent from a capability that
    came from one of the function's own borrows, and every borrow of the function is still held
    at a call. The invariant gains "the capability of borrow i covers borrow i's entry range".

- **I39 Field guarantees across calls.** Both checkers preserve old fields proved disjoint from
  every write loan from their holder. A surviving byte capability receives field maps from each
  unconditional borrow exit clause with nonempty fields, a nonnegative constant offset
  from the held base, and a nonnegative constant difference between the held length and
  the end of the borrow. Normalize both differences and translate each field offset. Earlier clauses take
  precedence at duplicate offsets. Retain the held capability's identity, origin, guard, mode, and
  heap mark. A field whose disjointness cannot be proved is removed before installing
  the returned fields. `Fn.callee_writes` bounds writes through the actual loans and
  `Fn.kept_cap` uses the callee frame property to justify preservation.
  `give` adds capabilities with their fields substituted alongside the base and length.
  Lean derives field validity from the callee's postcondition
  (`Cap.subst_valid`, `Cap.restoreFields_valid`, `Fn.afterCall_inv`). The rule leaves
  separation, permissions, and heap-unit conditions unchanged.
- **I40 Callees that never return.** A callee whose exit condition is exactly `false`
  (`Sig.noReturn`: the exported `post` is `.ff`) needs no edge to the call's return point,
  so a call can end a path, also as the last instruction (a Rust bounds-check panic).
  Soundness (`Fn.callAt_step`): if the callee returned, its `Post` would give `false`; if it
  exits, the caller's run exits. The callee's entry still needs the return address outside its
  domain. For a call at the last point that address is the word after `f`, so `Prog.callsOk`
  asks such callees' domains to avoid `f.callSpan g = f.size + 1` words from `f`'s entry
  instead of `f.size` (`Fn.apartFrom Dg n`). The Rust checker gives such a call no successor
  (`Sig::no_return`). The frontend writes `extern fn f [] out a0: int where false stack N`
  for linked callees that LLVM marks `noreturn` (Rust `!`, C `_Noreturn`). These are
  assumptions: under the total meaning they say the callee ends the run by `exit`.
- **I41 Or then mask.** `or rd, a, b` of two words not known to be bits gives a fresh word
  `x` with `0 ≤ x < 2^64` and, for each width `k` of the function's masks (`xorBits`),
  `2^k ∣ x ⇔ 2^k ∣ a ∧ 2^k ∣ b` (`orBitFact`): the low bits of an or are zero exactly when
  both operands' are (`or_low_zero_iff`). This decides alignment tests such as
  `(len | ptr) & 7 == 0`. As for xor (I23), the Rust checker adds the derived fact at the
  mask and the export writes `orBitFact` into the record where `x`, `a` and `b` are live.
- **I42 And with a mask.** `and rd, a, b` where one operand `m` provably lies in
  `[−1, 0]` (as `seqz`/`snez` then `addi −1` produce it) gives a fresh word `x` with
  `0 ≤ x < 2^64` and `(m = 0 ∧ x = 0) ∨ (m = −1 ∧ x ≡ e (mod 2^64))` (`selFact`): a branchless
  select. The word standing for `m` is zero or all ones (`mask_word`), and `sel_holds` gives
  the value of the and. Both checkers try this after the 0/1 table of I29.

- **I43 A region whose length is stored in the region (user decision 2026-11-29).** libfdt bounds
  every access by `fdt_totalsize(fdt)`, the big-endian 32-bit word at offset 4 of the blob.
  *Byte fields.* A field `{k: u8(e)}` of a byte capability says that the byte `k` bytes from its
  start is exactly `e` (an integer in `[0, 2^8)`): `Field.byte` in Lang.lean, and in Sem.lean
  `Field.holds` for it is `k + 1 ≤ len ∧ (m (base + k)).toNat = ⟦e⟧`. This is a change of the
  trusted meaning ⟦σ⟧ (Sem.lean), for byte fields only; word fields mean what they did.
  *The contract form.* A function that reads such a blob takes two read-only capabilities: the
  fixed-size header with byte fields for the length's four bytes, and the body whose length is
  their big-endian value:
  `[p, b0, b1, b2, b3] borrow p ↦ bytes[40] ro {4: u8(b0), 5: u8(b1), 6: u8(b2), 7: u8(b3)},
  p ↦ bytes[16777216·b0 + 65536·b1 + 256·b2 + b3] ro where 0 ≤ bi < 2^8`. The header is its own
  capability, so a malformed blob whose length field is smaller than the header is still covered
  (the body is then shorter than the header). `b0..b3` are signature variables fixed at entry
  to the field values: no write can change a capability's length.
  *Rules (both checkers).* (1) `lbu` at a constant offset `k` from the start of an unguarded held
  capability with a byte field at `k` gives that field's value (the address is matched
  syntactically, `byteAt`). Otherwise the load gives a fresh `x` as before, and if the capability
  the access lies in is read-only and the offset is constant, it gains the field `k: u8(x)`
  (`addByte`; the byte of a read-only capability does not change while it is held, and every
  rule that changes memory drops fields it may overlap, I39). (2) `or rd, a, b` with
  `Ψ ⊢ 2^k ∣ a ∧ 0 ≤ b < 2^k` (or swapped) for a `k` of the record's `orAddBits` (the function's
  shift amounts) is `int(a + b)`: the operands' bits are disjoint (`or_disjoint_add`). This is
  how rv64ima, without `rev8`, assembles a big-endian word from `lbu`, `slli`/`slliw` and `or`.
  (3) A call: a clause's byte field must be a byte field of the held capability at the same
  address with an equal value (exact equality, not mod 2^64; `fieldsLent`, `capSub`), and a
  callee variable that is a clause's bare byte field value is instantiated from that held field
  (`fieldInst`, untrusted like the rest of `callInst`). Byte fields take part in joins and loop
  heads as word fields do.
  *Lean.* `Inv.addField`, `Fn.addByte_inv`, `byteAt_sound`, `or_disjoint_add`,
  `Field.holds_width`, `field_holds_congr`, `Fn.byteAt_maxVar`; the existing field lemmas cover
  both kinds. The axiom audit (`TypedTests/SoundnessAudit.lean`) is unchanged.
  *Scope (user constraints).* (a) The form is used only from an explicit source annotation
  (`nocompiler.inband p 40 be32@4 t`, provenance `source-annotation`), never inferred.
  (b) Only read-only capabilities carry byte fields (a signature with a byte field on a `rw`
  capability is rejected, `sig`), and the length is fixed at entry; `fdt_rw.c`, which rewrites
  `totalsize`, is out of scope. (c) The model has one hart: another hart writing the blob while
  a function holds it read-only is not modelled (as for every `ro` capability). (d) A contract
  "the caller lends `totalsize` bytes" trusts a value in possibly untrusted data, so the
  end-to-end statement comes from an explicit-length wrapper with an ordinary contract
  (`borrow fdt n ro`) that checks `n ≥ 40` and `totalsize ≤ n` before calling: its own byte loads
  create the byte fields it lends (`tests/typed/corpus/pos_byte_field.s` `wrap`;
  `neg_byte_field_wrap.s` is the wrapper without the check, rejected).
- **I44 Lean edge instantiation leaves unbindable variables alone.** `Fn.edge` (untrusted) took a
  target register's bare variable as "changed" when the source's expression differed only
  syntactically (`IExpr.sub` does not normalise, so `(m + l) − l` is not `m`). For a loop's
  measure variable inside the loop `edgeOk` forbids binding it, so the edge failed although the
  Rust checker (which normalises) accepted. The candidates now exclude every variable `edgeOk`
  would refuse to bind; the register still matches by entailment. No proof changed (the proofs
  are for any `θ`).

## AArch64 (branch `support-arm`)

Decisions of the AArch64 port, numbered A64-1, A64-2, … so code comments can cite them. The
goal they are judged by: memory safety and functional equivalence for production AArch64
firmware binaries, with the same developer experience as RISC-V.

### Semantics and trusted base

- **A64-1 The ISA semantics are vendored, unmodified.** Candidates (2026-12-01):
  google-deepmind/code-verification `arm64-semantics` (Lean v4.35.0 as here, no dependencies,
  SIMD/FP, ldp/stp, every addressing mode, atomics, a kernel-checked decode/encode round trip and
  differential tests against LLVM, Unicorn and Sail), leanprover/LNSym (heavy dependencies,
  coverage centred on crypto kernels), sail-arm-lean (backend unfinished), a hand-written
  semantics (does not scale to firmware). Taken: the first. Of the ways to use it, a lake
  `require` breaks the repository's no-dependency rule and the offline build; vendoring only the
  ISA layer keeps the trusted base auditable in the repository and keeps upstream's Linux syscall
  model out of it (unsuitable for firmware). The six files `Arm64/Trusted/ISA/{Syntax,Decode,
  Memory,State,Float,Eval}.lean` are copied at a pinned commit under upstream's module names, so a
  later switch to `require` changes no import; `scripts/arm64/check-vendor.sh` checks they are
  byte-identical. The layer builds in about 10 s. Upstream's `Semantics.lean` (its `Step`, which
  imports the syscall model) is not vendored; the step relation is nocompiler's (A64-3, A64-T3).
- **A64-2 Upstream decoding gaps are not patched.** The decode differential test (A64-T2) found
  valid encodings upstream does not decode (non-canonical logical immediates, CONSTRAINED
  UNPREDICTABLE write-back overlaps, byte register-index loads with S=1, `smulh` with Ra ≠ 31,
  PAC and unprivileged loads). They cost completeness only: a word that does not decode has no
  `A64.Step`, so no theorem is produced for code containing it. clang does not emit them. It also
  found two unallocated AdvSIMD encodings upstream decodes as `simdImmShift` (`6f00fc90`: modified
  immediate with op=1, cmode=1111, o2=1; `6f10ed00`: shift by immediate, opcode 11101). Since
  A64-16 gives SIMD steps, `access` is `.none` for exactly those shapes, so a theorem never rests
  on upstream executing an encoding the hardware treats as undefined.
- **A64-3 The step relation goes through `access`.** `A64.InstrOk` is defined by
  `access : Instr → State → Access` (none, pure, read of `[a, a+n)`, write of `[a, a+n)`).
  The first definition matched on more than 100 constructors with a `False` default; neither
  `split` nor `cases` on it finished within the heartbeat limit, and the call rule needs
  monotonicity in the permission (`InstrOk.mono`). Through `access` that is four cases. The
  value at every instruction was unchanged (the existing proofs passed untouched). Each
  extension of the profile is a new `access` line, listed in docs/isa/trust.md with its reason.
- **A64-4 Memory has hardware permissions.** Upstream's memory faults on an access without
  permission. The meaning of a signature therefore assumes the capabilities' and the stack's
  bytes are mapped readable/writable (`Mapped`, an environment assumption RISC-V does not need);
  the proof-side permission `Perm` is RISC-V's. Upstream's `write8` changes no permission and
  only clears lazy-free marks (`MemMono`), so stores keep what was mapped.
- **A64-5 Calling convention: Linux AAPCS64.** Arguments x0–x7, results x0–x1; preserved
  x19–x29, sp and the low 64 bits of v8–v15; return to the entry x30. x16/x17 (veneers) and x18
  (a temporary on Linux, a platform register elsewhere) are not preserved: a callee may clobber
  them, a caller may not rely on them. The results say nothing about x18 on Android, Fuchsia,
  Windows or Darwin.

### The type system on AArch64

- **A64-6 One core, ISA-specific machines.** `NoCompiler/Core/Reach.lean` (`Reach`, `Exec`,
  `ReachP`, `ExecP`, composition, the rank rule `Reach.wf`, `lift`, `cycle`) and
  `Core/Rank.lean` (ranks from loops and measures) are written over an abstract step relation;
  AArch64 instantiates them. The typed layer is reused as is: `Typed.Lang` (IExpr, Constr, Cap,
  Sig), `STy.ent` and its certificate checking, the capability, separation and pool definitions
  of `Typed.Sem`, the `HasInt` lemmas. AArch64 registers map into `Reg = Fin 32` as x0–x30 ↦
  0–30 and sp ↦ 31; xzr is not a location and has no number. RISC-V is not moved onto Core in this PR (A64-22)
  (its proofs are 13k lines). Inventory (2026-12-02): about 700 lines are duplicated with a
  clear way to share them (signature meaning parameterised by register and byte reads, the
  `entryVal` lemmas, the machine-free capability lemmas of `Ret`, the whole-program theorem, the
  adequacy theorems), about 1500 counting the harder ones (ranks, edge checks, the main theorem's
  skeleton). Planned order: machine-free lemmas into `Typed`, adequacy into Core, RISC-V's
  `Reach`/`Exec` as a Core instance, then signatures, entry, ranks.
- **A64-7 Flags are a relation in the type.** `subs`/`adds`/`cmp`/`cmn` record that NZCV is the
  comparison of two expressions (at width 32 or 64); `b.cond`, `csel`/`csinc` use it. The
  unsigned and signed conditions introduce representatives (fresh x, x+1) and are proved from
  upstream's `AddWithCarry`. `mi`/`pl`/`vs`/`vc` learn nothing.
- **A64-8 Rules come in two tiers.** Each instruction class has an exact rule where the value is
  linear (constants, add/sub, shifts and bitfield moves, masks, multiplication by a constant,
  `mvn`) and a sound default otherwise (an unknown word, flags unknown). Only what makes safety
  unprovable is rejected: an access outside the capabilities and the stack, a bad sp update, an
  instruction outside the profile. Rules are added per class and checked on several clang
  outputs, never shaped to one example. The Rust checker never computes a stronger type than the
  Lean rule (Lean's edge checks would fail), and numbers fresh variables as Lean's `freshAt`.
- **A64-9 Loops.** The default is natural loops (as RISC-V's I36): the record carries an order τ,
  loops are τ-intervals, a back edge does not go up in τ, ranks are lists compared
  lexicographically (one component per loop: before, inside with the measure, after; then the
  position), which handles nesting. `--loops interval` keeps address intervals. Natural loops
  became the default because clang's layout (back edges into return blocks) broke the address
  rule in six musl functions.
- **A64-10 Contradictory incoming types.** A path whose type entails false (eight unrolled
  alignment steps that cannot all fail) weakened the join it entered: its stores could not be
  told from stack stores, so the join lost the callee-saved slots. The Rust join and inheritance
  ignore such inputs, and Lean's `edgeOk` accepts an edge whose type entails `false`
  (`edgeOk0 || ent S .ff`; sound because `Holds` then gives `False`). Dropping the edges
  altogether was tried first and was cheaper, but the random Rust/Lean agreement test found a
  contradiction Lean's search cannot refute (`cmp` of two constants through 2^64
  representatives), so the edges stay.
- **A64-11 Stores and fields.** A store must lie in a held exclusive capability (or a known stack
  slot). The memory values are not followed, so a function holding a capability with fields
  cannot store (profile): a store into a field's bytes could invalidate it. `MemOk` (what was
  readable/writable stays so, capabilities stay valid) replaced "memory is the entry memory".
- **A64-12 Frames.** The type has 8-byte and 4-byte stack slots at sp₀ + c. sp may be written by
  `add`/`sub sp, sp, #imm`; an sp-based access needs `16 ∣ sp` entailed (upstream's alignment
  check); `stp`/`ldp` of x registers address the stack. `inv` can type slots (`[sp + c]: τ`,
  `[sp + c, 4]: τ`) for -O0 loops. A store through a register other than sp inside a loop is
  taken to be a capability store when slots are inherited; a store that does hit the stack fails
  the back edge's check.
- **A64-13 Calls assume `MeetsF` of the callee.** RISC-V's call rule uses a frame lemma for every
  `Step`. For AArch64 this needed a case split over every upstream constructor, which ran past
  the heartbeat limit, so the checker instead proves the stronger `MeetsF` (`Meets` plus: bytes
  outside the write permission unchanged, permissions monotone) and callees are assumed to meet
  it (`Lib.Ok` for externals). The adequacy work later proved the whole-step frame
  (`Adequacy.step_frame`, by splitting on `access` first), so the RISC-V style is now available.
  Calls check the callee's pre, borrows, `stack_g ≤ stack_f + (sp − sp₀)` with 16 ∣ sp, and keep
  x19–x29, sp and the slots at or above the call's sp.
- **A64-14 take/give without tokens.** There are no token capabilities (Heap) on AArch64 yet, so
  a range given back can only lie inside a range taken: the caller already holds it. A callee's
  take is checked like a borrow; give adds nothing to the caller's type; a function's own gives
  are checked on return (each inside one take, writable only from an rw take, two from the same
  take disjoint unless both read-only). Tokens need the capability list in `Ty` and a per-point
  footprint in `Holds`, and are future work.
- **A64-15 Indirect branches, as RISC-V.** `blr` is accepted when the register's value is one of
  a list of known function entries (taken by `adrp`/`add :lo12:`); computed jumps (`br`, jump
  tables) are outside the profile (`-fno-jump-tables`).
- **A64-16 Static data.** `adrp` and `adr` give constants (the instruction's address is known);
  `:lo12:` is a decoded immediate. Data is reached through signature borrows with `ℓ = address`
  in `pre` (RISC-V's I30/I32). Links use `ld.lld --no-relax`: otherwise ld.lld rewrites `adrp` +
  `add :lo12:` into `nop` + `adr` and the image no longer matches the checked text. Local labels
  missing from the symbol table are found by decoding the linked `adrp`/`:lo12:` pair (untrusted;
  Lean checks the constants).
- **A64-17 SIMD/FP (audit A-11).** Hand-written NEON is allowed for the end-to-end optimisation
  work. Vector registers are not typed.
  - Data processing: the classes listed in docs/isa/trust.md are `pure` in `access`; the rule
    `simdSuccs` gives the general register an instruction may write an unknown word, marks a
    written one of v8–v15 (below), and keeps the flags unless the instruction is
    `fcmp`/`fccmp`. Forgetting all flags at every SIMD instruction lost loop conditions in
    clang's `subs; add v…; b.ne`, so "keeps the flags" is proved per constructor.
  - Soundness is proved without computing values: structure-following tactics show, for each
    constructor, the step's effect (only the named registers change, pc advances) and that it
    faults either on every state or on none, so one kernel evaluation at the empty state decides
    that it runs. `bv_decide` was avoided: it adds an axiom, and the axiom check in
    `TypedTests/A64Adequacy.lean` rejects it. Crypto instructions are left out.
  - Loads and stores: `ldr`/`str`/`ldur`/`stur` of b, h, s, d, q, `ldp`/`stp` of s, d, q, and
    `ld1`/`st1` of one to four whole registers (no write-back, or post-index by their size or by a
    register; the Rust side reads the immediate post-index). A load reads inside a capability or
    the stack; a store writes inside an exclusive capability or, for d registers by `str`/`stp`,
    an 8-byte stack slot. Other vector stores to the stack are not followed (the type has no
    16-byte slots).
  - v8–v15. The type has `vdirty`, the ones among v8–v15 whose low half may differ from its
    entry value; the return needs it empty, an edge needs the target's to include the source's,
    a call keeps it (the callee preserves them). The function's record may name a variable for
    the entry low half of each (`Fn.vVar`, protected like the kept registers' variables, and
    given its value by the entry valuation). Saving is an ordinary 8-byte slot holding that
    variable: a `str d_i`/`stp` to the stack of an unmarked v_i stores it (`vSaved`, `dStore`); a
    `ldr d_i`/`ldp` from a slot whose value is entailed equal to the variable unmarks v_i
    (`vBack`, `vLoad`); any other write marks it. This reuses everything slots already have
    (overlapping stores, calls keeping slots above sp, edges, inheritance at annotated points),
    needs no annotation, and leaves existing records unchanged (an empty `vVar` and `vdirty`
    mean what the earlier rule meant: v8–v15 are never written). Checked on clang -O3 output
    that holds 24 or 26 coefficient vectors in registers (`o3_neon_save`: `str d8, [sp, #-16]!`,
    `str d10, [sp, #-32]!` with `stp d9, d8, [sp, #16]`; proved in 21.5 s / 3.9 GB and
    23.9 s / 4.3 GB).
- **A64-18 Record size.** The Rust checker drops, at unannotated points, registers and facts the
  rest of the function does not use (`needs`/`forget`); Lean's checks still pass because the type
  is only weaker. Each point is its own kernel-checked theorem (`chk_f_k`, combined by
  `Fn.check_of_parts_n`), so no single declaration holds the whole function; the record
  definitions alone get `maxHeartbeats 0` and a larger `maxRecDepth` (elaborating the literal,
  not proof search). Measurements on straight-line code (`ldr x10, [x0, #8i]; add x9, x9, x10`
  N times, `--certs`, 16 GB scope, no swap):

  | N (points) | before `forget` | after |
  | --- | --- | --- |
  | 32 (65) | 44.5 s, 1.33 GB | 7.7 s, 0.85 GB |
  | 96 (195) | 11 min 53 s, 4.85 GB | 25.6 s, 1.68 GB |

  Before, each point carried every earlier load's facts (O(N²) in total); after, about 0.13 s per
  point. Search mode without certificates on 32 loads took 31.5 s and 6.09 GB. Large functions
  should use `--certs`: one -O0 point (o0_isum, a bound under `ldrsw`, a `cset` disjunction and a
  `tbnz` fact) takes 10.5 GB in search mode and the whole function 1.0 GB with certificates.
  `forget` also drops a case split (`or` fact) on a dead value whose other facts only bound
  it: `cset` leaves one per use, and eight in a row in musl memchr made every later entailment
  split 2^8 ways (two points over 12 GB); with them dropped memchr proves in 298.7 s
  (docs/typed/musl-trial-a64.md).
- **A64-19 Extern declarations must match their bodies.** A caller's theorem assumes its
  externals meet their declarations (`Lib.Ok`), so a declaration weaker than the body's real
  behaviour makes the theorem rest on a false hypothesis. The execution tester found one in the
  musl corpus: `__stpncpy` declared `stack 0` while its body uses 16 bytes (fixed: `stack 16`, the
  caller `stack 32`), and three `int(n)` declarations whose bodies need `u64(n)`. A multi-file
  `safe link` that compares declarations with signatures would catch this mechanically.
- **A64-20 Developer experience is shared.** Same subcommands and flags (`safe check|prove|link`,
  `--certs`, `--object`, `--export-json`, `--loops`), same annotation grammar (only register names
  differ), same rule names in errors, the same corpus format (`tests/typed/corpus/a64/`), the same
  Lean record shape and theorem names in the `NoCompiler.A64` namespace. The target comes from
  `--target`, the ELF `e_machine`, a `#! target aarch64` line, or the file's mnemonics.
- **A64-21 Dot product (`SDOT`/`UDOT`, FEAT_DotProd).** int8 kernels on Cortex-A55/A76-class
  cores use it; upstream does not have it. The exec worker added it as nocompiler's extension
  layer (docs/isa/a64-extensions.md: decoded only where upstream decodes nothing, a second
  `Step` constructor, checked against QEMU and LLVM). The checker's rule is A64-17's default
  for data processing: the result register is not typed (marked if one of v8–v15), nothing
  else changes. The only trusted change is `extAccess` (`.dot` is `pure`). `Fn.instr` takes the
  extension's decoding where upstream's is `none`; the proof is one lemma (`ext_sound`) and the
  `Step.ext` case of the two point theorems. Rust needed nothing new: its SIMD parser already
  reads `sdot`/`udot` as a data-processing instruction with its destination. AArch64 files are
  assembled with `-march=armv8.2-a+dotprod` (LLVM 15 has no directive for it). Corpus:
  `o3_dotprod` (clang -O3 -march=armv8.2-a+dotprod -mcpu=cortex-a55 of `vdotq_s32` and
  `vdotq_lane_u32` kernels; clang turns the lane form into `dup` + the vector form),
  `o3_dotprod_lane` (hand-edited to the by-element form), `neg_dotprod_short`,
  `neg_dotprod_v8`; Lean audit `TypedTests/A64AuditDot.lean`.
- **A64-22 RISC-V stays off Core for now (user decision, 2026-12-02).** The AArch64 and
  RISC-V proofs stay parallel: AArch64 instantiates `Core` (A64-6), RISC-V keeps its own
  `Reach`/`Exec`/`Spec` and typed soundness proofs. Reason: the RISC-V side works and is tested,
  and moving it touches about 13k lines of RISC-V proofs, so it is kept out of the AArch64 PR
  (`support-arm`) and done later as a separate PR. The inventory for it is the exec worker's
  (audit addendum 5 (a), 2026-12-02, in that worker's work log, which is not in the repository;
  the numbers are repeated here): Core 367 lines /
  21 theorems; 29 theorems with the same name on both sides; about 700 duplicated lines with a
  clear way to share them (signature meaning, entry valuation, machine-free capability lemmas,
  the whole-program theorem, adequacy), about 1500 with the harder ones (ranks, edge checks,
  the main theorem's skeleton); the proposed order is the one in A64-6.
- **A64-23 Tokens and heap units across calls (own capabilities).** A function's capabilities are
  split in two. The static ones (byte ranges that are not heap units) are fixed for the whole run,
  as before (`Fn.caps`). The others (borrowed tokens, taken heap units, and the ranges a callee
  gives) are the type's own capabilities (`Ty.own`); a call may take them away or add new ones.
  Their meaning depends on token footprints that change at calls, so the invariant states them
  under some current footprint `F` (`OwnOk`). `OwnOk` requires that they are valid, apart from
  each other and from the static ones, inside the run's permission and outside the stack, inside
  the function's pool, have no fields, and are exclusive. Heap units that stay outside the pool
  remain units (Q5).
  - Call rule (`tokCallAt`, beside `callAtS`). The callee borrows at most one unguarded token,
    takes unguarded `rw` heap units without fields, and gives `rw` ranges without fields; it may
    give heap units only with `Heap` borrowed. Each clause is lent from a distinct own capability:
    a token by name, a unit by entailed base and length (`tokLend`). A borrowed token must be the
    only own capability of its kind. The callee may change that token's footprint, so a second
    copy could no longer be shown apart from the first.
  - After the call, the taken units are gone. The given ranges are own capabilities with new
    identities above every held one (`nextId`), renamed as `out` variables are. Under the
    footprint after the call (the callee's for the borrowed token, the old one for every other
    token), the kept ones are unchanged, and every new byte lies in the lent ones
    (`CallOwn.lean`, `tok_own`).
  - A parameter that only a taken heap unit's length names (`free [p, n]`) takes the held unit's
    length (`unitArg`, untrusted).
  - Edges compare own capabilities as RISC-V does (`capSub`): same identity, the footprint inside
    and validity implied, so the record need not repeat the rule's expressions syntactically.
  - At the return, a borrowed token must be held again.
  - Not yet: a tail call to such a callee, giving back an own unit (malloc wrappers; `giveFrom`
    takes only static takes), and borrowing a heap unit. Rejected: modelling the full RISC-V
    capability list in `Ty`. The static/own split keeps every proof about static capabilities as
    it was.
  - No trusted file changed: `Sig.Pre`/`Sig.Post` and the token meanings are Typed/Sem.lean's.
  - Corpus: `o1_heap` (malloc, two stores, free; proved), `neg_heap_uaf` (mem-bounds),
    `neg_heap_double` and `neg_heap_null` (call-cap).
- **A64-24 System calls: a generic contract, Linux AArch64 its first instance (user decision,
  2026-12-02).** The rule for `svc #0` is written against a contract, not against Linux.
  - The contract (`SysContract`, `lean/NoCompiler/A64/Env.lean`) lists calls by number in x8.
    Each call (`SysCall`) gives the buffer it reads or writes (pointer and length registers),
    a constraint on the result in x0 (over the result and the length), and whether it ends the
    process. The handler is a relation that must keep to the calls (`sound`) and answer every
    call (`total`).
  - A returning call may change x0 and the bytes of a buffer it writes. It changes nothing else
    the proofs read (the other general registers, sp, vector registers, flags, memory
    permissions) and continues at pc + 4 (`SysCall.Allowed`).
  - The machine takes `svc #0` by `Step.svc` under `sysEnv`, the buffer's bytes in the
    permission (`SysContract.Ok`). The checker rule (`Fn.svcOk K`) and its proof (`svc_sound`)
    take any contract. A firmware contract (another kernel, a hypervisor or secure-monitor call
    table) is a second `SysContract` and a one-line change of `sysEnv`.
  - Options considered: the machine's step relation taking the contract as a parameter
    (rejected for now: every `Step c P` in the proofs would carry it, with no second instance
    yet); the handler as upstream's `State → State` function (rejected: a kernel's results are a
    relation, the count a write accepts is the kernel's choice).
  - The first instance is the Linux AArch64 user-space model (`linux`), ported from RISC-V's
    `Env.lean`, its `ecall` rule and `syscall_sig` in `sig.rs`. It has the asm-generic numbers:
    read 63, write 64, exit 93, exit_group 94. The number is in x8, the arguments in x0–x5, the
    result in x0. read and write have the RISC-V result relation (decision I31). No event trace
    is kept (upstream's state has one; the results say nothing about I/O contents).
  - Scope: `svc #0` only, with x8 a known constant. Anything else is rejected (`syscall`, or
    `profile` for `svc #imm` with imm ≠ 0). A buffer gets the capability checks of a call: x1
    and x2 known, `0 ≤ n < 2^64`, `[b, b + n)` in a held capability, `rw` for read. read needs no
    capability with fields to be held, since its bytes are new.
  - Exits: `Spec.Done` has an exit branch, as RISC-V's `onExit` (a typed signature promises
    nothing more, I9). `InD` needs the process running, so an exited state is final. A caller
    passes a callee's exit on as its own (`AfterCall ∨ Exited`). The Rust checker gives an
    `svc` that a `mov x8, #93|#94` in the same straight-line run makes an exit no successor in
    the control-flow structure, so code after musl's `_Exit` needs no loop invariant.
  - Adequacy: the machine's handler must keep to the contract (`Adequacy.HandlerOk`). That is
    the assumption about the kernel, recorded in docs/isa/trust.md and environment.md.
  - Corpus: `o2_syscall` (musl's `__syscall3` wrappers for write and read, a write loop that
    terminates because a write of n ≥ 1 bytes accepts at least one, and musl's `_Exit`; all four
    proved), `neg_syscall_overrun`, `neg_syscall_ro` (mem-bounds), `neg_syscall_number`,
    `neg_syscall_x8` (syscall).

### Testing and adequacy

- **A64-T1 Execution tester (`tests/a64_exec.rs`).** Accepted functions run on upstream's
  evaluator, the semantics the theorems are about, through `lake exe a64exec`
  (`lean/A64Exec.lean`, a line protocol; one native process per file, about 6.5 µs per step).
  Each step is checked to be an `A64.Step c P` step (status, `instrAt`, `InstrOk` by `decide`,
  `exec`), inside the code domain, with up to 100 000 steps (10 000 for `partial`). Inputs are
  sampled as RISC-V's `exec.rs` does. Callees declared by signature only are played by the test
  against their contract (pre-conditions, lent ranges allowed, scratch writes, clobbered
  registers, a post-satisfying `out`), since that is all a caller's theorem assumes. Outside the
  permission, data sections are mapped with their hardware permission but are not in `P`.
  Mutated signatures (one byte short, rw made ro, 16 bytes less stack, `out` off by one) of
  accepted functions model a checker with one rule loosened; the tester must catch at least half
  of each kind (2026-12-02: short 56 of 64, ro 13 of 15, stack 12 of 12, out 7 of 7; the short
  misses do not read the last byte). A separate test links bodies from other corpus files with
  their callers (A64-19).
- **A64-T2 Decoder differential test (`tests/a64_decode.rs`).** Three readings of every corpus
  word (upstream `decode` printed in LLVM's base syntax by `A64Exec/Print.lean`, `nocompiler-arch`,
  and LLVM) are compared by re-encoding each with `llvm-mc`, which avoids normalising alias and
  spelling differences, then the same on 1–4-bit variants of each word with LLVM's disassembler as
  the validity oracle. Findings are A64-2 and errors of `nocompiler-arch` (untrusted; used by the
  IR lifter and listings), which are listed in the test's `KNOWN`.
- **A64-T3 Adequacy (`lean/NoCompiler/A64/Adequacy.lean`).** Options: vendor upstream's
  `Semantics.lean` (brings the Linux syscall model into the trusted base), say nothing, or restate
  upstream's machine without hooks (`fetchMem`, `HwStep`) and prove it equal to upstream's
  `Arm64.Step` against a pinned upstream checkout (`scripts/arm64/upstream-step/check.sh`, outside
  the build). Taken: the last. For every SVC handler, `Exec.hw_safe`, `Exec.hw_final`,
  `Exec.hw_terminates` and `VerifiedImg.hw` carry a function's result to the machine that fetches
  from memory, under `Code.LoadedA`. Upstream's hooks (`externs`/`overrides`) and process loading
  are out of scope; the loader's promises stay hypotheses (`Code.LoadedA`, `Entry`, `Mapped`,
  `Protected`).

## Proposals (not adopted: the default checker does not use them)

- **P1 Natural loops instead of address intervals** (adopted as I36, 2026-11-23, user; docs/Tab 1.md decision 11, docs/健全性の証明.md S2 and Theorem C) (from the musl trial, docs/typed/musl-trial.md
  "Stage 2"). S2 asks that every edge to a lower address goes to an `inv` head and that loops
  be nested address intervals entered at the head. clang's block layout breaks this in 8 of 29
  musl files (backward jumps to return blocks; interleaved loops) although every compiled CFG
  is reducible. Proposal: a back edge is an edge u → h where h dominates u, and goes to an `inv`
  head; the CFG without back edges must be acyclic; a loop is h's natural loop; points are
  checked in a topological order of the acyclic graph; an `inv` on a label that heads no loop
  acts as a `join`. What Theorem C uses still holds: every cycle contains a back edge (the rest
  is acyclic), natural loops of a reducible graph are nested or disjoint, and a loop is entered
  only through its head (it dominates the body), so the outermost-loop argument goes through
  with "an edge into L's body from outside L" replaced by "an edge into the natural loop",
  which only the head receives. Lemmas 2–10 do not mention addresses.
  Implemented in the Rust checker as an opt-in (`--loops natural`, `Options::natural_loops`).
  With it, all 8 musl files move past `cfg` to an ordinary typing obligation. With V's
  annotations as of 2026-11-23 18:50 UTC, of the 38 files of `tests/typed/corpus/musl`
  (functions + variants) the default rules accept 19 and P1 accepts 25 (`memcpy`, `memmove`,
  `__stpncpy` and the `-x` variants of `memcpy`, `memccpy`, `stpncpy`); every function P1
  accepts also passes tests/exec.rs (300 random runs each, no fault). Adopting it needs: T's agreement (the Lean checker uses S2), the proof's S2 and
  Theorem C text updated, and the export to carry the back-edge set instead of intervals.
- **T on P1 (2026-11-23): agree, with one amendment.** The Lean checker's termination proof
  (`lean/NoCompiler/Typed/Sound/Rank.lean`) needs loops to be intervals of *some* order in
  which every edge other than a back edge goes up, not necessarily the address order. So:
  the record carries an order τ of the function's points (a permutation of the word
  indices); the checker checks S2 with τ in place of addresses (forward edges increase τ,
  each back edge goes to an `inv` head from inside the head's τ-interval, the intervals
  nest, and no edge enters an interval except at its head). For a reducible CFG an order
  in which every natural loop is contiguous always exists (e.g. a reverse postorder that
  finishes a loop's body before leaving it); the Rust checker can emit it. The proof's S2 and
  Theorem C then hold with τ for addresses, and nothing else changes. Until the export carries
  τ, the Lean checker keeps addresses (τ = identity).
- **T on I30 (2026-11-23): no change to ⟦σ⟧ needed.** An implicit read-only data capability
  is a `borrow ℓ_sym ↦ bytes[size] ro {fields}` clause with `ℓ_sym` a parameter and
  `align ∣ ℓ_sym` in the entry constraint: P4/P5 then say exactly "readable, holds its bytes,
  disjoint from every `rw` capability and token". The export should list them as ordinary
  borrow clauses of each function's signature (the call rule lends them `ro`, which may
  overlap). Program level (Theorem D): `_start`'s caller is the loader, which must establish
  them (the image's data loaded, the permission including it).
- **I31 Syscall signatures follow Env.lean.** `read` and `write` return
  `int(r)` with `−4095 ≤ r ≤ −1 ∨ (0 ≤ r ≤ n ∧ r ≤ 0x7ffff000)`, and for `write` also
  `n ≥ 1 ⇒ r ≥ 1` in the success case: this is `Sys.writeOk`/`writeErr`/`readOk`/`readErr`
  read as a signature (E1), and it implies the note's weaker `−4095 ≤ r ≤ n, r ≤ 0x7ffff000`.
  Without `r ≥ 1`, a write loop cannot be shown to terminate (`write_all`, note-trial.md).
  The assumption is Env.lean's (docs/isa/environment.md lists it as a kernel assumption).

The following come from the v0 rejections in the trials (note-trial.md, musl-trial.md). Each
is a design proposal only: nothing is implemented, and the user decides. Each would be a
general extension of the type language or the profile; none is a rule for a particular
function.

- **P2 Per-byte content facts at joins** (musl `memchr`, `memchr-x`). clang joins the head
  loop's "byte found" exit (`p` unaligned) with its aligned exits, re-reads `b[p]`, and enters
  the word loop only if it is not the target. `8 ∣ p` there holds only because "`p` unaligned ⇒
  `b[p] = c`": a fact about memory contents at a symbolic offset, carried across a join.
  v0 has fields only for 8-byte words at constant offsets, and decision 2 drops path
  conditions at joins. Options: (a) *indexed fields* `{[e]: u8(x)}` — a byte at offset `e`, an
  index expression, with the same invalidation rules as fields (a store that may overlap drops
  it); a `join where` could then state `8 ∣ p ∨ b[p − b] = c` with `[p − b]` named;
  (b) fields of width 1/2/4 at constant offsets only (cheaper; does not cover memchr). Cost:
  (a) adds a memory-content sort to Ψ and makes field invalidation a query per store.
- **P3 NUL-terminated strings** (musl `strlen`, and `a64l` through `strchr`'s missing
  contract). "There is a NUL inside readable memory" is not a v0 signature (note item 5). A
  *string capability* `s ↦ str[n] ro` would mean `s ↦ bytes[n + 1] ro`, the byte at `n` is 0
  and none before it is: then `strlen [s, n] in a0: int(s) borrow s ↦ str[n] ro out a0: int(n)`
  is expressible and its body checkable (the loop reads `b[i]` for `i ≤ n`; reading 0 at `i`
  gives `i = n`). It needs: the per-byte "is not 0 before n" fact (an indexed fact as in P2,
  quantified over `i < n`, i.e. the first quantified fact in v0) and a way to create such
  capabilities (string literals in `.rodata`, whose bytes are known; or a check loop that
  establishes it). Alternative without quantifiers: keep strings as pointer + length in safe
  code (`strnlen` form, as the note suggests) and give `strlen`/`strchr` only unsafe contracts
  with a length bound — which is what v0 already allows.
- **P4 Function pointers** (musl `bsearch`'s comparator, `__fwritex`'s `f->write`). Calls
  through a register are outside the profile (S1). A value type `fn σ` — "the word is the
  entry of a function meeting σ" — would let `jalr ra, 0(rs)` be typed as a call of σ when
  `rs : fn σ`. Values of the type come from `auipc`/`addi` of a function symbol whose
  signature is σ, from signature `in` clauses, and from fields typed `fn σ` (`f->write`).
  Needs: the profile to admit `jalr ra, 0(rs)` (a change to S1 and to T's Lean model, where the
  jump target must be shown to be such an entry), and Theorem D's induction to range over the
  functions whose address is taken (S5 with indirect edges: a conservative call graph that
  links every `fn σ` call to every function of signature σ).
- **P5 Products of two variables** (musl `fwrite`: `__fwritex` is lent `size·nmemb` bytes).
  `mul` of two non-constant values gives `int` today, and lengths must be linear. Proposal:
  *product terms* — `mul rd, a, b` gives `int(a ⋆ b)` where `a ⋆ b` is an uninterpreted atom
  (a fresh variable remembered with its two factors), with the facts the representatives allow
  (`0 ≤ u(a)·u(b)` is not linear, so only sign facts and `mulhu = 0 ⇒ a ⋆ b < 2^64`), matched
  syntactically against a callee's `bytes[size ⋆ nmemb]`. Signatures could then state
  `borrow b ↦ bytes[size ⋆ nmemb] ro`. Cost: Ψ stays linear (the atom is a variable); the
  matching rule must keep atoms identical across the call.
- **P6 Writable static data in signatures beyond `_start`** is in (I32); no proposal.
- **P9 Theorem D relative to callee contracts in the ledger** (U, 2026-11-24; the default taken
  until the user decides). `Prog.check_sound` already proves theorem D for an environment of
  external functions assumed to meet their signatures. The ledger's `--prove` today only tries
  closed programs, so a file whose functions call one it only declares (musl bzero → memset,
  bcmp → memcmp, strncpy → __stpncpy, strnlen → memchr) gets no proof. Proposal: with `--image`,
  each declared-only callee goes into the module's environment as `(address, sig_g, domain)`. The
  domain is its code range in the image (the symbol's size, or one word for a stub), and the
  module proves `prog_meets_rel : (∀ e ∈ ext, Meets code …) → ∀ e ∈ Prog.env ext progc, Meets code …`
  (no new Lean proof). The ledger records such functions as `proved_assuming` with the assumed
  callees listed: weaker than `proved`, and it says so. A later `link --prove` (P7 step 3)
  discharges the assumption with the callee's own proof. The default taken: implement it, with
  the new status kept distinct from `proved`.
  Update: `link --prove` (P7 step 3, also taken as the default; export.md "Linked programs") does that: musl bzero.s with memset.s is proved outright.
- **P8 Splitting and joining a held capability** (T, 2026-11-24; the design note's "足す順" lists it
  as the cheapest v1 addition; needs the user's choice). Annotations without instructions:
  `split κ at k` turns a held `b ↦ bytes[n] m` into `b ↦ bytes[k] m` and `b+k ↦ bytes[n−k] m`
  (fields go to the part they lie in), and `join κ1 κ2` turns two held adjacent capabilities of
  the same mode back into one. Uses: lending one half of a buffer `rw` and keeping the other, or
  giving back part of a taken block. Lean side: the edge rule's subtyping already lets a target
  capability shrink only to an equal range, so split/join become part of `sub`: a target capability
  may be covered by one source capability (split: several targets from one source, pairwise
  provably disjoint when exclusive) or a `join` target by two adjacent sources (both exclusive or
  both `ro`, with the same guard). Soundness: footprints only move between capabilities the
  function already held, so `Inv.perm`, `Inv.stack` and the Pool argument carry over; separation
  needs the pairwise disjointness of split parts, which the rule asks for. `heap` capabilities
  are not split or joined (an allocation unit stays whole, I38). Cost: the record names the split
  points (untrusted hints); Rust: the two annotations.
- **P7 The ledger across files: canonical signatures** (U, 2026-11-24; needs the user's choice).
  `--prove` proves theorem D for one file's functions on the linked image. For a program whose
  functions are in several files (`link`), the caller's copy of a callee's signature must be
  `=` to the callee's own (`Prog.callsOk`), and today it is not: each file's export numbers
  variables in its own name table, and adds every data symbol of its own file to every
  signature (I30's implicit `borrow ℓ_sym` clauses). Proposal: (1) export each signature in a
  canonical form, its parameters numbered 0.. in order, then its `out` variables, then the
  rest of the function's variables (the record renumbered consistently); (2) a signature lists
  only the data symbols it uses (its own clauses' and, transitively, its callees'), named by
  symbol, not by file-local variable; (3) `link --prove` writes one Lean module for the linked
  image with every file's functions and proves `Prog.check code [] prog` over all of them.
  Cost: export-side only (untrusted); the Lean checker re-checks everything as now. Without it
  the ledger says `proved` only within a file whose callees are all in the same file.
  **T (2026-11-24), Lean side:** no Lean change needed. `Prog.callsOk` keeps comparing
  signatures by `=` (the trusted check stays syntactic and simple); canonical numbering and
  per-signature data symbols are the export's job, which is untrusted. Data symbols that a
  signature uses as parameters fixed by `ℓ_sym = address` in `pre` are already instantiated at
  calls (`Fn.pinned`), so (2) works with the Lean call rule as it is.
