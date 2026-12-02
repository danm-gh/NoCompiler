# Functional equivalence of two functions (the relational checker)

The type checker proves one function safe (`Meets`: it terminates, faults never, touches only
its capabilities and stack, returns as its signature says). The relational checker proves that
two functions — an original and a rewrite of it (an optimisation by a compiler, a superoptimiser,
an LLM, a hand) — compute the same thing. Both are about the decoded machine code; neither
trusts the assembler, the compiler or whoever wrote the rewrite.

Lean: `lean/NoCompiler/Rel/`. Tests: `lean/RelTests/`. Driver: `nocompiler equiv prove`.
Examples: `examples/rel/`.

## What is proved

Trusted, to read: `Rel/Spec.lean` (next to the machine model and `Spec.lean`).

```lean
-- a finished run of the code image c inside the region D, from s to the first state outside D
inductive Run (c : Code) (D : Dom) : State → State → Prop

-- what the caller of a call entered in s0 can tell apart
def Obs.Eq (o : Obs) (s0 sL sR : State) : Prop :=
  sL.pc = sR.pc ∧ sL.exit = sR.exit ∧ sL.trace = sR.trace ∧
    (∀ r ∈ o.outs, sL.reg r = sR.reg r) ∧
    (∀ x, ¬ (Spec.stackRegion s0 o.zone).mem x → sL.mem x = sR.mem x)

def PartialEquiv cL DL eL cR DR eR pre o : Prop :=
  ∀ s sL sR, s.pc = eL → RelEntry DL DR s → pre s →
    Run cL DL s sL → Run cR DR (s.setPc eR) sR → o.Eq s sL sR
```

The two functions start in the same machine state (same registers, same memory; only the pc
differs): that is what replacing one function by the other at a call means. The observation is
the result registers `outs` (e.g. `a0`) and every byte of memory except the `zone` bytes below
the entry `sp` (the callees' dead stack frames). Registers not in `outs`, the stack below `sp`,
and the number of instructions are free to differ.

Theorems (axioms `propext`, `Classical.choice`, `Quot.sound` only):

* `Rel.check_sound : check cL DL eL cR DR eR X = true → PartialEquiv cL DL eL cR DR eR X.Pre X.obs`
* `Rel.equiv_of_meets`: with `VerifiedImg` (e.g. `Meets`) of both functions, both runs exist and
  terminate, both meet their specifications, and all finished runs are observably equal.
* `Rel.equiv_of_sig`: the same from the two signatures, with the certificate's entry facts
  discharged from the signatures (`sigPreOk2 σL σR X.pre = true`, decided by the kernel: each fact
  entailed by one of them, both holding of the same entry state): the
  relational theorem then has no hypothesis beyond the type checker's entry conditions.

* `Rel.check_soundU`: the general form. A certificate's cuts may carry *unary facts*
  (`Cut.uniL`/`uniR`, below), which the relational checker assumes at the start of the cut's
  segment; the theorem's precondition is then `X.Pre s ∧ X.Uni … s`: the facts hold of every
  state at the cut that the run from `s` reaches. `check_sound` is the case without them.
* `Rel.equiv_of_typed` (`Rel/Point.lean`): for two functions the type checker accepts (no calls),
  `X.Uni` is discharged from the types at the cut points (`uniOkWith fL fR X = true`, decided by
  the kernel), so the total equivalence again has only the two signatures' entry conditions as
  hypotheses.
* `Rel.equiv_of_sig_left`, `Rel.equiv_of_typed_left`: when the right signature asks no more than
  the left one (`sigWeaker σL σR = true`: its in-registers are among the left's, the same
  capabilities, no larger stack, its constraint entailed by the left's; `sigWeaker_sound`), the
  equivalence holds on *every* input of the left function, only the left signature assumed: a
  rewrite cannot be proved equivalent by silently demanding more of its caller.

Partial equivalence plus the unary `Meets` is total equivalence: the relational checker never
reasons about termination or memory safety, the type checker already did. The
observation includes the process exit and the trace (`Obs.Eq`), so a run that ends the process
is equivalent only to one that ends it the same way; callee-saved registers are not compared by
`Obs`, but both `Meets` restore them (`Spec.Done`).

## Reusing the type checker's types (`Rel/Point.lean`)

The type checker proves more than the entry and exit conditions: at every instruction `k` the
state satisfies the type `tyAt k` (the soundness proof's invariant `Inv`: registers are
`int(e)` over index variables, the constraints on them, the capabilities held, valid and
separated). The relational checker uses that, without changing the type checker:

* `reach_inv`: every state that a run from an admitted entry reaches (`Steps`: steps inside the
  region) at point `k` satisfies `Inv` of `tyAt k`. It reuses the per-instruction part of the
  soundness proof, `Fn.runStep`, which is generic in what a run must establish (`Runner`), with a
  runner whose judgment is "every later state at a point satisfies its type"
  (`Runner.points`), by the same well-founded induction on the loops' ranks as `Fn.run`.
* `styEntails side f S t`: the type `S` entails `t`, a condition over the entry registers
  (`var r`) and the registers at the point (`hv side r`), by the Presburger procedure; its
  hypotheses (`styHyps`, sound by `styHyps_holds`): the type's constraints, `r ≡ e (mod 2^64)` for
  each typed register, the entry registers of the function's register variables (protected, so
  equal to their entry values), each byte capability's bounds, and that a writable capability
  misses every other one (`bytes_disjoint`, from `Inv.sep`). The index variables are existential:
  the encoding takes them as further integer variables, as `sigEntails` does for a signature.
* `Cut.uniL`/`uniR` are such facts. The checker adds them (registers at the cut replaced by the
  cut state's terms, `substHv`) to the path at the start of the cut's segment; they are not
  proved inductive. The relational soundness proof carries, along the segments, that each state
  is reached from the entry (`Steps`, returned by `explore_sound`), which is what `Cert.Uni`
  needs; `Ctx.regs` keeps that `var r` is the entry register throughout.

The entry signature's capabilities are separated the same way (`sigSepH` in `sigHyps`, from
`Separated`): a load reads through a store to another capability's bytes (`disjP`) once the
inference adds the disjointness fact (`sigCapSeps`).

Inference (`Rel/InferTyped.lean`, untrusted): at each cut point, the candidates are the least
power-of-two bound of each typed register, the unsigned order between typed registers and entry
registers, and, for the capabilities, that their bytes do not wrap and that a writable one
misses the others; those the type entails are kept, and `minimize` drops what the check does not
need.

## Block-level certificates (`Rel/Refine.lean`, untrusted)

A segment is checked path by path, so a segment with `n` successive branches costs `2^n` paths.
`refineCert` splits an accepted certificate's segments into product nodes, one per basic block of
one side: from a cut, the left side one block and the right side one instruction (so no later
node of the segment sits at the cut's pair of points), then the left side block by block while
the right one waits (`stepR := false`), then the right side block by block while the left one
waits at its end (`stepL := false`, or `retL` when it has returned: the right side then runs to
its end). A node's invariant is the merge of the states that reach it: equal values as they are,
differing ones as conditionals on the literals that separate their paths, the literals common to
all as facts; the values of the segment's start are kept by ghost variables (`carry`). The
kernel then checks one block per edge. The default pipeline (`pickCert`) tries the split first
when the two functions have six conditional branches or more (counted, not explored: counting
the paths would itself be exponential), and the certificate as it is otherwise or if the split
does not check; `inferBlocks` (the Lean inference) uses it when a segment has more than 8 paths.

`examples/rel/diamonds_l.s ~ diamonds_r.s` and its smaller and larger versions (`n` if/else in a row
against the same without branches), `nocompiler equiv prove … --prove`, wall clock:

| n (paths 2^n) | block-level | path-level |
|---|---|---|
| 8 | 1.3 s | 2.3 s |
| 12 | 1.3 s | over 60 s |
| 16 | 1.8 s | – |
| 20 | 2.3 s | – |

Houdini (dropping facts that are not inductive) still explores a segment path by path: a loop
whose body has many branches is the case this does not yet cover.

| chain of `n` if-diamonds vs branchless (`slt`, `sub`) | kernel, paths | kernel, blocks |
|---|---|---|
| n = 4 | 1.3 s, 0.7 GB | 2.5 s, 0.9 GB (13 nodes) |
| n = 8 | 31.4 s, 6.1 GB | 8.1 s, 2.0 GB (25 nodes) |

## How the checker works

`Rel/Check.lean`, sound by `Rel/Sound.lean`.

**Symbolic values** (`Rel/Term.lean`). A term language for words, conditions and memories, built
from the machine's own operations (`rop`, `rwop`, `ld`, `st`, `br`, …), so a symbolic step
(`symStep`, `Rel/Exec.lean`) builds exactly the operation an instruction performs.
`Rel/SoundStep.lean` proves each step represents the machine step.

**Normal forms** (`Rel/Norm.lean`, proved value-preserving in `Rel/NormSound.lean`). The checker
compares terms syntactically after normalisation, so the normal form carries the reasoning:

* linear forms `c + Σ k·a` modulo 2^64 for `add`, `sub`, `addi`, multiplication by constants,
  `slli`, `sll` by constants, `sh1add`–`sh3add` (any instruction sequence computing the same
  degree-one polynomial gets the same form);
* congruence for everything else: operands normalised, commutative operands sorted, constants
  folded, identities of `and`/`or`/`xor`/shifts, `addw`/`subw`/`addiw` as the sign extension
  of the 64-bit form, inner sign extensions and 32-bit masks removed (only the low 32 bits count);
* comparisons: `slt`/`sltu` are `1`/`0` of a condition; `=` is `x − y = 0` sign-normalised,
  `≠`/`≥`/`≥ᵤ` are negations, `<ᵤ 1` is `= 0`, a 0/1 flag compared with constants is the
  condition itself (so `slt t, a, b; bnez t` is `blt a, b`);
* `min`/`max` (Zbb) are conditionals `ite`, so they meet the branches that compute them;
* loads through stores: a store at a constant distance from the load either contains its bytes
  (the value is the stored word shifted and extended) or misses them.

**Equality of results** (`eqUnder`). Two terms are equal under a path when their normal forms
are; or, once the path simplifies them (`simpP`: conditionals it decides are resolved, and a load
reads through a store whose address is not at a constant distance when the path shows the two
byte ranges disjoint — one ends, without wrapping, before the other starts: `disjP`), they are; or when the decision procedure proves
the equality; or, by cases on the condition of a remaining conditional, in both cases (so a branch
on `lo ≤ x ∧ x ≤ hi` meets `min x hi`).

**Memory equality** (`memEq`). Two memories are equal when they have the same base and every byte
any store of either side wrote reads back the same on both (stores in the zone excepted at the
return). This is per byte, so `sd` matches two `sw`s.

**Conditions** (`Rel/Arith.lean`). A branch's condition is decided by the path (the conditions
taken so far), syntactically or by arithmetic: the literals become Presburger constraints over
the integers (each word atom `a` is `a.toNat ∈ [0, 2^64)`, an operand `c + Σ k·a` the integer
`c + Σ k·X_a` with `c` and `k` taken signed — `−8`, not `2^64 − 8`, congruent modulo 2^64 and
small enough for the search —, `x = y` is `2^64 ∣ E_x − E_y`, `<ᵤ` and `<` go through variables for `toNat` and
`toInt`), refuted by the type checker's procedure (`Typed.Query.decide`, checked certificates).
Before Presburger, equalities alone are decided by linear algebra modulo 2^64 (`decLin`): a
condition `x = y` holds when `x − y` is a combination of the path's equalities, and fails when with
them it gives one of the path's disequalities; the coefficients are searched (Gaussian elimination
over ℤ/2^64) and the combination is checked by normal forms. The integer encoding also knows what
an atom's form says: `sext32 u` is the low 32 bits of `u` as a signed value, `u & (2^k − 1)` is
`u mod 2^k`. A fact may be a disjunction, written `ite c true d` (`c ∨ d`): it is encoded as a
disjunction of constraints, which the Presburger procedure splits. Undecided branches fork.

**Product program** (`checkSeg`). From the entry, the left side runs first, every path to a
return or a cut point; then, for each of them, the right side under the left path's conditions.
Paired path ends must both return (results and memory compared) or both stop at the two points
of one cut (its invariant established). From every cut the same is done again. A loop is cut,
so every segment is finite; `explore` has fuel for the rest.

**Cuts** (`Cut`). A pair of program points, the visit that ends a segment on each side (`kL`,
`kR`: 2 for a loop unrolled twice), and the relational invariant: register `r` of the left side
holds the term `e` (over the entry registers `var 0..31` and the cut's variables `var ≥ 32`), same
for the right, facts (conditions) hold, and memory: there is one common memory `mvar mem`, and each
side's memory is it with that side's stack slots stored (`slotsL`/`slotsR`: address, width,
value). The common memory is taken from the left side at the end of a segment, or from the right
(`baseR`, for the side that keeps nothing on the stack). So `-O0` code, which keeps its loop
variables in stack slots, can be related to code that keeps them in registers. Each cut variable
is pinned by a register or a slot written as exactly `var v`.

What it does not do (the checker rejects): system calls, indirect jumps other than the return
through the entry `ra`, jumps out of the function (calls into code outside the region; calls
whose callee lies inside the region are executed through), loads overlapping a store partially
or at a symbolic distance from it (it keeps the load as a term over the memory then, equal only
to the same term).

**What the kernel runs.** A proof is `decide +kernel` of `check … = true`: the kernel evaluates
the checker, nothing else; no `omega` or other tactic runs per instance (they are used once, in
the general lemmas of `Rel/*Sound*.lean`, `Rel/Arith.lean`). The Presburger search is not run by
the kernel either: a certificate carries a table (`Cert.table`) of the refutations its check
performs, each with its cutting-plane certificates, found beforehand by the untrusted search
(`Rel.withTable`); the kernel checks them (`Query.check`, `refutesT`), and with `search := false`
a refutation missing from the table simply fails. The equalities modulo 2^64 (`decLin`) work the
same way: Gaussian elimination proposes coefficients, the kernel checks the combination by normal
forms.

What keeps the kernel's work small (each of these was a proof that ran out of memory):

* *Each table entry is its own theorem.* The kernel's reduction cache lives as long as one
  declaration, so checking every cutting-plane certificate inside `decide +kernel` of the check
  accumulated (≈ 0.2 GB per certificate). `relcheck` writes each entry as `ref_i`, proves
  `tab_i : (refuteQuery ref_i.1).check ref_i.2 = true` one by one, and the check itself
  (`checkV`, sound by `checkV_soundU` given `TableOk`) only looks entries up (`refutesV`).
* *Minimal refutations.* An entry may refute a subset of a query's literals (`refutesT`,
  `refutesV`: then all of them are contradictory); `withTable` shrinks each recorded refutation to
  a minimal core (`shrinkRef`), so the kernel checks small queries.
* *Hypotheses by subsets.* A query first leaves out the path's disjunctive literals, then adds
  one at a time, then all (`hypSets`): each disjunction multiplies the branches of a refutation.
* *Cases outside the arithmetic.* Disjointness of two byte ranges (`disjP`) is a disjunction of
  conjunctions; instead of one query for its negation (dozens of branches), `provesCases` proves
  one conjunction literal by literal, splitting a conditional literal of the path into its two
  cases when needed.

On `sum ~ sum_spill` these took the kernel proof from more than 24 GB (killed) to 72 s.

## Certificates without writing them: `nocompiler-rel` (Rust, untrusted)

When no certificate is given, `crates/nocompiler-rel` proposes one, like the Rust side of the type
checker infers what the Lean checker then verifies:

1. Both functions run, concretely, from the same random entry states (`emu.rs`, an interpreter
   of the profile; memory is lazy: a byte never written reads as a fixed pseudo-random function
   of its address, so any pointer can be followed and both sides see the same memory). An
   argument is a small count, a value below 200 or a buffer address; the return address is a
   random address that is no code of either function. Runs where the two results (or the
   memories, outside the zone) differ are dropped; the first one is reported, as a
   counterexample (`# differs on a0=… a1=…: left … right …`), when no certificate results.
2. Cut points: the loop heads (targets of backward branches), then the other block leaders of
   each loop body, at the ratios 1:1, 2:1, 1:2; a pair is kept when every run reaches it equally
   often on both sides.
3. At the paired visits, each register and each stack slot written in the zone (aligned 8-, 4-,
   1-byte pieces below the entry `sp`) is written as an affine combination, modulo 2^64, of the
   entry registers and the cut's variables (Gaussian elimination over ℤ/2^64, `linalg.rs`, each
   solution checked on every sample); one that is none becomes a variable, the counters (odd
   per-visit change) first.
4. Candidate facts: each variable nonzero, its unsigned order with the arguments and the other
   variables, kept when true in every sample.

`nocompiler equiv prove` then has one Lean run decide: `pickCert` adds the signatures' entry facts to each
candidate, drops the facts that are not inductive (Houdini, `Rel/Infer.lean`), and takes the
first the checker accepts (again with the types' unary facts at the cuts if none does); the proof
module states its theorems about that certificate (`@[irreducible] def cert := (pickCert …).1`)
and proves them natively. Only if that fails does a second run report the reasons.

| pair (proofs included, wall clock) | Lean inference | Rust inference |
|---|---|---|
| 28 pairs of clang -O1/-O2/-Os/-O3 (sum, dot, fill, absdiff, clamp, sel, mul3add) | – | 0.7–1.6 s each |
| sum ~ sum_endptr (typed, total) | 3.2 s | 2.3 s |
| sum ~ sum_spill (stack slot) | 22.5 s | 3.7 s |
| alias_l ~ alias_r | 2.4 s | 1.7 s |
| copysum_l ~ copysum_r | 80 s (before the fixes: out of memory) | 5.5 s |
| sumalign_l ~ sumalign_r (alignment from `8 ∣ ρ`) | rejected | accepted, total |
| sum ~ sum_wrong | rejected | rejected with a counterexample, 2.2 s |

## The Lean inference (`Rel/Infer.lean`, untrusted, `--infer lean`)

`Rel.infer` proposes a certificate; `check` decides. Nothing here is trusted.

1. Cut points: per loop (backward jump), the block leaders from its head to its back edge, the
   head first; pairs of choices are tried in order (a loop tested at the top and the same loop
   rotated to test at the bottom are aligned at the body, not at the heads).
2. Samples: both sides' symbolic states at the heads, at the first arrival and after three more
   iterations (explored the way the checker explores).
3. Registers and stack slots (the zone stores of each side): a left one equal in all samples is that term. The others are affine
   combinations of each other or variables: their samples' linear forms are solved modulo 2^64
   (Gaussian elimination over ℤ/2^64, pivots of least 2-adic valuation, constants allowed to be
   any term of the entry values). A right register is constant, an affine combination of the left
   variables, or its own variable.
4. Facts, Houdini style: candidates (each variable nonzero, unsigned comparisons with the other
   variables and the arguments the entry facts mention), repeatedly dropping those some arrival
   does not establish.
5. Entry facts from the typed sides (`sigBounds` of each signature), each kept only if the signature entails it
   (`sigEntails`): per argument register, the least power-of-two bound (e.g. `n ≤ 2^61` for
   `borrow ρ ↦ bytes[8n]`, and the strict `n < 2^61` when the function has a stack, which the
   buffer must miss); `sp ≥ stack`; per unguarded byte capability, that its last byte does not
   wrap and that it misses the stack (`len = 0 ∨ base + len − 1 < sp − stack ∨ sp ≤ base`, from
   the signature's meaning: no capability meets the stack region, `sep_of_disjoint`). The
   encoding of the signature always has `sp` as an atom, so these facts are decided with it. The last is what lets a load
   from the buffer read through the function's own stack stores (`disjP`).
6. Alignments 1:1, 2:1, 1:2; the first certificate the checker accepts is minimised (entries
   and facts it does not need are dropped) and given its table of refutation certificates.

`Rel.explain` says why a certificate is rejected (which segment, which pair of path ends,
which registers or facts).

**Entry facts from samples.** `nocompiler-rel infer` adds entry facts about the buffers the sample
runs touched (`a0 <u a0 + L`, disjointness), with the lengths it saw. For an untyped pair they
are the theorem's stated precondition. A typed pair's precondition must follow from the
signatures (`sigPreOk2`), so relcheck passes `--no-buffer-facts` there and uses the signatures'
bounds instead.

## Certificates are annotations: the rewriter writes them

A certificate is the relational counterpart of the type annotations of `docs/typed`: which points
of the two functions correspond, and what holds between their states there. Given it, the check
is local and decidable, like a type check (seconds); finding it is inference (minutes at worst,
and fallible). So the intended path is that whoever produces the rewrite (an optimising pass, a
superoptimiser, a language model, a person) emits the certificate with it, and the checker only
verifies; inference is the fallback.

The certificate is not trusted: a wrong one is rejected, never accepted.

```
# examples/rel/copysum.rel: copysum_l ~ copysum_r
cut L .LBB0_1 R .LBB0_1         # program points by label (or label+offset, or 0x… address)
  vars k sum                    # the cut's variables
  L a0 = a0 + 8*a2 - 8*k        # left a0 at the cut; a0 alone is its entry value
  L a1 = a1 + 8*a2 - 8*k
  L a2 = k
  L a3 = sum
  L free a4                     # registers whose value does not matter here
  R a0 = a0 + 8*a2 - 8*k        # every register not given keeps its entry value (checked)
  R a1 = a1 + 8*a2 - 8*k
  R a2 = k
  R a3 = sum
  R free a4 a5
  fact k != 0                   # proved on arrival, assumed after
  fact k <=u a2
```

```sh
nocompiler equiv prove examples/rel/copysum_l.s examples/rel/copysum_r.s \
    --cert examples/rel/copysum.rel --prove          # total equivalence, about 3 s
```

The driver adds the signatures' entry facts to `pre` and to every cut (they speak of the entry
values only, so they hold everywhere and are proved on arrival like any fact), so the separation
of `d` and `s` need not be written. `pre` lines are facts of every cut too. Other lines: `slot`
(a stack slot's value), `uni` (a unary fact from the type at the point), `k 2 1` (an unrolled
loop's visits), `flags`. `nocompiler equiv cert` (`src/relcert.rs`) converts it to and
from the Lean `Cert` terms.

On a rejection the reasons come back in the same notation, e.g.

```
cut .LBB0_1~.LBB0_1: left end return, right end return: differing result registers [10];
  x10: left v201 + ld(M1, a1 + 8*a2 - 8*v200)
       right v201 + ld(st8(M1, a0 + 8*a2 - 8*v200, …), a1 + 8*a2 - 8*v200); path [...]
```

(here without `fact k <=u a2`: the right side's reload is not seen to miss its own store, as the
ranges might wrap), and `cert.txt` (the JSON's `cert_text`) holds the certificate tried, the
inferred one when none was given: the starting point to edit.

## Straight-line code: the shared graph (`Rel/Dag.lean`, `nocompiler-rel check`)

Loop-free pairs (Fiat-Crypto field arithmetic, hand-scheduled variants of it) need no cut points:
both sides run symbolically into one graph, and equal values become the same node.

* **Lean** (`Rel/Dag.lean`, `Rel/DagSound.lean`): `dagCheck` builds linear forms modulo 2^64 over a
  shared table of operations (products, shifts, bit operations, loads), with the carry of an
  addition (`sltu`) as an atom, and loads resolved through stores at disjoint addresses.
  `dag_sound`: `dagCheck … C = true` gives `PartialEquiv … (RegionsOk C.regions) ⟨outs, zone⟩`,
  meaning any two finished runs from the same entry state, where the declared regions are
  disjoint, agree on the outputs and on memory outside the stack zone (standard axioms only).
  `nocompiler equiv prove` takes this path for straight-line pairs: untyped ones always, typed ones with
  `--dag` or when both have more than 64 instructions (`--no-dag` skips it). The regions are
  the left signature's byte capabilities (below), or `--region REG:OFF:LEN` as an override. Fiat `mul25519`, `sq25519` and `mulp256`, clang `-O3` against
  `-mtune=sifive-7-series`, are proved in about 1 s each.
* **Rust** (`nocompiler-rel check`, untrusted, for verdicts in milliseconds while rewriting):
  the same graph, plus three things the Lean checker does not have yet.
  1. **Normal forms for bit-split arithmetic.** With bounds on the input words (from the
     signature, `--sig`, below; `--bound HEX` bounds every 8-byte input word instead):
     * `(Σ t) >> k` splits into `Σ (t >> k) + (Σ (t mod 2^k)) >> k − 2^(64−k)·ovf{t}`, and
       `(Σ t) mod 2^k` into `(Σ (t mod 2^k)) mod 2^k`. This is the column split of
       `split_div`/`split_mod`, so a 128-bit accumulator shifted by 51 (`(hi << 13) | (lo >> 51)`)
       and the per-product form meet.
     * A low part of a sum inside such a sum is folded back:
       `(c·(S mod 2^k) + R) >> k = (c·S + R) >> k − c·(S >> k)`. This is what makes a carry
       chain split early (`(A + b) >> 51 = (A >> 51) + ((A mod 2^51) + b) >> 51`) meet the
       compiler's.
     * `or` of disjoint bits becomes `+`.
     * Bound folds: `x >> k = 0` when `x < 2^k`, `x & m = x` when `x ≤ m`, and no overflow
       atom when the words cannot carry.

     `REL_NO_NORMAL=1` turns these off.
  2. **SMT sweeping.** Random simulation (48 samples, inputs within the bound) proposes pairs
     of equal values. A solver proves them over the part where their cones differ, with the
     values both cones share abstract and the earlier merges as assumptions. Products are 128-bit
     variables, and `mul`/`mulhu` are slices of them. Pairs are tried in rounds with growing
     timeouts (`REL_SMT_MAX`, default 16 s); an undecided pair is retried after more merges.
     The solvers are z3 and Bitwuzla, raced on each query (`src/smt.rs`): the first `sat` or
     `unsat` wins. Bitwuzla is a binary, from `REL_BITWUZLA` or PATH, and z3 comes from
     `REL_Z3_BIN` or PATH; without Bitwuzla, z3 answers alone. `nocompiler-rel solvers` prints
     the ones found. `REL_Z3` (a z3-style command line) overrides the race. The solvers are
     untrusted, like the rest of the checker.

     If the outputs already differ on a sample, the verdict is "not shown equal" at once, with
     that sample.
  3. **Rewrite lemmas** (`--lemmas FILE.lem`), below.

  Debugging: `REL_DEBUG=1` (merged, refuted and undecided pairs), `REL_DEBUG_DIFF=1` (where two
  outputs differ, descending into the operands), `REL_SMT_DUMP=DIR`.

### The normalizing Lean checker (`Rel/DagN.lean`)

`dagCheckN` brings the normal forms and the rules into Lean:

* **Bounds.** Table entries carry claimed bounds, re-checked by `wfTabN`; `bounds_hold` proves
  them under `InputsOk`, the input ranges from the signature.
* **Carries** are overflow atoms over sorted word multisets.
* **Normalizers** for `srl`, `and` and `or` (column split, folding a low part back, the disjoint
  `or`, bound folds), with fuel.
* **Rules** come from the certificate: `Rule`, `Pat`, and `Rule.Valid`
  (`nocompiler-rel lemmas FILE --lean-rules` prints them).

The theorem (`Rel/DagNRun.lean`):

```lean
theorem dagN_sound (hrules : ∀ r ∈ C.rules, r.Valid) (h : dagCheckN cL DL eL cR DR eR C = true) :
    PartialEquiv cL DL eL cR DR eR (PreN C) ⟨C.outs, C.zone⟩
```

`PreN C` is `RegionsOk C.regions ∧ InputsOk C.inputs`: the declared regions are pairwise
disjoint and the declared input words are within their bounds. The proof:

* `Rel/DagNSound.lean`: bounds, atoms, overflow atoms and carries, rule matching;
* `Rel/DagNNorm.lean`: the normalizers, by one induction on fuel (`norm_ok`);
* `Rel/DagNRun.lean`: loads, steps, runs, and the memory outside the stack, as in
  `Rel/DagSound.lean`.

`nocompiler equiv prove … --lemmas FILE.lem` runs it when the plain DAG checker fails. When every rule's
lemma has a Lean proof (`(proof lean FILE THEOREM)`), the generated module proves `rules_valid`
from those proofs and states

```lean
theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR (PreN C) ⟨C.outs, C.zone⟩ :=
  dagN_sound rules_valid dagN_ok
```

and relcheck reports `"verdict": "accept"`. Its axioms are the standard ones, the
`native_decide` of `dagN_ok`, and those of the lemma proofs (`bv_decide` for `srl_shl13`).
If some lemma has no Lean proof, the verdict is `"accept (checker)"` (no theorem).
Proved this way: sh13, fast, s1, s2, r_p670 and r_x60 against `-O3`, and sh13 against u74
(about 12 s each, mostly Lean start-up). The broken variants are rejected.

### The precondition from the signature

The precondition of a straight-line check is the left function's `#:` signature, the one the
memory-safety checker reads (`docs/typed/syntax.md`). No new syntax is needed. Buffers are byte
capabilities, and the range of each input word is a field `{k: int(f)}` with `0 ≤ f ≤ M` (or
`f < N`) among the entry `where` facts:

```
#: fn mul25519 [o, a, b, x0, x1, x2, x3, x4, y0, y1, y2, y3, y4]
#:   in     a0: int(o), a1: int(a), a2: int(b)
#:   borrow o ↦ bytes[40] rw
#:   borrow a ↦ bytes[40] ro {0: int(x0), 8: int(x1), 16: int(x2), 24: int(x3), 32: int(x4)}
#:   borrow b ↦ bytes[40] ro {0: int(y0), 8: int(y1), 16: int(y2), 24: int(y3), 32: int(y4)}
#:   where  8 ∣ o, 8 ∣ a, 8 ∣ b,
#:          0 ≤ x0 ≤ 0x1a666666666664, …, 0 ≤ y4 ≤ 0x1a666666666664
#:   stack  80
#:   frame  80 slots 0, 8, 16, 24, 32, 40, 48, 56, 64, 72
```

Since `int(f)` is the word modulo 2^64 and `0 ≤ f ≤ M < 2^64`, the word *is* `f` and is at most
`M`. `nocompiler-rel check --sig FILE.s[:FN]` (and `nocompiler-rel sig FILE.s[:FN]`, which
prints JSON for `nocompiler equiv prove`) reads off:

* **Regions.** A capability `p ↦ bytes[n]` whose base is an `in` register's `int(p)` (plus a
  constant) is a region of that register.
* **Separation, as the signature's meaning states it.** Two accesses through different
  registers miss each other when both lie inside capabilities and one of them is writable, or
  when one is below the entry `sp` and the other inside a capability. Without a signature, the
  Rust checker takes any two base registers to be disjoint.
* **Input ranges.** The bound of the word at `register + offset + k` for each field with such
  facts. They feed the bounds analysis, the normal forms' bound folds and the sampling.

The memory-safety checker accepts these signatures as they are: the ranges are entry facts,
which it assumes and never claims to prove. All the `mul25519` variants in `examples/rel/fiat/`
are accepted by it.

Not yet done:
* **P-256.** The memory-safety checker rejects `mulp256` with "arithmetic overflow in an index
  expression", a limit of its index arithmetic on the code's `slli …, 32`, not of the signature.
* **Aliased inputs.** The Lean DAG checker's `RegionsOk` takes the regions pairwise disjoint,
  so `nocompiler equiv prove` warns (`regions_note`) when two read-only inputs could alias: the signature
  allows that, the theorem does not cover it.

### Writing a lemma

When the solver cannot show a fact the graph needs (typically one about products of shifted
operands), state it as a rewrite lemma:

```
(lemma mulhu_pre13
  (vars x y)
  (when (< x 2^58) (< y 2^57))
  (lhs (mulhu (* 64 x) (* 128 y)))
  (rhs (+ (* 8192 (mulhu x y)) (srl (mul x y) 51))))

(lemma mul_pre13
  (vars x y)
  (lhs (mul (* 64 x) (* 128 y)))
  (rhs (* 8192 (mul x y)))
  (proof lean preshift13.lean mul_pre13))
```

* **Expressions:** variables; numbers (`2^k` and `0x…` allowed); `(+ e …)`, `(- e e)`,
  `(* K e)` (a constant factor), `(shl e K)`, `(srl e K)`, `(sra e K)`; and
  `mul mulhu mulh and or xor` of two operands.
* **Left side:** must be an operation. When the checker is about to build that operation, and
  its operands match (`(* K v)` matches a value that `K` divides exactly, and commutative
  operations match either way) and the bounds analysis shows every `(< v N)`, it builds the
  right side instead. Matching is untrusted: only the lemma's validity matters to the verdict.
* **Who vouches for it**, printed per lemma used:
  * `proved by SMT`: checked at load time over the bit-vectors.
  * `proved in Lean: THM`: the lemma names a proof (`(proof lean FILE THEOREM)`, FILE relative
    to the lemma file), and `--lean-check` had Lean check it. Lean must accept the
    `theorem RelLemma.NAME : ∀ (x y : BitVec 64), x.toNat < N → … → lhs = rhs := @THEOREM` check,
    with `mulhu` as the machine's `mulhUU`, and the proof's axioms are printed. A `sorry`, an
    error, or a different statement rejects it.
  * `ASSUMED`: nobody vouches yet. The tool prints the Lean statement with a `sorry` slot, to
    prove (by `bv_decide`, `omega`, or by hand) and name in the file.

  `nocompiler-rel lemmas FILE.lem [--lean-check] [--emit-lean OUT.lean]` checks a lemma file on
  its own.

* **In the Lean theorem** (`nocompiler equiv prove … --lemmas FILE.lem`), every rule needs a Lean proof.
  For each lemma, in order:
  1. The proof it names, `(proof lean FILE THEOREM)`.
  2. Otherwise relcheck tries `bv_decide` (with `mulhUU` unfolded), then `omega` (as `bv_omega`,
     on the statement moved to natural numbers). Each attempt is its own Lean job, capped at
     `REL_MEM` (8G) and `REL_LEMMA_SECS` seconds (default 300). A proof is accepted only if it
     has no error and no `sorry`, and its axioms are the standard ones plus `bv_decide`'s.
  3. Otherwise relcheck writes `NAME.slots.lean` in its run directory (`--keep DIR` keeps it).
     That file holds one `theorem NAME : … := by sorry` per open lemma, with the reasons each
     tactic failed.

  `"lemma_proofs"` in the result says which of these proved each lemma.
  * If every lemma has a proof, the result is `"verdict": "accept"`: the pair is a theorem.
  * If some lemma is open, the result is `"accept (checker)"` and `"lemma_slots"` names the slot
    file. To turn it into a theorem: fill the slots (by hand or with a language model), put the
    file next to the lemma file, and name the proofs with `(proof lean NAME.slots.lean NAME)`.

`examples/rel/lemmas/preshift13.lem` (with `preshift13.lean`) holds the lemmas for 51-bit-radix
code that pre-shifts its inputs (`x·2^6`, `y·2^7`) so that the high word of each product is
already `product >> 51`.

### The Fiat-Crypto regression set

`crates/nocompiler-rel/tests/fiat.sh` checks hand-optimized `mul25519` variants
(`examples/rel/fiat/`) against clang `-O3`. The precondition (buffers, limbs at most
`0x1a666666666664`) comes from the left file's signature, with no `--bound`/`--region` flags.
`nocompiler equiv prove examples/rel/fiat/w25519.O3.s:mul25519 examples/rel/fiat/w25519.u74.s:mul25519 --outs ''`
proves the u74-tuned pair in Lean with the regions and zone from the signatures (Lean run 0.8 s).
With `--lemmas examples/rel/lemmas/preshift13.lem`, sh13, fast, s1, s2, r_p670 and r_x60 are
proved against `-O3` the same way, through `dagN_sound` (Lean run about 1 s each), and so are
sh13_rp550, s2_rp550 and s2_rp670. P-256 `p1` is proved against `wp256.O3` with
`dag_sound` from signature-stripped copies, with `--zone 96 --region a0:0:32 --region a1:0:32
--region a2:0:32`: the memory-safety checker rejects the P-256 signatures, and relcheck would run
it on signed files. `FIAT_LEAN=1 fiat.sh` runs these theorem cases.

| variant | what changed | verdict (Rust) |
|---|---|---|
| `w25519.u74.s` | `-mtune=sifive-7-series` | equal, 0.01 s |
| `h1.s` | callee-saved restores moved up | equal, 0.01 s |
| `fast.s`, `f1.s` | carry chain split off the 128-bit shifts (`fast25519.c`), restores moved | equal, 0.01 s, no SMT |
| `sh13.s` | pre-shifted operands, no 128-bit carries (197 instructions against 215) | equal, 0.2 s, 3 lemmas (all proved in Lean) |
| `s1.s` | sh13, each callee-saved restore right after its register's last use | equal, 0.2 s, 3 lemmas |
| `s2.s` | sh13, `19b·2^7` by sh3add/sh1add/slli instead of multiplications | equal, 0.2 s, 3 lemmas |
| `r_p670.s`, `r_x60.s` | sh13 rescheduled and register-allocated for P670 / X60 | equal, 0.2 s, 3 lemmas |
| `sh13_rp550.s`, `s2_rp550.s`, `s2_rp670.s` | sh13 / s2 rescheduled with the P550 / P670 latencies | equal, 0.2 s, 3 lemmas |
| `p1.s` | P-256 `mulp256`, restores moved | equal, 0.01 s; Lean theorem via `--region` (below) |
| `bad1.s`, `bad2.s`, `w25519.bad.s` | broken on purpose | rejected |
| `bad_f1.s` | a reload of a spilled operand scheduled after its use | rejected, 0.01 s |

## Forward branches: symbolic execution and `bv_decide` (`Rel/BvEquiv.lean`, `--bv`)

For small loop-free functions with branches (TFLite Micro's requantization, libfixmath's
`fix16_mul`), relcheck can prove the pair without a certificate:

```
nocompiler equiv prove LEFT.s:FN RIGHT.s:FN --outs a0 --bv --sext a0,a1,a2 --range a2:-31:31
```

* **Exploration.** Each side is explored with the sound symbolic explorer (`explore`, as in
  `examples/rel/tflm/rdpot_Proof.lean`). `exploreOut` keeps, per finished path, the terms of
  the observed registers and the path condition. It fails unless every path returns with the
  entry memory, i.e. no stores.
  * Backward jumps are fine as long as they don't close a cycle (`explore` has fuel and no cut
    points).
  * The Rust checker likewise refuses only a pc revisited on the current path.
* **Theorem.** `bv_equiv`: if the two summaries are `SL`/`SR` (`native_decide` of `exploreOut`)
  and `PairsAgree pre SL SR` holds, then the pair is partially equivalent (results `outs`, memory
  unchanged). `PairsAgree` asks, for every pair of paths whose conditions hold on an entry state
  satisfying `pre`, that the observed registers' terms agree.
* **Per pair, one theorem `pair_i_j`.**
  * The path conditions and results are rewritten into bit-vector expressions over the entry
    registers.
  * Machine shifts and rotates by `toNat % 64` become shifts by a bit-vector amount (`sll_bv`,
    `ror_bv`, …), which `bv_decide` supports.
  * Then `bv_decide`, with SAT timeout `REL_SAT_SECS`, default 300 s.
  * Pairs whose conditions contradict each other are closed by the same call.
* **Precondition `pre`.** `--sext r` gives `r = sext32 r` (the LP64 ABI for C `int`), and
  `--range r:lo:hi` gives `lo ≤ r ≤ hi` (signed). Both are on the entry registers, and both are
  part of the theorem's statement.
* **How the terms are unfolded.** The kernel cannot unfold `Tm.eval` on these terms: it goes
  through `brecOn`, and checking a `dsimp` of the 8-path requantization exceeded 8 GB. Nested
  `if`s, whose `Decidable` instances repeat their conditions, make it worse. The proofs
  therefore go through `evp`, the same evaluation written with `Tm.rec` and `cond`
  (`evp_spec : Tm.eval ρ t` agrees with `evp ρ t`). They rewrite with `evp`'s equation lemmas,
  so neither the elaborator nor the kernel unfolds anything deep.
* **Axioms:** `propext`, `Classical.choice`, `Quot.sound`, the `native_decide` of the two
  explorations, and one `bv_decide` certificate per pair (`Lean.ofReduceBool`).
* Each path is its own `def` (`oL0`, `cL0`, …), so the final case split moves names, not terms.

`crates/nocompiler-rel/tests/tflm.sh` with `TFLM_LEAN=1` runs this on every case: a theorem for
the equal pairs, none for the rejected ones.

## Native and kernel proofs

By default the theorems are proved by `native_decide`: the checker, already proved sound in Lean,
is compiled and run once (with the library's precompiled code), and the proof trusts the Lean
compiler as well (axioms `Lean.ofReduceBool` and one `…native_decide.ax_…` per use). With
`--kernel` the kernel alone proves them (`decide +kernel`; axioms `propext`, `Classical.choice`,
`Quot.sound`), at a much higher cost (below).

| pair | native: inference | native: proof | kernel: proof |
|---|---|---|---|
| sum ~ sum_endptr | 1.6 s | 1.6 s | 8 s |
| sum ~ sum_spill | 18.8 s | 3.7 s | 72 s |
| alias_l ~ alias_r | 1.3 s | 1.1 s | 24 s |
| copysum_l ~ copysum_r | 6.5 s | 2.8 s | over 24 GB before the fixes below; not retried |
| copysum with the certificate given | – | 3.1 s in all | |

Inference in Lean was slow for algorithmic reasons: minimisation re-checked the certificate once
per element, and the same arithmetic questions were decided again and again. It now remembers
the answers (`Rel/Smt.lean`; with `REL_SMT=z3` or a cvc5 path an SMT solver answers instead, but
on these 64-bit linear queries z3 and cvc5 take 0.3–1 s each, slower than the checker's own
procedure) and minimises only for kernel proofs.

## Using it

```sh
cargo build --release -p nocompiler-typed -p nocompiler-rel
(cd lean && lake build NoCompiler)
nocompiler equiv prove examples/rel/sum.s examples/rel/sum_endptr.s            # seconds
nocompiler equiv prove examples/rel/sum.s examples/rel/sum_endptr.s --prove    # the theorems
nocompiler equiv prove examples/rel/copysum_l.s examples/rel/copysum_r.s \
    --cert examples/rel/copysum.rel --prove                                       # a given certificate
nocompiler equiv prove examples/rel/sum.s examples/rel/sum_wrong.s             # report why equivalence was unestablished
```

Options: `LEFT.s[:fn] RIGHT.s[:fn]`, `--outs a0,a1` (default `a0`; `--outs ''` for a `void`
function), `--sext a0,a1` (arguments that are C `int`s, sign-extended by the LP64 convention), `--zone N` (default the
larger `stack` of the signatures), `--pre TERM` (entry facts, Lean `Tm` terms), `--cert FILE`
(a certificate instead of inference: the text notation above or a Lean `Cert` term), `--kernel`
(kernel-only proofs), `--keep DIR`, `--paths` (no block-level split),
`--no-sty` (no unary facts from the types at the cuts), `--no-cap` (no capability separation). With `--prove` the generated module states
`rel_ok`, `partial_equiv` and, when both files carry a signature the Rust checker accepts,
`chkL`/`chkR` (the type check of each side), `pre_ok`, `uni_ok` and `total_equiv`
(`equiv_of_typed`), and `total_equiv_left` when `sigWeaker` holds.

Further options: `--region REG:OFF:LEN` (DAG regions, instead of the signature's), `--lemmas
FILE.lem` (rules for the normalizing DAG checker), `--dag`, `--no-dag`, `--bv` (loop-free
functions with branches, by `bv_decide`) and `--range REG:LO:HI` (a signed entry range).

**The driver (`nocompiler equiv prove`, `crates/nocompiler-rel/src/prove.rs`).** `nocompiler equiv
prove` and `nocompiler-rel prove` share the same CLI. The separate `nocompiler verify` command
requests an RV64 replacement proof. See [verification commands and results](cli.md) for their
output contracts. The relational driver's parts:
* sides: assembling and linking with clang and ld.lld, reading the image with the crate's ELF
  reader, the typed export;
* the shared-graph checker and the normalizing one with lemmas (named Lean proofs, then
  `bv_decide`/`omega`, then a slot file);
* `--bv`;
* the general path checker. Stage 1 is the certificate (given by `--cert` as text or Lean,
  inferred by `nocompiler-rel infer`, or inferred in Lean with `--infer lean`), Houdini, the
  check and the reasons. Stage 2 is the theorems, natively or with `--kernel`, including the
  refutation table, `total_equiv` and `total_equiv_left`;
* the certificate text format: `nocompiler equiv cert to-text|to-lean|explain FILE`
  (`src/relcert.rs`, which also describes the notation);
* `nocompiler equiv link FILE.s[:fn] DIR` links one side and prints `ELF:ENTRY:SIZE`.

It writes the Lean modules as text and runs `lake` under the memory cap, one job at a time.
Limits are flags, with environment variables as defaults: `--mem` (`REL_MEM`, 4G for the CLI), `--timeout`
(`REL_TIMEOUT`, 3600 s), `--safe-secs` (`REL_SAFE_SECS`, 180), `--sat-secs`, `--bv-secs`,
`--lemma-secs`.

## Tests

**Suites.** `crates/nocompiler-rel/tests/`:
* `fiat.sh` (Fiat-Crypto field multiplication), `tflm.sh` (forward branches, int32
  preconditions);
* `relcert.sh` (the certificate format: text and Lean terms round-trip, on `copysum.rel`,
  inference's candidates and the `cert.lean` files runs leave);
* `rust-checks.sh`: runs fmt and clippy (CI's commands), `cargo test -p nocompiler-rel`,
  `fiat.sh`, `tflm.sh` and `relcert.sh` in parallel, with no Lean job.

Every case has a budget, so a slow case fails instead of stalling the run:
* `REL_CASE_SECS`, default 60 s per checker case. The one slow case, requant_branchless at
  about 54 s, names its own 120 s;
* `REL_LEAN_CASE_SECS`, default 300 s per Lean proof;
* `REL_SUITE_SECS` per suite, default 300 s, or 600 s with `FIAT_LEAN=1` / `TFLM_LEAN=1`.

The Lean modes run one at a time, after `rust-checks.sh`.

* `lean/RelTests/Basic.lean` (generated by `lean/scripts/relcases.py`): constant folding, linear rewrites, strength reduction
  (`mul` by 10 ~ `sh2add` + `slli`), a stack spill removed (zone), if-conversion (branch ~ `max`),
  a branch through a flag inverted, store merging (`sw`+`sw` ~ `sd`); and the wrong rewrites next
  to them rejected (a wrong constant, `maxu` for `max`, the spill without the zone, an extra
  store, a clobbered register observed); clamping (branches ~ `min`, by cases); `int` arguments
  re-extended (`sext.w`) ~ used as they are, under the LP64 convention and rejected without it.
* `lean/RelTests/SumTotal.lean`: generated by `nocompiler equiv prove --prove` on `examples/rel/sum.s` and
  `sum_endptr.s`: the type checks of both, the relational check, `total_equiv`.
* `examples/rel/sum_spill.s`: `sum` with the accumulator in `s0`, saved on the stack: its loads
  from the buffer read through its own stack store. `nocompiler equiv prove sum.s sum_spill.s --prove`
  proves the total equivalence with the separation fact the right signature implies (a stack
  slot in the right side's memory at the cut, the common memory from the left).
* `lean/RelTests/Sum.lean`: the note's `sum` against the end-pointer loop, with the certificate
  `infer` produced; the wrong stride rejected; without the entry bound rejected (the loop tests
  agree only when `8n` does not wrap).

## Compiler output

`clang -O1/-O2/-Os/-O3 --target=riscv64 -march=rv64im_zba_zbb` on seven small C functions (`sum`,
`dot`, `fill`, `absdiff`, `clamp`, `sel`, an affine expression): all six pairs among `-O1`, `-O2`,
`-Os`, `-O3`, for each function (42 pairs), are accepted by `nocompiler equiv prove` with an inferred
certificate (`sel` with `--sext`; inference 0.4 s for loop-free functions, 10–20 s for the loops,
most of it trying cut points). Against `-O0`
(`-fomit-frame-pointer`): the loop-free functions are (`sel` with `--sext`, its arguments being
`int`s); the loops are not yet: `-O0` reads the array between its own stack stores, and that the
array does not overlap the stack is not among the checker's facts (the type checker knows it,
from the signature's separation of capabilities and stack, but it is a disjunction the path's
literals cannot carry yet).

## Limits, stated as what is rejected

System calls; indirect jumps other than the return through the entry `ra`; jumps out of the
function (calls into code outside the region); loads overlapping a store partially or at a
symbolic distance (the load is kept as a term over that memory, equal only to the same term);
loops whose correspondence needs a ratio other than 1:1, 2:1, 1:2, or an invariant that is not
affine in the left side's registers and slots; facts outside the candidate comparisons.

## AArch64

The same pipeline for two AArch64 functions (an original and a rewrite, e.g. clang `-O0` and
`-O2`): `nocompiler equiv prove L.s[:fn] R.s[:fn] --prove`. The target comes from the linked
ELF (`e_machine` 183), or `--target aarch64`. Lean: `lean/NoCompiler/A64/Rel/`, the generic
checker `lean/NoCompiler/Rel/Gen/`, the ISA-independent statement `lean/NoCompiler/Core/Equiv.lean`.

What is proved (trusted, `A64/Rel/Spec.lean`): `A64.Rel.PartialEquiv cL DL eL cR DR eR pre o`,
over `A64.Step c Perm.top` (upstream's evaluator, every access allowed). Two finished runs from the
same state (the pc at each entry) end at the same pc, with the same status, the same result
registers `o.outs` (`x0`, `x1`), the same AAPCS64 callee-saved registers (x19 to x29, sp), and the
same memory outside the `o.zone` bytes below the entry sp. With both functions' `A64.Meets` this is
total equivalence (`A64.Rel.equiv_of_meets`); for typed pairs the driver proves it from the two
signatures (`A64.Rel.equiv_of_sig`: `A64.Fn.check_sound` of both, and the certificate's entry facts
entailed by the signatures, `A64.Rel.sigPreOk2`).

For typed pairs the observation is the certificate's (`obsOf X`), which the relational checker does
not constrain, so `equiv_of_sig` also requires `A64.Rel.outsOk σL σR X = true`: every output
register of either signature is in `X.outs`, and `X.zone` is at most the larger of the two
signatures' `stack`. The driver puts both signatures' output registers into `outs` whatever
`--outs` says (so `--outs ''` cannot hide a promised result; `examples/rel/a64/const1.s` against
`const2.s`, `x0 = 1` against `x0 = 2`, is rejected) and takes the zone from the signatures. A
signature without output registers (a `void` function) adds nothing, and then only `--outs`
decides which registers are compared, as for untyped pairs. When the right signature asks no
more than the left one (`A64.Rel.sigWeaker`: its input registers among the left one's, the same
capabilities, at most as much stack, its `pre` entailed by the left one's), the theorem `total_equiv_left` needs
only the left signature's entry condition (`A64.Rel.equiv_of_sig_left`; JSON `"proof":
"total-left"`), so a caller of the original can call the rewrite.

The status conjunct of `Obs.Eq` is trivial for finished runs (both statuses are `.running` at a
return) and is kept for symmetry with the RISC-V statement; the observation is pc, `outs`, the
callee-saved registers and the memory.

**Axioms.** By default Stage 2 proves the check theorems with `native_decide`, so the axioms
include one `…._native.native_decide.ax_…` per use (`Lean.ofReduceBool` in older Lean versions):
the compiled checker and the Lean compiler are trusted. With `--kernel` they are proved with `decide +kernel` and the axioms are
`propext`, `Classical.choice`, `Quot.sound` only. The generated module (`Stage2.lean`, kept with
`--keep`) ends with `#print axioms` for each theorem; the JSON verdict lists them (`"axioms"`).

How: the checker of the sections above with one instruction-set part replaced, the symbolic
execution of one instruction (`A64.Rel.step1`, proved against upstream's evaluator class by class
in `A64/Rel/Sound*.lean`, `sym_sound`). Terms, normal forms, the decision procedure, certificates and
their text are shared. The flags are conditions in extra slots of the symbolic state: `cmp a, b`
sets `LT` to `a <ₛ b`, so `b.lt` meets RISC-V's `blt`; `cset` is the condition as a 0/1 word; a
`csel` is a conditional term (and may be a cut variable's value). 32-bit operations keep the low
word zero-extended, so a `w` register reloaded from an `-O0` stack slot meets the one kept in a
register. Certificate text names registers `x0` .. `x30`, `sp`. `--pre` takes a Lean term or the
text notation (`x0 + 8*x1 <=u sp - 64 || sp <=u x0`). Without `--zone`, the zone is the larger of
the two frames (`sub sp, sp, #N` and pre-indexed `stp`/`str` to sp).

Inference is Lean's (`A64.Rel.infer`, the procedure of `Rel/Infer.lean` through the generic
checker). Memory is compared store by store (`Rel.Gen.memEq`): the footprint of a 2-, 4- or
8-byte store as one load on each side first (`wordEq`; equal words have equal bytes), byte by byte
only if that fails. An `-O0` loop keeps its variables in stack slots next to a buffer it writes,
and a word load passes the buffer store with one disjointness query where the bytes took one each.
The refutation table of `--kernel` holds only the entries the check uses, the most used first
(`orderByUse`): the kernel's lookup compares a query with the entries in order, and a query the
table does not refute pays for all of them. Tests: `crates/nocompiler-rel/tests/a64.sh` (examples/rel/a64: clang 15 at `-O0`, `-O1`,
`-Os`, `-O2`, `-O3 -mcpu=neoverse-n1`, `-O2 -mcpu=cortex-a53` of the same C, a hand-written
rewrite, a typed pair proved totally equivalent, and wrong variants); `lean/RelTests/A64Basic.lean`;
`tests/a64-fiat.sh` and `tests/a64-tflm.sh` (examples/rel/a64/{fiat,tflm}, regenerated by
`examples/rel/a64/gen.sh`: Fiat-Crypto's `mul25519` and small 128-bit products, TFLite Micro's
requantization and libfixmath's `fix16_mul`, each at the levels and CPU models whose code
differs, and broken variants); the trial's results are below. A condition built from conditions (a flag after `ccmp`,
the HI flag after `adds`) is kept in its slot as the 0/1 comparison `b2w c == 1` (`asB`), since a
slot holds only condition terms.

Add and subtract with carry (`adc`, `sbc`, `adcs`, `sbcs`; `A64/Rel/SoundCarry.lean`) read the
carry flag as a 0/1 word (`a + b + C`, `a + ~b + C`); the flag-setting forms give N, Z and the
carry out (with a carry in, the sum wraps exactly when it is at most `a`) and leave V and the
signed comparisons unknown, so a later `b.lt` on them is rejected. `extr` at 64 bits is
`(m >> k) | (n << (64 − k))`, or a rotate when both registers are the same; the 32-bit `extr` is
rejected.

System calls: the machine steps `svc #0` by the system-call contract (`A64.Step.svc`,
`A64/Env.lean`), and `A64.InD` counts only running states as inside the region, so a run ends at
an `exit`. The relational checkers do not model the contract: their symbolic step stops at `svc`
(`step1` gives `.stuck`), and a path that reaches it is rejected. The generic checker's
`Mach.inD` asks for a live state as `A64.InD` does, so its runs are the machine's.

Calls into the image: `bl` (and `blr` to a known address) writes the return address into x30
and jumps; the callee's code runs as part of the function. The driver adds the region of every
function of the source the function reaches by `bl` to the domain (not the link's stubs for
undefined symbols, so a call out of the image is still rejected), and the callees' frames to the
zone. clang `-O0`, which calls its static helpers, then meets `-O2`, which inlines them
(`examples/rel/a64/calls_O0.s`).

Masks (shared with RISC-V, `Rel/Norm.lean`): two constant masks are one, a mask under one that
keeps its bits is dropped, an odd mask keeps a 0/1 word, a mask within the low word reads through
a sign extension, and `m & ((k & u) >> n)` is `m & (u >> n)` when `m << n` is within `k`; `~y` is
the linear `−1 − y`; a constant shifted left by `b` is a multiple of `1 << b`; a 32-bit shift
left by a constant is a multiplication; 32-bit shifts, multiplications and divisions, and the
amount of a 64-bit shift, read the low words of their operands only, and an `and` keeps the low
words of its operands (two levels down).

### Design choices

* **A generic checker instead of a second RISC-V checker.** `Rel/Gen/` is the RISC-V checker of
  the sections above with the machine (`Mach`: states, steps, registers, flags as boolean
  registers, memory) and the symbolic step (`Isa`) as parameters. The RISC-V checker
  (`Rel/Check.lean`) is left as it is, since its proofs and tests depend on it; porting it onto
  the generic one is possible but not done.
* **Flags as conditions.** Slots 32 to 38 of a symbolic state hold N, Z, C, V and the derived
  LT, HI, GT as condition terms, so that a compare and a branch on it give the same path
  condition as RISC-V's `blt`. An unknown flag is the word `0` (not a condition), and an
  instruction that reads it is rejected, which is always sound.
* **The observation of a typed pair.** The relational checker proves whatever observation the
  certificate names; the signatures fix the outputs, so the theorem checks that the observation
  covers them (`outsOk`, above) instead of trusting the certificate.
* **Calls by running the callee.** A call into the image is followed as code of the function:
  no specification of the callee is needed, and `-O0` (which calls) meets `-O2` (which
  inlines). Two calls of a callee assumed only through its signature (`A64.MeetsF`) are not
  handled: equal results of two calls do not follow from a specification, they need the callee
  to be deterministic on what it reads, or a relational assumption about it.
* **Unrolled loops** (`-O3 -mcpu=neoverse-n1` and `-O2 -mcpu=cortex-a53` unroll by four with a
  remainder loop) are not expressible: a certificate relates one loop of each side, and here one
  loop of one side corresponds to two of the other. The suite keeps the loop-free functions of
  those builds.

### Memory and time of the kernel proofs

`--kernel` evaluates the check with `decide +kernel`; each refutation the check needs is looked up
in the certificate's table (`refutesV`), and each entry's certificate is checked in a theorem of
its own. For `-O0` loops the cost was the main check theorem, not the table: the kernel compared
every lookup the table could not answer with every entry (fill: 3205 lookups, 1448 of them not
refutable, 258 entries, about 0.5 s per failed lookup). Two changes brought it down: memory
compared one word per store (`wordEq`, fewer disjointness queries) and tables cut to the entries
the check uses, most used first (`orderByUse`). Stage 2 alone, under a 12 GB cap:

| pair (`--kernel`) | before | after |
|---|---|---|
| `-O0` sum ~ `-O2` sum | over 14.5 GB (out of memory); 6.3 GB / 100 s with pruned table certificates | 1.3 GB / 21 s (28 entries) |
| `-O0` fill ~ `-O2` fill | over 12 GB (258 entries) | 2.3 GB / 40 s (39 entries) |
| `-O0` copy ~ `-O2` copy | timed out at 1800 s | 4.0 GB / 63 s (53 entries) |

Loop-free pairs are inferred with a memoised check: the same refutation recurs (word and byte
comparisons, both polarities); on a Fiat-Crypto pair 1967 of 5688 queries are distinct, and
inference went from 65 s to 15 s.

### Trial: Fiat-Crypto and TFLite Micro on AArch64

The RISC-V trial compared hand-optimised variants with the shared-graph checker and `--bv`; on
AArch64, the same C was compiled at the levels and CPU models whose code differs
(`examples/rel/a64/gen.sh`; `-O1`, `-O3`, `-Os` are dropped where they equal `-O2`) and compared
with the general checker (native mode):

| pairs | result | why |
|---|---|---|
| `mul25519` (Fiat carry_mul, `fast25519`, `sh13`) across `-O2`, `-O3`, a53, n1 | accepted, 8 pairs, 50–90 s each | needed `adc` and `extr` |
| `sh13` `-O0` ~ `-O2` | accepted, 140 s | |
| Fiat carry_mul and `fast25519` at `-O0` ~ `-O2` | accepted by the shared-graph checker (below) | `-O0` calls `fiat_25519_carry_mul`; the general checker takes over 20 min and its masks of carries kept as bytes differ |
| `w25519` ~ `fast25519`, `w25519` ~ `sh13` | not shown (equivalent) | different C: needs the input ranges (no carry out of a column) or the pre-shift lemmas the RISC-V trial used |
| broken `mul25519` (a carry taken from the wrong column, a shift by 50) | rejected | |
| 128-bit products (`mul2`, `mulhi`, `madd3`), `-O0` and CPU models | accepted, 9 pairs | |
| TFLM `RoundingDivideByPOT`, `MultiplyByQuantizedMultiplier`, libfixmath `fix16_mul` across `-O2`, `-Os`, a53, n1 | accepted, 9 pairs, also with `--kernel` | requantization needed flags after `ccmp` (`asB`) |
| `RoundingDivideByPOT` and `fix16_mul` at `-O0` ~ `-O2` | accepted | the mask normal forms above |
| `MultiplyByQuantizedMultiplier` `-O0` ~ `-O2` | not shown | the rewrite selects the saturation with `csel` on `a == MIN && b == MIN`, which the left path's conditions do not decide |
| broken TFLM / fixmath variants | rejected | |

The kernel proof of a `mul25519` pair with the general checker goes over 12 GB: the tree terms
copy every partial sum into each use; the shared-graph checker below proves them.

### The shared-graph checker for AArch64 (`A64/Rel/Dag*.lean`)

For straight-line code (forward jumps and calls into the image followed, no conditional
branch), `nocompiler equiv prove` tries the shared-graph checker first and falls back to the
general one when it does not accept. As for RISC-V (`Rel/Dag.lean`), a value is a linear form
modulo 2^64 over the atoms of a table, so a partial sum used in several places is one atom, and
the kernel evaluates the check without the tree terms that made the general checker's kernel
proof of `mul25519` go over 12 GB.

* **Kernel-friendly lookups.** An operation finds its atom in the table by a hint (the index a
  native run recorded, `DAGCert.hints`, untrusted): the hint is used if the table holds that atom
  there, else the atom is appended. Commutative operations order their operands structurally.
  No hashing or string keys are evaluated in the kernel.
* **Carries.** The carry flag is a 0/1 word: `adds` sets it, `adc` and `cinc` read it. The carry
  of `x + y`, two sums of atoms, is `ovf(x ∪ y) − ovf(x) − ovf(y)`, where `ovf(S)` is
  `⌊Σ S / 2^64⌋` over a sorted multiset of atoms; so the carries of a sum taken in any order
  meet (clang `-O0` adds the 128-bit partial products of Fiat's `carry_mul` in another order
  than `-O2`).
* **Bounds.** Each atom has a bound computed from its operands' (`atomUb`; `wfTab` re-checks them
  at the end). `x & m` is `x` when `m` keeps every bit `x`'s bound allows: `-O0` stores Fiat's
  one-bit carries as bytes and reloads them with `ldrb`, `-O2` uses the shifted value directly.
* **Memory.** Each side's stores, latest first. A load reads the latest store at the same address
  and width (8 bytes; 1 byte for `ldrb` after `strb`), goes past a store it provably misses
  (constant distance, or two declared regions with a writable member), else reads the entry
  memory. At the return, every store footprint outside the stack zone is read on both sides and
  the reads must agree; so stores in different orders meet.
* **Precondition.** `RegionsOk`: the regions given with `--region REG:OFF:LEN[:ro]` (AArch64 names)
  and the stack zone below sp are disjoint where one of a pair is writable.
* **Proof.** `dagA_sound : dagCheckA … C = true → A64.Rel.PartialEquiv … (RegionsOk C.regions)
  ⟨C.outs, C.zone⟩` (standard axioms only). The per-instruction part reuses the general checker:
  a side here agrees in value with a side of the general checker (`Agree`), each instruction
  keeps the agreement (`dStep_agree`), and the general checker's step is sound (`sym_sound`);
  jumps and the return are proved against the machine directly.

Kernel proofs of Fiat-Crypto `mul25519` pairs (`tests/a64-fiat.sh --kernel`, Stage 2 alone):

| pair | time | peak |
|---|---|---|
| `sh13` `-O2` ~ a53 | 34 s | 3.8 GB |
| `w25519` `-O2` ~ n1 | 18 s | 2.8 GB |
| `fast25519` `-O2` ~ a53 | 24 s | 3.3 GB |
| `w25519` `-O0` (calls `carry_mul`) ~ `-O2` | 236 s | 7.9 GB |
| `fast25519` `-O0` ~ `-O2` | 367 s | 8.5 GB |
| `sh13` `-O0` ~ `-O2` | over 12 GB | |

`sh13` at `-O0` keeps 161 values in stack slots, and every load walks past the later slot stores;
it is proved in native mode.

Not handled yet by the shared-graph checker (rejected there; the general checker covers the SIMD
and FP of the next sections): calls out of the image, SIMD and FP, one-operand data
processing (`clz`, `rev`, ...), loops unrolled with a remainder loop (one loop of one side against
two of the other), and other equalities that need bit-level reasoning; there is no `--bv`
checker for AArch64.

### Vector registers (NEON) and dot product (`A64/Rel/Vec*.lean`, `SoundVec*.lean`)

The symbolic state has the 32 vector registers (`VecDefs.lean`): register `vj` takes 17 slots
from 64 on, its layout (the lane size, a literal 8, 16 or 32; anything else means 64) and up to
16 lanes, each a word term holding the lane's bits zero-extended (`laneN`). The generic checker
carries them as further state (`Rel.Gen.Mach.xrep`): a slot from 64 on at the entry or at a cut
is an unknown word (`var r`, `hv side r`), so the entry state sees each register as its two
64-bit halves. An instruction reads lanes at its arrangement (`rdL`): smaller lanes are put
together (`or` of shifted lanes), a larger lane is cut (shift and mask), and a lane cut out of
an unsigned load is the load of those bytes, so a 128-bit `ldr q` cut into 32-bit lanes meets the
scalar code's `ldr w`. 32-bit lanes drop the 32-bit extensions of their operands, also inside
products (`strip32M`, AArch64 only; the scalar `w` registers use it too), and an unsigned lane
load sign-extended is the signed load, so `smull`/`smlal` lanes meet `ldrsh`/`madd`.

Covered, each proved against upstream's evaluator (or the extension layer's) class by class:

- loads and stores: `ldr`/`str`/`ldp`/`stp` of d and q registers (all addressing modes), `ld1`/`st1`
  of one to four registers (post-index included); a store writes the register's lanes at its
  layout, so a 32-bit layout stores four words, as the scalar code does;
- three same: `and`, `bic`, `orr` (`mov`), `orn`, `eor`, `add`, `sub`, `mul`, `mla`, `mls`;
- three different: `saddl`, `saddw`, `ssubl`, `ssubw`, `smlal`, `smlsl`, `smull` and the unsigned
  forms, low and high halves (`…2`), lanes as integers (`IArg`: the low bits of a word term are
  `BitVec.ofInt` of upstream's integer);
- across lanes: `addv`, `saddlv`, `uaddlv`;
- lane moves: `dup` (general register or lane), `ins` (general register or lane), `umov`, `smov`,
  `fmov` between general and vector registers;
- shifts by an immediate: `shl`, `ushr`, `sshr`, `ushll`/`sshll` (`uxtl`/`sxtl`); `movi` with
  cmode 1110 (a byte repeated, and `movi v.2d, #0`);
- dot product, the extension layer's `SDOT`/`UDOT` (`A64/Ext/Dot.lean`, vector and by-element
  forms): `extAccess` puts the family in the profile as pure (it touches no memory) and the
  symbolic step executes it where upstream decodes nothing (`vDot`, `SoundVecDot.lean`). The
  driver assembles AArch64 inputs with `-march=armv8.2-a+dotprod`.

Everything else (saturating, rounding, narrowing and pairwise operations, permutes, table
lookups, `ld2`–`ld4`, the other `movi` forms) is `stuck` and rejected. Tests
(`examples/rel/a64/neon`, `neon.c` at `-O2`, `-O2 -mgeneral-regs-only` and
`-march=armv8.2-a+dotprod`, regenerated by `gen.sh`): vector against scalar for lane-wise
arithmetic, `mla`, `dup`, widening products and reductions (`dot16`, `sum8`, `dot8`, `udot8`);
SDOT/UDOT against both; wrong pairs rejected (`sdot` against the unsigned scalar code, a dot
product against a sum). Kernel proofs take seconds (dot8 4.8 s, dot16 3.0 s); `add16`'s does not
fit the case budget (its scalar side stores 16 bytes between its loads, one disjointness
refutation each) and runs in native mode only.

Limits: the vector registers are not part of the observation (results compared are general
registers and memory; AAPCS64's d8–d15 are not compared), and a cut does not carry them (its
slots from 64 on are unknown), so a loop whose vector accumulator lives across iterations is
rejected; vectorized loops whose vector state is rebuilt each iteration, and straight-line
kernels, are covered. An arithmetic shift of a 32-bit lane (`sshr v.4s`) against the scalar
`asr w` is rejected: their normal forms differ. Single-precision `ldr s`/`str s` and `ldp` of s
registers are not covered.

### Floating point (`fpStep`, `A64/Rel/SoundFp.lean`)

A floating-point operation is an uninterpreted function of its operands' bits: the term language
has `Tm.uf k a b c` (shared with RISC-V, which never builds one), evaluated through the
environment's `Env.u`, and the generic checker's environments interpret it as the machine's
(`Mach.uf`; `Rel.Gen.Ctx.uf`, and `Sym.sound` assumes it). AArch64's interpretation `fpU` is
upstream's operation (`evalFp2Op64`, `evalFp3Op32`, `evalFpCmp64`, …): with upstream's FPCR fixed
at 0 the result is a function of the operands. The checker knows only that the same operation of
equal operands is equal, so a pair whose floating-point operations are the same and whose integer
code differs (addresses, stack slots, register allocation, scheduling) is checked bit for bit, and
a pair that reorders, contracts (`fmadd` for `fmul` + `fadd`) or swaps the operands of an
operation is rejected; reasoning about floating-point arithmetic is separate work.

Covered: `fadd`, `fsub`, `fmul`, `fdiv`, `fmax`, `fmin`, `fmaxnm`, `fminnm`, `fnmul` (data
processing, 2 sources); `fmadd`, `fmsub`, `fnmadd`, `fnmsub`; `fmov` (register), `fabs`, `fneg`,
`fsqrt`, `fcvt` between single and double; `fmov` (immediate, a literal); `fcmp`/`fcmpe` (each flag
a 0/1 comparison of a function of the operands, so `b.mi` and `fcsel` read them); `fcsel`;
`fcvt{n,p,m,z}{s,u}` to a general register; `scvtf`/`ucvtf` from one. FPSR, which the operations
update, is not in the symbolic state and not observed. Half precision and the vector
floating-point operations are not covered. Tests (`examples/rel/a64/neon/fp.c`, `-ffp-contract=off`):
`-O2` against `-O2 -mcpu=cortex-a53` and `-O0` (stack slots) against `-O2` accepted; the
contracted `fmadd` and swapped `fadd` operands rejected.

## Safe and equivalent: the shared-graph checkers under the signatures

Equivalence alone does not carry memory safety from one function to the other: two functions can
agree on every finished run while one of them reads out of bounds, or misbehaves on inputs outside
the precondition. When both functions have `#:` signatures, the straight-line checkers state
their theorem under the signatures and include both type checks (`Rel/DagSig.lean`):

* `sigRegions_ok`: the left signature's entry condition `σ.Pre` implies the region precondition
  `RegionsOk`.
  * Each region carries a write permission, and only pairs with a writable member must be
    disjoint, so two read-only inputs may alias, as the signature allows.
  * A region must lie inside a byte capability based at its register, or inside the stack.
* `sigInputs_ok`: the input bounds follow from the signature's fields (`{0: int(x0)}`) and its
  `where` constraint, decided by the Presburger procedure.
* `dag_equiv_of_typed` / `dagN_equiv_of_typed`: both type checks plus the shared-graph check
  give `total_equiv`. Both functions finish and meet their signatures (memory safety), and they
  agree on what the caller observes.

`nocompiler-rel prove` / `nocompiler equiv prove` do this automatically for a typed pair whose regions come
from the signature. The JSON verdict then says `"proof": "total", "safe": true`. If the rewrite
does not type-check, the verdict falls back to the partial theorem with `"safe": false` and the
type checker's error in `safe_error`. Regions given with `--region` carry no permission and are
treated as writable (every pair disjoint), as before.
