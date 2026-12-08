# Writing and checking typed assembly

Typed assembly is ordinary assembly with `#:` annotations: a signature per function and an invariant per loop. The language is in [reference/syntax.md](../reference/syntax.md); this page is the workflow.

```mermaid
flowchart LR
  O[compiled object .o] -->|typed skeleton| S[assembly tied to the bytes]
  S -->|typed annotate + .ann| T[typed assembly]
  T -->|typed verify-text| V{same bytes?}
  T -->|safe check| C[checker-accepted / rejected]
  T -->|safe prove| P[Lean theorem]
```

## 1. Start from assembly

Write the function by hand, or take it from a compiled object so the text stays tied to the bytes:

```sh
nocompiler typed skeleton foo.o --function foo -o foo.s     # assembly that re-assembles to foo.o's bytes
nocompiler typed annotate foo.s foo.ann -o foo.typed.s      # insert the #: lines from foo.ann
nocompiler typed verify-text foo.typed.s foo.o --ann foo.ann
```

`nocompiler compile` does all of this for supported C, C++ and Rust ([compile.md](compile.md)).

## 2. Annotate

- A **signature** before the function: inputs (`in`), memory it may read or write (`borrow`, `take`), constraints (`where`), results (`out`), stack bytes (`stack`).
- An **`inv`** at each loop head: register types, constraints, and `decreases` for a terminating loop. Mark the function `partial` instead to prove safety without termination.
- A call needs the callee's signature in the same file or in a file checked with it.

## 3. Check, then prove

```sh
nocompiler safe check foo.typed.s                       # fast Rust checker: checker-accepted, or a rejection with its rule
nocompiler safe check a.s b.s                           # several files linked by direct calls
nocompiler safe prove foo.typed.s                       # a Lean theorem per function (RV64)
nocompiler safe prove foo.typed.s --image linked.elf --export-lean Foo.lean   # against the linked image (all ISAs)
```

A rejection names the rule and the instruction. Usually a `where` fact is missing or an `inv` is too weak; fix the annotation and check again. Only `safe prove` gives a theorem; `safe check` trusts the Rust checker ([trust.md](../trust.md)).

## 4. Read the result

`--ledger FILE` writes JSON with `status` (`checker-accepted`, `checker-rejected`, `proved`, `unknown`), the evidence per function (`total` or `partial`) and the assumed contracts the result depends on ([reference/cli.md](../reference/cli.md#output)).
