# Writing and checking typed assembly

The language is specified in [specification/typed-assembly.md](../specification/typed-assembly.md);
this page is the workflow.

## 1. Start from assembly

Write the function by hand, or take it from a compiled object so the text stays tied to the bytes:

```sh
nocompiler typed skeleton foo.o --function foo -o foo.s     # assembly that re-assembles to foo.o's bytes
nocompiler typed annotate foo.s foo.ann -o foo.typed.s      # insert the #: lines from foo.ann
nocompiler typed verify-text foo.typed.s foo.o --ann foo.ann
```

`nocompiler compile` does all of this for supported C, C++ and Rust ([frontend](../typed/frontend.md)).

## 2. Annotate

- A **signature** before the function: inputs (`in`), memory it may read or write (`borrow`,
  `take`), constraints (`where`), results (`out`), stack bytes (`stack`).
- An **`inv`** at each loop head: register types, constraints, and `decreases` for a terminating
  loop. Mark the function `partial` instead to prove safety without termination.
- Calls need the callee's signature in the same file or in a linked group.

## 3. Check, then prove

```sh
nocompiler safe check foo.typed.s                       # fast Rust checker: checker-accepted or a rejection with its rule
nocompiler safe check a.s b.s                           # several files linked together
nocompiler safe prove foo.typed.s                       # Lean theorem per function (kernel-checked)
nocompiler safe prove foo.typed.s --image linked.elf --export-lean Foo.lean   # against the linked image
```

A rejection names the rule and the instruction; fix the annotation (usually a missing `where`
fact or a too-weak `inv`) and check again. Only `safe prove` gives a theorem; `safe check` trusts
the Rust checker ([trust.md](../trust.md)).

## 4. Read the result

`--ledger FILE` writes JSON with `status` (`checker-accepted`, `checker-rejected`, `proved`,
`unknown`), per-function evidence (`total` or `partial`) and the assumed contracts the result
depends on ([guides/cli.md](cli.md#output)).
