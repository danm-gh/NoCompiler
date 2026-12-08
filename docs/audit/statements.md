# Statement audit

A theorem is only as good as its statement: a hypothesis that quietly assumes what the checker should establish would make it vacuous. The statement audit lists every public end-to-end theorem in [`statements.toml`](statements.toml) with each hypothesis's name, Lean type, category and source, and CI fails when the theorems Lean actually elaborated disagree with the file or when a hypothesis is in a forbidden category.

## Categories

| Category | Allowed | Meaning |
|---|---|---|
| `input-contract` | yes | what the caller must meet: entry state, signature precondition, valid buffers, callee contracts |
| `environment` | yes | an explicit environment assumption: system-call model, coupled inputs |
| `l2-relocation` | yes, stated | a run-time relocation assumption of a deployment theorem |
| `certificate-check` | yes | a Boolean check `… = true` of a certificate; the generated instance discharges it by evaluation |
| `forbidden-checker-internal` | **no** | a property the checker is supposed to establish (indirect targets, frames, loop facts) |
| `forbidden-restated-conclusion` | **no** | a restatement of the conclusion |

Only proposition binders count as hypotheses; data binders are universally quantified variables. These categories are the audit's; a proof report groups the same hypotheses into the coarser kinds of [trust.md](../trust.md).

## What the audit checks

The audit fails when a listed theorem does not exist; when its hypotheses (names, order, types as Lean pretty-prints them) differ from the file; when a hypothesis is in a forbidden or unknown category or has no source; when a `certificate-check` hypothesis is not of the form `… = true`; when a hypothesis's type equals the conclusion or one of its conjuncts; when a hypothesis is headed by a checker-internal constant (such as `PartialEquiv` or `Exec`); and, for a theorem the CLI generates per input, when the checked-in instance differs from the generator's template, so that it no longer witnesses what the tool emits. Templates no checked-in instance witnesses are printed as `not covered:`.

## Adding or changing a public theorem

1. Build its module: `nc-lean lake build <Module>` (in `lean/`).
2. Print a skeleton: `cargo run --release -p nocompiler-audit -- skeleton <Module> <Theorem>…`
3. Paste it into `statements.toml`; fill `about`, and each hypothesis's `category` and `source` (the caller, the environment, or the certificate that discharges it).
4. Run the audit: `cargo run --release -p nocompiler-audit -- statements` (another file with `--file`).

A theorem the CLI emits per input is audited through a checked-in instance generated on a toy input, with `template` pointing at the generator; regenerate the instance when the template changes. A change to a listed statement changes `statements.toml` in the same PR, and the PR says why each changed hypothesis is in its category.
