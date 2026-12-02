# Replacement proof review

The RV64 `RelCheck.verified_replacement` theorem takes the original `Entry` and typed
`Sig.Pre`. The generated module proves range containment before deriving the candidate's
`Entry`, and uses `sigWeaker_sound` to derive its typed precondition with the original
valuation and token footprints. `equiv_of_typed_left` supplies finished executions and
universal agreement of finished runs. The candidate also has `Exec` under the original
permissions and `Done` under the original postcondition. The typed spec allows process exit.
The relational observation includes its status and trace as well as the return PC, `a0`,
declared outputs, and memory outside the original stack zone. Both typed return contracts
preserve the callee-saved registers.

The proof checks decoded words taken from the assembled and linked ELF snapshots. The
generated Lean module checks the typed descriptors against the selected linked symbol ranges.
The CLI hashes the same bytes that supplied the words and checks the kept ELFs again before
reporting success. An ELF changed after verification requires digest comparison with the
reported identity. This is a selected-function proof in the repository's machine model.
Whole-program relinking, deployment, and the loader's adequacy conditions remain separate.

The current path requires two typed RV64 leaf functions with total signatures and a
certificate the automatic path checker can find and the kernel can validate. Precondition
compatibility is conservative. The candidate may change input bindings and pure constraints
if `sigWeaker` discharges them. Other fields, including capabilities, output witnesses,
and stack size, require structural agreement. The code range condition can reject a correct
larger replacement, since a return address admitted by the original linked range could then
lie inside the candidate's range. Supporting more layouts requires proving a caller or
loader invariant at the chosen placement. A `not-established` result covers both behavioral
differences and limitations of the proof search or contract rules.
