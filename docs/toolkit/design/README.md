# Design documents

One per subsystem, in the order a binary passes through them: what it is for, the decision that shaped
it, and what it deliberately does not do. The code is the API reference.

| document | crate | what it is about |
| --- | --- | --- |
| [loading.md](loading.md) | `nocompiler-format` | turning a file into an address space, and refusing to guess |
| [decoding.md](decoding.md) | `nocompiler-arch` | bytes to instructions, and why the gate is another disassembler |
| [lifting.md](lifting.md) | `nocompiler-ir` | instructions to IR, and why a processor is the oracle |
| [recovery.md](recovery.md) | `nocompiler-analysis` | finding functions, and the difference between evidence and a scan |
| [decompiling.md](decompiling.md) | `nocompiler-decomp` | IR to C, and why running the C is the only real gate |
| [db.md](db.md) | `nocompiler-db` | the annotation store, and why it merges |
| [limits.md](limits.md) | `nocompiler-core` | what to do with a count read from a file, and the one unsafe block |

## Shared rules

Every document assumes these.

**Wrong and missing are different.** A wrong answer is a bug with no allowance; a test asserts zero of
them. A missing answer is a gap with a number (a floor or ceiling that moves one way only), kept in
`docs/toolkit/scorecard.md` even when unflattering.

**An external oracle wherever one exists.** Decoder vs `objdump` and `llvm-objdump`; lifter vs a real
processor; demangler vs `c++filt`; debug info vs `readelf`; merge vs `git merge`; decompiler vs running its
own output. Comparing the tool against itself is not evidence.

**Say what is not known.** An analysis that cannot work something out reports that instead of guessing,
visibly in the types: an `Option`, an explicit `Unresolved`, a `Strength` on the evidence. `Strength` is
ordered `Heuristic < Inferred < Proven < Asserted`, and a consumer can ask for only the top of it.
