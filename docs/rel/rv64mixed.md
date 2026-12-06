# The mixed-width RV64 model (`Rel/RV64Mixed`): what it decodes, and why

`NoCompiler.Rel.RV64Mixed` is the byte-addressed RV64 model used by the relational and
replacement proofs: whole processes, linked images and in-place replacement. Its
micro-operation lowering is `Rel/RV64MixedLower` (`RV64MixedLower.isa : Shared.IsaLowering 64`).
This note lists the semantic choices made for instructions beyond the base integer ISA, with
the reason for each.

## Why not every instruction needs its exact meaning

A replacement proof relates two runs of almost the same program:

- one run executes the original code, the other the candidate;
- the two images differ only in the replaced code (the zone `Z`);
- outside the replaced ranges both sides execute the same shared code, from states the proof
  relates. Registers are equal, and memories agree outside `Z` (`InvZ`, docs/specification/replacement.md).

Take an instruction of the shared code that reads only registers and writes only registers.
Run from related states, it gives related states for any deterministic function of the
registers. So its exact meaning (IEEE 754 rounding, NaN payloads, exception flags) never enters
the proof. Two properties do matter:

1. **Determinism.** The same input must give the same output on both sides. A nondeterministic
   value would break the relation. Examples are a cycle counter, or a choice of the environment.
2. **Footprint.** The model must state exactly what the instruction reads and writes:
   - a memory access must be visible, so that H-miss (a shared load must not read `Z`) and the
     permission checks cover it;
   - a control transfer must be visible, so that the proof follows the pc.

Instructions inside a replaced range are different: the checker relates the original's code to
the candidate's, so they need their exact meaning. That is the existing integer model.

## `Operation.unmodeled`: one deterministic step for a fixed class

`unmodeledClass` lists the ordinary (32-bit) encodings that run as `Operation.unmodeled raw`:

| class | encodings |
|---|---|
| F/D arithmetic, sign injection, min/max, sqrt, conversions, comparisons, `fclass` | OP-FP (`0x53`) with fmt S or D, valid funct5/rs2/rm (`fpValid`). The `fmv` transfers are excluded: they are modelled exactly |
| fused multiply-add | `fmadd`/`fmsub`/`fnmsub`/`fnmadd` (`0x43`/`0x47`/`0x4b`/`0x4f`), fmt S or D, static rm valid |
| FP CSR accesses | `csrrw`/`csrrs`/`csrrc` and their immediate forms on `fflags` (1), `frm` (2), `fcsr` (3); this covers `frflags`, `fsflags`, `frrm`, `fsrm`, `frcsr`, `fscsr` |
| `fence` | MISC-MEM funct3 = 0 |

The step is
`unmodeledStep raw (integer registers) (FP registers) fcsr = (registers', FP registers', fcsr')`.
`unmodeledStep` is a Lean `opaque` function: it is deterministic, and nothing else about it is
known. No proof can unfold it, so every theorem proved about the model holds whichever function
the hardware computes. The pc moves to `pc + 4`. Memory, the trace and the exit status are
unchanged. There are no memory events, and the step never faults.

Why each class is sound to treat this way:

- **No memory access.** None of these encodings loads or stores; the FP loads and stores are
  decoded exactly. H-miss therefore has nothing to cover for them. The step does not read
  memory, so it depends only on state outside `Z`.
- **No control transfer.** All of them fall through.
- **Deterministic.**
  - F/D results and flags are functions of the source registers and the rounding mode. The
    rounding mode is `frm` in `fcsr`, which is part of the step's input.
  - The FP CSRs live only in `fcsr`, which is part of the state (`State.fcsr`). The only writers
    of `fcsr` are the step itself and the CSR instructions, so a later `frflags` sees the flags
    the earlier FP operations produced.
  - `fence` has no architectural effect on a single hart.
- **Hart model.** One hart, as everywhere in nocompiler, so `fence` is a no-op.

Deliberately not in the class:

- `rdcycle`/`rdtime`/`rdinstret` and other counters or environment state: the values differ
  between runs.
- `fence.i`: the image is fixed.
- Any encoding that touches memory or the pc: it needs exact decoding (below).
- Reserved encodings, because they raise illegal-instruction. Examples: fmt H or Q, static rm 5
  or 6, unknown funct5, CSRs other than 1–3.

Known gap: an FP operation with dynamic rounding (rm = 7) traps on hardware if `frm` holds an
invalid value (5–7). The model does not trap there. Only `fsrm`/`fscsr` can set `frm`, and C
library code passes only valid modes (musl's `fesetround` checks its argument). An original
that sets an invalid `frm` is outside the model, which is the H-safe input contract below.

## Memory-touching instructions: exact decoding on the existing memory rules

- **Compressed integer loads and stores**: `c.lw`, `c.sw`, `c.lwsp`, `c.swsp` decode to the base
  `lw`/`sw` with the scaled offsets.
- **Compressed integer ALU forms**: `c.lui`, `c.addiw` (including `sext.w`), `c.addw`, `c.subw`.
  They touch no memory, but they map exactly onto existing integer instructions (`lui`,
  `addiw`, `addw`, `subw`), so they are decoded exactly instead of opaquely.
- **LR/SC (A extension)**, single hart:
  - `lr.w`/`lr.d` is the `lw`/`ld` load and sets the reservation `State.resv` to its address.
  - `sc.w`/`sc.d` stores and writes 0 to `rd` if the reservation is this address. Otherwise it
    writes 1 and does not store. It clears the reservation either way.
  - A misaligned address faults for both.
  - Events: `lr` is one read. `sc` is one write when it succeeds, and none when it fails.
  - The `aq`/`rl` bits are ignored (one hart).
  - Not modelled: spurious SC failure (for example after a context switch). The model takes the
    success path when the reservation matches; hardware may fail and the program retries.
    The model therefore covers the runs where SC succeeds at its first matching attempt. This
    is the deterministic choice the replacement proof needs, because both sides execute the same
    LR/SC sequence.
- **AMOs** `amo{swap,add,xor,and,or,min,max,minu,maxu}.{w,d}`:
  - a read-modify-write: `rd` gets the old value (`lw`-extended for `.w`), and the new value's
    low 4 or 8 bytes are stored;
  - events: one read and one write (only the read if the address is misaligned, which faults);
  - the reservation is unchanged.

## Lowering (`RV64MixedLower`)

- `Ext` (in `aux`) holds the FP registers, `fcsr` and the reservation.
- An `unmodeled` instruction is one `MOp.opaque (.unmodeled raw)`:
  - its sources are all 32 integer registers;
  - it writes `x1`–`x31` and updates `Ext.fp`/`Ext.fcsr`;
  - then it falls through to `pc + len`.
- `lr`: a `load` into the temporary, an opaque `setResv`, then the write to `rd`.
- `sc`: an alignment `guard`, then an opaque `scCheck` (temporary := match, clears the
  reservation), then an `ite` choosing store-and-`rd := 0` or `rd := 1`.
- AMO: a `load` into the temporary, then a `store` of the new value. min/max choose the stored
  register with an `ite` on `slt`/`ult` of the sign- or zero-extended operands. Then `rd` gets
  the loaded value.
- The `IsaLowering` obligations hold for all of these: `lower_exact`, `lower_access` (events
  equal `Allowed`) and `lower_sys`.

## Relation to the replacement hypotheses (docs/rel/replacement-notes.md §13–14)

- **H-miss**: `unmodeled` steps have no loads. `c.lw`/`c.lwsp`/`lr`/AMO loads are ordinary
  read events, so `MissHyp`/`loadMissB` apply to them unchanged.
- **H-safe** (`FaultFreeS` of the original):
  - `unmodeled` steps never fault;
  - LR/SC/AMO fault only on misalignment or a missing permission, like other accesses;
  - the invalid-`frm` gap above belongs to the input contract (asserted for an untyped
    original).
