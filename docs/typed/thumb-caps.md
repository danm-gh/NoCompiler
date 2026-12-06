# Thumb-2 capability features in the Lean checker (design, 2026-12-06)

Goal: the Lean Thumb checker (`Armv7em/Check`, `Armv7em/Sound`) accepts the signature features the
Rust Thumb checker accepts (E, rust/thumb-parity). These are struct fields, conditional borrows,
take/give with the heap, subword writes into fields, partial contracts and loop `owns` clauses.
The meaning stays the shared one: `Shared.CapW` at `w = 32`, `k = 4` (`Armv7em/Sem`, `Sig32`).
An `int` field is an aligned 4-byte word equal to its value modulo 2^32. A `u8` field is a byte.

Today `sigOk` rejects all of these. The abstract state `Ty` holds no capabilities: borrows are read
from the signature, and their fields are never tracked.

## Milestones (one PR each)

- **M1, fields of borrows.**
  - `Ty.fld`: known field values of the signature's borrows, as (borrow index, offset, value,
    byte?). The default is `[]`, so existing certificates stay valid.
  - Entry: the borrows' fields.
  - Loads: `ldr` at `base_i + c` with a known word field, or `ldrb` with a known byte field,
    gives the field's value.
  - Stores at `base_i + c`, with `c` constant:
    - fields of borrow `i` that overlap the store are dropped, and a 4-byte store at a word
      field's offset sets the field;
    - fields of the other borrows are kept, because a written (rw) borrow is separated from the
      rest (`Separated`).
  - Stack stores keep all fields (the stack is apart from the borrows). Any other store or call
    drops every field.
  - Joins (`sub`) need each target field to be entailed.
  - Exit (`retOk`) needs each `outField` to be entailed: the exit capability is valid.
  - `Holds.fld`: every tracked field holds (`fieldHolds 4`) in the current memory.
- **M2, conditional borrows** (`guard ≠ tt`). A guarded capability is usable where `ent H guard`
  holds (`capCovers`, `capFacts`). Its fields are tracked only under the guard.
- **M3, take/give and heap.**
  - This follows A64's design (`Ty.own`, `OwnOk`, `giveFrom`/`gives_sound`, token calls),
    reusing `Typed.Fn.lends` and `Shared.CapW`.
  - Callee borrows with fields and `outFields` restore fields after a call (RV64's
    `restoreBorrow`).
- **M4, partial contracts and loop `owns`.**
  - `MeetsFP`/`MeetsFA` exist in `Armv7em/Sem`.
  - A partial function skips the measure (`edgeOk`), and a total one may not call a partial one.
  - `owns` clauses at loop heads use the per-point capability list from M3.

Subword writes into fields: in M1 a constant `strb` sets a byte field, and the word fields it
overlaps are dropped. E's `heap_field_byte_store` (`int(2)`, then `strb 1` at +1, gives
`int(258)`) needs the constant word update. It comes with the heap in M3: the new word is
computed from the old literal and the stored byte.

## Status

- **M1 (done, thumb/typed-parity).** It follows the list above, with these choices:
  - **Field address.** The address of a field access is the first unguarded byte borrow `i`
    whose `ea - base_i` is a constant (`Fn.fieldAddr?`).
  - **Callers and callees.** A caller's own signature may carry `fields`/`outFields`
    (`sigOkWith true`). A callee's still may not; that comes in M3.
  - **Soundness.** It lives in `Armv7em/Sound`:
    - `FieldOk` and `Holds.fld`;
    - `FieldOk.transfer`, `FieldOk.mem_congr`, `FieldOk.bytes`;
    - `Holds.fld_stackWrite`, `Holds.fld_capWrite`, `loadField_sound`;
    - `retOk_sound`, which shows the exit capabilities valid with their `outFields`.
  - **Tests.** `RelTests/Armv7emFields` runs on the linked Cortex-M4 `copy_pair`:
    - accepted: the word field moves from the read-only source to the writable destination;
    - rejected: the exit field is claimed at the wrong offset;
    - rejected: the source has no field.
    - The `Meets` axioms are standard.
- **M2 (done, thumb/typed-guards, stacked on M1).**
  - **Own signature.** It may borrow guarded byte capabilities. A guard's variables are parameters,
    as with all capability variables.
  - **Using a guarded borrow.** It covers an access only where `ent H guard` holds
    (`Fn.guardOk`, in `capCovers`). The same holds when it covers a callee's borrow at a call
    (`capsOk`).
  - **Fields.** They are tracked only for unguarded borrows: `entryFields` and
    `fieldAddr?` skip guarded ones, and `FieldOk` records `guard = tt`. So a guarded borrow
    with `outFields` is rejected for now.
  - **Callee signatures.** They still need unguarded borrows; that comes in M3, with the
    callee capability transfer.
  - **Soundness.**
    - `guardOk_sound`: the guard holds at entry and now.
    - `capCovers_sound`, `applyCall_sound` (caller borrow covering a callee borrow) and
      `retOk_sound` now use the guard's value instead of `guard = tt`.
    - At exit, a guarded capability is valid when its guard holds. Its footprint is the
      entry one, because guard variables are parameters.
  - **Tests.** `RelTests/Armv7emFields` has two cases: `copy_guarded_meets` (pre gives
    `n ≥ 1`) and `guard_not_entailed` (rejected).
