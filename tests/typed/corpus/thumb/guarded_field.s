#! target thumb
#! expect guarded_field: accept
#: fn guarded_field [p, enabled]
#:   in r0: int(p), r1: int(enabled)
#:   out r0: int(42)
#:   borrow enabled = 1 => p ↦ bytes[1] ro {0: u8(42)}
#:   requires 0 ≤ enabled, enabled ≤ 1
#:   stack 0
guarded_field:
    cbz r1, .Ldisabled
    ldrb r0, [r0]
    bx lr
.Ldisabled:
    movs r0, #42
    bx lr
