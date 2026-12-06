#! target thumb
#! expect update_field: accept
#: fn update_field [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[8] rw {0: int(2)} -> {0: int(3)}
#:   stack 0
update_field:
    ldr r1, [r0]
    adds r1, #1
    str r1, [r0]
    bx lr
