#! target thumb
#! expect wide_mul: accept
#! expect signed_wide: accept
#: fn wide_mul [x, y]
#:   in r0: int(x), r1: int(y)
#:   out r0: int, r1: int
#:   stack 0
#: fn signed_wide [x, y]
#:   in r0: int(x), r1: int(y)
#:   out r0: int, r1: int
#:   stack 0
.syntax unified
.thumb
.text
.globl wide_mul
.thumb_func
.type wide_mul,%function
wide_mul:
    umull r0, r1, r0, r1
    bx lr
.globl signed_wide
.thumb_func
.type signed_wide,%function
signed_wide:
    smull r2, r3, r0, r1
    mov r0, r2
    mov r1, r3
    bx lr
