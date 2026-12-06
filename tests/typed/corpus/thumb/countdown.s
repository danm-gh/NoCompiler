#! target thumb
#! expect countdown: accept
#: fn countdown [n]
#:   in r0: int(n)
#:   out r0: int(0)
#:   requires 0 ≤ n, n < 4294967296
#:   stack 0
.syntax unified
.thumb
.text
.globl countdown
.thumb_func
.type countdown,%function
countdown:
.Lhead:
    #: inv [k] r0: int(k) where 0 ≤ k, k < 4294967296 decreases k
    cmp r0, #0
    beq .Lexit
    subs r0, #1
    b .Lhead
.Lexit:
    bx lr
.size countdown, .-countdown
