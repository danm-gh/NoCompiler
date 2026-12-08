#! target thumb
#! expect lsr_exact: reject ret-out
#: fn lsr_exact [x]
#:   in r0: int(x)
#:   where 0 ≤ x < 16
#:   out r0: int(x)
#:   stack 0
.syntax unified
.thumb
.text
.globl lsr_exact
.thumb_func
.type lsr_exact,%function
lsr_exact:
    lsrs r0, r0, #0x1
    lsls r0, r0, #1
    bx lr
