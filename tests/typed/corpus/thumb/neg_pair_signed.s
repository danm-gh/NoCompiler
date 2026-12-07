#! target thumb
#! expect signed_high: reject ret-out
#: fn signed_high [x]
#:   in r0:r1: i64(x)
#:   where -1 ≤ x < 0
#:   out r0: int(0)
#:   stack 0
.syntax unified
.thumb
.text
.globl signed_high
.thumb_func
.type signed_high,%function
signed_high:
    mov r0, r1
    bx lr
