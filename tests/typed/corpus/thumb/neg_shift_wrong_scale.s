#! target thumb
#! expect lsl_thrice: reject ret-out
#: fn lsl_thrice [x]
#:   in r0: int(x)
#:   out r0: int(3*x)
#:   stack 0
.syntax unified
.thumb
.text
.globl lsl_thrice
.thumb_func
.type lsl_thrice,%function
lsl_thrice:
    lsls r0, r0, #1
    bx lr
