#! target thumb
#! expect skip_r1: reject ret-out
#: fn skip_r1 [a, b, x]
#:   in r0: int(a), r1: int(b), r2:r3: u64(x)
#:   out r0:r1: u64(x)
#:   stack 0
.syntax unified
.thumb
.text
.globl skip_r1
.thumb_func
.type skip_r1,%function
skip_r1:
    mov r0, r1
    mov r1, r2
    bx lr
