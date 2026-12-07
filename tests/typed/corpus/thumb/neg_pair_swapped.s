#! target thumb
#! expect swap64: reject ret-out
#: fn swap64 [x]
#:   in r0:r1: u64(x)
#:   out r0:r1: u64(x)
#:   stack 0
.syntax unified
.thumb
.text
.globl swap64
.thumb_func
.type swap64,%function
swap64:
    mov r2, r0
    mov r0, r1
    mov r1, r2
    bx lr
