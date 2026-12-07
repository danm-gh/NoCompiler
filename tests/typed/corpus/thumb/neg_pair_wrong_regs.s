#! target thumb
#! expect wrong_pair: reject ret-out
#: fn wrong_pair [a, b, x]
#:   in r0: int(a), r1: int(b), r2:r3: u64(x)
#:   where x < 4294967296
#:   out r0: int(x)
#:   stack 0
.syntax unified
.thumb
.text
.globl wrong_pair
.thumb_func
.type wrong_pair,%function
wrong_pair:
    mov r0, r1
    bx lr
