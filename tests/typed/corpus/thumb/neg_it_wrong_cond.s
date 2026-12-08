#! target thumb
#! expect wrong_cond: reject profile
#: fn wrong_cond [x, y]
#:   in r0: int(x), r1: int(y)
#:   stack 0
.syntax unified
.thumb
.text
.globl wrong_cond
.thumb_func
.type wrong_cond,%function
wrong_cond:
    cmp r0, r1
    ite hi
    movhi r2, #1
    movhi r2, #0
    bx lr
