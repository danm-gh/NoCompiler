#! target thumb
#! expect divide: reject profile
#: fn divide [x, y]
#:   in r0: int(x), r1: int(y)
#:   where 1 ≤ y < 4294967296
#:   out r1: int(y)
#:   stack 0
.syntax unified
.thumb
.text
.globl divide
.thumb_func
.type divide,%function
divide:
    udiv r0, r0, r1
    bx lr
