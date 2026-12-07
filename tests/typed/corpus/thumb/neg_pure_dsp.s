#! target thumb
#! expect sat_add: reject profile
#: fn sat_add [x, y]
#:   in r0: int(x), r1: int(y)
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl sat_add
.thumb_func
.type sat_add,%function
sat_add:
    qadd r0, r0, r1
    bx lr
