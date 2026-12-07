#! target thumb
#! expect umull_low: reject ret-out
#: fn umull_low [x, y]
#:   in r0: int(x), r1: int(y)
#:   where 0 ≤ x < 65536, 0 ≤ y < 65536
#:   out r0: int(x)
#:   stack 0
.syntax unified
.thumb
.text
.globl umull_low
.thumb_func
.type umull_low,%function
umull_low:
    umull r0, r1, r0, r1
    bx lr
