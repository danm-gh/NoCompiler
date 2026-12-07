#! target thumb
#! expect umull_r4: reject ret-preserved
#: fn umull_r4 [x, y]
#:   in r0: int(x), r1: int(y)
#:   stack 0
.syntax unified
.thumb
.text
.globl umull_r4
.thumb_func
.type umull_r4,%function
umull_r4:
    umull r4, r1, r0, r1
    bx lr
