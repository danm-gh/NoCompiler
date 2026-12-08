#! target thumb
#! expect clobber_r4: reject ret-preserved
#: fn clobber_r4 [x, y]
#:   in r0: int(x), r1: int(y)
#:   stack 0
.syntax unified
.thumb
.text
.globl clobber_r4
.thumb_func
.type clobber_r4,%function
clobber_r4:
    cmp r0, r1
    it eq
    moveq r4, #0
    bx lr
