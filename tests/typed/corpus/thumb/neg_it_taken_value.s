#! target thumb
#! expect taken_only: reject ret-out
#: fn taken_only [x, y]
#:   in r0: int(x), r1: int(y)
#:   out r0: int(y)
#:   stack 0
.syntax unified
.thumb
.text
.globl taken_only
.thumb_func
.type taken_only,%function
taken_only:
    cmp r0, r1
    it lo
    movlo r0, r1
    bx lr
