#! target thumb
#! expect into_block: reject cfg
#: fn into_block [x, y]
#:   in r0: int(x), r1: int(y)
#:   stack 0
.syntax unified
.thumb
.text
.globl into_block
.thumb_func
.type into_block,%function
into_block:
    cmp r0, r1
    beq .Lin
    itt hi
    movhi r2, #1
.Lin:
    movhi r3, #0
    bx lr
