#! target thumb
#! expect twice: accept
#! expect times8_plus: accept
#! expect shr_bounded: accept
#! expect asr_keeps_r4: accept
#: fn twice [x]
#:   in r0: int(x)
#:   out r0: int(2*x)
#:   stack 0
#: fn times8_plus [x, y]
#:   in r0: int(x), r1: int(y)
#:   out r0: int(8*x + y)
#:   stack 0
#: fn shr_bounded [x]
#:   in r0: int(x)
#:   out r0: int(r)
#:   where 0 ≤ r < 4294967296
#:   stack 0
#: fn asr_keeps_r4 [x]
#:   in r0: int(x)
#:   stack 0
.syntax unified
.thumb
.text
.globl twice
.thumb_func
.type twice,%function
twice:
    lsls r0, r0, #1
    bx lr
.globl times8_plus
.thumb_func
.type times8_plus,%function
times8_plus:
    lsl.w r2, r0, #3
    add r0, r2, r1
    bx lr
.globl shr_bounded
.thumb_func
.type shr_bounded,%function
shr_bounded:
    lsrs r0, r0, #4
    bx lr
.globl asr_keeps_r4
.thumb_func
.type asr_keeps_r4,%function
asr_keeps_r4:
    asrs r0, r0, #31
    asr r1, r0, #32
    bx lr
