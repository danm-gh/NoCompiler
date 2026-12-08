#! target thumb
#! expect eor_self: reject ret-out
#: fn eor_self [x]
#:   in r0: int(x)
#:   out r0: int(0)
#:   stack 0
.syntax unified
.thumb
.text
.globl eor_self
.thumb_func
.type eor_self,%function
eor_self:
    eors r0, r0
    bx lr
