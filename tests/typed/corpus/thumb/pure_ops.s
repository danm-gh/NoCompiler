#! target thumb
#! expect hash_step: accept
#! expect bits_keep_r1: accept
#! expect mul_acc: accept
#: fn hash_step [h, b]
#:   in r0: int(h), r1: int(b)
#:   out r0: int
#:   stack 0
#: fn bits_keep_r1 [x, y]
#:   in r0: int(x), r1: int(y)
#:   out r1: int(y)
#:   stack 0
#: fn mul_acc [x, y, z]
#:   in r0: int(x), r1: int(y), r2: int(z)
#:   out r2: int(z)
#:   stack 0
.syntax unified
.thumb
.text
.globl hash_step
.thumb_func
.type hash_step,%function
hash_step:
    eors r0, r1
    movw r2, #435
    mul r0, r0, r2
    bx lr
.globl bits_keep_r1
.thumb_func
.type bits_keep_r1,%function
bits_keep_r1:
    and r0, r0, #255
    orr r0, r0, #1
    bic r0, r0, #2
    mvns r0, r0
    uxtb r0, r0
    ubfx r0, r0, #4, #4
    bx lr
.globl mul_acc
.thumb_func
.type mul_acc,%function
mul_acc:
    mla r0, r0, r1, r2
    mls r0, r0, r1, r2
    bx lr
