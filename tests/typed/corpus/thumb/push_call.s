#! target thumb
#! expect push_call_inc: accept
#! expect inc: accept
#: fn push_call_inc [x]
#:   in r0: int(x)
#:   out r0: int(x + 1)
#:   stack 8
#: fn inc [x]
#:   in r0: int(x)
#:   out r0: int(x + 1)
#:   stack 0
.syntax unified
.thumb
.text
.globl push_call_inc
.thumb_func
.type push_call_inc,%function
push_call_inc:
    push {r4, lr}
    bl inc
    pop {r4, pc}
.size push_call_inc, .-push_call_inc

.globl inc
.thumb_func
.type inc,%function
inc:
    adds r0, #1
    bx lr
.size inc, .-inc
