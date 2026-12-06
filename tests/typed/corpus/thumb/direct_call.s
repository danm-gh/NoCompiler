#! target thumb
#! expect call_inc: accept
#! expect inc: accept
#: fn call_inc [x]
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
.globl call_inc
.thumb_func
.type call_inc,%function
call_inc:
    sub sp, #8
    str lr, [sp, #4]
    bl inc
    ldr lr, [sp, #4]
    add sp, #8
    bx lr
.size call_inc, .-call_inc

.globl inc
.thumb_func
.type inc,%function
inc:
    adds r0, #1
    bx lr
.size inc, .-inc
