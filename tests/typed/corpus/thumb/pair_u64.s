#! target thumb
#! expect id64: accept
#! expect second64: accept
#! expect signed64: accept
#: fn id64 [x]
#:   in r0:r1: u64(x)
#:   out r0:r1: u64(x)
#:   stack 0
#: fn second64 [a, x]
#:   in r0: int(a), r2:r3: u64(x)
#:   out r0:r1: u64(x)
#:   stack 0
#: fn signed64 [x]
#:   in r0:r1: i64(x)
#:   out r0:r1: i64(x)
#:   stack 0
.syntax unified
.thumb
.text
.globl id64
.thumb_func
.type id64,%function
id64:
    bx lr
.globl second64
.thumb_func
.type second64,%function
second64:
    mov r0, r2
    mov r1, r3
    bx lr
.globl signed64
.thumb_func
.type signed64,%function
signed64:
    bx lr
