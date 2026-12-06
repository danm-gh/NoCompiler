#! target thumb
#! expect restore_slot: accept
#: fn restore_slot [x]
#:   in r0: int(x)
#:   out r0: int(x)
#:   stack 4
.syntax unified
.thumb
.text
.globl restore_slot
.thumb_func
.type restore_slot,%function
restore_slot:
    sub sp, #4
    str r0, [sp]
    movs r0, #0
    ldr r0, [sp]
    add sp, #4
    bx lr
.size restore_slot, .-restore_slot
