    .syntax unified
    .thumb
    .section .vectors, "a", %progbits
    .word 0x20004000
    .word reset
    .text
    .global reset
    .thumb_func
reset:
#ifdef INITIALIZE
    ldr r0, =_data_load
    ldr r1, =_data_start
    ldr r2, [r0]
    str r2, [r1]
    movs r2, #0
    str r2, [r1, #4]
#endif
    bl leaf
    b .
    .global leaf
    .thumb_func
leaf:
#ifdef INITIALIZE
#ifdef REPLACEMENT
    mov r0, r0
#else
    nop
#endif
#endif
    bx lr

    .data
    .word 0x12345678
    .bss
    .space 4
