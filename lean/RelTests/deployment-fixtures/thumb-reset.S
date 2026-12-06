    .syntax unified
    .thumb
    .section .vectors, "a", %progbits
    .word 0x20004000
    .word reset
    .text
    .global reset
    .thumb_func
reset:
    bl leaf
    b .
    .global leaf
    .thumb_func
leaf:
    bx lr

    .data
    .word 0x12345678
    .bss
    .space 4
