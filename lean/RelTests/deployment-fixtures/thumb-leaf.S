    .syntax unified
    .thumb
    .global _start
    .type _start, %function
_start:
    ldrd r2, r3, [r0]
    adds r0, r2, r3
    bx lr
