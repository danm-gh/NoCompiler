// def_binary by symbol on ELF32 (RelTests/DefBinary.lean): two Thumb functions, symbol table kept.
    .syntax unified
    .thumb
    .text
    .globl add1
    .p2align 1
    .thumb_func
    .type add1,%function
add1:
    adds r0, r0, #1
    bx lr
    .size add1, .-add1
    .globl add2
    .p2align 1
    .thumb_func
    .type add2,%function
add2:
    push {r4, lr}
    bl add1
    bl add1
    pop {r4, pc}
    .size add2, .-add2
