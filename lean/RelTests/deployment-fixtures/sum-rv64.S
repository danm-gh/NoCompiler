.option norvc
.global _start
_start:
    li a2, 0
    beqz a1, .Ldone
#ifdef EXTRA
    sh3add a1, a1, a0
.Lloop:
    ld a3, 0(a0)
    addi a0, a0, 8
    add a2, a2, a3
    bne a0, a1, .Lloop
#else
.Lloop:
    ld a3, 0(a0)
    add a2, a3, a2
    addi a1, a1, -1
    addi a0, a0, 8
    bnez a1, .Lloop
#endif
.Ldone:
    mv a0, a2
    ret
