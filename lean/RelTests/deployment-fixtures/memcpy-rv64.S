.option norvc
.global _start
_start:
    mv a3, a0
    beqz a2, .Ldone
.Lloop:
#ifdef EXTRA
    lbu a5, 0(a1)
    sb a5, 0(a3)
#else
    lbu a4, 0(a1)
    sb a4, 0(a3)
#endif
    addi a1, a1, 1
    addi a3, a3, 1
    addi a2, a2, -1
    bnez a2, .Lloop
.Ldone:
    ret
