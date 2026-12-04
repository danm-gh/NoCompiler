.option norvc
.global _start
_start:
#ifdef EXTRA
    addi a0, a0, 1
    addi a0, a0, 1
#else
    addi a0, a0, 2
#endif
    ret
