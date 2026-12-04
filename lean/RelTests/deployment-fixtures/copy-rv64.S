.option norvc
.global _start
_start:
#ifdef EXTRA
    ld a3, 0(a1)
    sd a3, 0(a0)
#else
    ld a2, 0(a1)
    sd a2, 0(a0)
#endif
    ret
