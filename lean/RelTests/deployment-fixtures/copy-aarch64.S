.global _start
_start:
#ifdef EXTRA
    ldr x3, [x1]
    str x3, [x0]
#else
    ldr x2, [x1]
    str x2, [x0]
#endif
    ret
