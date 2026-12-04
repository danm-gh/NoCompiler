.global _start
_start:
#ifdef EXTRA
    add x0, x0, #1
    add x0, x0, #1
#else
    add x0, x0, #2
#endif
    ret
