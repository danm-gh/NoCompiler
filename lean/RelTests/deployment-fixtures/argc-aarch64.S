.global _start
_start:
    ldr x0, [sp]
#ifdef EXTRA
    add x0, x0, #0
#endif
    mov x8, #93
    svc #0
