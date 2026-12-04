.global _start
_start:
#ifdef EXTRA
    cbz x1, .Lzero
    mov x8, #0
    mov x9, #0
.Lloop:
    ldr x10, [x0, x8, lsl #3]
    add x8, x8, #1
    add x9, x9, x10
    cmp x1, x8
    b.ne .Lloop
    mov x0, x9
    ret
.Lzero:
    mov x0, #0
#else
    cbz x1, .Lzero
    add x8, x0, #0
    mov x0, #0
.Lloop:
    ldr x9, [x8], #8
    sub x1, x1, #1
    add x0, x9, x0
    cbnz x1, .Lloop
    ret
.Lzero:
    mov x0, #0
#endif
    ret
