.option norvc
.global _start
_start:
#ifdef BSS
    jal ra, frame
#else
    ld a0, 0(sp)
#ifdef EXTRA
    addi a0, a0, 0
#endif
#endif
    li a7, 93
    ecall

#ifdef BSS
// Same leaf as TypedTests.Frame, entered from the linked _start.
frame:
    addi sp, sp, -32
    sd ra, 24(sp)
    sd zero, 0(sp)
    ld a0, 0(sp)
    ld ra, 24(sp)
    addi sp, sp, 32
    ret

.section .data
.byte 42
.section .bss
.space 15
.section .bss.pure,"aw",@nobits
.space 17
#endif
