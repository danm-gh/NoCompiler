# musl 1.2.5 src/exit/_Exit.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): reject (svc #0 is not in the AArch64 profile; RISC-V has ecall)
# Expected now (after running the checker): reject profile, as predicted, until A-12; accept since svc #0 is in the profile under the Linux AArch64 model, as RISC-V accepts the ecall.
#! expect _Exit: accept
#: fn _Exit [c]
#:   in     x0: int(c)
#:   stack  0
#:   exits
	.section .text._Exit,"ax",@progbits
	.globl _Exit
	.p2align 2
	.type _Exit,@function
_Exit:
	sxtw	x9, w0                             // 0: 93407c09
	mov	w8, #94                             // 4: 52800bc8
	mov	x0, x9                              // 8: aa0903e0
	svc	#0                                  // c: d4000001
.Lo10:
	#: inv where false decreases 0
	mov	x0, x9                              // 10: aa0903e0
	mov	w8, #93                             // 14: 52800ba8
	svc	#0                                  // 18: d4000001
	b	.Lo10                                 // 1c: 17fffffd
	.size _Exit, .-_Exit
