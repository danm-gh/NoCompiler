# Whole-program replacement with a syscall in shared code (RelTests/ReplaceSysCtx): main calls f
# and exits (status 0) when f's result is 0, else returns (ecall in main, which both programs
# share); f is the replaced region.
#: fn main []
#:   frame  16 slots 8
#:   stack  16
#:   exits
	.text
	.globl	main
	.p2align	2
main:
	addi	sp, sp, -16
	sd	ra, 8(sp)
	jal	ra, f
	bnez	a0, .Ldone
	li	a7, 93
	ecall
.Ldone:
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret
#: fn f [x]
#:   in     a0: int(x)
#:   out    a0: int
	.globl	f
	.p2align	2
f:
	slli	a0, a0, 1
	ret
