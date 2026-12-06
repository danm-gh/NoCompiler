# Whole-program replacement of a function called from two sites (RelTests/ReplaceTwoCtx): main
# calls f twice; at f's entry ra is one of the two return addresses (CtxCert.ras).
#: fn main []
#:   frame  16 slots 8
#:   stack  16
	.text
	.globl	main
	.p2align	2
main:
	addi	sp, sp, -16
	sd	ra, 8(sp)
	jal	ra, f
	jal	ra, f
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret
#: fn f [x]
#:   in     a0: int(x)
#:   out    a0: int
	.globl	f
	.p2align	2
f:
	add	a0, a0, a0
	ret
