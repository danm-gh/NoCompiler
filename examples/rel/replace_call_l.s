# Whole-program replacement where the replaced function calls an unchanged one
# (RelTests/ReplaceCallCtx): main calls f; f (replaced) saves ra, calls g (unchanged, the same
# code at the same address in both programs) and doubles its result.
#: fn main []
#:   frame  16 slots 8
#:   stack  32
	.text
	.globl	main
	.p2align	2
main:
	addi	sp, sp, -16
	sd	ra, 8(sp)
	jal	ra, f
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret
#: fn f [x]
#:   in     a0: int(x)
#:   out    a0: int
#:   frame  16 slots 8
#:   stack  16
	.globl	f
	.p2align	2
f:
	addi	sp, sp, -16
	sd	ra, 8(sp)
	jal	ra, g
	slli	a0, a0, 1
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret
#: fn g [x]
#:   in     a0: int(x)
#:   out    a0: int
#:   stack  0
	.globl	g
	.p2align	2
g:
	addi	a0, a0, 3
	ret
