# Whole-program replacement with an added helper (RelTests/ReplaceHelperCtx): main calls f; the
# candidate f calls a new helper h (placed after f), saving ra in its frame (the stack zone).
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
	jal	ra, h
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret
#: fn h [x]
#:   in     a0: int(x)
#:   out    a0: int
	.globl	h
	.p2align	2
h:
	add	a0, a0, a0
	ret
