# Whole-program replacement with an unchanged typed callee (RelTests/ReplaceCalleeCtx): as
# replace_main, plus h (two arguments, a precondition, its own frame), called after g and unchanged.
#: fn main []
#:   frame  16 slots 0, 8
#:   stack  32
	.text
	.globl	main
	.p2align	2
main:
	addi	sp, sp, -16
	sd	ra, 8(sp)
	sd	s1, 0(sp)
	addi	s1, zero, 2
.Lloop:
	#: inv [k] s1: int(k) where 1 ≤ k ≤ 2 decreases k
	jal	ra, f
	jal	ra, g
	addi	a1, zero, 7
	jal	ra, h
	addi	s1, s1, -1
	bne	s1, zero, .Lloop
	ld	s1, 0(sp)
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret
#: fn h [x, y]
#:   in     a0: int(x), a1: int(y)
#:   where  y ≤ 100
#:   out    a0: int
#:   frame  16 slots 0
#:   stack  16
	.globl	h
	.p2align	2
h:
	addi	sp, sp, -16
	sd	s0, 0(sp)
	add	s0, a0, a1
	addi	a0, s0, 0
	ld	s0, 0(sp)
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
#: fn g [x]
#:   in     a0: int(x)
#:   out    a0: int
	.globl	g
	.p2align	2
g:
	addi	a0, a0, 1
	addi	a0, a0, 2
	ret
