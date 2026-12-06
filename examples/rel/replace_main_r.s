# Whole-program replacement test with a typed main (RelTests/ReplaceRV64Main): main saves ra and
# s1, calls f and g twice in a loop, restores and returns; f and g are the replaced regions.
#: fn main []
#:   frame  16 slots 0, 8
#:   stack  16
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
	addi	s1, s1, -1
	bne	s1, zero, .Lloop
	ld	s1, 0(sp)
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
#: fn g [x]
#:   in     a0: int(x)
#:   out    a0: int
	.globl	g
	.p2align	2
g:
	addi	a0, a0, 1
	addi	a0, a0, 2
	ret
