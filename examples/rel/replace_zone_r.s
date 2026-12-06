# Whole-program replacement with a stack zone (RelTests/ReplaceZoneCtx): main calls f in a loop;
# the candidate f spills its argument below the caller's sp (16 bytes the original leaves alone).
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
	addi	s1, s1, -1
	bne	s1, zero, .Lloop
	ld	s1, 0(sp)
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
	sd	a0, 8(sp)
	ld	a0, 8(sp)
	add	a0, a0, a0
	addi	sp, sp, 16
	ret
