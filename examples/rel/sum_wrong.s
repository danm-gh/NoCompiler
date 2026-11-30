# A wrong rewrite of sum: the pointer steps by 16.
#: fn sum_wrong [ρ, n]
#:   in     a0: int(ρ), a1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ
#:   out    a0: int
#:   stack  0
	.text
	.globl	sum_wrong
	.p2align	2
	.type	sum_wrong,@function
sum_wrong:
	li	a2, 0
	beqz	a1, .LBB0_2
	sh3add	a1, a1, a0
.LBB0_1:
	#: inv [k] a0: int(ρ + 8n − 8k), a1: int(ρ + 8n), a2: int where 1 ≤ k ≤ n decreases k
	ld	a3, 0(a0)
	addi	a0, a0, 16
	add	a2, a2, a3
	bne	a0, a1, .LBB0_1
.LBB0_2:
	mv	a0, a2
	ret
.Lfunc_end0:
	.size	sum_wrong, .Lfunc_end0-sum_wrong
