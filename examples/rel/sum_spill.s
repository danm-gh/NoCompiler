# sum with the accumulator in a callee-saved register, saved on the stack: the loop's loads from
# the buffer pass the function's own stack store, so the relational checker needs to know that
# the buffer misses the stack (which the signature says).
#: fn sum_spill [ρ, n]
#:   in     a0: int(ρ), a1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ
#:   out    a0: int
#:   frame  16 slots 8
#:   stack  16
	.text
	.globl	sum_spill
	.p2align	2
	.type	sum_spill,@function
sum_spill:
	addi	sp, sp, -16
	sd	s0, 8(sp)
	li	s0, 0
	beqz	a1, .LBB0_2
.LBB0_1:
	#: inv [k] a0: int(ρ + 8n − 8k), a1: int(k), s0: int where 1 ≤ k ≤ n decreases k
	ld	a3, 0(a0)
	add	s0, s0, a3
	addi	a1, a1, -1
	addi	a0, a0, 8
	bnez	a1, .LBB0_1
.LBB0_2:
	mv	a0, s0
	ld	s0, 8(sp)
	addi	sp, sp, 16
	ret
.Lfunc_end0:
	.size	sum_spill, .Lfunc_end0-sum_spill
