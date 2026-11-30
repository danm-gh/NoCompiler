# sum over an array read through its pointer rounded down to 8 bytes (a no-op: the pointer is
# 8-aligned at every iteration, which the type at the loop head says and nothing else does).
#: fn sumalign_l [ρ, n]
#:   in     a0: int(ρ), a1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ
#:   out    a0: int
#:   stack  0
	.text
	.globl	sumalign_l
	.p2align	2
	.type	sumalign_l,@function
sumalign_l:
	li	a2, 0
	beqz	a1, .LBB0_2
.LBB0_1:
	#: inv [k] a0: int(ρ + 8n − 8k), a1: int(k), a2: int where 1 ≤ k ≤ n decreases k
	andi	t0, a0, -8
	ld	a3, 0(t0)
	add	a2, a3, a2
	addi	a1, a1, -1
	addi	a0, a0, 8
	bnez	a1, .LBB0_1
.LBB0_2:
	mv	a0, a2
	ret
.Lfunc_end0:
	.size	sumalign_l, .Lfunc_end0-sumalign_l
