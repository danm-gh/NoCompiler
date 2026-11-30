# copysum_l with the summed word loaded again after the store to d: the same value only because
# d misses s (the capabilities), at every iteration (the types at the loop head).
#: fn copysum_r [d, s, n]
#:   in     a0: int(d), a1: int(s), a2: int(n)
#:   borrow s ↦ bytes[8n] ro
#:   borrow d ↦ bytes[8n] rw
#:   where  8 ∣ s, 8 ∣ d
#:   out    a0: int
#:   stack  0
	.text
	.globl	copysum_r
	.p2align	2
	.type	copysum_r,@function
copysum_r:
	li	a3, 0
	beqz	a2, .LBB0_2
.LBB0_1:
	#: inv [k] a0: int(d + 8n − 8k), a1: int(s + 8n − 8k), a2: int(k), a3: int where 1 ≤ k ≤ n decreases k
	ld	a4, 0(a1)
	sd	a4, 0(a0)
	ld	a5, 0(a1)
	add	a3, a3, a5
	addi	a0, a0, 8
	addi	a1, a1, 8
	addi	a2, a2, -1
	bnez	a2, .LBB0_1
.LBB0_2:
	mv	a0, a3
	ret
.Lfunc_end0:
	.size	copysum_r, .Lfunc_end0-copysum_r
