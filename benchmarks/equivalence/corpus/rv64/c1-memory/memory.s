# C1 memory layout and memory operations (RV64). NAME_l original, NAME_r transformed, NAME_bad wrong.
	.text
	.p2align 2

# two stores to disjoint offsets of one buffer, in the other order
	.globl storeswap_l
storeswap_l:
	sd	a1, 0(a0)
	sd	a2, 8(a0)
	ret
	.globl storeswap_r
storeswap_r:
	sd	a2, 8(a0)
	sd	a1, 0(a0)
	ret

# stores through two pointers in the other order: equal when p and q are disjoint
	.globl storeptr_l
storeptr_l:
	sd	a2, 0(a0)
	sd	a3, 0(a1)
	ret
	.globl storeptr_r
storeptr_r:
	sd	a3, 0(a1)
	sd	a2, 0(a0)
	ret

# store-to-load forwarding
	.globl forward_l
forward_l:
	sd	a1, 0(a0)
	ld	a0, 0(a0)
	ret
	.globl forward_r
forward_r:
	sd	a1, 0(a0)
	mv	a0, a1
	ret

# redundant load elimination
	.globl rle_l
rle_l:
	ld	a1, 0(a0)
	ld	a2, 0(a0)
	mul	a0, a1, a2
	ret
	.globl rle_r
rle_r:
	ld	a1, 0(a0)
	mul	a0, a1, a1
	ret

# a load reused across a store through another pointer: equal when the pointers are disjoint
	.globl reuse_l
reuse_l:
	ld	a3, 0(a1)
	sd	a2, 0(a0)
	ld	a4, 0(a1)
	add	a0, a3, a4
	ret
	.globl reuse_r
reuse_r:
	ld	a3, 0(a1)
	sd	a2, 0(a0)
	slli	a0, a3, 1
	ret

# store merging: eight byte stores of a word, little-endian, against one doubleword store
	.globl storemerge_l
storemerge_l:
	sb	a1, 0(a0)
	srli	t0, a1, 8
	sb	t0, 1(a0)
	srli	t0, a1, 16
	sb	t0, 2(a0)
	srli	t0, a1, 24
	sb	t0, 3(a0)
	srli	t0, a1, 32
	sb	t0, 4(a0)
	srli	t0, a1, 40
	sb	t0, 5(a0)
	srli	t0, a1, 48
	sb	t0, 6(a0)
	srli	t0, a1, 56
	sb	t0, 7(a0)
	ret
	.globl storemerge_r
storemerge_r:
	sd	a1, 0(a0)
	ret
	.globl storemerge_bad
storemerge_bad:
	sw	a1, 0(a0)
	ret

# load widening: two byte loads combined against one halfword load
	.globl loadwiden_l
loadwiden_l:
	lbu	a1, 0(a0)
	lbu	a2, 1(a0)
	slli	a2, a2, 8
	or	a0, a1, a2
	ret
	.globl loadwiden_r
loadwiden_r:
	lhu	a0, 0(a0)
	ret
	.globl loadwiden_bad
loadwiden_bad:
	lh	a0, 0(a0)
	ret

# stack layout: two locals at swapped frame offsets
	.globl frame_l
frame_l:
	addi	sp, sp, -16
	sd	a0, 0(sp)
	sd	a1, 8(sp)
	ld	a2, 0(sp)
	ld	a3, 8(sp)
	sub	a0, a2, a3
	addi	sp, sp, 16
	ret
	.globl frame_r
frame_r:
	addi	sp, sp, -32
	sd	a1, 16(sp)
	sd	a0, 24(sp)
	ld	a3, 16(sp)
	ld	a2, 24(sp)
	sub	a0, a2, a3
	addi	sp, sp, 32
	ret

# copy n bytes: a byte loop against a doubleword loop (n a multiple of 8)
	.globl copy8_l
copy8_l:
	beqz	a2, 2f
1:	lbu	t0, 0(a1)
	sb	t0, 0(a0)
	addi	a0, a0, 1
	addi	a1, a1, 1
	addi	a2, a2, -1
	bnez	a2, 1b
2:	ret
	.globl copy8_r
copy8_r:
	srli	a2, a2, 3
	beqz	a2, 2f
1:	ld	t0, 0(a1)
	sd	t0, 0(a0)
	addi	a0, a0, 8
	addi	a1, a1, 8
	addi	a2, a2, -1
	bnez	a2, 1b
2:	ret
