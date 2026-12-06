# C1 register allocation (RV64). NAME_l original, NAME_r transformed, NAME_bad wrong.
	.text
	.p2align 2

# renaming: (a + b)^2 - a with other temporaries
	.globl rename_l
rename_l:
	add	a2, a0, a1
	mul	a3, a2, a2
	sub	a0, a3, a0
	ret
	.globl rename_r
rename_r:
	add	t0, a1, a0
	mul	t1, t0, t0
	sub	a0, t1, a0
	ret
	.globl rename_bad
rename_bad:
	add	t0, a1, a0
	mul	t1, t0, t0
	sub	a0, t1, a1
	ret

# spill and reload through the stack
	.globl spill_l
spill_l:
	add	a2, a0, a1
	xor	a3, a0, a1
	mul	a0, a2, a3
	ret
	.globl spill_r
spill_r:
	addi	sp, sp, -16
	add	a2, a0, a1
	sd	a2, 8(sp)
	xor	a2, a0, a1
	sd	a2, 0(sp)
	ld	a3, 8(sp)
	ld	a2, 0(sp)
	mul	a0, a3, a2
	addi	sp, sp, 16
	ret

# a callee-saved register used, saved and restored
	.globl calleesaved_l
calleesaved_l:
	slli	a2, a0, 3
	sub	a0, a2, a1
	ret
	.globl calleesaved_r
calleesaved_r:
	addi	sp, sp, -16
	sd	s1, 8(sp)
	slli	s1, a0, 3
	sub	a0, s1, a1
	ld	s1, 8(sp)
	addi	sp, sp, 16
	ret
	.globl calleesaved_bad
calleesaved_bad:
	slli	s1, a0, 3
	sub	a0, s1, a1
	ret

# loop with other registers: sum of n words
	.globl loopregs_l
loopregs_l:
	li	a2, 0
	beqz	a1, 2f
1:	ld	a3, 0(a0)
	add	a2, a2, a3
	addi	a1, a1, -1
	addi	a0, a0, 8
	bnez	a1, 1b
2:	mv	a0, a2
	ret
	.globl loopregs_r
loopregs_r:
	mv	t2, a0
	li	a0, 0
	beqz	a1, 2f
1:	ld	t0, 0(t2)
	addi	t2, t2, 8
	add	a0, t0, a0
	addi	a1, a1, -1
	bnez	a1, 1b
2:	ret

# loop with the accumulator and the pointer spilled to the stack every iteration (-O0 style)
	.globl loopspill_r
loopspill_r:
	addi	sp, sp, -32
	sd	zero, 8(sp)
	sd	a0, 16(sp)
	beqz	a1, 2f
1:	ld	t0, 16(sp)
	ld	t1, 0(t0)
	ld	t2, 8(sp)
	add	t2, t2, t1
	sd	t2, 8(sp)
	addi	t0, t0, 8
	sd	t0, 16(sp)
	addi	a1, a1, -1
	bnez	a1, 1b
2:	ld	a0, 8(sp)
	addi	sp, sp, 32
	ret
	.globl loopspill_bad
loopspill_bad:
	addi	sp, sp, -32
	sd	zero, 8(sp)
	sd	a0, 16(sp)
	beqz	a1, 2f
1:	ld	t0, 16(sp)
	ld	t1, 0(t0)
	ld	t2, 8(sp)
	add	t2, t2, t1
	sd	t2, 16(sp)
	addi	t0, t0, 8
	sd	t0, 16(sp)
	addi	a1, a1, -1
	bnez	a1, 1b
2:	ld	a0, 8(sp)
	addi	sp, sp, 32
	ret
