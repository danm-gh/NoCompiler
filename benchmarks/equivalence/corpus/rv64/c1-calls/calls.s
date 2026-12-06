# C1 calls inside one image (RV64). NAME_l original, NAME_r transformed, NAME_bad wrong.
# helper(a, b) = 3a - b, a leaf in the same image.
	.text
	.p2align 2
	.globl helper
helper:
	sh1add	a0, a0, a0
	sub	a0, a0, a1
	ret

# inlining: f(a, b, c) = helper(a, b) + c
	.globl inline_l
inline_l:
	addi	sp, sp, -16
	sd	ra, 8(sp)
	sd	s0, 0(sp)
	mv	s0, a2
	call	helper
	add	a0, a0, s0
	ld	s0, 0(sp)
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret
	.globl inline_r
inline_r:
	sh1add	a0, a0, a0
	sub	a0, a0, a1
	add	a0, a0, a2
	ret
	.globl inline_bad
inline_bad:
	addi	sp, sp, -16
	sd	ra, 8(sp)
	sd	s0, 0(sp)
	mv	s0, a2
	mv	t0, a0
	mv	a0, a1
	mv	a1, t0
	call	helper
	add	a0, a0, s0
	ld	s0, 0(sp)
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret

# tail call: g(a, b) = helper(a + 1, b) by call-and-return against a jump
	.globl tail_l
tail_l:
	addi	sp, sp, -16
	sd	ra, 8(sp)
	addi	a0, a0, 1
	call	helper
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret
	.globl tail_r
tail_r:
	addi	a0, a0, 1
	tail	helper

# outlining: the inlined form against a call (the reverse of inlining)
	.globl outline_l
outline_l:
	sh1add	a0, a0, a0
	sub	a0, a0, a1
	add	a0, a0, a2
	ret

# helper called twice: h(a, b) = helper(helper(a, b), a)
	.globl twice_l
twice_l:
	addi	sp, sp, -16
	sd	ra, 8(sp)
	sd	s0, 0(sp)
	mv	s0, a0
	call	helper
	mv	a1, s0
	call	helper
	ld	s0, 0(sp)
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret
	.globl twice_r
twice_r:
	sh1add	t0, a0, a0
	sub	t0, t0, a1
	sh1add	t0, t0, t0
	sub	a0, t0, a0
	ret

# frame pointer set up against none
	.globl frame_l
frame_l:
	mul	a0, a0, a1
	addi	a0, a0, 5
	ret
	.globl frame_r
frame_r:
	addi	sp, sp, -16
	sd	ra, 8(sp)
	sd	s0, 0(sp)
	addi	s0, sp, 16
	mul	a0, a0, a1
	addi	a0, a0, 5
	ld	s0, 0(sp)
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret
