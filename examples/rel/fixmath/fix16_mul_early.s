	.text
	.globl fix16_mul
	.p2align 2
	.type fix16_mul,@function
fix16_mul:
	mul	a1, a1, a0
	lui	a0, 524288
	# The original product must fit in 48 signed bits.
	srai	a2, a1, 63
	srai	a3, a1, 47
	bne	a2, a3, .Lreturn
	# After the negative nudge, rotate bit 15 to the top. The low
	# word now holds bits 16 through 47 for the wrapping addw.
	add	a1, a1, a2
	rori	a1, a1, 16
	srli	a2, a1, 63
	addw	a0, a1, a2
.Lreturn:
	ret
	.size fix16_mul, .-fix16_mul
