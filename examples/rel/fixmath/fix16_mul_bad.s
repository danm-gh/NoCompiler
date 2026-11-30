	.text
	.globl fix16_mul
	.p2align 2
	.type fix16_mul,@function
fix16_mul:
	mul	a1, a1, a0
	lui	a2, 8
	# BROKEN ON PURPOSE: the sign correction is added the wrong way (p + 32768 + (p < 0)).
	srai	a3, a1, 63
	add	a1, a1, a2
	sub	a1, a1, a3
	srai	a1, a1, 16
	# Check the rounded value against its signed 32-bit representation.
	sext.w	a0, a1
	beq	a0, a1, .Lreturn
	lui	a0, 524288
.Lreturn:
	ret
	.size fix16_mul, .-fix16_mul
