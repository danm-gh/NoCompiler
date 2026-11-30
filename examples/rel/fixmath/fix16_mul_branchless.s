	.text
	.globl fix16_mul
	.p2align 2
	.type fix16_mul,@function
fix16_mul:
	mul	a1, a1, a0
	lui	a2, 8
	lui	a3, 524288
	# Round p / 65536 using p + 32768 - (p < 0).
	srai	a4, a1, 63
	add	a1, a1, a2
	add	a1, a1, a4
	neg	a4, a3
	srai	a1, a1, 16
	# Both clamp endpoints become the overflow sentinel after sext.w.
	min	a1, a1, a4
	max	a1, a1, a3
	sext.w	a0, a1
	ret
	.size fix16_mul, .-fix16_mul
