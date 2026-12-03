	.text
	.attribute 4, 16
	.attribute 5, "rv64i2p0_m2p0_zba1p0_zbb1p0"
	.option norvc
	.option norelax
	.globl MultiplyByQuantizedMultiplier
	.p2align 2
	.type MultiplyByQuantizedMultiplier,@function
MultiplyByQuantizedMultiplier:
	# Pair the multiply with the clamp constant on X60.
	max	a3, a2, zero
	min	a2, zero, a2
	lui	a5, 0x40000
	sllw	a0, a0, a3
	li	a4, 1
	neg	a2, a2
	lui	a3, 0x80000
	mul	a0, a0, a1
	sll	a4, a4, a2
	addiw	a3, a3, -1
	addi	a6, a2, 1
	add	a0, a0, a5

	# Extract the Q31 quotient and clamp the sole positive overflow.
	srai	a5, a0, 63
	srai	a0, a0, 31
	add	a4, a4, a5
	min	a0, a0, a3

	# Divide the doubled numerator by 2^(k+1), including k=0.
	sh1add	a0, a0, a4
	sra	a0, a0, a6
	ret
	.size MultiplyByQuantizedMultiplier, .-MultiplyByQuantizedMultiplier
	.section .note.GNU-stack,"",@progbits
