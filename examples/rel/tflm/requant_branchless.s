	.text
	.attribute 4, 16
	.attribute 5, "rv64i2p0_m2p0_zba1p0_zbb1p0"
	.option norvc
	.option norelax
	.globl MultiplyByQuantizedMultiplier
	.p2align 2
	.type MultiplyByQuantizedMultiplier,@function
MultiplyByQuantizedMultiplier:
	# Prepare the clamp and Q31 nudge before the multiply for U74.
	max	a3, a2, zero
	lui	a7, 0x80000
	sllw	a0, a0, a3
	min	a2, zero, a2
	addiw	a7, a7, -1
	lui	a5, 0x40000
	li	a4, 1
	mul	a0, a0, a1
	neg	a2, a2
	add	a0, a0, a5
	sll	a4, a4, a2
	srai	a5, a0, 63

	# Extract the Q31 quotient and clamp the sole positive overflow.
	srai	a0, a0, 31
	addi	a6, a2, 1
	add	a4, a4, a5
	min	a0, a0, a7

	# Divide the doubled numerator by 2^(k+1), including k=0.
	sh1add	a0, a0, a4
	sra	a0, a0, a6
	ret
	.size MultiplyByQuantizedMultiplier, .-MultiplyByQuantizedMultiplier
	.section .note.GNU-stack,"",@progbits
