	.text
	.attribute 4, 16
	.attribute 5, "rv64i2p0_m2p0_zba1p0_zbb1p0"
	.option norvc
	.option norelax
	.globl MultiplyByQuantizedMultiplier
	.p2align 2
	.type MultiplyByQuantizedMultiplier,@function
MultiplyByQuantizedMultiplier:
	# Split the shift with signed min/max and fill the multiply issue gap.
	max	a4, a2, zero
	min	a3, zero, a2
	lui	a6, 0x80000
	xor	a5, a1, a6
	sllw	a2, a0, a4
	neg	a3, a3
	xor	a4, a2, a6
	or	a0, a5, a4
	lui	a4, 0x40000
	mul	a1, a2, a1
	bgez	a1, .Lround_product
	lui	a4, 0xc0000
	addiw	a4, a4, 1
.Lround_product:
	beqz	a0, .Lsaturated
	add	a0, a4, a1
	srai	a1, a0, 63
	srli	a1, a1, 33
	add	a0, a0, a1
	srli	a0, a0, 31
	j	.Ldivide
.Lsaturated:
	addiw	a0, a6, -1
.Ldivide:
	li	a1, -1
	sll	a1, a1, a3
	not	a2, a1
	andn	a1, a0, a1
	sraiw	a2, a2, 1
	srliw	a4, a0, 31
	sext.w	a1, a1
	add	a2, a4, a2
	sraw	a0, a0, a3
	slt	a1, a2, a1
	addw	a0, a0, a1
	ret
	.size MultiplyByQuantizedMultiplier, .-MultiplyByQuantizedMultiplier
	.section .note.GNU-stack,"",@progbits
