	.file	"kernels.c"
	.option nopic
	.option norelax
	.attribute unaligned_access, 0
	.attribute stack_align, 16
	.text
	.align	2
	.globl	k_sum
	.type	k_sum, @function
k_sum:
	beq	a1,zero,.L4
	mv	a5,a0
	sh3add	a1,a1,a0
	li	a0,0
.L3:
	ld	a4,0(a5)
	addi	a5,a5,8
	add	a0,a0,a4
	bne	a1,a5,.L3
	ret
.L4:
	li	a0,0
	ret
	.size	k_sum, .-k_sum
	.align	2
	.globl	k_dot
	.type	k_dot, @function
k_dot:
	beq	a2,zero,.L10
	mv	a5,a0
	sh3add	a2,a2,a0
	li	a0,0
.L9:
	ld	a4,0(a5)
	ld	a3,0(a1)
	addi	a5,a5,8
	addi	a1,a1,8
	mul	a4,a4,a3
	add	a0,a0,a4
	bne	a2,a5,.L9
	ret
.L10:
	li	a0,0
	ret
	.size	k_dot, .-k_dot
	.align	2
	.globl	k_fill
	.type	k_fill, @function
k_fill:
	beq	a1,zero,.L12
	sh3add	a1,a1,a0
.L14:
	sd	a2,0(a0)
	addi	a0,a0,8
	bne	a0,a1,.L14
.L12:
	ret
	.size	k_fill, .-k_fill
	.align	2
	.globl	k_copy
	.type	k_copy, @function
k_copy:
	beq	a2,zero,.L19
	sh3add	a2,a2,a1
.L21:
	ld	a5,0(a1)
	addi	a1,a1,8
	addi	a0,a0,8
	sd	a5,-8(a0)
	bne	a1,a2,.L21
.L19:
	ret
	.size	k_copy, .-k_copy
	.align	2
	.globl	k_strnlen
	.type	k_strnlen, @function
k_strnlen:
	li	a5,0
	bne	a1,zero,.L27
	j	.L28
.L29:
	addi	a5,a5,1
	beq	a1,a5,.L28
.L27:
	add	a4,a0,a5
	lbu	a4,0(a4)
	bne	a4,zero,.L29
	mv	a1,a5
.L28:
	mv	a0,a1
	ret
	.size	k_strnlen, .-k_strnlen
	.align	2
	.globl	k_clamp
	.type	k_clamp, @function
k_clamp:
	blt	a0,a1,.L33
	min	a1,a0,a2
.L33:
	mv	a0,a1
	ret
	.size	k_clamp, .-k_clamp
	.align	2
	.globl	k_absdiff
	.type	k_absdiff, @function
k_absdiff:
	ble	a0,a1,.L35
	sub	a0,a0,a1
	ret
.L35:
	sub	a0,a1,a0
	ret
	.size	k_absdiff, .-k_absdiff
	.align	2
	.globl	k_popcount
	.type	k_popcount, @function
k_popcount:
	beq	a0,zero,.L37
	cpop	a0,a0
.L37:
	ret
	.size	k_popcount, .-k_popcount
	.align	2
	.globl	k_maxv
	.type	k_maxv, @function
k_maxv:
	li	a4,1
	mv	a5,a0
	ld	a0,0(a0)
	bleu	a1,a4,.L40
	sh3add	a1,a1,a5
	addi	a5,a5,8
.L42:
	ld	a4,0(a5)
	addi	a5,a5,8
	max	a0,a0,a4
	bne	a1,a5,.L42
.L40:
	ret
	.size	k_maxv, .-k_maxv
	.align	2
	.globl	k_bytesum
	.type	k_bytesum, @function
k_bytesum:
	beq	a1,zero,.L47
	mv	a5,a0
	add	a1,a0,a1
	li	a0,0
.L46:
	lb	a4,0(a5)
	addi	a5,a5,1
	add	a0,a0,a4
	bne	a1,a5,.L46
	ret
.L47:
	li	a0,0
	ret
	.size	k_bytesum, .-k_bytesum
	.align	2
	.globl	k_axpy32
	.type	k_axpy32, @function
k_axpy32:
	beq	a3,zero,.L49
	sh2add	a3,a3,a0
.L51:
	lw	a4,0(a1)
	lw	a5,0(a0)
	addi	a0,a0,4
	mulw	a4,a4,a2
	addi	a1,a1,4
	addw	a5,a5,a4
	sw	a5,-4(a0)
	bne	a3,a0,.L51
.L49:
	ret
	.size	k_axpy32, .-k_axpy32
	.align	2
	.globl	k_memcmp
	.type	k_memcmp, @function
k_memcmp:
	beq	a2,zero,.L60
	add	a2,a0,a2
	j	.L59
.L58:
	beq	a0,a2,.L60
.L59:
	lbu	a4,0(a0)
	lbu	a5,0(a1)
	addi	a0,a0,1
	addi	a1,a1,1
	beq	a4,a5,.L58
	li	a0,1
	bgeu	a4,a5,.L57
	li	a0,-1
	ret
.L60:
	li	a0,0
.L57:
	ret
	.size	k_memcmp, .-k_memcmp
	.align	2
	.globl	k_crc32
	.type	k_crc32, @function
k_crc32:
	beq	a1,zero,.L66
	li	a4,-306675712
	add	a2,a0,a1
	addi	a4,a4,800
	li	a5,-1
.L65:
	lbu	a3,0(a0)
	addi	a0,a0,1
	xor	a5,a5,a3
	slli	a1,a5,63
	srai	a3,a1,63
	and	a3,a3,a4
	srliw	a5,a5,1
	xor	a5,a5,a3
	slli	a1,a5,63
	srai	a3,a1,63
	and	a3,a3,a4
	srliw	a5,a5,1
	xor	a5,a5,a3
	slli	a1,a5,63
	srai	a3,a1,63
	and	a3,a3,a4
	srliw	a5,a5,1
	xor	a5,a5,a3
	slli	a1,a5,63
	srai	a3,a1,63
	and	a3,a3,a4
	srliw	a5,a5,1
	xor	a5,a5,a3
	slli	a1,a5,63
	srai	a3,a1,63
	and	a3,a3,a4
	srliw	a5,a5,1
	xor	a5,a5,a3
	slli	a1,a5,63
	srai	a3,a1,63
	and	a3,a3,a4
	srliw	a5,a5,1
	xor	a5,a5,a3
	slli	a1,a5,63
	srai	a3,a1,63
	and	a3,a3,a4
	srliw	a5,a5,1
	xor	a5,a5,a3
	slli	a1,a5,63
	srai	a3,a1,63
	and	a3,a3,a4
	srliw	a5,a5,1
	xor	a5,a5,a3
	bne	a2,a0,.L65
	not	a0,a5
	ret
.L66:
	li	a0,0
	ret
	.size	k_crc32, .-k_crc32
	.align	2
	.globl	k_nibsq
	.type	k_nibsq, @function
k_nibsq:
	lui	a4,%hi(.LANCHOR0)
	addi	a4,a4,%lo(.LANCHOR0)
	srli	a5,a0,60
	andi	a3,a0,15
	srli	a1,a0,4
	add	a3,a4,a3
	add	a5,a4,a5
	srli	a2,a0,8
	andi	a1,a1,15
	lbu	a7,0(a3)
	add	a1,a4,a1
	lbu	a5,0(a5)
	srli	a3,a0,12
	andi	a2,a2,15
	lbu	a6,0(a1)
	add	a2,a4,a2
	srli	a1,a0,16
	andi	a3,a3,15
	lbu	t1,0(a2)
	add	a3,a4,a3
	srli	a2,a0,20
	andi	a1,a1,15
	add	a1,a4,a1
	add	a5,a5,a7
	andi	a2,a2,15
	lbu	a7,0(a3)
	srli	a3,a0,24
	add	a2,a4,a2
	add	a5,a5,a6
	andi	a3,a3,15
	lbu	a6,0(a1)
	add	a3,a4,a3
	add	a5,a5,t1
	srli	a1,a0,32
	lbu	t1,0(a2)
	srliw	a2,a0,28
	add	a5,a5,a7
	andi	a1,a1,15
	lbu	a7,0(a3)
	add	a3,a4,a2
	srli	a2,a0,36
	add	a1,a4,a1
	add	a5,a5,a6
	andi	a2,a2,15
	lbu	a6,0(a3)
	srli	a3,a0,40
	add	a2,a4,a2
	add	a5,a5,t1
	andi	a3,a3,15
	lbu	t1,0(a1)
	srli	a1,a0,44
	add	a3,a4,a3
	add	a5,a5,a7
	andi	a1,a1,15
	lbu	a7,0(a2)
	srli	a2,a0,48
	add	a5,a5,a6
	add	a1,a4,a1
	lbu	a6,0(a3)
	andi	a2,a2,15
	srli	a3,a0,52
	lbu	a1,0(a1)
	add	a5,a5,t1
	add	a2,a4,a2
	andi	a3,a3,15
	srli	a0,a0,56
	lbu	a2,0(a2)
	add	a5,a5,a7
	add	a3,a4,a3
	andi	a0,a0,15
	lbu	a3,0(a3)
	add	a5,a5,a6
	add	a4,a4,a0
	lbu	a0,0(a4)
	add	a5,a5,a1
	add	a5,a5,a2
	add	a5,a5,a3
	add	a0,a5,a0
	ret
	.size	k_nibsq, .-k_nibsq
	.align	2
	.globl	k_satadd
	.type	k_satadd, @function
k_satadd:
	li	a5,-2147483648
	add	a1,a0,a1
	xori	a0,a5,-1
	bgt	a1,a0,.L70
	blt	a1,a5,.L72
	sext.w	a0,a1
	ret
.L72:
	mv	a0,a5
.L70:
	ret
	.size	k_satadd, .-k_satadd
	.align	2
	.globl	k_mulhi
	.type	k_mulhi, @function
k_mulhi:
	mulhu	a0,a0,a1
	ret
	.size	k_mulhi, .-k_mulhi
	.section	.rodata
	.align	3
	.set	.LANCHOR0,. + 0
	.type	sq, @object
	.size	sq, 16
sq:
	.byte	0, 1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225
	.ident	"GCC: (xPack GNU RISC-V Embedded GCC x86_64) 15.2.0"
	.section	.note.GNU-stack,"",@progbits
