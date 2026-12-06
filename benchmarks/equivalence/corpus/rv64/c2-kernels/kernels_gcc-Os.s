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
	mv	a5,a0
	sh3add	a1,a1,a0
	li	a0,0
.L2:
	bne	a5,a1,.L3
	ret
.L3:
	ld	a4,0(a5)
	addi	a5,a5,8
	add	a0,a0,a4
	j	.L2
	.size	k_sum, .-k_sum
	.align	2
	.globl	k_dot
	.type	k_dot, @function
k_dot:
	slli	a2,a2,3
	li	a5,0
	li	a4,0
.L5:
	bne	a5,a2,.L6
	mv	a0,a4
	ret
.L6:
	add	a3,a0,a5
	add	a6,a1,a5
	ld	a3,0(a3)
	ld	a6,0(a6)
	addi	a5,a5,8
	mul	a3,a3,a6
	add	a4,a4,a3
	j	.L5
	.size	k_dot, .-k_dot
	.align	2
	.globl	k_fill
	.type	k_fill, @function
k_fill:
	sh3add	a1,a1,a0
.L8:
	bne	a0,a1,.L9
	ret
.L9:
	sd	a2,0(a0)
	addi	a0,a0,8
	j	.L8
	.size	k_fill, .-k_fill
	.align	2
	.globl	k_copy
	.type	k_copy, @function
k_copy:
	slli	a2,a2,3
	li	a5,0
.L11:
	bne	a5,a2,.L12
	ret
.L12:
	add	a3,a1,a5
	ld	a3,0(a3)
	add	a4,a0,a5
	addi	a5,a5,8
	sd	a3,0(a4)
	j	.L11
	.size	k_copy, .-k_copy
	.align	2
	.globl	k_strnlen
	.type	k_strnlen, @function
k_strnlen:
	li	a5,0
.L14:
	beq	a5,a1,.L13
	add	a4,a0,a5
	lbu	a4,0(a4)
	bne	a4,zero,.L16
.L13:
	mv	a0,a5
	ret
.L16:
	addi	a5,a5,1
	j	.L14
	.size	k_strnlen, .-k_strnlen
	.align	2
	.globl	k_clamp
	.type	k_clamp, @function
k_clamp:
	blt	a0,a1,.L19
	min	a1,a0,a2
.L19:
	mv	a0,a1
	ret
	.size	k_clamp, .-k_clamp
	.align	2
	.globl	k_absdiff
	.type	k_absdiff, @function
k_absdiff:
	ble	a0,a1,.L21
	sub	a0,a0,a1
	ret
.L21:
	sub	a0,a1,a0
	ret
	.size	k_absdiff, .-k_absdiff
	.align	2
	.globl	k_popcount
	.type	k_popcount, @function
k_popcount:
	cpop	a0,a0
	ret
	.size	k_popcount, .-k_popcount
	.align	2
	.globl	k_maxv
	.type	k_maxv, @function
k_maxv:
	ld	a4,0(a0)
	li	a5,1
.L25:
	bltu	a5,a1,.L26
	mv	a0,a4
	ret
.L26:
	sh3add	a3,a5,a0
	ld	a3,0(a3)
	addi	a5,a5,1
	max	a4,a4,a3
	j	.L25
	.size	k_maxv, .-k_maxv
	.align	2
	.globl	k_bytesum
	.type	k_bytesum, @function
k_bytesum:
	li	a5,0
	li	a4,0
.L28:
	bne	a5,a1,.L29
	mv	a0,a4
	ret
.L29:
	add	a3,a0,a5
	lb	a3,0(a3)
	addi	a5,a5,1
	add	a4,a4,a3
	j	.L28
	.size	k_bytesum, .-k_bytesum
	.align	2
	.globl	k_axpy32
	.type	k_axpy32, @function
k_axpy32:
	sh2add	a3,a3,a0
.L31:
	bne	a0,a3,.L32
	ret
.L32:
	lw	a4,0(a1)
	lw	a5,0(a0)
	addi	a1,a1,4
	mulw	a4,a4,a2
	addi	a0,a0,4
	addw	a5,a5,a4
	sw	a5,-4(a0)
	j	.L31
	.size	k_axpy32, .-k_axpy32
	.align	2
	.globl	k_memcmp
	.type	k_memcmp, @function
k_memcmp:
	li	a5,0
.L34:
	bne	a5,a2,.L37
	li	a0,0
.L36:
	ret
.L37:
	add	a4,a0,a5
	lbu	a3,0(a4)
	add	a4,a1,a5
	lbu	a4,0(a4)
	beq	a3,a4,.L35
	li	a0,1
	bgeu	a3,a4,.L36
	li	a0,-1
	ret
.L35:
	addi	a5,a5,1
	j	.L34
	.size	k_memcmp, .-k_memcmp
	.align	2
	.globl	k_crc32
	.type	k_crc32, @function
k_crc32:
	li	a3,-306675712
	li	a4,0
	li	a5,-1
	addi	a3,a3,800
.L40:
	bne	a4,a1,.L42
	not	a0,a5
	ret
.L42:
	add	a2,a0,a4
	lbu	a2,0(a2)
	xor	a5,a5,a2
	li	a2,8
.L41:
	slli	a7,a5,63
	srliw	a6,a5,1
	srai	a5,a7,63
	and	a5,a5,a3
	addiw	a2,a2,-1
	xor	a5,a6,a5
	bne	a2,zero,.L41
	addi	a4,a4,1
	j	.L40
	.size	k_crc32, .-k_crc32
	.align	2
	.globl	k_nibsq
	.type	k_nibsq, @function
k_nibsq:
	lui	a2,%hi(.LANCHOR0)
	li	a4,0
	li	a3,0
	addi	a2,a2,%lo(.LANCHOR0)
	li	a1,64
.L45:
	srl	a5,a0,a4
	andi	a5,a5,15
	add	a5,a2,a5
	lbu	a5,0(a5)
	addiw	a4,a4,4
	add	a3,a3,a5
	bne	a4,a1,.L45
	mv	a0,a3
	ret
	.size	k_nibsq, .-k_nibsq
	.align	2
	.globl	k_satadd
	.type	k_satadd, @function
k_satadd:
	li	a5,-2147483648
	add	a1,a0,a1
	xori	a0,a5,-1
	bgt	a1,a0,.L48
	mv	a0,a5
	blt	a1,a5,.L48
	sext.w	a0,a1
.L48:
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
