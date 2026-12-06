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
	slli	a1,a1,3
	mv	a5,a0
	add	a1,a0,a1
	li	a0,0
.L3:
	ld	a4,0(a5)
	addi	a5,a5,8
	add	a0,a0,a4
	bne	a5,a1,.L3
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
	slli	a2,a2,3
	mv	a5,a0
	add	a2,a0,a2
	li	a0,0
.L9:
	ld	a4,0(a5)
	ld	a3,0(a1)
	addi	a5,a5,8
	addi	a1,a1,8
	mul	a4,a4,a3
	add	a0,a0,a4
	bne	a5,a2,.L9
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
	slli	a1,a1,3
	add	a1,a0,a1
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
	slli	a2,a2,3
	add	a2,a1,a2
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
	mv	a1,a0
	bgt	a0,a2,.L35
.L33:
	mv	a0,a1
	ret
.L35:
	mv	a1,a2
	mv	a0,a1
	ret
	.size	k_clamp, .-k_clamp
	.align	2
	.globl	k_absdiff
	.type	k_absdiff, @function
k_absdiff:
	ble	a0,a1,.L37
	sub	a0,a0,a1
	ret
.L37:
	sub	a0,a1,a0
	ret
	.size	k_absdiff, .-k_absdiff
	.align	2
	.globl	k_popcount
	.type	k_popcount, @function
k_popcount:
	mv	a5,a0
	li	a0,0
	beq	a5,zero,.L42
.L41:
	addi	a4,a5,-1
	and	a5,a5,a4
	addi	a0,a0,1
	bne	a5,zero,.L41
	ret
.L42:
	ret
	.size	k_popcount, .-k_popcount
	.align	2
	.globl	k_maxv
	.type	k_maxv, @function
k_maxv:
	li	a4,1
	mv	a5,a0
	ld	a0,0(a0)
	bleu	a1,a4,.L44
	slli	a1,a1,3
	add	a1,a5,a1
	addi	a5,a5,8
.L47:
	ld	a4,0(a5)
	addi	a5,a5,8
	bge	a0,a4,.L46
	mv	a0,a4
.L46:
	bne	a5,a1,.L47
.L44:
	ret
	.size	k_maxv, .-k_maxv
	.align	2
	.globl	k_bytesum
	.type	k_bytesum, @function
k_bytesum:
	beq	a1,zero,.L52
	mv	a5,a0
	add	a1,a0,a1
	li	a0,0
.L51:
	lb	a4,0(a5)
	addi	a5,a5,1
	add	a0,a0,a4
	bne	a5,a1,.L51
	ret
.L52:
	li	a0,0
	ret
	.size	k_bytesum, .-k_bytesum
	.align	2
	.globl	k_axpy32
	.type	k_axpy32, @function
k_axpy32:
	beq	a3,zero,.L54
	slli	a3,a3,2
	add	a3,a0,a3
.L56:
	lw	a4,0(a1)
	lw	a5,0(a0)
	addi	a0,a0,4
	mulw	a4,a4,a2
	addi	a1,a1,4
	addw	a5,a5,a4
	sw	a5,-4(a0)
	bne	a0,a3,.L56
.L54:
	ret
	.size	k_axpy32, .-k_axpy32
	.align	2
	.globl	k_memcmp
	.type	k_memcmp, @function
k_memcmp:
	beq	a2,zero,.L65
	add	a2,a0,a2
	j	.L64
.L63:
	beq	a0,a2,.L65
.L64:
	lbu	a4,0(a0)
	lbu	a5,0(a1)
	addi	a0,a0,1
	addi	a1,a1,1
	beq	a4,a5,.L63
	li	a0,1
	bgeu	a4,a5,.L62
	li	a0,-1
	ret
.L65:
	li	a0,0
.L62:
	ret
	.size	k_memcmp, .-k_memcmp
	.align	2
	.globl	k_crc32
	.type	k_crc32, @function
k_crc32:
	beq	a1,zero,.L72
	li	a2,-306675712
	add	a6,a0,a1
	addi	a2,a2,800
	li	a5,-1
.L71:
	lbu	a4,0(a0)
	li	a3,8
	xor	a5,a5,a4
.L70:
	slli	a1,a5,63
	srai	a4,a1,63
	and	a4,a4,a2
	srliw	a5,a5,1
	addiw	a3,a3,-1
	xor	a5,a5,a4
	bne	a3,zero,.L70
	addi	a0,a0,1
	bne	a0,a6,.L71
	not	a0,a5
	ret
.L72:
	li	a0,0
	ret
	.size	k_crc32, .-k_crc32
	.align	2
	.globl	k_nibsq
	.type	k_nibsq, @function
k_nibsq:
	lui	a2,%hi(.LANCHOR0)
	addi	a2,a2,%lo(.LANCHOR0)
	li	a4,0
	li	a3,0
	li	a1,64
.L76:
	srl	a5,a0,a4
	andi	a5,a5,15
	add	a5,a2,a5
	lbu	a5,0(a5)
	addiw	a4,a4,4
	add	a3,a3,a5
	bne	a4,a1,.L76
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
	bgt	a1,a0,.L79
	blt	a1,a5,.L81
	sext.w	a0,a1
	ret
.L81:
	mv	a0,a5
.L79:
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
