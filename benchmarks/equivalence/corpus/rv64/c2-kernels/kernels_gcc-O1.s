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
	sh3add	a3,a1,a0
	li	a0,0
.L3:
	ld	a4,0(a5)
	add	a0,a0,a4
	addi	a5,a5,8
	bne	a5,a3,.L3
	ret
.L4:
	mv	a0,a1
	ret
	.size	k_sum, .-k_sum
	.align	2
	.globl	k_dot
	.type	k_dot, @function
k_dot:
	beq	a2,zero,.L9
	mv	a5,a0
	sh3add	a2,a2,a0
	li	a0,0
.L8:
	ld	a4,0(a5)
	ld	a3,0(a1)
	mul	a4,a4,a3
	add	a0,a0,a4
	addi	a5,a5,8
	addi	a1,a1,8
	bne	a5,a2,.L8
	ret
.L9:
	mv	a0,a2
	ret
	.size	k_dot, .-k_dot
	.align	2
	.globl	k_fill
	.type	k_fill, @function
k_fill:
	beq	a1,zero,.L11
	mv	a5,a0
	sh3add	a1,a1,a0
.L13:
	sd	a2,0(a5)
	addi	a5,a5,8
	bne	a5,a1,.L13
.L11:
	ret
	.size	k_fill, .-k_fill
	.align	2
	.globl	k_copy
	.type	k_copy, @function
k_copy:
	beq	a2,zero,.L15
	mv	a5,a1
	sh3add	a2,a2,a1
.L17:
	ld	a4,0(a5)
	sd	a4,0(a0)
	addi	a5,a5,8
	addi	a0,a0,8
	bne	a5,a2,.L17
.L15:
	ret
	.size	k_copy, .-k_copy
	.align	2
	.globl	k_strnlen
	.type	k_strnlen, @function
k_strnlen:
	mv	a3,a0
	mv	a0,a1
	li	a5,0
	beq	a1,zero,.L25
.L20:
	add	a4,a3,a5
	lbu	a4,0(a4)
	beq	a4,zero,.L26
	addi	a5,a5,1
	bne	a0,a5,.L20
	ret
.L25:
	ret
.L26:
	mv	a0,a5
.L21:
	ret
	.size	k_strnlen, .-k_strnlen
	.align	2
	.globl	k_clamp
	.type	k_clamp, @function
k_clamp:
	mv	a5,a0
	mv	a0,a1
	blt	a5,a1,.L28
	min	a0,a5,a2
.L28:
	ret
	.size	k_clamp, .-k_clamp
	.align	2
	.globl	k_absdiff
	.type	k_absdiff, @function
k_absdiff:
	ble	a0,a1,.L30
	sub	a0,a0,a1
	ret
.L30:
	sub	a0,a1,a0
	ret
	.size	k_absdiff, .-k_absdiff
	.align	2
	.globl	k_popcount
	.type	k_popcount, @function
k_popcount:
	beq	a0,zero,.L32
	mv	a5,a0
.L34:
	addi	a4,a5,-1
	and	a5,a5,a4
	bne	a5,zero,.L34
	cpop	a0,a0
.L32:
	ret
	.size	k_popcount, .-k_popcount
	.align	2
	.globl	k_maxv
	.type	k_maxv, @function
k_maxv:
	mv	a4,a0
	ld	a0,0(a0)
	li	a5,1
	bleu	a1,a5,.L37
	addi	a5,a4,8
	sh3add	a1,a1,a4
.L39:
	ld	a4,0(a5)
	max	a0,a0,a4
	addi	a5,a5,8
	bne	a5,a1,.L39
.L37:
	ret
	.size	k_maxv, .-k_maxv
	.align	2
	.globl	k_bytesum
	.type	k_bytesum, @function
k_bytesum:
	beq	a1,zero,.L44
	mv	a5,a0
	add	a3,a0,a1
	li	a0,0
.L43:
	lb	a4,0(a5)
	add	a0,a0,a4
	addi	a5,a5,1
	bne	a5,a3,.L43
	ret
.L44:
	li	a0,0
	ret
	.size	k_bytesum, .-k_bytesum
	.align	2
	.globl	k_axpy32
	.type	k_axpy32, @function
k_axpy32:
	beq	a3,zero,.L46
	mv	a5,a0
	sh2add	a3,a3,a0
.L48:
	lw	a0,0(a1)
	mulw	a0,a0,a2
	lw	a4,0(a5)
	addw	a4,a4,a0
	sw	a4,0(a5)
	addi	a5,a5,4
	addi	a1,a1,4
	bne	a5,a3,.L48
.L46:
	ret
	.size	k_axpy32, .-k_axpy32
	.align	2
	.globl	k_memcmp
	.type	k_memcmp, @function
k_memcmp:
	beq	a2,zero,.L54
	mv	a5,a0
	add	a0,a0,a2
.L53:
	lbu	a3,0(a5)
	lbu	a4,0(a1)
	bne	a3,a4,.L57
	addi	a5,a5,1
	addi	a1,a1,1
	bne	a5,a0,.L53
	li	a0,0
	ret
.L57:
	li	a0,1
	bgeu	a3,a4,.L51
	li	a0,-1
	ret
.L54:
	li	a0,0
.L51:
	ret
	.size	k_memcmp, .-k_memcmp
	.align	2
	.globl	k_crc32
	.type	k_crc32, @function
k_crc32:
	beq	a1,zero,.L62
	mv	a6,a0
	add	a1,a0,a1
	li	a0,-1
	li	a7,8
	li	a3,-306675712
	addi	a3,a3,800
.L61:
	lbu	a5,0(a6)
	xor	a0,a0,a5
	sext.w	a0,a0
	mv	a5,a7
.L60:
	srliw	a4,a0,1
	slli	a2,a0,63
	srai	a0,a2,63
	and	a0,a0,a3
	xor	a0,a4,a0
	addiw	a5,a5,-1
	bne	a5,zero,.L60
	addi	a6,a6,1
	bne	a6,a1,.L61
.L59:
	not	a0,a0
	ret
.L62:
	li	a0,-1
	j	.L59
	.size	k_crc32, .-k_crc32
	.align	2
	.globl	k_nibsq
	.type	k_nibsq, @function
k_nibsq:
	mv	a2,a0
	li	a4,0
	li	a0,0
	lui	a3,%hi(.LANCHOR0)
	addi	a3,a3,%lo(.LANCHOR0)
	li	a1,64
.L66:
	srl	a5,a2,a4
	andi	a5,a5,15
	add	a5,a3,a5
	lbu	a5,0(a5)
	add	a0,a0,a5
	addiw	a4,a4,4
	bne	a4,a1,.L66
	ret
	.size	k_nibsq, .-k_nibsq
	.align	2
	.globl	k_satadd
	.type	k_satadd, @function
k_satadd:
	add	a0,a0,a1
	li	a5,-2147483648
	xori	a5,a5,-1
	bgt	a0,a5,.L70
	li	a5,-2147483648
	blt	a0,a5,.L71
	sext.w	a0,a0
	ret
.L70:
	li	a0,-2147483648
	xori	a0,a0,-1
	ret
.L71:
	li	a0,-2147483648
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
