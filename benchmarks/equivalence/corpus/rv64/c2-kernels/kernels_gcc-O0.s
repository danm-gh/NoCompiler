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
	addi	sp,sp,-48
	sd	ra,40(sp)
	sd	s0,32(sp)
	addi	s0,sp,48
	sd	a0,-40(s0)
	sd	a1,-48(s0)
	sd	zero,-24(s0)
	sd	zero,-32(s0)
	j	.L2
.L3:
	ld	a5,-32(s0)
	slli	a5,a5,3
	ld	a4,-40(s0)
	add	a5,a4,a5
	ld	a5,0(a5)
	ld	a4,-24(s0)
	add	a5,a4,a5
	sd	a5,-24(s0)
	ld	a5,-32(s0)
	addi	a5,a5,1
	sd	a5,-32(s0)
.L2:
	ld	a4,-32(s0)
	ld	a5,-48(s0)
	bltu	a4,a5,.L3
	ld	a5,-24(s0)
	mv	a0,a5
	ld	ra,40(sp)
	ld	s0,32(sp)
	addi	sp,sp,48
	jr	ra
	.size	k_sum, .-k_sum
	.align	2
	.globl	k_dot
	.type	k_dot, @function
k_dot:
	addi	sp,sp,-64
	sd	ra,56(sp)
	sd	s0,48(sp)
	addi	s0,sp,64
	sd	a0,-40(s0)
	sd	a1,-48(s0)
	sd	a2,-56(s0)
	sd	zero,-24(s0)
	sd	zero,-32(s0)
	j	.L6
.L7:
	ld	a5,-32(s0)
	slli	a5,a5,3
	ld	a4,-40(s0)
	add	a5,a4,a5
	ld	a4,0(a5)
	ld	a5,-32(s0)
	slli	a5,a5,3
	ld	a3,-48(s0)
	add	a5,a3,a5
	ld	a5,0(a5)
	mul	a5,a4,a5
	ld	a4,-24(s0)
	add	a5,a4,a5
	sd	a5,-24(s0)
	ld	a5,-32(s0)
	addi	a5,a5,1
	sd	a5,-32(s0)
.L6:
	ld	a4,-32(s0)
	ld	a5,-56(s0)
	bltu	a4,a5,.L7
	ld	a5,-24(s0)
	mv	a0,a5
	ld	ra,56(sp)
	ld	s0,48(sp)
	addi	sp,sp,64
	jr	ra
	.size	k_dot, .-k_dot
	.align	2
	.globl	k_fill
	.type	k_fill, @function
k_fill:
	addi	sp,sp,-64
	sd	ra,56(sp)
	sd	s0,48(sp)
	addi	s0,sp,64
	sd	a0,-40(s0)
	sd	a1,-48(s0)
	sd	a2,-56(s0)
	sd	zero,-24(s0)
	j	.L10
.L11:
	ld	a5,-24(s0)
	slli	a5,a5,3
	ld	a4,-40(s0)
	add	a5,a4,a5
	ld	a4,-56(s0)
	sd	a4,0(a5)
	ld	a5,-24(s0)
	addi	a5,a5,1
	sd	a5,-24(s0)
.L10:
	ld	a4,-24(s0)
	ld	a5,-48(s0)
	bltu	a4,a5,.L11
	nop
	nop
	ld	ra,56(sp)
	ld	s0,48(sp)
	addi	sp,sp,64
	jr	ra
	.size	k_fill, .-k_fill
	.align	2
	.globl	k_copy
	.type	k_copy, @function
k_copy:
	addi	sp,sp,-64
	sd	ra,56(sp)
	sd	s0,48(sp)
	addi	s0,sp,64
	sd	a0,-40(s0)
	sd	a1,-48(s0)
	sd	a2,-56(s0)
	sd	zero,-24(s0)
	j	.L13
.L14:
	ld	a5,-24(s0)
	slli	a5,a5,3
	ld	a4,-48(s0)
	add	a4,a4,a5
	ld	a5,-24(s0)
	slli	a5,a5,3
	ld	a3,-40(s0)
	add	a5,a3,a5
	ld	a4,0(a4)
	sd	a4,0(a5)
	ld	a5,-24(s0)
	addi	a5,a5,1
	sd	a5,-24(s0)
.L13:
	ld	a4,-24(s0)
	ld	a5,-56(s0)
	bltu	a4,a5,.L14
	nop
	nop
	ld	ra,56(sp)
	ld	s0,48(sp)
	addi	sp,sp,64
	jr	ra
	.size	k_copy, .-k_copy
	.align	2
	.globl	k_strnlen
	.type	k_strnlen, @function
k_strnlen:
	addi	sp,sp,-48
	sd	ra,40(sp)
	sd	s0,32(sp)
	addi	s0,sp,48
	sd	a0,-40(s0)
	sd	a1,-48(s0)
	sd	zero,-24(s0)
	j	.L16
.L18:
	ld	a5,-24(s0)
	addi	a5,a5,1
	sd	a5,-24(s0)
.L16:
	ld	a4,-24(s0)
	ld	a5,-48(s0)
	bgeu	a4,a5,.L17
	ld	a4,-40(s0)
	ld	a5,-24(s0)
	add	a5,a4,a5
	lbu	a5,0(a5)
	bne	a5,zero,.L18
.L17:
	ld	a5,-24(s0)
	mv	a0,a5
	ld	ra,40(sp)
	ld	s0,32(sp)
	addi	sp,sp,48
	jr	ra
	.size	k_strnlen, .-k_strnlen
	.align	2
	.globl	k_clamp
	.type	k_clamp, @function
k_clamp:
	addi	sp,sp,-48
	sd	ra,40(sp)
	sd	s0,32(sp)
	addi	s0,sp,48
	sd	a0,-24(s0)
	sd	a1,-32(s0)
	sd	a2,-40(s0)
	ld	a4,-24(s0)
	ld	a5,-32(s0)
	blt	a4,a5,.L21
	ld	a4,-24(s0)
	ld	a5,-40(s0)
	min	a5,a4,a5
	j	.L23
.L21:
	ld	a5,-32(s0)
.L23:
	mv	a0,a5
	ld	ra,40(sp)
	ld	s0,32(sp)
	addi	sp,sp,48
	jr	ra
	.size	k_clamp, .-k_clamp
	.align	2
	.globl	k_absdiff
	.type	k_absdiff, @function
k_absdiff:
	addi	sp,sp,-32
	sd	ra,24(sp)
	sd	s0,16(sp)
	addi	s0,sp,32
	sd	a0,-24(s0)
	sd	a1,-32(s0)
	ld	a4,-24(s0)
	ld	a5,-32(s0)
	ble	a4,a5,.L25
	ld	a4,-24(s0)
	ld	a5,-32(s0)
	sub	a5,a4,a5
	j	.L27
.L25:
	ld	a4,-32(s0)
	ld	a5,-24(s0)
	sub	a5,a4,a5
.L27:
	mv	a0,a5
	ld	ra,24(sp)
	ld	s0,16(sp)
	addi	sp,sp,32
	jr	ra
	.size	k_absdiff, .-k_absdiff
	.align	2
	.globl	k_popcount
	.type	k_popcount, @function
k_popcount:
	addi	sp,sp,-48
	sd	ra,40(sp)
	sd	s0,32(sp)
	addi	s0,sp,48
	sd	a0,-40(s0)
	sd	zero,-24(s0)
	j	.L29
.L30:
	ld	a5,-40(s0)
	addi	a5,a5,-1
	ld	a4,-40(s0)
	and	a5,a4,a5
	sd	a5,-40(s0)
	ld	a5,-24(s0)
	addi	a5,a5,1
	sd	a5,-24(s0)
.L29:
	ld	a5,-40(s0)
	bne	a5,zero,.L30
	ld	a5,-24(s0)
	mv	a0,a5
	ld	ra,40(sp)
	ld	s0,32(sp)
	addi	sp,sp,48
	jr	ra
	.size	k_popcount, .-k_popcount
	.align	2
	.globl	k_maxv
	.type	k_maxv, @function
k_maxv:
	addi	sp,sp,-48
	sd	ra,40(sp)
	sd	s0,32(sp)
	addi	s0,sp,48
	sd	a0,-40(s0)
	sd	a1,-48(s0)
	ld	a5,-40(s0)
	ld	a5,0(a5)
	sd	a5,-24(s0)
	li	a5,1
	sd	a5,-32(s0)
	j	.L33
.L35:
	ld	a5,-32(s0)
	slli	a5,a5,3
	ld	a4,-40(s0)
	add	a5,a4,a5
	ld	a5,0(a5)
	ld	a4,-24(s0)
	bge	a4,a5,.L34
	ld	a5,-32(s0)
	slli	a5,a5,3
	ld	a4,-40(s0)
	add	a5,a4,a5
	ld	a5,0(a5)
	sd	a5,-24(s0)
.L34:
	ld	a5,-32(s0)
	addi	a5,a5,1
	sd	a5,-32(s0)
.L33:
	ld	a4,-32(s0)
	ld	a5,-48(s0)
	bltu	a4,a5,.L35
	ld	a5,-24(s0)
	mv	a0,a5
	ld	ra,40(sp)
	ld	s0,32(sp)
	addi	sp,sp,48
	jr	ra
	.size	k_maxv, .-k_maxv
	.align	2
	.globl	k_bytesum
	.type	k_bytesum, @function
k_bytesum:
	addi	sp,sp,-48
	sd	ra,40(sp)
	sd	s0,32(sp)
	addi	s0,sp,48
	sd	a0,-40(s0)
	sd	a1,-48(s0)
	sd	zero,-24(s0)
	sd	zero,-32(s0)
	j	.L38
.L39:
	ld	a4,-40(s0)
	ld	a5,-32(s0)
	add	a5,a4,a5
	lb	a5,0(a5)
	mv	a4,a5
	ld	a5,-24(s0)
	add	a5,a5,a4
	sd	a5,-24(s0)
	ld	a5,-32(s0)
	addi	a5,a5,1
	sd	a5,-32(s0)
.L38:
	ld	a4,-32(s0)
	ld	a5,-48(s0)
	bltu	a4,a5,.L39
	ld	a5,-24(s0)
	mv	a0,a5
	ld	ra,40(sp)
	ld	s0,32(sp)
	addi	sp,sp,48
	jr	ra
	.size	k_bytesum, .-k_bytesum
	.align	2
	.globl	k_axpy32
	.type	k_axpy32, @function
k_axpy32:
	addi	sp,sp,-64
	sd	ra,56(sp)
	sd	s0,48(sp)
	addi	s0,sp,64
	sd	a0,-40(s0)
	sd	a1,-48(s0)
	mv	a5,a2
	sd	a3,-64(s0)
	sw	a5,-52(s0)
	sd	zero,-24(s0)
	j	.L42
.L43:
	ld	a5,-24(s0)
	slli	a5,a5,2
	ld	a4,-40(s0)
	add	a5,a4,a5
	lw	a3,0(a5)
	ld	a5,-24(s0)
	slli	a5,a5,2
	ld	a4,-48(s0)
	add	a5,a4,a5
	lw	a5,0(a5)
	lw	a4,-52(s0)
	mulw	a5,a4,a5
	sext.w	a4,a5
	ld	a5,-24(s0)
	slli	a5,a5,2
	ld	a2,-40(s0)
	add	a5,a2,a5
	addw	a4,a3,a4
	sext.w	a4,a4
	sw	a4,0(a5)
	ld	a5,-24(s0)
	addi	a5,a5,1
	sd	a5,-24(s0)
.L42:
	ld	a4,-24(s0)
	ld	a5,-64(s0)
	bltu	a4,a5,.L43
	nop
	nop
	ld	ra,56(sp)
	ld	s0,48(sp)
	addi	sp,sp,64
	jr	ra
	.size	k_axpy32, .-k_axpy32
	.align	2
	.globl	k_memcmp
	.type	k_memcmp, @function
k_memcmp:
	addi	sp,sp,-64
	sd	ra,56(sp)
	sd	s0,48(sp)
	addi	s0,sp,64
	sd	a0,-40(s0)
	sd	a1,-48(s0)
	sd	a2,-56(s0)
	sd	zero,-24(s0)
	j	.L45
.L50:
	ld	a4,-40(s0)
	ld	a5,-24(s0)
	add	a5,a4,a5
	lbu	a3,0(a5)
	ld	a4,-48(s0)
	ld	a5,-24(s0)
	add	a5,a4,a5
	lbu	a5,0(a5)
	mv	a4,a3
	beq	a4,a5,.L46
	ld	a4,-40(s0)
	ld	a5,-24(s0)
	add	a5,a4,a5
	lbu	a3,0(a5)
	ld	a4,-48(s0)
	ld	a5,-24(s0)
	add	a5,a4,a5
	lbu	a5,0(a5)
	mv	a4,a3
	bgeu	a4,a5,.L47
	li	a5,-1
	j	.L49
.L47:
	li	a5,1
	j	.L49
.L46:
	ld	a5,-24(s0)
	addi	a5,a5,1
	sd	a5,-24(s0)
.L45:
	ld	a4,-24(s0)
	ld	a5,-56(s0)
	bltu	a4,a5,.L50
	li	a5,0
.L49:
	mv	a0,a5
	ld	ra,56(sp)
	ld	s0,48(sp)
	addi	sp,sp,64
	jr	ra
	.size	k_memcmp, .-k_memcmp
	.align	2
	.globl	k_crc32
	.type	k_crc32, @function
k_crc32:
	addi	sp,sp,-64
	sd	ra,56(sp)
	sd	s0,48(sp)
	addi	s0,sp,64
	sd	a0,-56(s0)
	sd	a1,-64(s0)
	li	a5,-1
	sw	a5,-20(s0)
	sd	zero,-32(s0)
	j	.L52
.L55:
	ld	a4,-56(s0)
	ld	a5,-32(s0)
	add	a5,a4,a5
	lbu	a5,0(a5)
	sext.w	a5,a5
	lw	a4,-20(s0)
	xor	a5,a4,a5
	sw	a5,-20(s0)
	sw	zero,-36(s0)
	j	.L53
.L54:
	lw	a5,-20(s0)
	srliw	a5,a5,1
	sext.w	a4,a5
	lw	a5,-20(s0)
	andi	a5,a5,1
	sext.w	a5,a5
	negw	a5,a5
	mv	a3,a5
	li	a5,-306675712
	addi	a5,a5,800
	and	a5,a3,a5
	sext.w	a5,a5
	xor	a5,a4,a5
	sw	a5,-20(s0)
	lw	a5,-36(s0)
	addiw	a5,a5,1
	sw	a5,-36(s0)
.L53:
	lw	a5,-36(s0)
	sext.w	a4,a5
	li	a5,7
	ble	a4,a5,.L54
	ld	a5,-32(s0)
	addi	a5,a5,1
	sd	a5,-32(s0)
.L52:
	ld	a4,-32(s0)
	ld	a5,-64(s0)
	bltu	a4,a5,.L55
	lw	a5,-20(s0)
	not	a5,a5
	sext.w	a5,a5
	mv	a0,a5
	ld	ra,56(sp)
	ld	s0,48(sp)
	addi	sp,sp,64
	jr	ra
	.size	k_crc32, .-k_crc32
	.section	.rodata
	.align	3
	.type	sq, @object
	.size	sq, 16
sq:
	.byte	0, 1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225
	.text
	.align	2
	.globl	k_nibsq
	.type	k_nibsq, @function
k_nibsq:
	addi	sp,sp,-48
	sd	ra,40(sp)
	sd	s0,32(sp)
	addi	s0,sp,48
	sd	a0,-40(s0)
	sd	zero,-24(s0)
	sw	zero,-28(s0)
	j	.L58
.L59:
	lw	a5,-28(s0)
	slliw	a5,a5,2
	sext.w	a5,a5
	mv	a4,a5
	ld	a5,-40(s0)
	srl	a5,a5,a4
	andi	a5,a5,15
	lui	a4,%hi(sq)
	addi	a4,a4,%lo(sq)
	add	a5,a4,a5
	lbu	a5,0(a5)
	mv	a4,a5
	ld	a5,-24(s0)
	add	a5,a5,a4
	sd	a5,-24(s0)
	lw	a5,-28(s0)
	addiw	a5,a5,1
	sw	a5,-28(s0)
.L58:
	lw	a5,-28(s0)
	sext.w	a4,a5
	li	a5,15
	ble	a4,a5,.L59
	ld	a5,-24(s0)
	mv	a0,a5
	ld	ra,40(sp)
	ld	s0,32(sp)
	addi	sp,sp,48
	jr	ra
	.size	k_nibsq, .-k_nibsq
	.align	2
	.globl	k_satadd
	.type	k_satadd, @function
k_satadd:
	addi	sp,sp,-48
	sd	ra,40(sp)
	sd	s0,32(sp)
	addi	s0,sp,48
	mv	a5,a0
	mv	a4,a1
	sw	a5,-36(s0)
	mv	a5,a4
	sw	a5,-40(s0)
	lw	a4,-36(s0)
	lw	a5,-40(s0)
	add	a5,a4,a5
	sd	a5,-24(s0)
	ld	a4,-24(s0)
	li	a5,-2147483648
	xori	a5,a5,-1
	bgt	a4,a5,.L62
	ld	a4,-24(s0)
	li	a5,-2147483648
	blt	a4,a5,.L63
	ld	a5,-24(s0)
	sext.w	a5,a5
	j	.L65
.L63:
	li	a5,-2147483648
	j	.L65
.L62:
	li	a5,-2147483648
	xori	a5,a5,-1
.L65:
	mv	a0,a5
	ld	ra,40(sp)
	ld	s0,32(sp)
	addi	sp,sp,48
	jr	ra
	.size	k_satadd, .-k_satadd
	.align	2
	.globl	k_mulhi
	.type	k_mulhi, @function
k_mulhi:
	addi	sp,sp,-32
	sd	ra,24(sp)
	sd	s0,16(sp)
	addi	s0,sp,32
	sd	a0,-24(s0)
	sd	a1,-32(s0)
	ld	a1,-24(s0)
	mv	a2,a1
	li	a3,0
	ld	a1,-32(s0)
	mv	a4,a1
	li	a5,0
	mul	a0,a3,a4
	mul	a1,a5,a2
	add	a1,a0,a1
	mul	a0,a2,a4
	mulhu	a5,a2,a4
	mv	a6,a0
	mv	a7,a5
	add	a5,a1,a7
	mv	a7,a5
	srli	t1,a7,0
	li	t2,0
	mv	a5,t1
	mv	a0,a5
	ld	ra,24(sp)
	ld	s0,16(sp)
	addi	sp,sp,32
	jr	ra
	.size	k_mulhi, .-k_mulhi
	.ident	"GCC: (xPack GNU RISC-V Embedded GCC x86_64) 15.2.0"
	.section	.note.GNU-stack,"",@progbits
