	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p0_m2p0"
	.file	"kernels.c"
	.globl	k_sum
	.p2align	2
	.type	k_sum,@function
k_sum:
	li	a2, 0
	beqz	a1, .LBB0_2
.LBB0_1:
	ld	a3, 0(a0)
	add	a2, a3, a2
	addi	a1, a1, -1
	addi	a0, a0, 8
	bnez	a1, .LBB0_1
.LBB0_2:
	mv	a0, a2
	ret
.Lfunc_end0:
	.size	k_sum, .Lfunc_end0-k_sum

	.globl	k_dot
	.p2align	2
	.type	k_dot,@function
k_dot:
	li	a3, 0
	beqz	a2, .LBB1_2
.LBB1_1:
	ld	a4, 0(a0)
	ld	a5, 0(a1)
	mul	a4, a5, a4
	add	a3, a4, a3
	addi	a2, a2, -1
	addi	a1, a1, 8
	addi	a0, a0, 8
	bnez	a2, .LBB1_1
.LBB1_2:
	mv	a0, a3
	ret
.Lfunc_end1:
	.size	k_dot, .Lfunc_end1-k_dot

	.globl	k_fill
	.p2align	2
	.type	k_fill,@function
k_fill:
	beqz	a1, .LBB2_2
.LBB2_1:
	sd	a2, 0(a0)
	addi	a1, a1, -1
	addi	a0, a0, 8
	bnez	a1, .LBB2_1
.LBB2_2:
	ret
.Lfunc_end2:
	.size	k_fill, .Lfunc_end2-k_fill

	.globl	k_copy
	.p2align	2
	.type	k_copy,@function
k_copy:
	beqz	a2, .LBB3_2
.LBB3_1:
	ld	a3, 0(a1)
	sd	a3, 0(a0)
	addi	a2, a2, -1
	addi	a0, a0, 8
	addi	a1, a1, 8
	bnez	a2, .LBB3_1
.LBB3_2:
	ret
.Lfunc_end3:
	.size	k_copy, .Lfunc_end3-k_copy

	.globl	k_strnlen
	.p2align	2
	.type	k_strnlen,@function
k_strnlen:
	beqz	a1, .LBB4_6
	mv	a2, a0
	li	a0, 0
.LBB4_2:
	add	a3, a2, a0
	lbu	a3, 0(a3)
	beqz	a3, .LBB4_5
	addi	a0, a0, 1
	bne	a1, a0, .LBB4_2
	mv	a0, a1
.LBB4_5:
	ret
.LBB4_6:
	li	a0, 0
	ret
.Lfunc_end4:
	.size	k_strnlen, .Lfunc_end4-k_strnlen

	.globl	k_clamp
	.p2align	2
	.type	k_clamp,@function
k_clamp:
	mv	a3, a0
	bge	a0, a2, .LBB5_3
	bge	a0, a1, .LBB5_4
.LBB5_2:
	mv	a0, a1
	ret
.LBB5_3:
	mv	a3, a2
	blt	a0, a1, .LBB5_2
.LBB5_4:
	mv	a1, a3
	mv	a0, a1
	ret
.Lfunc_end5:
	.size	k_clamp, .Lfunc_end5-k_clamp

	.globl	k_absdiff
	.p2align	2
	.type	k_absdiff,@function
k_absdiff:
	blt	a1, a0, .LBB6_2
	sub	a0, a1, a0
	ret
.LBB6_2:
	sub	a0, a0, a1
	ret
.Lfunc_end6:
	.size	k_absdiff, .Lfunc_end6-k_absdiff

	.globl	k_popcount
	.p2align	2
	.type	k_popcount,@function
k_popcount:
	li	a1, 0
	beqz	a0, .LBB7_2
.LBB7_1:
	addi	a2, a0, -1
	and	a0, a2, a0
	addi	a1, a1, 1
	bnez	a0, .LBB7_1
.LBB7_2:
	mv	a0, a1
	ret
.Lfunc_end7:
	.size	k_popcount, .Lfunc_end7-k_popcount

	.globl	k_maxv
	.p2align	2
	.type	k_maxv,@function
k_maxv:
	ld	a3, 0(a0)
	li	a2, 2
	bltu	a1, a2, .LBB8_5
	addi	a1, a1, -1
	addi	a2, a0, 8
	j	.LBB8_3
.LBB8_2:
	addi	a1, a1, -1
	addi	a2, a2, 8
	mv	a3, a0
	beqz	a1, .LBB8_6
.LBB8_3:
	ld	a0, 0(a2)
	blt	a3, a0, .LBB8_2
	mv	a0, a3
	j	.LBB8_2
.LBB8_5:
	mv	a0, a3
.LBB8_6:
	ret
.Lfunc_end8:
	.size	k_maxv, .Lfunc_end8-k_maxv

	.globl	k_bytesum
	.p2align	2
	.type	k_bytesum,@function
k_bytesum:
	li	a2, 0
	beqz	a1, .LBB9_2
.LBB9_1:
	lb	a3, 0(a0)
	add	a2, a2, a3
	addi	a1, a1, -1
	addi	a0, a0, 1
	bnez	a1, .LBB9_1
.LBB9_2:
	mv	a0, a2
	ret
.Lfunc_end9:
	.size	k_bytesum, .Lfunc_end9-k_bytesum

	.globl	k_axpy32
	.p2align	2
	.type	k_axpy32,@function
k_axpy32:
	beqz	a3, .LBB10_2
.LBB10_1:
	lw	a4, 0(a1)
	lw	a5, 0(a0)
	mulw	a4, a4, a2
	addw	a4, a5, a4
	sw	a4, 0(a0)
	addi	a3, a3, -1
	addi	a0, a0, 4
	addi	a1, a1, 4
	bnez	a3, .LBB10_1
.LBB10_2:
	ret
.Lfunc_end10:
	.size	k_axpy32, .Lfunc_end10-k_axpy32

	.globl	k_memcmp
	.p2align	2
	.type	k_memcmp,@function
k_memcmp:
	beqz	a2, .LBB11_3
.LBB11_1:
	lbu	a3, 0(a0)
	lbu	a4, 0(a1)
	bne	a3, a4, .LBB11_4
	addi	a2, a2, -1
	addi	a1, a1, 1
	addi	a0, a0, 1
	bnez	a2, .LBB11_1
.LBB11_3:
	li	a0, 0
	ret
.LBB11_4:
	li	a0, -1
	bltu	a3, a4, .LBB11_6
	li	a0, 1
.LBB11_6:
	ret
.Lfunc_end11:
	.size	k_memcmp, .Lfunc_end11-k_memcmp

	.globl	k_crc32
	.p2align	2
	.type	k_crc32,@function
k_crc32:
	beqz	a1, .LBB12_20
	li	t0, -1
	lui	a2, 973704
	addiw	a2, a2, 800
	lui	a3, 30428
	addiw	a3, a3, 1049
	lui	a4, 60857
	addiw	a4, a4, -1998
	lui	a5, 121713
	addiw	a5, a5, 100
	lui	a6, 243426
	addiw	a6, a6, 200
	lui	a7, 486852
	addiw	a7, a7, 400
	j	.LBB12_3
.LBB12_2:
	addi	a1, a1, -1
	addi	a0, a0, 1
	beqz	a1, .LBB12_19
.LBB12_3:
	lbu	t1, 0(a0)
	xor	t3, t0, t1
	andi	t0, t3, 1
	srliw	t1, t3, 1
	beqz	t0, .LBB12_5
	xor	t1, t1, a2
.LBB12_5:
	andi	t0, t3, 2
	srliw	t2, t1, 1
	beqz	t0, .LBB12_7
	xor	t2, t2, a2
.LBB12_7:
	andi	t4, t3, 4
	srliw	t0, t2, 6
	bnez	t4, .LBB12_13
	andi	t4, t3, 8
	bnez	t4, .LBB12_14
.LBB12_9:
	andi	t4, t3, 16
	bnez	t4, .LBB12_15
.LBB12_10:
	andi	t3, t3, 32
	bnez	t3, .LBB12_16
.LBB12_11:
	andi	t1, t1, 32
	bnez	t1, .LBB12_17
.LBB12_12:
	andi	t1, t2, 32
	beqz	t1, .LBB12_2
	j	.LBB12_18
.LBB12_13:
	xor	t0, t0, a3
	andi	t4, t3, 8
	beqz	t4, .LBB12_9
.LBB12_14:
	xor	t0, t0, a4
	andi	t4, t3, 16
	beqz	t4, .LBB12_10
.LBB12_15:
	xor	t0, t0, a5
	andi	t3, t3, 32
	beqz	t3, .LBB12_11
.LBB12_16:
	xor	t0, t0, a6
	andi	t1, t1, 32
	beqz	t1, .LBB12_12
.LBB12_17:
	xor	t0, t0, a7
	andi	t1, t2, 32
	beqz	t1, .LBB12_2
.LBB12_18:
	xor	t0, t0, a2
	j	.LBB12_2
.LBB12_19:
	not	a0, t0
	ret
.LBB12_20:
	li	a0, 0
	ret
.Lfunc_end12:
	.size	k_crc32, .Lfunc_end12-k_crc32

	.globl	k_nibsq
	.p2align	2
	.type	k_nibsq,@function
k_nibsq:
	andi	a2, a0, 15
	lui	a1, %hi(sq)
	addi	a1, a1, %lo(sq)
	add	a2, a1, a2
	lbu	a2, 0(a2)
	slli	a3, a0, 56
	srli	a3, a3, 60
	add	a3, a1, a3
	lbu	a3, 0(a3)
	slli	a4, a0, 52
	srli	a4, a4, 60
	add	a4, a1, a4
	lbu	a4, 0(a4)
	slli	a5, a0, 48
	srli	a5, a5, 60
	add	a5, a1, a5
	lbu	a5, 0(a5)
	add	a2, a2, a3
	add	a2, a2, a4
	add	a2, a2, a5
	slli	a3, a0, 44
	srli	a3, a3, 60
	add	a3, a1, a3
	lbu	a3, 0(a3)
	slli	a4, a0, 40
	srli	a4, a4, 60
	add	a4, a1, a4
	lbu	a4, 0(a4)
	slli	a5, a0, 36
	srli	a5, a5, 60
	add	a5, a1, a5
	lbu	a5, 0(a5)
	srliw	a6, a0, 28
	add	a6, a1, a6
	lbu	a6, 0(a6)
	add	a2, a2, a3
	add	a2, a2, a4
	add	a2, a2, a5
	add	a2, a2, a6
	slli	a3, a0, 28
	srli	a3, a3, 60
	add	a3, a1, a3
	lbu	a3, 0(a3)
	slli	a4, a0, 24
	srli	a4, a4, 60
	add	a4, a1, a4
	lbu	a4, 0(a4)
	slli	a5, a0, 20
	srli	a5, a5, 60
	add	a5, a1, a5
	lbu	a5, 0(a5)
	slli	a6, a0, 16
	srli	a6, a6, 60
	add	a6, a1, a6
	lbu	a6, 0(a6)
	add	a2, a2, a3
	add	a2, a2, a4
	add	a2, a2, a5
	add	a2, a2, a6
	slli	a3, a0, 12
	srli	a3, a3, 60
	add	a3, a1, a3
	slli	a4, a0, 8
	srli	a4, a4, 60
	add	a4, a1, a4
	slli	a5, a0, 4
	srli	a5, a5, 60
	add	a5, a1, a5
	srli	a0, a0, 60
	add	a0, a1, a0
	lbu	a1, 0(a3)
	lbu	a3, 0(a4)
	lbu	a4, 0(a5)
	lbu	a0, 0(a0)
	add	a1, a2, a1
	add	a1, a1, a3
	add	a1, a1, a4
	add	a0, a1, a0
	ret
.Lfunc_end13:
	.size	k_nibsq, .Lfunc_end13-k_nibsq

	.globl	k_satadd
	.p2align	2
	.type	k_satadd,@function
k_satadd:
	add	a0, a0, a1
	lui	a1, 524288
	addiw	a2, a1, -1
	bge	a0, a2, .LBB14_3
	bge	a1, a0, .LBB14_4
.LBB14_2:
	ret
.LBB14_3:
	mv	a0, a2
	blt	a1, a0, .LBB14_2
.LBB14_4:
	lui	a0, 524288
	ret
.Lfunc_end14:
	.size	k_satadd, .Lfunc_end14-k_satadd

	.globl	k_mulhi
	.p2align	2
	.type	k_mulhi,@function
k_mulhi:
	mulhu	a0, a1, a0
	ret
.Lfunc_end15:
	.size	k_mulhi, .Lfunc_end15-k_mulhi

	.type	sq,@object
	.section	.rodata.cst16,"aM",@progbits,16
sq:
	.ascii	"\000\001\004\t\020\031$1@Qdy\220\251\304\341"
	.size	sq, 16

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
