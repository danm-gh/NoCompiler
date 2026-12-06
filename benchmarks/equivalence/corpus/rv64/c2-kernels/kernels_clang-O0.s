	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p0_m2p0_zba1p0_zbb1p0"
	.file	"kernels.c"
	.globl	k_sum
	.p2align	2
	.type	k_sum,@function
k_sum:
	addi	sp, sp, -48
	sd	ra, 40(sp)
	sd	s0, 32(sp)
	addi	s0, sp, 48
	sd	a0, -24(s0)
	sd	a1, -32(s0)
	li	a0, 0
	sd	a0, -40(s0)
	sd	a0, -48(s0)
	j	.LBB0_1
.LBB0_1:
	ld	a0, -48(s0)
	ld	a1, -32(s0)
	bgeu	a0, a1, .LBB0_4
	j	.LBB0_2
.LBB0_2:
	ld	a1, -24(s0)
	ld	a0, -48(s0)
	sh3add	a0, a0, a1
	ld	a1, 0(a0)
	ld	a0, -40(s0)
	add	a0, a0, a1
	sd	a0, -40(s0)
	j	.LBB0_3
.LBB0_3:
	ld	a0, -48(s0)
	addi	a0, a0, 1
	sd	a0, -48(s0)
	j	.LBB0_1
.LBB0_4:
	ld	a0, -40(s0)
	ld	ra, 40(sp)
	ld	s0, 32(sp)
	addi	sp, sp, 48
	ret
.Lfunc_end0:
	.size	k_sum, .Lfunc_end0-k_sum

	.globl	k_dot
	.p2align	2
	.type	k_dot,@function
k_dot:
	addi	sp, sp, -64
	sd	ra, 56(sp)
	sd	s0, 48(sp)
	addi	s0, sp, 64
	sd	a0, -24(s0)
	sd	a1, -32(s0)
	sd	a2, -40(s0)
	li	a0, 0
	sd	a0, -48(s0)
	sd	a0, -56(s0)
	j	.LBB1_1
.LBB1_1:
	ld	a0, -56(s0)
	ld	a1, -40(s0)
	bgeu	a0, a1, .LBB1_4
	j	.LBB1_2
.LBB1_2:
	ld	a0, -24(s0)
	ld	a1, -56(s0)
	sh3add	a0, a1, a0
	ld	a0, 0(a0)
	ld	a2, -32(s0)
	sh3add	a1, a1, a2
	ld	a1, 0(a1)
	mul	a1, a0, a1
	ld	a0, -48(s0)
	add	a0, a0, a1
	sd	a0, -48(s0)
	j	.LBB1_3
.LBB1_3:
	ld	a0, -56(s0)
	addi	a0, a0, 1
	sd	a0, -56(s0)
	j	.LBB1_1
.LBB1_4:
	ld	a0, -48(s0)
	ld	ra, 56(sp)
	ld	s0, 48(sp)
	addi	sp, sp, 64
	ret
.Lfunc_end1:
	.size	k_dot, .Lfunc_end1-k_dot

	.globl	k_fill
	.p2align	2
	.type	k_fill,@function
k_fill:
	addi	sp, sp, -48
	sd	ra, 40(sp)
	sd	s0, 32(sp)
	addi	s0, sp, 48
	sd	a0, -24(s0)
	sd	a1, -32(s0)
	sd	a2, -40(s0)
	li	a0, 0
	sd	a0, -48(s0)
	j	.LBB2_1
.LBB2_1:
	ld	a0, -48(s0)
	ld	a1, -32(s0)
	bgeu	a0, a1, .LBB2_4
	j	.LBB2_2
.LBB2_2:
	ld	a0, -40(s0)
	ld	a2, -24(s0)
	ld	a1, -48(s0)
	sh3add	a1, a1, a2
	sd	a0, 0(a1)
	j	.LBB2_3
.LBB2_3:
	ld	a0, -48(s0)
	addi	a0, a0, 1
	sd	a0, -48(s0)
	j	.LBB2_1
.LBB2_4:
	ld	ra, 40(sp)
	ld	s0, 32(sp)
	addi	sp, sp, 48
	ret
.Lfunc_end2:
	.size	k_fill, .Lfunc_end2-k_fill

	.globl	k_copy
	.p2align	2
	.type	k_copy,@function
k_copy:
	addi	sp, sp, -48
	sd	ra, 40(sp)
	sd	s0, 32(sp)
	addi	s0, sp, 48
	sd	a0, -24(s0)
	sd	a1, -32(s0)
	sd	a2, -40(s0)
	li	a0, 0
	sd	a0, -48(s0)
	j	.LBB3_1
.LBB3_1:
	ld	a0, -48(s0)
	ld	a1, -40(s0)
	bgeu	a0, a1, .LBB3_4
	j	.LBB3_2
.LBB3_2:
	ld	a0, -32(s0)
	ld	a1, -48(s0)
	sh3add	a0, a1, a0
	ld	a0, 0(a0)
	ld	a2, -24(s0)
	sh3add	a1, a1, a2
	sd	a0, 0(a1)
	j	.LBB3_3
.LBB3_3:
	ld	a0, -48(s0)
	addi	a0, a0, 1
	sd	a0, -48(s0)
	j	.LBB3_1
.LBB3_4:
	ld	ra, 40(sp)
	ld	s0, 32(sp)
	addi	sp, sp, 48
	ret
.Lfunc_end3:
	.size	k_copy, .Lfunc_end3-k_copy

	.globl	k_strnlen
	.p2align	2
	.type	k_strnlen,@function
k_strnlen:
	addi	sp, sp, -48
	sd	ra, 40(sp)
	sd	s0, 32(sp)
	addi	s0, sp, 48
	sd	a0, -24(s0)
	sd	a1, -32(s0)
	li	a0, 0
	sd	a0, -40(s0)
	j	.LBB4_1
.LBB4_1:
	ld	a0, -40(s0)
	ld	a1, -32(s0)
	li	a2, 0
	sd	a2, -48(s0)
	bgeu	a0, a1, .LBB4_3
	j	.LBB4_2
.LBB4_2:
	ld	a0, -24(s0)
	ld	a1, -40(s0)
	add	a0, a0, a1
	lbu	a0, 0(a0)
	snez	a0, a0
	sd	a0, -48(s0)
	j	.LBB4_3
.LBB4_3:
	ld	a0, -48(s0)
	andi	a0, a0, 1
	li	a1, 0
	beq	a0, a1, .LBB4_5
	j	.LBB4_4
.LBB4_4:
	ld	a0, -40(s0)
	addi	a0, a0, 1
	sd	a0, -40(s0)
	j	.LBB4_1
.LBB4_5:
	ld	a0, -40(s0)
	ld	ra, 40(sp)
	ld	s0, 32(sp)
	addi	sp, sp, 48
	ret
.Lfunc_end4:
	.size	k_strnlen, .Lfunc_end4-k_strnlen

	.globl	k_clamp
	.p2align	2
	.type	k_clamp,@function
k_clamp:
	addi	sp, sp, -64
	sd	ra, 56(sp)
	sd	s0, 48(sp)
	addi	s0, sp, 64
	sd	a0, -24(s0)
	sd	a1, -32(s0)
	sd	a2, -40(s0)
	ld	a0, -24(s0)
	ld	a1, -32(s0)
	bge	a0, a1, .LBB5_2
	j	.LBB5_1
.LBB5_1:
	ld	a0, -32(s0)
	sd	a0, -48(s0)
	j	.LBB5_6
.LBB5_2:
	ld	a1, -24(s0)
	ld	a0, -40(s0)
	bge	a0, a1, .LBB5_4
	j	.LBB5_3
.LBB5_3:
	ld	a0, -40(s0)
	sd	a0, -56(s0)
	j	.LBB5_5
.LBB5_4:
	ld	a0, -24(s0)
	sd	a0, -56(s0)
	j	.LBB5_5
.LBB5_5:
	ld	a0, -56(s0)
	sd	a0, -48(s0)
	j	.LBB5_6
.LBB5_6:
	ld	a0, -48(s0)
	ld	ra, 56(sp)
	ld	s0, 48(sp)
	addi	sp, sp, 64
	ret
.Lfunc_end5:
	.size	k_clamp, .Lfunc_end5-k_clamp

	.globl	k_absdiff
	.p2align	2
	.type	k_absdiff,@function
k_absdiff:
	addi	sp, sp, -48
	sd	ra, 40(sp)
	sd	s0, 32(sp)
	addi	s0, sp, 48
	sd	a0, -24(s0)
	sd	a1, -32(s0)
	ld	a1, -24(s0)
	ld	a0, -32(s0)
	bge	a0, a1, .LBB6_2
	j	.LBB6_1
.LBB6_1:
	ld	a0, -24(s0)
	ld	a1, -32(s0)
	sub	a0, a0, a1
	sd	a0, -40(s0)
	j	.LBB6_3
.LBB6_2:
	ld	a0, -32(s0)
	ld	a1, -24(s0)
	sub	a0, a0, a1
	sd	a0, -40(s0)
	j	.LBB6_3
.LBB6_3:
	ld	a0, -40(s0)
	ld	ra, 40(sp)
	ld	s0, 32(sp)
	addi	sp, sp, 48
	ret
.Lfunc_end6:
	.size	k_absdiff, .Lfunc_end6-k_absdiff

	.globl	k_popcount
	.p2align	2
	.type	k_popcount,@function
k_popcount:
	addi	sp, sp, -32
	sd	ra, 24(sp)
	sd	s0, 16(sp)
	addi	s0, sp, 32
	sd	a0, -24(s0)
	li	a0, 0
	sd	a0, -32(s0)
	j	.LBB7_1
.LBB7_1:
	ld	a0, -24(s0)
	li	a1, 0
	beq	a0, a1, .LBB7_3
	j	.LBB7_2
.LBB7_2:
	ld	a0, -24(s0)
	addi	a1, a0, -1
	and	a0, a0, a1
	sd	a0, -24(s0)
	ld	a0, -32(s0)
	addi	a0, a0, 1
	sd	a0, -32(s0)
	j	.LBB7_1
.LBB7_3:
	ld	a0, -32(s0)
	ld	ra, 24(sp)
	ld	s0, 16(sp)
	addi	sp, sp, 32
	ret
.Lfunc_end7:
	.size	k_popcount, .Lfunc_end7-k_popcount

	.globl	k_maxv
	.p2align	2
	.type	k_maxv,@function
k_maxv:
	addi	sp, sp, -48
	sd	ra, 40(sp)
	sd	s0, 32(sp)
	addi	s0, sp, 48
	sd	a0, -24(s0)
	sd	a1, -32(s0)
	ld	a0, -24(s0)
	ld	a0, 0(a0)
	sd	a0, -40(s0)
	li	a0, 1
	sd	a0, -48(s0)
	j	.LBB8_1
.LBB8_1:
	ld	a0, -48(s0)
	ld	a1, -32(s0)
	bgeu	a0, a1, .LBB8_6
	j	.LBB8_2
.LBB8_2:
	ld	a1, -24(s0)
	ld	a0, -48(s0)
	sh3add	a0, a0, a1
	ld	a1, 0(a0)
	ld	a0, -40(s0)
	bge	a0, a1, .LBB8_4
	j	.LBB8_3
.LBB8_3:
	ld	a1, -24(s0)
	ld	a0, -48(s0)
	sh3add	a0, a0, a1
	ld	a0, 0(a0)
	sd	a0, -40(s0)
	j	.LBB8_4
.LBB8_4:
	j	.LBB8_5
.LBB8_5:
	ld	a0, -48(s0)
	addi	a0, a0, 1
	sd	a0, -48(s0)
	j	.LBB8_1
.LBB8_6:
	ld	a0, -40(s0)
	ld	ra, 40(sp)
	ld	s0, 32(sp)
	addi	sp, sp, 48
	ret
.Lfunc_end8:
	.size	k_maxv, .Lfunc_end8-k_maxv

	.globl	k_bytesum
	.p2align	2
	.type	k_bytesum,@function
k_bytesum:
	addi	sp, sp, -48
	sd	ra, 40(sp)
	sd	s0, 32(sp)
	addi	s0, sp, 48
	sd	a0, -24(s0)
	sd	a1, -32(s0)
	li	a0, 0
	sd	a0, -40(s0)
	sd	a0, -48(s0)
	j	.LBB9_1
.LBB9_1:
	ld	a0, -48(s0)
	ld	a1, -32(s0)
	bgeu	a0, a1, .LBB9_4
	j	.LBB9_2
.LBB9_2:
	ld	a0, -24(s0)
	ld	a1, -48(s0)
	add	a0, a0, a1
	lb	a1, 0(a0)
	ld	a0, -40(s0)
	add	a0, a0, a1
	sd	a0, -40(s0)
	j	.LBB9_3
.LBB9_3:
	ld	a0, -48(s0)
	addi	a0, a0, 1
	sd	a0, -48(s0)
	j	.LBB9_1
.LBB9_4:
	ld	a0, -40(s0)
	ld	ra, 40(sp)
	ld	s0, 32(sp)
	addi	sp, sp, 48
	ret
.Lfunc_end9:
	.size	k_bytesum, .Lfunc_end9-k_bytesum

	.globl	k_axpy32
	.p2align	2
	.type	k_axpy32,@function
k_axpy32:
	addi	sp, sp, -64
	sd	ra, 56(sp)
	sd	s0, 48(sp)
	addi	s0, sp, 64
	sd	a0, -24(s0)
	sd	a1, -32(s0)
	sw	a2, -36(s0)
	sd	a3, -48(s0)
	li	a0, 0
	sd	a0, -56(s0)
	j	.LBB10_1
.LBB10_1:
	ld	a0, -56(s0)
	ld	a1, -48(s0)
	bgeu	a0, a1, .LBB10_4
	j	.LBB10_2
.LBB10_2:
	lw	a1, -36(s0)
	ld	a2, -32(s0)
	ld	a0, -56(s0)
	sh2add	a2, a0, a2
	lw	a2, 0(a2)
	mulw	a2, a1, a2
	ld	a1, -24(s0)
	sh2add	a1, a0, a1
	lw	a0, 0(a1)
	addw	a0, a0, a2
	sw	a0, 0(a1)
	j	.LBB10_3
.LBB10_3:
	ld	a0, -56(s0)
	addi	a0, a0, 1
	sd	a0, -56(s0)
	j	.LBB10_1
.LBB10_4:
	ld	ra, 56(sp)
	ld	s0, 48(sp)
	addi	sp, sp, 64
	ret
.Lfunc_end10:
	.size	k_axpy32, .Lfunc_end10-k_axpy32

	.globl	k_memcmp
	.p2align	2
	.type	k_memcmp,@function
k_memcmp:
	addi	sp, sp, -80
	sd	ra, 72(sp)
	sd	s0, 64(sp)
	addi	s0, sp, 80
	sd	a0, -32(s0)
	sd	a1, -40(s0)
	sd	a2, -48(s0)
	li	a0, 0
	sd	a0, -56(s0)
	j	.LBB11_1
.LBB11_1:
	ld	a0, -56(s0)
	ld	a1, -48(s0)
	bgeu	a0, a1, .LBB11_8
	j	.LBB11_2
.LBB11_2:
	ld	a0, -32(s0)
	ld	a2, -56(s0)
	add	a0, a0, a2
	lbu	a0, 0(a0)
	ld	a1, -40(s0)
	add	a1, a1, a2
	lbu	a1, 0(a1)
	beq	a0, a1, .LBB11_6
	j	.LBB11_3
.LBB11_3:
	ld	a0, -32(s0)
	ld	a2, -56(s0)
	add	a0, a0, a2
	lbu	a0, 0(a0)
	ld	a1, -40(s0)
	add	a1, a1, a2
	lbu	a1, 0(a1)
	li	a2, 1
	sd	a2, -72(s0)
	li	a2, -1
	sd	a2, -64(s0)
	blt	a0, a1, .LBB11_5
	ld	a0, -72(s0)
	sd	a0, -64(s0)
.LBB11_5:
	ld	a0, -64(s0)
	sw	a0, -20(s0)
	j	.LBB11_9
.LBB11_6:
	j	.LBB11_7
.LBB11_7:
	ld	a0, -56(s0)
	addi	a0, a0, 1
	sd	a0, -56(s0)
	j	.LBB11_1
.LBB11_8:
	li	a0, 0
	sw	a0, -20(s0)
	j	.LBB11_9
.LBB11_9:
	lw	a0, -20(s0)
	ld	ra, 72(sp)
	ld	s0, 64(sp)
	addi	sp, sp, 80
	ret
.Lfunc_end11:
	.size	k_memcmp, .Lfunc_end11-k_memcmp

	.globl	k_crc32
	.p2align	2
	.type	k_crc32,@function
k_crc32:
	addi	sp, sp, -64
	sd	ra, 56(sp)
	sd	s0, 48(sp)
	addi	s0, sp, 64
	sd	a0, -24(s0)
	sd	a1, -32(s0)
	li	a0, -1
	sw	a0, -36(s0)
	li	a0, 0
	sd	a0, -48(s0)
	j	.LBB12_1
.LBB12_1:
	ld	a0, -48(s0)
	ld	a1, -32(s0)
	bgeu	a0, a1, .LBB12_8
	j	.LBB12_2
.LBB12_2:
	ld	a0, -24(s0)
	ld	a1, -48(s0)
	add	a0, a0, a1
	lbu	a1, 0(a0)
	lw	a0, -36(s0)
	xor	a0, a0, a1
	sw	a0, -36(s0)
	li	a0, 0
	sw	a0, -52(s0)
	j	.LBB12_3
.LBB12_3:
	lw	a1, -52(s0)
	li	a0, 7
	blt	a0, a1, .LBB12_6
	j	.LBB12_4
.LBB12_4:
	lwu	a1, -36(s0)
	srli	a0, a1, 1
	andi	a2, a1, 1
	li	a1, 0
	sub	a1, a1, a2
	lui	a2, 973704
	addiw	a2, a2, 800
	and	a1, a1, a2
	xor	a0, a0, a1
	sw	a0, -36(s0)
	j	.LBB12_5
.LBB12_5:
	lw	a0, -52(s0)
	addiw	a0, a0, 1
	sw	a0, -52(s0)
	j	.LBB12_3
.LBB12_6:
	j	.LBB12_7
.LBB12_7:
	ld	a0, -48(s0)
	addi	a0, a0, 1
	sd	a0, -48(s0)
	j	.LBB12_1
.LBB12_8:
	lw	a0, -36(s0)
	not	a0, a0
	ld	ra, 56(sp)
	ld	s0, 48(sp)
	addi	sp, sp, 64
	ret
.Lfunc_end12:
	.size	k_crc32, .Lfunc_end12-k_crc32

	.globl	k_nibsq
	.p2align	2
	.type	k_nibsq,@function
k_nibsq:
	addi	sp, sp, -48
	sd	ra, 40(sp)
	sd	s0, 32(sp)
	addi	s0, sp, 48
	sd	a0, -24(s0)
	li	a0, 0
	sd	a0, -32(s0)
	sw	a0, -36(s0)
	j	.LBB13_1
.LBB13_1:
	lw	a1, -36(s0)
	li	a0, 15
	blt	a0, a1, .LBB13_4
	j	.LBB13_2
.LBB13_2:
	ld	a0, -24(s0)
	lw	a1, -36(s0)
	slli	a1, a1, 2
	srl	a0, a0, a1
	andi	a1, a0, 15
	lui	a0, %hi(sq)
	addi	a0, a0, %lo(sq)
	add	a0, a0, a1
	lbu	a1, 0(a0)
	ld	a0, -32(s0)
	add	a0, a0, a1
	sd	a0, -32(s0)
	j	.LBB13_3
.LBB13_3:
	lw	a0, -36(s0)
	addiw	a0, a0, 1
	sw	a0, -36(s0)
	j	.LBB13_1
.LBB13_4:
	ld	a0, -32(s0)
	ld	ra, 40(sp)
	ld	s0, 32(sp)
	addi	sp, sp, 48
	ret
.Lfunc_end13:
	.size	k_nibsq, .Lfunc_end13-k_nibsq

	.globl	k_satadd
	.p2align	2
	.type	k_satadd,@function
k_satadd:
	addi	sp, sp, -48
	sd	ra, 40(sp)
	sd	s0, 32(sp)
	addi	s0, sp, 48
	sw	a0, -20(s0)
	sw	a1, -24(s0)
	lw	a0, -20(s0)
	lw	a1, -24(s0)
	add	a0, a0, a1
	sd	a0, -32(s0)
	ld	a0, -32(s0)
	li	a1, 1
	slli	a1, a1, 31
	blt	a0, a1, .LBB14_2
	j	.LBB14_1
.LBB14_1:
	lui	a0, 524288
	addiw	a0, a0, -1
	sd	a0, -40(s0)
	j	.LBB14_6
.LBB14_2:
	ld	a1, -32(s0)
	lui	a0, 524288
	addi	a0, a0, -1
	blt	a0, a1, .LBB14_4
	j	.LBB14_3
.LBB14_3:
	lui	a0, 524288
	sd	a0, -48(s0)
	j	.LBB14_5
.LBB14_4:
	ld	a0, -32(s0)
	sd	a0, -48(s0)
	j	.LBB14_5
.LBB14_5:
	ld	a0, -48(s0)
	sd	a0, -40(s0)
	j	.LBB14_6
.LBB14_6:
	ld	a0, -40(s0)
	sext.w	a0, a0
	ld	ra, 40(sp)
	ld	s0, 32(sp)
	addi	sp, sp, 48
	ret
.Lfunc_end14:
	.size	k_satadd, .Lfunc_end14-k_satadd

	.globl	k_mulhi
	.p2align	2
	.type	k_mulhi,@function
k_mulhi:
	addi	sp, sp, -32
	sd	ra, 24(sp)
	sd	s0, 16(sp)
	addi	s0, sp, 32
	sd	a0, -24(s0)
	sd	a1, -32(s0)
	ld	a0, -24(s0)
	ld	a1, -32(s0)
	mulhu	a0, a0, a1
	ld	ra, 24(sp)
	ld	s0, 16(sp)
	addi	sp, sp, 32
	ret
.Lfunc_end15:
	.size	k_mulhi, .Lfunc_end15-k_mulhi

	.type	sq,@object
	.section	.rodata,"a",@progbits
sq:
	.ascii	"\000\001\004\t\020\031$1@Qdy\220\251\304\341"
	.size	sq, 16

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
	.addrsig_sym sq
