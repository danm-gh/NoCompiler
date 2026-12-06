# musl 1.2.5 src/misc/ffsl.c (MIT, see examples/musl/COPYRIGHT), compiled by benchmarks/memory-safety/musl-rv64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-rv64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (batch 3, fixed before compiling): accept
# Expected now (after reading the compiled code): accept, with a twist: musl's a_ctz_64 is a De Bruijn multiply and a lookup in a 64-byte read-only table, not Zbb ctz. The index comes from srli 58, so it is in [0, 64) without a comparison: the note's 'no extra check' case.
#! expect ffsl: accept
#: fn ffsl [x]
#:   in     a0: int(x)
#:   out    a0: int
#:   stack  0
	.section .text.ffsl,"ax",@progbits
	.globl ffsl
	.p2align 2
	.type ffsl,@function
ffsl:
	beq	a0, zero, .Lffsl_30     # 0: 02050863
.Lpcrel_4:
	auipc	a1, %pcrel_hi(.LCPI88_0)# 4: 00000597
	ld	a1, %pcrel_lo(.Lpcrel_4)(a1)# 8: 0005b583
	sub	a2, zero, a0            # c: 40a00633
	and	a0, a0, a2              # 10: 00c57533
	mul	a0, a0, a1              # 14: 02b50533
.Lpcrel_18:
	auipc	a1, %pcrel_hi(.LCPI88_1)# 18: 00000597
	srli	a0, a0, 58              # 1c: 03a55513
	addi	a1, a1, %pcrel_lo(.Lpcrel_18)# 20: 00058593
	add	a0, a1, a0              # 24: 00a58533
	lbu	a0, 0(a0)               # 28: 00054503
	addi	a0, a0, 1               # 2c: 00150513
.Lffsl_30:
	jalr	zero, 0(ra)             # 30: 00008067
	.size ffsl, .-ffsl

	.section .rodata.cst8,"aM",@progbits,8
	.p2align 3
	.quad	0x48d159e26af37c05
	.quad	0x0044b82fa09b5a53
	.quad	0x112e0be826d694b3
	.quad	0x0044b82fa09b5a53
	.quad	0x0044b82fa09b5a53
.LCPI88_0:
	.quad	0x0218a392cd3d5dbf
.Lend_const_piece_41:
	.quad	0x6168732f7273752f
	.quad	0x69656e6f7a2f6572
	.quad	0x1845c8a0ce512957
	.quad	0x6168732f7273752f
	.quad	0x69656e6f7a2f6572
	.quad	0x1845c8a0ce512957
	.quad	0x1845c8a0ce512957
	.quad	0x20c49ba5e353f7cf
	.quad	0x6168732f7273752f
	.quad	0x69656e6f7a2f6572
	.quad	0x48d159e26af37c05
	.quad	0x6168732f7273752f
	.quad	0x69656e6f7a2f6572
	.quad	0x1845c8a0ce512957
	.quad	0x1845c8a0ce512957
	.quad	0x726f7272456c754e

	.section .rodata,"a",@progbits
	.p2align 3
.LCPI88_1:
	.quad	0x13080d0307020100
	.quad	0x281422091c0e1904
	.quad	0x301d2e0f261a1105
	.quad	0x3929321536231f0a
	.quad	0x27211b18120c063f
	.quad	0x3831351e2f2d2510
	.quad	0x37342c2420170b3e
	.quad	0x3a3b2a3c332b163d
