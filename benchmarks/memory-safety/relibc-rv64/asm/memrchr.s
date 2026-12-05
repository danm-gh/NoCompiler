#: fn memrchr [s, n]
#:   in a0: int(s), a2: int(n)
#:   borrow s |-> bytes[n] ro
#:   out a0: int
#:   stack 0
	.section .text.memrchr,"ax",@progbits
	.globl memrchr
	.p2align 2
	.type memrchr,@function
memrchr:
	beq	a2, zero, .Lmemrchr_16c # 0: 16060663
	andi	a3, a1, 255             # 4: 0ff5f693
	addi	a1, zero, 7             # 8: 00700593
	add	a4, a0, a2              # c: 00c50733
	bltu	a1, a2, .Lmemrchr_30    # 10: 02c5e063
.Lmemrchr_14:
	#: inv [m] a4: int(s+m), a3: int where 0 <= m <= n decreases m
	bgeu	a0, a4, .Lmemrchr_16c   # 14: 14e57c63
	lbu	a2, -1(a4)              # 18: fff74603
	addi	a1, a4, -1              # 1c: fff70593
	addi	a4, a1, 0               # 20: 00058713
	bne	a2, a3, .Lmemrchr_14    # 24: fed618e3
.Lmemrchr_28:
	addi	a0, a1, 0               # 28: 00058513
	jalr	zero, 0(ra)             # 2c: 00008067
.Lmemrchr_30:
	lui	a1, 4112                # 30: 010105b7
	lbu	a5, -8(a4)              # 34: ff874783
	lbu	a6, -7(a4)              # 38: ff974803
	lbu	a7, -6(a4)              # 3c: ffa74883
	lbu	t0, -5(a4)              # 40: ffb74283
	addi	a1, a1, 257             # 44: 10158593
	slli	t1, a1, 32              # 48: 02059313
	add	t1, a1, t1              # 4c: 00658333
	slli	a6, a6, 8               # 50: 00881813
	slli	a7, a7, 16              # 54: 01089893
	slli	t0, t0, 24              # 58: 01829293
	or	t2, a6, a5              # 5c: 00f863b3
	or	a7, t0, a7              # 60: 0112e8b3
	lbu	a1, -3(a4)              # 64: ffd74583
	lbu	a5, -4(a4)              # 68: ffc74783
	lbu	a6, -2(a4)              # 6c: ffe74803
	lbu	t0, -1(a4)              # 70: fff74283
	slli	a1, a1, 8               # 74: 00859593
	or	t3, a1, a5              # 78: 00f5ee33
.Lpcrel_7c:
	auipc	a1, %pcrel_hi(.LCPI127_0)# 7c: 00000597
	slli	a6, a6, 16              # 80: 01081813
	slli	t0, t0, 24              # 84: 01829293
	or	t0, t0, a6              # 88: 0102e2b3
.Lpcrel_8c:
	auipc	a5, %pcrel_hi(.LCPI127_1)# 8c: 00000797
	ld	a1, %pcrel_lo(.Lpcrel_7c)(a1)# 90: 0005b583
	ld	a5, %pcrel_lo(.Lpcrel_8c)(a5)# 94: 0007b783
	mul	a6, a3, t1              # 98: 02668833
	or	a7, a7, t2              # 9c: 0078e8b3
	or	t0, t0, t3              # a0: 01c2e2b3
	slli	t0, t0, 32              # a4: 02029293
	or	a7, t0, a7              # a8: 0112e8b3
	xor	a7, a7, a6              # ac: 0108c8b3
	sub	t0, a1, a7              # b0: 411582b3
	or	a7, t0, a7              # b4: 0112e8b3
	and	a7, a7, a5              # b8: 00f8f8b3
	bne	a7, a5, .Lmemrchr_ec    # bc: 02f89863
	andi	a4, a4, 7               # c0: 00777713
	addi	a7, zero, 17            # c4: 01100893
	sub	t0, a2, a4              # c8: 40e602b3
	bgeu	a2, a7, .Lmemrchr_104   # cc: 03167c63
	add	a2, a0, t0              # d0: 00550633
.Lmemrchr_d4:
	#: inv [m] a2: int(s+m), a3: int where 0 <= m <= n decreases m
	bgeu	a0, a2, .Lmemrchr_16c   # d4: 08c57c63
	lbu	a4, -1(a2)              # d8: fff64703
	addi	a1, a2, -1              # dc: fff60593
	addi	a2, a1, 0               # e0: 00058613
	bne	a4, a3, .Lmemrchr_d4    # e4: fed718e3
	jal	zero, .Lmemrchr_28      # e8: f41ff06f
.Lmemrchr_ec:
	#: inv [m] a4: int(s+m), a3: int where 0 <= m <= n decreases m
	bgeu	a0, a4, .Lmemrchr_16c   # ec: 08e57063
	lbu	a2, -1(a4)              # f0: fff74603
	addi	a1, a4, -1              # f4: fff70593
	addi	a4, a1, 0               # f8: 00058713
	bne	a2, a3, .Lmemrchr_ec    # fc: fed618e3
	jal	zero, .Lmemrchr_28      # 100: f29ff06f
.Lmemrchr_104:
	addi	a4, t0, -16             # 104: ff028713
	add	t0, a0, t0              # 108: 005502b3
	addi	a7, zero, 16            # 10c: 01000893
.Lmemrchr_110:
	#: inv [m] a0: int(s), a4: int(m-16), t0: int(s+m), a7: int(16), a1: int, a3: int, a5: int, a6: int where 0 <= m <= n, 8 | s+m decreases m
	addi	t1, a4, 16              # 110: 01070313
	addi	a2, t0, 0               # 114: 00028613
	blt	t1, a7, .Lmemrchr_168   # 118: 05134863
	ld	t0, -16(a2)             # 11c: ff063283
	xor	t0, t0, a6              # 120: 0102c2b3
	sub	t1, a1, t0              # 124: 40558333
	or	t0, t1, t0              # 128: 005362b3
	and	t0, t0, a5              # 12c: 00f2f2b3
	bne	t0, a5, .Lmemrchr_168   # 130: 02f29c63
	ld	t0, -8(a2)              # 134: ff863283
	xor	t0, t0, a6              # 138: 0102c2b3
	sub	t1, a1, t0              # 13c: 40558333
	or	t0, t1, t0              # 140: 005362b3
	and	t1, t0, a5              # 144: 00f2f333
	addi	a4, a4, -16             # 148: ff070713
	addi	t0, a2, -16             # 14c: ff060293
	beq	t1, a5, .Lmemrchr_110   # 150: fcf300e3
	jal	zero, .Lmemrchr_168     # 154: 0140006f
.Lmemrchr_158:
	lbu	a4, -1(a2)              # 158: fff64703
	addi	a1, a2, -1              # 15c: fff60593
	addi	a2, a1, 0               # 160: 00058613
	beq	a4, a3, .Lmemrchr_28    # 164: ecd702e3
.Lmemrchr_168:
	#: inv [m] a2: int(s+m), a3: int where 0 <= m <= n decreases m
	bltu	a0, a2, .Lmemrchr_158   # 168: fec568e3
.Lmemrchr_16c:
	addi	a0, zero, 0             # 16c: 00000513
	jalr	zero, 0(ra)             # 170: 00008067
	.size memrchr, .-memrchr

	.section .rodata.cst8,"aM",@progbits,8
	.p2align 3
	.quad	0x8080808080808080
	.quad	0x0101010101010100
	.quad	0x0101010101010100
	.quad	0x8080808080808080
	.quad	0x8080808080808080
	.quad	0x0101010101010100
	.quad	0x0101010101010100
	.quad	0x8080808080808080
	.quad	0x8080808080808080
	.quad	0x0101010101010100
	.quad	0x8080808080808080
	.quad	0x0101010101010100
	.quad	0x2f656d656863732f
	.quad	0x657274735f736475
	.quad	0x2f656d656863732f
	.quad	0x0101010101010100
	.quad	0x8080808080808080
	.quad	0x0101010101010100
	.quad	0x8080808080808080
.LCPI127_0:
	.quad	0x0101010101010100
.Lend_LCPI127_0:
.LCPI127_1:
	.quad	0x8080808080808080
.Lend_LCPI127_1:
	.quad	0x000000000000000a
	.quad	0x0000000000000001
	.quad	0x74726f68536f6f54
	.quad	0x65646f6e61206f4e
