#: fn memcmp [l, r, n]
#:   in     a0: int(l), a1: int(r), a2: int(n)
#:   borrow l |-> bytes[n] ro
#:   borrow r |-> bytes[n] ro
#:   out    a0: int
#:   stack  16
#:   frame  16 slots 8
	.section .text.memcmp,"ax",@progbits
	.globl memcmp
	.p2align 2
	.type memcmp,@function
memcmp:
	addi	sp, sp, -16             # 0: ff010113
	sd	s0, 8(sp)               # 4: 00813423
	srli	a3, a2, 3               # 8: 00365693
	beq	a3, zero, .Lmemcmp_e8   # c: 0c068e63
	andi	a5, a2, -8              # 10: ff867793
	add	a4, a0, a5              # 14: 00f50733
	add	a5, a1, a5              # 18: 00f587b3
.Lmemcmp_1c:
	#: inv [g, m] a0: int(l+8g-8m), a1: int(r+8g-8m), a3: int(m), a4: int(l+8g), a5: int(r+8g) where 8g <= n <= 8g+7, 1 <= m <= g decreases m
	lbu	a6, 0(a0)               # 1c: 00054803
	lbu	a7, 1(a0)               # 20: 00154883
	lbu	t0, 2(a0)               # 24: 00254283
	lbu	t1, 3(a0)               # 28: 00354303
	lbu	t2, 4(a0)               # 2c: 00454383
	lbu	t3, 5(a0)               # 30: 00554e03
	lbu	t4, 6(a0)               # 34: 00654e83
	lbu	t5, 7(a0)               # 38: 00754f03
	slli	a7, a7, 8               # 3c: 00889893
	slli	t0, t0, 16              # 40: 01029293
	slli	t1, t1, 24              # 44: 01831313
	or	a6, a7, a6              # 48: 0108e833
	or	a7, t1, t0              # 4c: 005368b3
	lbu	t0, 0(a1)               # 50: 0005c283
	lbu	t1, 1(a1)               # 54: 0015c303
	lbu	t6, 2(a1)               # 58: 0025cf83
	lbu	s0, 3(a1)               # 5c: 0035c403
	slli	t3, t3, 8               # 60: 008e1e13
	slli	t4, t4, 16              # 64: 010e9e93
	slli	t5, t5, 24              # 68: 018f1f13
	slli	t1, t1, 8               # 6c: 00831313
	slli	t6, t6, 16              # 70: 010f9f93
	slli	s0, s0, 24              # 74: 01841413
	or	t2, t3, t2              # 78: 007e63b3
	or	t3, t5, t4              # 7c: 01df6e33
	or	t0, t1, t0              # 80: 005362b3
	or	t1, s0, t6              # 84: 01f46333
	lbu	t4, 5(a1)               # 88: 0055ce83
	lbu	t5, 4(a1)               # 8c: 0045cf03
	lbu	t6, 6(a1)               # 90: 0065cf83
	lbu	s0, 7(a1)               # 94: 0075c403
	slli	t4, t4, 8               # 98: 008e9e93
	or	t4, t4, t5              # 9c: 01eeeeb3
	slli	t6, t6, 16              # a0: 010f9f93
	slli	s0, s0, 24              # a4: 01841413
	or	t5, s0, t6              # a8: 01f46f33
	or	a6, a7, a6              # ac: 0108e833
	or	a7, t3, t2              # b0: 007e68b3
	or	t0, t1, t0              # b4: 005362b3
	or	t1, t5, t4              # b8: 01df6333
	slli	a7, a7, 32              # bc: 02089893
	slli	t1, t1, 32              # c0: 02031313
	or	a7, a7, a6              # c4: 0108e8b3
	or	a6, t1, t0              # c8: 00536833
	bne	a7, a6, .Lmemcmp_11c    # cc: 05089863
	addi	a0, a0, 8               # d0: 00850513
	addi	a3, a3, -1              # d4: fff68693
	addi	a1, a1, 8               # d8: 00858593
	bne	a3, zero, .Lmemcmp_1c   # dc: f40690e3
	addi	a1, a5, 0               # e0: 00078593
	addi	a0, a4, 0               # e4: 00070513
.Lmemcmp_e8:
	#: join [g] a0: int(l+8g), a1: int(r+8g), a2: int(n) where 8g <= n, 0 <= g, (n < 2^64 => n <= 8g+7), (n = 2^64 => g = 0)
	andi	a2, a2, 7               # e8: 00767613
	beq	a2, zero, .Lmemcmp_10c  # ec: 02060063
.Lmemcmp_f0:
	#: inv [m] a0: int(l+n-m), a1: int(r+n-m), a2: int(m) where 1 <= m <= n decreases m
	lbu	a3, 0(a0)               # f0: 00054683
	lbu	a4, 0(a1)               # f4: 0005c703
	bne	a3, a4, .Lmemcmp_1b4    # f8: 0ae69e63
	addi	a0, a0, 1               # fc: 00150513
	addi	a2, a2, -1              # 100: fff60613
	addi	a1, a1, 1               # 104: 00158593
	bne	a2, zero, .Lmemcmp_f0   # 108: fe0614e3
.Lmemcmp_10c:
	addi	a0, zero, 0             # 10c: 00000513
	ld	s0, 8(sp)               # 110: 00813403
	addi	sp, sp, 16              # 114: 01010113
	jalr	zero, 0(ra)             # 118: 00008067
.Lmemcmp_11c:
	andi	a1, a6, 255             # 11c: 0ff87593
	andi	a0, a7, 255             # 120: 0ff8f513
	bne	a0, a1, .Lmemcmp_1a4    # 124: 08b51063
	slli	a1, a6, 48              # 128: 03081593
	slli	a0, a7, 48              # 12c: 03089513
	srli	a1, a1, 56              # 130: 0385d593
	srli	a0, a0, 56              # 134: 03855513
	bne	a0, a1, .Lmemcmp_1a4    # 138: 06b51663
	slli	a0, a7, 40              # 13c: 02889513
	slli	a1, a6, 40              # 140: 02881593
	srli	a0, a0, 56              # 144: 03855513
	srli	a1, a1, 56              # 148: 0385d593
	bne	a0, a1, .Lmemcmp_1a4    # 14c: 04b51c63
	srliw	a0, a7, 24              # 150: 0188d51b
	srliw	a1, a6, 24              # 154: 0188559b
	bne	a0, a1, .Lmemcmp_1a4    # 158: 04b51663
	slli	a0, a7, 24              # 15c: 01889513
	slli	a1, a6, 24              # 160: 01881593
	srli	a0, a0, 56              # 164: 03855513
	srli	a1, a1, 56              # 168: 0385d593
	bne	a0, a1, .Lmemcmp_1a4    # 16c: 02b51c63
	slli	a0, a7, 16              # 170: 01089513
	slli	a1, a6, 16              # 174: 01081593
	srli	a0, a0, 56              # 178: 03855513
	srli	a1, a1, 56              # 17c: 0385d593
	bne	a0, a1, .Lmemcmp_1a4    # 180: 02b51263
	slli	a0, a7, 8               # 184: 00889513
	slli	a1, a6, 8               # 188: 00881593
	srli	a0, a0, 56              # 18c: 03855513
	srli	a1, a1, 56              # 190: 0385d593
	bne	a0, a1, .Lmemcmp_1a4    # 194: 00b51863
	srli	a0, a7, 56              # 198: 0388d513
	srli	a1, a6, 56              # 19c: 03885593
	beq	a0, a1, .Lmemcmp_1c4    # 1a0: 02b50263
.Lmemcmp_1a4:
	sub	a0, a0, a1              # 1a4: 40b50533
	ld	s0, 8(sp)               # 1a8: 00813403
	addi	sp, sp, 16              # 1ac: 01010113
	jalr	zero, 0(ra)             # 1b0: 00008067
.Lmemcmp_1b4:
	sub	a0, a3, a4              # 1b4: 40e68533
	ld	s0, 8(sp)               # 1b8: 00813403
	addi	sp, sp, 16              # 1bc: 01010113
	jalr	zero, 0(ra)             # 1c0: 00008067
.Lmemcmp_1c4:
.Lpcrel_1c4:
	auipc	a0, %pcrel_hi(anon.97d36bcc89216c7ee50e1acfe39870da.55.llvm.10192810064165993254)# 1c4: 00000517
.Lpcrel_1c8:
	auipc	a1, %pcrel_hi(anon.97d36bcc89216c7ee50e1acfe39870da.133.llvm.10192810064165993254)# 1c8: 00000597
	addi	a0, a0, %pcrel_lo(.Lpcrel_1c4)# 1cc: 00050513
	addi	a2, a1, %pcrel_lo(.Lpcrel_1c8)# 1d0: 00058613
	addi	a1, zero, 40            # 1d4: 02800593
	call	_RNvNtCscLmUuAFhUyu_4core9panicking5panic# 1d8: 00000097 000080e7
	.size memcmp, .-memcmp

	.section .rodata.anon.97d36bcc89216c7ee50e1acfe39870da.55.llvm.10192810064165993254,"a",@progbits
	.p2align 3
anon.97d36bcc89216c7ee50e1acfe39870da.55.llvm.10192810064165993254:
	.quad	0x6c616e7265746e69
	.quad	0x203a726f72726520
	.quad	0x2064657265746e65
	.quad	0x6168636165726e75
	.quad	0x65646f6320656c62

	.section .data.rel.ro.anon.97d36bcc89216c7ee50e1acfe39870da.133.llvm.10192810064165993254,"aw",@progbits
	.p2align 3
anon.97d36bcc89216c7ee50e1acfe39870da.133.llvm.10192810064165993254:
	.quad	0x0000000000000000
	.quad	0x0000000000000018
	.quad	0x0000000d00000054
