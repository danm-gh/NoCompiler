#: fn memcpy [d, s, n]
#:   in     a0: int(d), a1: int(s), a2: u64(n)
#:   borrow d |-> bytes[n] rw
#:   borrow s |-> bytes[n] ro
#:   out    a0: int(d)
#:   stack  0
	.section .text.memcpy,"ax",@progbits
	.globl memcpy
	.p2align 2
	.type memcpy,@function
memcpy:
	beq	a2, zero, .Lmemcpy_20   # 0: 02060063
	add	a2, a0, a2              # 4: 00c50633
	addi	a3, a0, 0               # 8: 00050693
.Lmemcpy_c:
	#: inv [m] a1: int(s+n-m), a3: int(d+n-m), a2: int(d+n) where 1 <= m <= n decreases m
	lbu	a4, 0(a1)               # c: 0005c703
	sb	a4, 0(a3)               # 10: 00e68023
	addi	a3, a3, 1               # 14: 00168693
	addi	a1, a1, 1               # 18: 00158593
	bne	a3, a2, .Lmemcpy_c      # 1c: fec698e3
.Lmemcpy_20:
	jalr	zero, 0(ra)             # 20: 00008067
	.size memcpy, .-memcpy

#: fn memccpy [d, s, n]
#:   in     a0: int(d), a1: int(s), a3: int(n)
#:   borrow d |-> bytes[n] rw
#:   borrow s |-> bytes[n] ro
#:   where  s + n < 2^64
#:   out    a0: int
#:   stack  32
#:   frame  32 slots 8, 16, 24
	.section .text.memccpy,"ax",@progbits
	.globl memccpy
	.p2align 2
	.type memccpy,@function
memccpy:
	addi	sp, sp, -32             # 0: fe010113
	sd	ra, 24(sp)              # 4: 00113c23
	sd	s0, 16(sp)              # 8: 00813823
	sd	s1, 8(sp)               # c: 00913423
	beq	a3, zero, .Lmemccpy_188 # 10: 16068c63
	addi	a4, zero, 7             # 14: 00700713
	andi	a2, a2, 255             # 18: 0ff67613
	bltu	a4, a3, .Lmemccpy_40    # 1c: 02d76263
	addi	a5, a3, 0               # 20: 00068793
	addi	a4, a1, 0               # 24: 00058713
.Lmemccpy_28:
	#: inv [m] a4: int(s+n-m), a5: int(m) where 1 <= m <= n decreases m
	lbu	a6, 0(a4)               # 28: 00074803
	beq	a6, a2, .Lmemccpy_1ac   # 2c: 18c80063
	addi	a5, a5, -1              # 30: fff78793
	addi	a4, a4, 1               # 34: 00170713
	bne	a5, zero, .Lmemccpy_28  # 38: fe0798e3
	jal	zero, .Lmemccpy_188     # 3c: 14c0006f
.Lmemccpy_40:
	lui	a4, 4112                # 40: 01010737
	lbu	a5, 0(a1)               # 44: 0005c783
	lbu	a6, 1(a1)               # 48: 0015c803
	lbu	a7, 2(a1)               # 4c: 0025c883
	lbu	t0, 3(a1)               # 50: 0035c283
	addi	a4, a4, 257             # 54: 10170713
	slli	t1, a4, 32              # 58: 02071313
	add	a4, a4, t1              # 5c: 00670733
	slli	a6, a6, 8               # 60: 00881813
	slli	a7, a7, 16              # 64: 01089893
	slli	t0, t0, 24              # 68: 01829293
	or	a6, a6, a5              # 6c: 00f86833
	or	t1, t0, a7              # 70: 0112e333
	lbu	a5, 5(a1)               # 74: 0055c783
	lbu	a7, 4(a1)               # 78: 0045c883
	lbu	t0, 6(a1)               # 7c: 0065c283
	lbu	t2, 7(a1)               # 80: 0075c383
	slli	a5, a5, 8               # 84: 00879793
	or	t3, a5, a7              # 88: 0117ee33
.Lpcrel_8c:
	auipc	a5, %pcrel_hi(.LCPI121_0)# 8c: 00000797
	slli	t0, t0, 16              # 90: 01029293
	slli	t2, t2, 24              # 94: 01839393
	or	t2, t2, t0              # 98: 0053e3b3
.Lpcrel_9c:
	auipc	a7, %pcrel_hi(.LCPI121_1)# 9c: 00000897
	ld	a5, %pcrel_lo(.Lpcrel_8c)(a5)# a0: 0007b783
	ld	a7, %pcrel_lo(.Lpcrel_9c)(a7)# a4: 0008b883
	mul	t0, a2, a4              # a8: 02e602b3
	or	a4, t1, a6              # ac: 01036733
	or	a6, t2, t3              # b0: 01c3e833
	slli	a6, a6, 32              # b4: 02081813
	or	a4, a6, a4              # b8: 00e86733
	xor	a4, a4, t0              # bc: 00574733
	sub	a6, a5, a4              # c0: 40e78833
	or	a4, a6, a4              # c4: 00e86733
	and	a4, a4, a7              # c8: 01177733
	bne	a4, a7, .Lmemccpy_10c   # cc: 05171063
	andi	a6, a1, 7               # d0: 0075f813
	addi	a4, zero, 8             # d4: 00800713
	sub	t1, a4, a6              # d8: 41070333
	addi	t2, zero, 17            # dc: 01100393
	add	a4, a1, t1              # e0: 00658733
	bgeu	a3, t2, .Lmemccpy_12c   # e4: 0476f463
	bgeu	t1, a3, .Lmemccpy_188   # e8: 0ad37063
	add	a5, a3, a6              # ec: 010687b3
	addi	a5, a5, -8              # f0: ff878793
.Lmemccpy_f4:
	#: inv [m] a4: int(s+n-m), a5: int(m) where 1 <= m <= n decreases m
	lbu	a6, 0(a4)               # f4: 00074803
	beq	a6, a2, .Lmemccpy_1ac   # f8: 0ac80a63
	addi	a5, a5, -1              # fc: fff78793
	addi	a4, a4, 1               # 100: 00170713
	bne	a5, zero, .Lmemccpy_f4  # 104: fe0798e3
	jal	zero, .Lmemccpy_188     # 108: 0800006f
.Lmemccpy_10c:
	addi	a5, a3, 0               # 10c: 00068793
	addi	a4, a1, 0               # 110: 00058713
.Lmemccpy_114:
	#: inv [m] a4: int(s+n-m), a5: int(m) where 1 <= m <= n decreases m
	lbu	a6, 0(a4)               # 114: 00074803
	beq	a6, a2, .Lmemccpy_1ac   # 118: 08c80a63
	addi	a5, a5, -1              # 11c: fff78793
	addi	a4, a4, 1               # 120: 00170713
	bne	a5, zero, .Lmemccpy_114 # 124: fe0798e3
	jal	zero, .Lmemccpy_188     # 128: 0600006f
.Lmemccpy_12c:
	addi	t2, a3, -16             # 12c: ff068393
	add	a6, a1, a3              # 130: 00d58833
	bltu	t2, t1, .Lmemccpy_174   # 134: 0463e063
	addi	t1, a6, -16             # 138: ff080313
.Lmemccpy_13c:
	#: inv [i] t1: int(s+n-16), a6: int(s+n), a4: int(s+i) where 1 <= i, i+16 <= n, 8 | s+i decreases n-i
	ld	t2, 0(a4)               # 13c: 00073383
	xor	t2, t2, t0              # 140: 0053c3b3
	sub	t3, a5, t2              # 144: 40778e33
	or	t2, t3, t2              # 148: 007e63b3
	and	t2, t2, a7              # 14c: 0113f3b3
	bne	t2, a7, .Lmemccpy_174   # 150: 03139263
	ld	t2, 8(a4)               # 154: 00873383
	xor	t2, t2, t0              # 158: 0053c3b3
	sub	t3, a5, t2              # 15c: 40778e33
	or	t2, t3, t2              # 160: 007e63b3
	and	t2, t2, a7              # 164: 0113f3b3
	bne	t2, a7, .Lmemccpy_174   # 168: 01139663
	addi	a4, a4, 16              # 16c: 01070713
	bgeu	t1, a4, .Lmemccpy_13c   # 170: fce376e3
.Lmemccpy_174:
	#: join [i] a6: int(s+n), a4: int(s+i) where 1 <= i <= n
	bgeu	a4, a6, .Lmemccpy_188   # 174: 01077a63
.Lmemccpy_178:
	#: inv [i] a6: int(s+n), a4: int(s+i) where 1 <= i, i < n decreases n-i
	lbu	a5, 0(a4)               # 178: 00074783
	beq	a5, a2, .Lmemccpy_1ac   # 17c: 02c78863
	addi	a4, a4, 1               # 180: 00170713
	bne	a4, a6, .Lmemccpy_178   # 184: ff071ae3
.Lmemccpy_188:
	addi	a2, a3, 0               # 188: 00068613
	call	memcpy                  # 18c: 00000097 000080e7
	addi	a0, zero, 0             # 194: 00000513
	ld	ra, 24(sp)              # 198: 01813083
	ld	s0, 16(sp)              # 19c: 01013403
	ld	s1, 8(sp)               # 1a0: 00813483
	addi	sp, sp, 32              # 1a4: 02010113
	jalr	zero, 0(ra)             # 1a8: 00008067
.Lmemccpy_1ac:
	#: join [i] a4: int(s+i) where 0 <= i < n
	sub	a4, a4, a1              # 1ac: 40b70733
	addi	s0, a4, 1               # 1b0: 00170413
	addi	s1, a0, 0               # 1b4: 00050493
	addi	a2, s0, 0               # 1b8: 00040613
	call	memcpy                  # 1bc: 00000097 000080e7
	add	a0, s1, s0              # 1c4: 00848533
	ld	ra, 24(sp)              # 1c8: 01813083
	ld	s0, 16(sp)              # 1cc: 01013403
	ld	s1, 8(sp)               # 1d0: 00813483
	addi	sp, sp, 32              # 1d4: 02010113
	jalr	zero, 0(ra)             # 1d8: 00008067
	.size memccpy, .-memccpy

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
.LCPI121_0:
	.quad	0x0101010101010100
.Lend_LCPI121_0:
.LCPI121_1:
	.quad	0x8080808080808080
.Lend_LCPI121_1:
	.quad	0x0101010101010100
	.quad	0x8080808080808080
	.quad	0x0101010101010100
	.quad	0x8080808080808080
	.quad	0x000000000000000a
	.quad	0x0000000000000001
	.quad	0x74726f68536f6f54
	.quad	0x65646f6e61206f4e
