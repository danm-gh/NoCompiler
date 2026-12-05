#: fn memchr [s, n]
#:   in a0: int(s), a2: int(n)
#:   borrow s |-> bytes[n] ro
#:   where s + n < 2^64
#:   out a0: int
#:   stack 0
	.section .text.memchr,"ax",@progbits
	.globl memchr
	.p2align 2
	.type memchr,@function
memchr:
	beq	a2, zero, .Lmemchr_174  # 0: 16060a63
	addi	a3, zero, 7             # 4: 00700693
	andi	a1, a1, 255             # 8: 0ff5f593
	bltu	a3, a2, .Lmemchr_28     # c: 00c6ee63
.Lmemchr_10:
	#: inv [m] a0: int(s+n-m), a2: int(m), a1: int where 1 <= m <= n decreases m
	lbu	a3, 0(a0)               # 10: 00054683
	beq	a3, a1, .Lmemchr_178    # 14: 16b68263
	addi	a2, a2, -1              # 18: fff60613
	addi	a0, a0, 1               # 1c: 00150513
	bne	a2, zero, .Lmemchr_10   # 20: fe0618e3
	jal	zero, .Lmemchr_174      # 24: 1500006f
.Lmemchr_28:
	lui	a3, 4112                # 28: 010106b7
	lbu	a4, 0(a0)               # 2c: 00054703
	lbu	a5, 1(a0)               # 30: 00154783
	lbu	a6, 2(a0)               # 34: 00254803
	lbu	a7, 3(a0)               # 38: 00354883
	addi	a3, a3, 257             # 3c: 10168693
	slli	t0, a3, 32              # 40: 02069293
	add	a3, a3, t0              # 44: 005686b3
	slli	a5, a5, 8               # 48: 00879793
	slli	a6, a6, 16              # 4c: 01081813
	slli	a7, a7, 24              # 50: 01889893
	or	t0, a5, a4              # 54: 00e7e2b3
	or	a7, a7, a6              # 58: 0108e8b3
	lbu	a4, 5(a0)               # 5c: 00554703
	lbu	a5, 4(a0)               # 60: 00454783
	lbu	a6, 6(a0)               # 64: 00654803
	lbu	t1, 7(a0)               # 68: 00754303
	slli	a4, a4, 8               # 6c: 00871713
	or	t2, a4, a5              # 70: 00f763b3
.Lpcrel_74:
	auipc	a4, %pcrel_hi(.LCPI122_0)# 74: 00000717
	slli	a6, a6, 16              # 78: 01081813
	slli	t1, t1, 24              # 7c: 01831313
	or	t1, t1, a6              # 80: 01036333
.Lpcrel_84:
	auipc	a5, %pcrel_hi(.LCPI122_1)# 84: 00000797
	ld	a4, %pcrel_lo(.Lpcrel_74)(a4)# 88: 00073703
	ld	a5, %pcrel_lo(.Lpcrel_84)(a5)# 8c: 0007b783
	mul	a6, a1, a3              # 90: 02d58833
	or	a3, a7, t0              # 94: 0058e6b3
	or	a7, t1, t2              # 98: 007368b3
	slli	a7, a7, 32              # 9c: 02089893
	or	a3, a7, a3              # a0: 00d8e6b3
	xor	a3, a3, a6              # a4: 0106c6b3
	sub	a7, a4, a3              # a8: 40d708b3
	or	a3, a7, a3              # ac: 00d8e6b3
	and	a3, a3, a5              # b0: 00f6f6b3
	bne	a3, a5, .Lmemchr_f8     # b4: 04f69263
	andi	t0, a0, 7               # b8: 00757293
	addi	a3, zero, 8             # bc: 00800693
	sub	a7, a3, t0              # c0: 405688b3
	addi	t1, zero, 17            # c4: 01100313
	add	a3, a0, a7              # c8: 011506b3
	bgeu	a2, t1, .Lmemchr_110    # cc: 04667263
	bgeu	a7, a2, .Lmemchr_174    # d0: 0ac8f263
	add	a2, a2, t0              # d4: 00560633
	addi	a2, a2, -8              # d8: ff860613
.Lmemchr_dc:
	#: inv [m] a3: int(s+n-m), a2: int(m), a1: int where 1 <= m <= n decreases m
	lbu	a0, 0(a3)               # dc: 0006c503
	beq	a0, a1, .Lmemchr_17c    # e0: 08b50e63
	addi	a0, zero, 0             # e4: 00000513
	addi	a2, a2, -1              # e8: fff60613
	addi	a3, a3, 1               # ec: 00168693
	bne	a2, zero, .Lmemchr_dc   # f0: fe0616e3
	jal	zero, .Lmemchr_178      # f4: 0840006f
.Lmemchr_f8:
	#: inv [m] a0: int(s+n-m), a2: int(m), a1: int where 1 <= m <= n decreases m
	lbu	a3, 0(a0)               # f8: 00054683
	beq	a3, a1, .Lmemchr_178    # fc: 06b68e63
	addi	a2, a2, -1              # 100: fff60613
	addi	a0, a0, 1               # 104: 00150513
	bne	a2, zero, .Lmemchr_f8   # 108: fe0618e3
	jal	zero, .Lmemchr_174      # 10c: 0680006f
.Lmemchr_110:
	addi	t0, a2, -16             # 110: ff060293
	add	a2, a0, a2              # 114: 00c50633
	bltu	t0, a7, .Lmemchr_158    # 118: 0512e063
	addi	a0, a2, -16             # 11c: ff060513
.Lmemchr_120:
	#: inv [i] a0: int(s+n-16), a2: int(s+n), a3: int(s+i), a4: int, a5: int, a6: int, a1: int where 1 <= i, i+16 <= n, 8 | s+i decreases n-i
	ld	a7, 0(a3)               # 120: 0006b883
	xor	a7, a7, a6              # 124: 0108c8b3
	sub	t0, a4, a7              # 128: 411702b3
	or	a7, t0, a7              # 12c: 0112e8b3
	and	a7, a7, a5              # 130: 00f8f8b3
	bne	a7, a5, .Lmemchr_158    # 134: 02f89263
	ld	a7, 8(a3)               # 138: 0086b883
	xor	a7, a7, a6              # 13c: 0108c8b3
	sub	t0, a4, a7              # 140: 411702b3
	or	a7, t0, a7              # 144: 0112e8b3
	and	a7, a7, a5              # 148: 00f8f8b3
	bne	a7, a5, .Lmemchr_158    # 14c: 00f89663
	addi	a3, a3, 16              # 150: 01068693
	bgeu	a0, a3, .Lmemchr_120    # 154: fcd576e3
.Lmemchr_158:
	#: join [i] a2: int(s+n), a3: int(s+i), a1: int where 1 <= i <= n
	bgeu	a3, a2, .Lmemchr_174    # 158: 00c6fe63
.Lmemchr_15c:
	#: inv [i] a2: int(s+n), a3: int(s+i), a1: int where 1 <= i, i < n decreases n-i
	lbu	a0, 0(a3)               # 15c: 0006c503
	beq	a0, a1, .Lmemchr_17c    # 160: 00b50e63
	addi	a3, a3, 1               # 164: 00168693
	addi	a0, zero, 0             # 168: 00000513
	bne	a3, a2, .Lmemchr_15c    # 16c: fec698e3
	jal	zero, .Lmemchr_178      # 170: 0080006f
.Lmemchr_174:
	addi	a0, zero, 0             # 174: 00000513
.Lmemchr_178:
	jalr	zero, 0(ra)             # 178: 00008067
.Lmemchr_17c:
	addi	a0, a3, 0               # 17c: 00068513
	jalr	zero, 0(ra)             # 180: 00008067
	.size memchr, .-memchr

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
.LCPI122_0:
	.quad	0x0101010101010100
.Lend_LCPI122_0:
.LCPI122_1:
	.quad	0x8080808080808080
.Lend_LCPI122_1:
	.quad	0x0101010101010100
	.quad	0x8080808080808080
	.quad	0x000000000000000a
	.quad	0x0000000000000001
	.quad	0x74726f68536f6f54
	.quad	0x65646f6e61206f4e
