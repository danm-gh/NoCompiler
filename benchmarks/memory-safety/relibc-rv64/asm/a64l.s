# musl 1.2.5 src/misc/a64l.c (MIT, see examples/musl/COPYRIGHT), compiled by benchmarks/memory-safety/musl-rv64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-rv64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (batch 3, fixed before compiling): not expressible
# Expected now (after reading the compiled code): not expressible, as predicted, but the reason narrowed: clang unrolled the loop completely (at most 6 characters, each read guarded by the previous one being non-zero), so a64l itself is fine with 'borrow s |-> bytes[6] ro' (narrower than C, where the string may be shorter). What is missing is strchr's contract: 'reads d up to its NUL' is not a v0 signature, so no contract is given and the call is rejected.
#! expect a64l: reject call-sig
#: fn a64l [s]
#:   in     a0: int(s)
#:   borrow s |-> bytes[6] ro
#:   out    a0: int
#:   stack  32
#:   frame  32 slots 0, 8, 16, 24
	.section .text.a64l,"ax",@progbits
	.globl a64l
	.p2align 2
	.type a64l,@function
a64l:
	beq	a0, zero, .La64l_208    # 0: 20050463
	addi	a1, a0, 0               # 4: 00050593
	lbu	a0, 0(a0)               # 8: 00054503
	beq	a0, zero, .La64l_208    # c: 1e050e63
	addi	a3, a0, -46             # 10: fd250693
	andi	a2, a3, 255             # 14: 0ff6f613
	addi	a4, zero, 12            # 18: 00c00713
	bltu	a2, a4, .La64l_34       # 1c: 00e66c63
	addi	a2, a0, -65             # 20: fbf50613
	andi	a3, a2, 255             # 24: 0ff67693
	addi	a2, zero, 26            # 28: 01a00613
	bgeu	a3, a2, .La64l_d8       # 2c: 0ac6f663
	addi	a3, a0, -53             # 30: fcb50693
.La64l_34:
	lbu	a2, 1(a1)               # 34: 0015c603
	andi	a0, a3, 255             # 38: 0ff6f513
	beq	a2, zero, .La64l_208    # 3c: 1c060663
.La64l_40:
	addi	a3, a2, -46             # 40: fd260693
	andi	a4, a3, 255             # 44: 0ff6f713
	addi	a5, zero, 12            # 48: 00c00793
	bltu	a4, a5, .La64l_64       # 4c: 00f76c63
	addi	a3, a2, -65             # 50: fbf60693
	andi	a3, a3, 255             # 54: 0ff6f693
	addi	a4, zero, 26            # 58: 01a00713
	bgeu	a3, a4, .La64l_f8       # 5c: 08e6fe63
	addi	a3, a2, -53             # 60: fcb60693
.La64l_64:
	lbu	a2, 2(a1)               # 64: 0025c603
	andi	a3, a3, 255             # 68: 0ff6f693
	slli	a3, a3, 6               # 6c: 00669693
	or	a0, a3, a0              # 70: 00a6e533
	beq	a2, zero, .La64l_208    # 74: 18060a63
.La64l_78:
	addi	a3, a2, -46             # 78: fd260693
	andi	a4, a3, 255             # 7c: 0ff6f713
	addi	a5, zero, 12            # 80: 00c00793
	bltu	a4, a5, .La64l_9c       # 84: 00f76c63
	addi	a3, a2, -65             # 88: fbf60693
	andi	a3, a3, 255             # 8c: 0ff6f693
	addi	a4, zero, 26            # 90: 01a00713
	bgeu	a3, a4, .La64l_124      # 94: 08e6f863
	addi	a3, a2, -53             # 98: fcb60693
.La64l_9c:
	lbu	a2, 3(a1)               # 9c: 0035c603
	andi	a3, a3, 255             # a0: 0ff6f693
	slli	a3, a3, 12              # a4: 00c69693
	or	a0, a3, a0              # a8: 00a6e533
	beq	a2, zero, .La64l_208    # ac: 14060e63
.La64l_b0:
	addi	a3, a2, -46             # b0: fd260693
	andi	a4, a3, 255             # b4: 0ff6f713
	addi	a5, zero, 12            # b8: 00c00793
	bltu	a4, a5, .La64l_164      # bc: 0af76463
	addi	a3, a2, -65             # c0: fbf60693
	andi	a3, a3, 255             # c4: 0ff6f693
	addi	a4, zero, 26            # c8: 01a00713
	bgeu	a3, a4, .La64l_150      # cc: 08e6f263
	addi	a3, a2, -53             # d0: fcb60693
	jal	zero, .La64l_164        # d4: 0900006f
.La64l_d8:
	addi	a3, a0, -97             # d8: f9f50693
	andi	a3, a3, 255             # dc: 0ff6f693
	bgeu	a3, a2, .La64l_20c      # e0: 12c6f663
	addi	a3, a0, -59             # e4: fc550693
	lbu	a2, 1(a1)               # e8: 0015c603
	andi	a0, a3, 255             # ec: 0ff6f513
	bne	a2, zero, .La64l_40     # f0: f40618e3
	jal	zero, .La64l_208        # f4: 1140006f
.La64l_f8:
	addi	a3, a2, -97             # f8: f9f60693
	andi	a3, a3, 255             # fc: 0ff6f693
	addi	a4, zero, 25            # 100: 01900713
	bltu	a4, a3, .La64l_20c      # 104: 10d76463
	addi	a3, a2, -59             # 108: fc560693
	lbu	a2, 2(a1)               # 10c: 0025c603
	andi	a3, a3, 255             # 110: 0ff6f693
	slli	a3, a3, 6               # 114: 00669693
	or	a0, a3, a0              # 118: 00a6e533
	bne	a2, zero, .La64l_78     # 11c: f4061ee3
	jal	zero, .La64l_208        # 120: 0e80006f
.La64l_124:
	addi	a3, a2, -97             # 124: f9f60693
	andi	a3, a3, 255             # 128: 0ff6f693
	addi	a4, zero, 25            # 12c: 01900713
	bltu	a4, a3, .La64l_20c      # 130: 0cd76e63
	addi	a3, a2, -59             # 134: fc560693
	lbu	a2, 3(a1)               # 138: 0035c603
	andi	a3, a3, 255             # 13c: 0ff6f693
	slli	a3, a3, 12              # 140: 00c69693
	or	a0, a3, a0              # 144: 00a6e533
	bne	a2, zero, .La64l_b0     # 148: f60614e3
	jal	zero, .La64l_208        # 14c: 0bc0006f
.La64l_150:
	addi	a3, a2, -97             # 150: f9f60693
	andi	a3, a3, 255             # 154: 0ff6f693
	addi	a4, zero, 25            # 158: 01900713
	bltu	a4, a3, .La64l_20c      # 15c: 0ad76863
	addi	a3, a2, -59             # 160: fc560693
.La64l_164:
	lbu	a2, 4(a1)               # 164: 0045c603
	andi	a3, a3, 255             # 168: 0ff6f693
	slli	a3, a3, 18              # 16c: 01269693
	or	a0, a3, a0              # 170: 00a6e533
	beq	a2, zero, .La64l_208    # 174: 08060a63
	addi	a3, a2, -46             # 178: fd260693
	andi	a4, a3, 255             # 17c: 0ff6f713
	addi	a5, zero, 12            # 180: 00c00793
	bltu	a4, a5, .La64l_1b4      # 184: 02f76863
	addi	a3, a2, -65             # 188: fbf60693
	andi	a3, a3, 255             # 18c: 0ff6f693
	addi	a4, zero, 26            # 190: 01a00713
	bgeu	a3, a4, .La64l_1a0      # 194: 00e6f663
	addi	a3, a2, -53             # 198: fcb60693
	jal	zero, .La64l_1b4        # 19c: 0180006f
.La64l_1a0:
	addi	a3, a2, -97             # 1a0: f9f60693
	andi	a3, a3, 255             # 1a4: 0ff6f693
	addi	a4, zero, 25            # 1a8: 01900713
	bltu	a4, a3, .La64l_20c      # 1ac: 06d76063
	addi	a3, a2, -59             # 1b0: fc560693
.La64l_1b4:
	lbu	a1, 5(a1)               # 1b4: 0055c583
	slliw	a2, a3, 24              # 1b8: 0186961b
	or	a0, a2, a0              # 1bc: 00a66533
	beq	a1, zero, .La64l_208    # 1c0: 04058463
	addi	a2, a1, -46             # 1c4: fd258613
	andi	a3, a2, 255             # 1c8: 0ff67693
	addi	a4, zero, 12            # 1cc: 00c00713
	bltu	a3, a4, .La64l_200      # 1d0: 02e6e863
	addi	a2, a1, -65             # 1d4: fbf58613
	andi	a2, a2, 255             # 1d8: 0ff67613
	addi	a3, zero, 26            # 1dc: 01a00693
	bgeu	a2, a3, .La64l_1ec      # 1e0: 00d67663
	addi	a2, a1, -53             # 1e4: fcb58613
	jal	zero, .La64l_200        # 1e8: 0180006f
.La64l_1ec:
	addi	a2, a1, -97             # 1ec: f9f58613
	andi	a2, a2, 255             # 1f0: 0ff67613
	addi	a3, zero, 25            # 1f4: 01900693
	bltu	a3, a2, .La64l_20c      # 1f8: 00c6ea63
	addi	a2, a1, -59             # 1fc: fc558613
.La64l_200:
	slliw	a1, a2, 30              # 200: 01e6159b
	or	a0, a1, a0              # 204: 00a5e533
.La64l_208:
	jalr	zero, 0(ra)             # 208: 00008067
.La64l_20c:
	addi	a0, zero, 0             # 20c: 00000513
	jalr	zero, 0(ra)             # 210: 00008067
	.size a64l, .-a64l
