# musl 1.2.5 src/string/memchr.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept (clang unrolled the 8 alignment steps, so no S2 problem as on RISC-V; 'n &&' is a cset/cbz pair; the word loads need no alignment)
# Expected now (after running the checker): accept, unlike RISC-V: clang unrolled the 8 alignment steps (0x0-0x13c), so there is no S2 violation, the saved boolean of n != 0 is a cset ne decided by cbz w10 (the cset rule keeps the case split through the joins at 0x140/0x148), and the word loads need no 8 | p. The first run failed at the join 0x148: the edges into 0x140 were joined without an annotation and lost p + m = s + n; a join at 0x140 was added.
#! expect memchr: accept
#: fn memchr [s, c, n]
#:   in     x0: int(s), x1: int(c), x2: u64(n)
#:   borrow s |-> bytes[n] ro
#:   out    x0: int
#:   stack  0
	.section .text.memchr,"ax",@progbits
	.globl memchr
	.p2align 2
	.type memchr,@function
memchr:
	cmp	x2, #0                              // 0: f100005f
	mov	x8, x0                              // 4: aa0003e8
	and	x9, x0, #0x7                        // 8: 92400809
	cset	w10, ne                            // c: 1a9f07ea
	cbz	x9, .Lo148                          // 10: b40009c9
	cbz	x2, .Lo148                          // 14: b40009a2
	ldrb	w9, [x8]                           // 18: 39400109
	and	w11, w1, #0xff                      // 1c: 12001c2b
	cmp	w9, w11                             // 20: 6b0b013f
	b.ne	.Lo34                              // 24: 54000081
	mov	x0, x8                              // 28: aa0803e0
	mov	x9, x2                              // 2c: aa0203e9
	b	.Lo154                                // 30: 14000049
.Lo34:
	add	x0, x8, #1                          // 34: 91000500
	subs	x9, x2, #1                         // 38: f1000449
	and	x12, x0, #0x7                       // 3c: 9240080c
	cset	w10, ne                            // 40: 1a9f07ea
	cbz	x12, .Lo140                         // 44: b40007ec
	cbz	x9, .Lo140                          // 48: b40007c9
	ldrb	w10, [x0]                          // 4c: 3940000a
	cmp	w10, w11                            // 50: 6b0b015f
	b.eq	.Lo154                             // 54: 54000800
	add	x0, x8, #2                          // 58: 91000900
	subs	x9, x2, #2                         // 5c: f1000849
	and	x12, x0, #0x7                       // 60: 9240080c
	cset	w10, ne                            // 64: 1a9f07ea
	cbz	x12, .Lo140                         // 68: b40006cc
	cbz	x9, .Lo140                          // 6c: b40006a9
	ldrb	w10, [x0]                          // 70: 3940000a
	cmp	w10, w11                            // 74: 6b0b015f
	b.eq	.Lo154                             // 78: 540006e0
	add	x0, x8, #3                          // 7c: 91000d00
	subs	x9, x2, #3                         // 80: f1000c49
	and	x12, x0, #0x7                       // 84: 9240080c
	cset	w10, ne                            // 88: 1a9f07ea
	cbz	x12, .Lo140                         // 8c: b40005ac
	cbz	x9, .Lo140                          // 90: b4000589
	ldrb	w10, [x0]                          // 94: 3940000a
	cmp	w10, w11                            // 98: 6b0b015f
	b.eq	.Lo154                             // 9c: 540005c0
	add	x0, x8, #4                          // a0: 91001100
	subs	x9, x2, #4                         // a4: f1001049
	and	x12, x0, #0x7                       // a8: 9240080c
	cset	w10, ne                            // ac: 1a9f07ea
	cbz	x12, .Lo140                         // b0: b400048c
	cbz	x9, .Lo140                          // b4: b4000469
	ldrb	w10, [x0]                          // b8: 3940000a
	cmp	w10, w11                            // bc: 6b0b015f
	b.eq	.Lo154                             // c0: 540004a0
	add	x0, x8, #5                          // c4: 91001500
	subs	x9, x2, #5                         // c8: f1001449
	and	x12, x0, #0x7                       // cc: 9240080c
	cset	w10, ne                            // d0: 1a9f07ea
	cbz	x12, .Lo140                         // d4: b400036c
	cbz	x9, .Lo140                          // d8: b4000349
	ldrb	w10, [x0]                          // dc: 3940000a
	cmp	w10, w11                            // e0: 6b0b015f
	b.eq	.Lo154                             // e4: 54000380
	add	x0, x8, #6                          // e8: 91001900
	subs	x9, x2, #6                         // ec: f1001849
	and	x12, x0, #0x7                       // f0: 9240080c
	cset	w10, ne                            // f4: 1a9f07ea
	cbz	x12, .Lo140                         // f8: b400024c
	cbz	x9, .Lo140                          // fc: b4000229
	ldrb	w10, [x0]                          // 100: 3940000a
	cmp	w10, w11                            // 104: 6b0b015f
	b.eq	.Lo154                             // 108: 54000260
	add	x0, x8, #7                          // 10c: 91001d00
	subs	x9, x2, #7                         // 110: f1001c49
	and	x12, x0, #0x7                       // 114: 9240080c
	cset	w10, ne                            // 118: 1a9f07ea
	cbz	x12, .Lo140                         // 11c: b400012c
	cbz	x9, .Lo140                          // 120: b4000109
	ldrb	w10, [x0]                          // 124: 3940000a
	cmp	w10, w11                            // 128: 6b0b015f
	b.eq	.Lo154                             // 12c: 54000140
	subs	x2, x2, #8                         // 130: f1002042
	add	x8, x8, #8                          // 134: 91002108
	cset	w10, ne                            // 138: 1a9f07ea
	b	.Lo148                                // 13c: 14000003
.Lo140:
	#: join [p, m, b] x0: int(p), x9: int(m), x10: int(b) where s <= p, p + m = s + n, 0 <= m, ((b = 1 && 1 <= m) || (b = 0 && m = 0))
	mov	x2, x9                              // 140: aa0903e2
	mov	x8, x0                              // 144: aa0003e8
.Lo148:
	#: join [p, m, b] x8: int(p), x2: int(m), x10: int(b) where s <= p, p + m = s + n, 0 <= m, ((b = 1 && 1 <= m) || (b = 0 && m = 0))
	mov	x0, x8                              // 148: aa0803e0
	mov	x9, x2                              // 14c: aa0203e9
	cbz	w10, .Lo1c0                         // 150: 3400038a
.Lo154:
	#: join [p, m] x0: int(p), x9: int(m) where s <= p, p + m = s + n, 1 <= m
	ldrb	w8, [x0]                           // 154: 39400008
	cmp	w8, w1, uxtb                        // 158: 6b21011f
	b.eq	.Lo1a4                             // 15c: 54000240
	cmp	x9, #8                              // 160: f100213f
	b.lo	.Lo1a4                             // 164: 54000203
	and	w8, w1, #0xff                       // 168: 12001c28
	mov	x10, #72340172838076673             // 16c: b200c3ea
	mul	x8, x8, x10                         // 170: 9b0a7d08
	mov	x10, #-72340172838076674            // 174: b207dbea
	movk	x10, #65279                        // 178: f29fdfea
.Lo17c:
	#: inv [p, m] x0: int(p), x9: int(m) where s <= p, p + m = s + n, 8 <= m decreases m
	ldr	x11, [x0]                           // 17c: f940000b
	eor	x11, x11, x8                        // 180: ca08016b
	add	x12, x11, x10                       // 184: 8b0a016c
	bic	x11, x12, x11                       // 188: 8a2b018b
	tst	x11, #0x8080808080808080            // 18c: f201c17f
	b.ne	.Lo1a8                             // 190: 540000c1
	add	x0, x0, #8                          // 194: 91002000
	sub	x9, x9, #8                          // 198: d1002129
	cmp	x9, #7                              // 19c: f1001d3f
	b.hi	.Lo17c                             // 1a0: 54fffee8
.Lo1a4:
	#: join [p, m] x0: int(p), x9: int(m) where s <= p, p + m = s + n, 0 <= m
	cbz	x9, .Lo1c0                          // 1a4: b40000e9
.Lo1a8:
	#: inv [p, m] x0: int(p), x9: int(m) where s <= p, p + m = s + n, 1 <= m decreases m
	ldrb	w8, [x0]                           // 1a8: 39400008
	cmp	w8, w1, uxtb                        // 1ac: 6b21011f
	b.eq	.Lo1c4                             // 1b0: 540000a0
	add	x0, x0, #1                          // 1b4: 91000400
	subs	x9, x9, #1                         // 1b8: f1000529
	b.ne	.Lo1a8                             // 1bc: 54ffff61
.Lo1c0:
	mov	x0, xzr                             // 1c0: aa1f03e0
.Lo1c4:
	ret                                     // 1c4: d65f03c0
	.size memchr, .-memchr
