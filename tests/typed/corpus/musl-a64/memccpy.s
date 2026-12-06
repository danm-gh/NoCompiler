# musl 1.2.5 src/string/memccpy.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): reject (eor alignment test at 0x0 as on RISC-V; backward edges to non-loop blocks)
# Expected now (after running the checker): reject: S2 (non-nested [0x10,0x208]/[0x1f4,0x21c]; the word loop exits back into the byte loop), as on RISC-V. Then the alignment test (s ^ d) & 7 is eor (0x0): no rule, as RISC-V xor.
#! expect memccpy: reject loop-inv
#: fn memccpy [d, s, c, n]
#:   in     x0: int(d), x1: int(s), x2: int(c), x3: u64(n)
#:   borrow d |-> bytes[n] rw
#:   borrow s |-> bytes[n] ro
#:   out    x0: int
#:   stack  0
	.section .text.memccpy,"ax",@progbits
	.globl memccpy
	.p2align 2
	.type memccpy,@function
memccpy:
	eor	w8, w1, w0                          // 0: 4a000028
	tst	x8, #0x7                            // 4: f240091f
	b.eq	.Lo3c                              // 8: 540001a0
.Loc:
	cbz	x3, .Lo34                           // c: b4000143
.Lo10:
	add	x0, x0, #1                          // 10: 91000400
.Lo14:
	ldrb	w8, [x1]                           // 14: 39400028
	cmp	w8, w2, uxtb                        // 18: 6b22011f
	sturb	w8, [x0, #-1]                     // 1c: 381ff008
	b.eq	.Lo1d4                             // 20: 54000da0
	subs	x3, x3, #1                         // 24: f1000463
	add	x1, x1, #1                          // 28: 91000421
	add	x0, x0, #1                          // 2c: 91000400
	b.ne	.Lo14                              // 30: 54ffff21
.Lo34:
	mov	x0, xzr                             // 34: aa1f03e0
	ret                                     // 38: d65f03c0
.Lo3c:
	ands	x9, x1, #0x7                       // 3c: f2400829
	cset	w8, ne                             // 40: 1a9f07e8
	cbz	x9, .Lo1c8                          // 44: b4000c29
	cbz	x3, .Lo1c8                          // 48: b4000c03
	ldrb	w8, [x1]                           // 4c: 39400028
	and	w9, w2, #0xff                       // 50: 12001c49
	cmp	w8, w9                              // 54: 6b09011f
	strb	w8, [x0]                           // 58: 39000008
	b.ne	.Lo68                              // 5c: 54000061
	mov	x10, x0                             // 60: aa0003ea
	b	.Lo170                                // 64: 14000043
.Lo68:
	add	x11, x1, #1                         // 68: 9100042b
	sub	x12, x3, #1                         // 6c: d100046c
	ands	x13, x11, #0x7                     // 70: f240096d
	add	x10, x0, #1                         // 74: 9100040a
	cset	w8, ne                             // 78: 1a9f07e8
	cbz	x13, .Lo1bc                         // 7c: b4000a0d
	cbz	x12, .Lo1bc                         // 80: b40009ec
	ldrb	w8, [x11]                          // 84: 39400168
	cmp	w8, w9                              // 88: 6b09011f
	strb	w8, [x10]                          // 8c: 39000148
	b.eq	.Lo170                             // 90: 54000700
	add	x11, x1, #2                         // 94: 9100082b
	sub	x12, x3, #2                         // 98: d100086c
	ands	x13, x11, #0x7                     // 9c: f240096d
	add	x10, x0, #2                         // a0: 9100080a
	cset	w8, ne                             // a4: 1a9f07e8
	cbz	x13, .Lo1bc                         // a8: b40008ad
	cbz	x12, .Lo1bc                         // ac: b400088c
	ldrb	w8, [x11]                          // b0: 39400168
	cmp	w8, w9                              // b4: 6b09011f
	strb	w8, [x10]                          // b8: 39000148
	b.eq	.Lo170                             // bc: 540005a0
	add	x11, x1, #3                         // c0: 91000c2b
	sub	x12, x3, #3                         // c4: d1000c6c
	ands	x13, x11, #0x7                     // c8: f240096d
	add	x10, x0, #3                         // cc: 91000c0a
	cset	w8, ne                             // d0: 1a9f07e8
	cbz	x13, .Lo1bc                         // d4: b400074d
	cbz	x12, .Lo1bc                         // d8: b400072c
	ldrb	w8, [x11]                          // dc: 39400168
	cmp	w8, w9                              // e0: 6b09011f
	strb	w8, [x10]                          // e4: 39000148
	b.eq	.Lo170                             // e8: 54000440
	add	x11, x1, #4                         // ec: 9100102b
	sub	x12, x3, #4                         // f0: d100106c
	ands	x13, x11, #0x7                     // f4: f240096d
	add	x10, x0, #4                         // f8: 9100100a
	cset	w8, ne                             // fc: 1a9f07e8
	cbz	x13, .Lo1bc                         // 100: b40005ed
	cbz	x12, .Lo1bc                         // 104: b40005cc
	ldrb	w8, [x11]                          // 108: 39400168
	cmp	w8, w9                              // 10c: 6b09011f
	strb	w8, [x10]                          // 110: 39000148
	b.eq	.Lo170                             // 114: 540002e0
	add	x11, x1, #5                         // 118: 9100142b
	sub	x12, x3, #5                         // 11c: d100146c
	ands	x13, x11, #0x7                     // 120: f240096d
	add	x10, x0, #5                         // 124: 9100140a
	cset	w8, ne                             // 128: 1a9f07e8
	cbz	x13, .Lo1bc                         // 12c: b400048d
	cbz	x12, .Lo1bc                         // 130: b400046c
	ldrb	w8, [x11]                          // 134: 39400168
	cmp	w8, w9                              // 138: 6b09011f
	strb	w8, [x10]                          // 13c: 39000148
	b.eq	.Lo170                             // 140: 54000180
	add	x11, x1, #6                         // 144: 9100182b
	sub	x12, x3, #6                         // 148: d100186c
	ands	x13, x11, #0x7                     // 14c: f240096d
	add	x10, x0, #6                         // 150: 9100180a
	cset	w8, ne                             // 154: 1a9f07e8
	cbz	x13, .Lo1bc                         // 158: b400032d
	cbz	x12, .Lo1bc                         // 15c: b400030c
	ldrb	w8, [x11]                          // 160: 39400168
	cmp	w8, w9                              // 164: 6b09011f
	strb	w8, [x10]                          // 168: 39000148
	b.ne	.Lo178                             // 16c: 54000061
.Lo170:
	add	x0, x10, #1                         // 170: 91000540
	ret                                     // 174: d65f03c0
.Lo178:
	add	x11, x1, #7                         // 178: 91001c2b
	sub	x12, x3, #7                         // 17c: d1001c6c
	ands	x13, x11, #0x7                     // 180: f240096d
	add	x10, x0, #7                         // 184: 91001c0a
	cset	w8, ne                             // 188: 1a9f07e8
	cbz	x13, .Lo1bc                         // 18c: b400018d
	cbz	x12, .Lo1bc                         // 190: b400016c
	ldrb	w8, [x11]                          // 194: 39400168
	cmp	w8, w9                              // 198: 6b09011f
	strb	w8, [x10]                          // 19c: 39000148
	b.eq	.Lo170                             // 1a0: 54fffe80
	add	x1, x1, #8                          // 1a4: 91002021
	sub	x3, x3, #8                          // 1a8: d1002063
	tst	x1, #0x7                            // 1ac: f240083f
	add	x0, x0, #8                          // 1b0: 91002000
	cset	w8, ne                             // 1b4: 1a9f07e8
	b	.Lo1c8                                // 1b8: 14000004
.Lo1bc:
	mov	x3, x12                             // 1bc: aa0c03e3
	mov	x0, x10                             // 1c0: aa0a03e0
	mov	x1, x11                             // 1c4: aa0b03e1
.Lo1c8:
	tbz	w8, #0, .Lo1d8                      // 1c8: 36000088
	cbz	x3, .Lo34                           // 1cc: b4fff343
	add	x0, x0, #1                          // 1d0: 91000400
.Lo1d4:
	ret                                     // 1d4: d65f03c0
.Lo1d8:
	cmp	x3, #8                              // 1d8: f100207f
	b.lo	.Loc                               // 1dc: 54fff183
	and	w8, w2, #0xff                       // 1e0: 12001c48
	mov	x9, #72340172838076673              // 1e4: b200c3e9
	mul	x8, x8, x9                          // 1e8: 9b097d08
	mov	x9, #-72340172838076674             // 1ec: b207dbe9
	movk	x9, #65279                         // 1f0: f29fdfe9
.Lo1f4:
	ldr	x10, [x1]                           // 1f4: f940002a
	eor	x11, x10, x8                        // 1f8: ca08014b
	add	x12, x11, x9                        // 1fc: 8b09016c
	bic	x11, x12, x11                       // 200: 8a2b018b
	tst	x11, #0x8080808080808080            // 204: f201c17f
	b.ne	.Lo10                              // 208: 54fff041
	sub	x3, x3, #8                          // 20c: d1002063
	add	x1, x1, #8                          // 210: 91002021
	cmp	x3, #7                              // 214: f1001c7f
	str	x10, [x0], #8                       // 218: f800840a
	b.hi	.Lo1f4                             // 21c: 54fffec8
	b	.Loc                                  // 220: 17ffff7b
	.size memccpy, .-memccpy
