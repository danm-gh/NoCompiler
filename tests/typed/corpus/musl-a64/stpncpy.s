# musl 1.2.5 src/string/stpncpy.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): reject (eor alignment test at 0x4 as on RISC-V; the word loop exits into the byte loop)
# Expected now (after running the checker): accept, unlike RISC-V. The eor alignment test (0x4) needs no rule here: AArch64 loads and stores need no alignment, so the word loop (0x1ac) needs only m >= 8. Clang unrolled the 8 alignment steps as in memchr; the path through all 8 unaligned steps is contradictory (s + i mod 8 covers every residue), and the checker now drops contradictory edges, which kept the saved-register slots through the joins. First runs: S2 with interval loops; then the slots lost on that dead path.
#! expect __stpncpy: accept
#: extern fn memset [s, c, n]
#:   in     x0: int(s), x1: int(c), x2: u64(n)
#:   borrow s |-> bytes[n] rw
#:   out    x0: int(s)
#:   stack  0
#: fn __stpncpy [d, s, n]
#:   in     x0: int(d), x1: int(s), x2: u64(n)
#:   borrow d |-> bytes[n] rw
#:   borrow s |-> bytes[n] ro
#:   out    x0: int
#:   stack  16
	.section .text.__stpncpy,"ax",@progbits
	.globl __stpncpy
	.p2align 2
	.type __stpncpy,@function
__stpncpy:
	stp	x30, x19, [sp, #-16]!               // 0: a9bf4ffe
	eor	w8, w1, w0                          // 4: 4a000028
	tst	x8, #0x7                            // 8: f240091f
	b.eq	.Lo3c                              // c: 54000180
	mov	x19, x0                             // 10: aa0003f3
.Lo14:
	#: join [p, m] x1: int(p), x2: int(m), x19: int(d + p - s) where s <= p, p + m = s + n, 0 <= m, n < 2^64
	cbz	x2, .Lo1e4                          // 14: b4000e82
.Lo18:
	#: join [p, m] x1: int(p), x2: int(m), x19: int(d + p - s) where s <= p, p + m = s + n, 1 <= m, n < 2^64
	mov	x8, x2                              // 18: aa0203e8
.Lo1c:
	#: inv [p, k] x1: int(p), x8: int(k), x19: int(d + p - s) where s <= p, p + k = s + n, 1 <= k, n < 2^64 decreases k
	ldrb	w9, [x1]                           // 1c: 39400029
	strb	w9, [x19]                          // 20: 39000269
	cbz	w9, .Lo1f4                          // 24: 34000e89
	subs	x8, x8, #1                         // 28: f1000508
	add	x1, x1, #1                          // 2c: 91000421
	add	x19, x19, #1                        // 30: 91000673
	b.ne	.Lo1c                              // 34: 54ffff41
	b	.Lo1f4                                // 38: 1400006f
.Lo3c:
	cmp	x2, #0                              // 3c: f100005f
	and	x8, x1, #0x7                        // 40: 92400828
	cset	w9, ne                             // 44: 1a9f07e9
	cbz	x8, .Lo18c                          // 48: b4000a28
	cbz	x2, .Lo18c                          // 4c: b4000a02
	ldrb	w8, [x1]                           // 50: 39400028
	strb	w8, [x0]                           // 54: 39000008
	cbz	w8, .Lo1ec                          // 58: 34000ca8
	add	x10, x1, #1                         // 5c: 9100042a
	subs	x8, x2, #1                         // 60: f1000448
	and	x11, x10, #0x7                      // 64: 9240094b
	add	x19, x0, #1                         // 68: 91000413
	cset	w9, ne                             // 6c: 1a9f07e9
	cbz	x11, .Lo1d8                         // 70: b4000b4b
	cbz	x8, .Lo1d8                          // 74: b4000b28
	ldrb	w9, [x10]                          // 78: 39400149
	strb	w9, [x19]                          // 7c: 39000269
	cbz	w9, .Lo1f4                          // 80: 34000ba9
	add	x10, x1, #2                         // 84: 9100082a
	subs	x8, x2, #2                         // 88: f1000848
	and	x11, x10, #0x7                      // 8c: 9240094b
	add	x19, x0, #2                         // 90: 91000813
	cset	w9, ne                             // 94: 1a9f07e9
	cbz	x11, .Lo1d8                         // 98: b4000a0b
	cbz	x8, .Lo1d8                          // 9c: b40009e8
	ldrb	w9, [x10]                          // a0: 39400149
	strb	w9, [x19]                          // a4: 39000269
	cbz	w9, .Lo1f4                          // a8: 34000a69
	add	x10, x1, #3                         // ac: 91000c2a
	subs	x8, x2, #3                         // b0: f1000c48
	and	x11, x10, #0x7                      // b4: 9240094b
	add	x19, x0, #3                         // b8: 91000c13
	cset	w9, ne                             // bc: 1a9f07e9
	cbz	x11, .Lo1d8                         // c0: b40008cb
	cbz	x8, .Lo1d8                          // c4: b40008a8
	ldrb	w9, [x10]                          // c8: 39400149
	strb	w9, [x19]                          // cc: 39000269
	cbz	w9, .Lo1f4                          // d0: 34000929
	add	x10, x1, #4                         // d4: 9100102a
	subs	x8, x2, #4                         // d8: f1001048
	and	x11, x10, #0x7                      // dc: 9240094b
	add	x19, x0, #4                         // e0: 91001013
	cset	w9, ne                             // e4: 1a9f07e9
	cbz	x11, .Lo1d8                         // e8: b400078b
	cbz	x8, .Lo1d8                          // ec: b4000768
	ldrb	w9, [x10]                          // f0: 39400149
	strb	w9, [x19]                          // f4: 39000269
	cbz	w9, .Lo1f4                          // f8: 340007e9
	add	x10, x1, #5                         // fc: 9100142a
	subs	x8, x2, #5                         // 100: f1001448
	and	x11, x10, #0x7                      // 104: 9240094b
	add	x19, x0, #5                         // 108: 91001413
	cset	w9, ne                             // 10c: 1a9f07e9
	cbz	x11, .Lo1d8                         // 110: b400064b
	cbz	x8, .Lo1d8                          // 114: b4000628
	ldrb	w9, [x10]                          // 118: 39400149
	strb	w9, [x19]                          // 11c: 39000269
	cbz	w9, .Lo1f4                          // 120: 340006a9
	add	x10, x1, #6                         // 124: 9100182a
	subs	x8, x2, #6                         // 128: f1001848
	and	x11, x10, #0x7                      // 12c: 9240094b
	add	x19, x0, #6                         // 130: 91001813
	cset	w9, ne                             // 134: 1a9f07e9
	cbz	x11, .Lo1d8                         // 138: b400050b
	cbz	x8, .Lo1d8                          // 13c: b40004e8
	ldrb	w9, [x10]                          // 140: 39400149
	strb	w9, [x19]                          // 144: 39000269
	cbz	w9, .Lo1f4                          // 148: 34000569
	add	x10, x1, #7                         // 14c: 91001c2a
	subs	x8, x2, #7                         // 150: f1001c48
	and	x11, x10, #0x7                      // 154: 9240094b
	add	x19, x0, #7                         // 158: 91001c13
	cset	w9, ne                             // 15c: 1a9f07e9
	cbz	x11, .Lo1d8                         // 160: b40003cb
	cbz	x8, .Lo1d8                          // 164: b40003a8
	ldrb	w9, [x10]                          // 168: 39400149
	strb	w9, [x19]                          // 16c: 39000269
	cbz	w9, .Lo1f4                          // 170: 34000429
	subs	x2, x2, #8                         // 174: f1002042
	add	x1, x1, #8                          // 178: 91002021
	add	x19, x0, #8                         // 17c: 91002013
	cset	w9, ne                             // 180: 1a9f07e9
	cbnz	w9, .Lo194                         // 184: 35000089
	b	.Lo1e4                                // 188: 14000017
.Lo18c:
	#: join [b] x0: int(d), x1: int(s), x2: int(n), x9: int(b) where ((b = 1 && 1 <= n) || (b = 0 && n = 0)), n < 2^64
	mov	x19, x0                             // 18c: aa0003f3
	cbz	w9, .Lo1e4                          // 190: 340002a9
.Lo194:
	#: join [p, m] x1: int(p), x2: int(m), x19: int(d + p - s) where s <= p, p + m = s + n, 1 <= m, n < 2^64
	ldrb	w8, [x1]                           // 194: 39400028
	cbz	w8, .Lo1f0                          // 198: 340002c8
	cmp	x2, #8                              // 19c: f100205f
	b.lo	.Lo14                              // 1a0: 54fff3a3
	mov	x8, #-72340172838076674             // 1a4: b207dbe8
	movk	x8, #65279                         // 1a8: f29fdfe8
.Lo1ac:
	#: inv [p, m] x1: int(p), x2: int(m), x19: int(d + p - s) where s <= p, p + m = s + n, 8 <= m, n < 2^64 decreases m
	ldr	x9, [x1]                            // 1ac: f9400029
	add	x10, x9, x8                         // 1b0: 8b08012a
	bic	x10, x10, x9                        // 1b4: 8a29014a
	tst	x10, #0x8080808080808080            // 1b8: f201c15f
	b.ne	.Lo18                              // 1bc: 54fff2e1
	sub	x2, x2, #8                          // 1c0: d1002042
	add	x1, x1, #8                          // 1c4: 91002021
	cmp	x2, #7                              // 1c8: f1001c5f
	str	x9, [x19], #8                       // 1cc: f8008669
	b.hi	.Lo1ac                             // 1d0: 54fffee8
	b	.Lo14                                 // 1d4: 17ffff90
.Lo1d8:
	#: join [p, m, b] x10: int(p), x8: int(m), x19: int(d + p - s), x9: int(b) where s <= p, p + m = s + n, 0 <= m, ((b = 1 && 1 <= m) || (b = 0 && m = 0)), n < 2^64
	mov	x1, x10                             // 1d8: aa0a03e1
	mov	x2, x8                              // 1dc: aa0803e2
	cbnz	w9, .Lo194                         // 1e0: 35fffda9
.Lo1e4:
	#: join [q] x19: int(q) where d <= q <= d + n, n < 2^64
	mov	x8, xzr                             // 1e4: aa1f03e8
	b	.Lo1f4                                // 1e8: 14000003
.Lo1ec:
	mov	x19, x0                             // 1ec: aa0003f3
.Lo1f0:
	#: join [p, m] x1: int(p), x2: int(m), x19: int(d + p - s) where s <= p, p + m = s + n, 0 <= m, n < 2^64
	mov	x8, x2                              // 1f0: aa0203e8
.Lo1f4:
	#: join [q, r] x19: int(q), x8: int(r) where d <= q, 0 <= r, q + r <= d + n, n < 2^64
	mov	x0, x19                             // 1f4: aa1303e0
	mov	w1, wzr                             // 1f8: 2a1f03e1
	mov	x2, x8                              // 1fc: aa0803e2
	bl	memset                               // 200: 94000000
	mov	x0, x19                             // 204: aa1303e0
	ldp	x30, x19, [sp], #16                 // 208: a8c14ffe
	ret                                     // 20c: d65f03c0
	.size __stpncpy, .-__stpncpy
