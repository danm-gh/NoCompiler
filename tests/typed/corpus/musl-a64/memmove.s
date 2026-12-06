# musl 1.2.5 src/string/memmove.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): reject (eor alignment test at 0x1c as on RISC-V; the tail call to memcpy at 0x50 is fine)
# Expected now (after running the checker): reject: S2 (non-nested [0x58,0x268]/[0x5c,0x28c]), as on RISC-V. Then eor alignment test (0x1c). The tail call b memcpy at 0x50 needs the disjointness from the test at 0x18.
#! expect memmove: reject loop-inv
#: extern fn memcpy [d, s, n]
#:   in     x0: int(d), x1: int(s), x2: u64(n)
#:   borrow d |-> bytes[n] rw
#:   borrow s |-> bytes[n] ro
#:   out    x0: int(d)
#:   stack  0
#: fn memmove [d, s, n, b, len]
#:   in     x0: int(d), x1: int(s), x2: int(n)
#:   borrow b |-> bytes[len] rw
#:   where  0 <= n < 2^63, b <= d, d + n <= b + len, b <= s, s + n <= b + len
#:   out    x0: int(d)
#:   stack  0
	.section .text.memmove,"ax",@progbits
	.globl memmove
	.p2align 2
	.type memmove,@function
memmove:
	cmp	x0, x1                              // 0: eb01001f
	b.eq	.Lo7c                              // 4: 540003c0
	add	x8, x0, x2                          // 8: 8b020008
	neg	x9, x2, lsl #1                      // c: cb0207e9
	sub	x8, x1, x8                          // 10: cb080028
	cmp	x8, x9                              // 14: eb09011f
	b.ls	.Lo50                              // 18: 540001c9
	eor	w8, w1, w0                          // 1c: 4a000028
	cmp	x0, x1                              // 20: eb01001f
	and	x8, x8, #0x7                        // 24: 92400908
	b.hs	.Lo54                              // 28: 54000162
	cbz	x8, .Lo80                           // 2c: b40002a8
	mov	x8, x2                              // 30: aa0203e8
	mov	x9, x0                              // 34: aa0003e9
.Lo38:
	cbz	x8, .Lo7c                           // 38: b4000228
.Lo3c:
	ldrb	w10, [x1], #1                      // 3c: 3840142a
	subs	x8, x8, #1                         // 40: f1000508
	strb	w10, [x9], #1                      // 44: 3800152a
	b.ne	.Lo3c                              // 48: 54ffffa1
	b	.Lo7c                                 // 4c: 1400000c
.Lo50:
	b	memcpy                                // 50: 14000000
.Lo54:
	cbz	x8, .Lo170                          // 54: b40008e8
.Lo58:
	mov	x8, x2                              // 58: aa0203e8
.Lo5c:
	cbz	x8, .Lo7c                           // 5c: b4000108
	sub	x9, x1, #1                          // 60: d1000429
.Lo64:
	subs	x10, x8, #1                        // 64: f100050a
	ldrb	w11, [x9, x8]                      // 68: 3868692b
	add	x12, x0, x8                         // 6c: 8b08000c
	mov	x8, x10                             // 70: aa0a03e8
	sturb	w11, [x12, #-1]                   // 74: 381ff18b
	b.ne	.Lo64                              // 78: 54ffff61
.Lo7c:
	ret                                     // 7c: d65f03c0
.Lo80:
	tst	x0, #0x7                            // 80: f240081f
	b.eq	.Lo254                             // 84: 54000e80
	cbz	x2, .Lo7c                           // 88: b4ffffa2
	mov	x10, x1                             // 8c: aa0103ea
	mov	x9, x0                              // 90: aa0003e9
	sub	x8, x2, #1                          // 94: d1000448
	ldrb	w11, [x10], #1                     // 98: 3840154b
	strb	w11, [x9], #1                      // 9c: 3800152b
	tst	x9, #0x7                            // a0: f240093f
	b.eq	.Lo290                             // a4: 54000f60
	cbz	x8, .Lo7c                           // a8: b4fffea8
	ldrb	w10, [x1, #1]                      // ac: 3940042a
	sub	x8, x2, #2                          // b0: d1000848
	add	x9, x0, #2                          // b4: 91000809
	tst	x9, #0x7                            // b8: f240093f
	strb	w10, [x0, #1]                      // bc: 3900040a
	b.eq	.Lo298                             // c0: 54000ec0
	cbz	x8, .Lo7c                           // c4: b4fffdc8
	ldrb	w10, [x1, #2]                      // c8: 3940082a
	sub	x8, x2, #3                          // cc: d1000c48
	add	x9, x0, #3                          // d0: 91000c09
	tst	x9, #0x7                            // d4: f240093f
	strb	w10, [x0, #2]                      // d8: 3900080a
	b.eq	.Lo2a0                             // dc: 54000e20
	cbz	x8, .Lo7c                           // e0: b4fffce8
	ldrb	w10, [x1, #3]                      // e4: 39400c2a
	sub	x8, x2, #4                          // e8: d1001048
	add	x9, x0, #4                          // ec: 91001009
	tst	x9, #0x7                            // f0: f240093f
	strb	w10, [x0, #3]                      // f4: 39000c0a
	b.eq	.Lo2a8                             // f8: 54000d80
	cbz	x8, .Lo7c                           // fc: b4fffc08
	ldrb	w10, [x1, #4]                      // 100: 3940102a
	sub	x8, x2, #5                          // 104: d1001448
	add	x9, x0, #5                          // 108: 91001409
	tst	x9, #0x7                            // 10c: f240093f
	strb	w10, [x0, #4]                      // 110: 3900100a
	b.eq	.Lo2b0                             // 114: 54000ce0
	cbz	x8, .Lo7c                           // 118: b4fffb28
	ldrb	w10, [x1, #5]                      // 11c: 3940142a
	sub	x8, x2, #6                          // 120: d1001848
	add	x9, x0, #6                          // 124: 91001809
	tst	x9, #0x7                            // 128: f240093f
	strb	w10, [x0, #5]                      // 12c: 3900140a
	b.eq	.Lo2b8                             // 130: 54000c40
	cbz	x8, .Lo7c                           // 134: b4fffa48
	ldrb	w10, [x1, #6]                      // 138: 3940182a
	sub	x8, x2, #7                          // 13c: d1001c48
	add	x9, x0, #7                          // 140: 91001c09
	tst	x9, #0x7                            // 144: f240093f
	strb	w10, [x0, #6]                      // 148: 3900180a
	b.eq	.Lo2c0                             // 14c: 54000ba0
	cbz	x8, .Lo7c                           // 150: b4fff968
	ldrb	w11, [x1, #7]                      // 154: 39401c2b
	add	x10, x1, #8                         // 158: 9100202a
	sub	x8, x2, #8                          // 15c: d1002048
	add	x9, x0, #8                          // 160: 91002009
	mov	x1, x10                             // 164: aa0a03e1
	strb	w11, [x0, #7]                      // 168: 39001c0b
	b	.Lo2c4                                // 16c: 14000056
.Lo170:
	add	w8, w0, w2                          // 170: 0b020008
	tst	x8, #0x7                            // 174: f240091f
	b.eq	.Lo264                             // 178: 54000760
	cbz	x2, .Lo7c                           // 17c: b4fff802
	sub	x8, x2, #1                          // 180: d1000448
	add	x10, x0, x8                         // 184: 8b08000a
	tst	x10, #0x7                           // 188: f240095f
	ldrb	w9, [x1, x8]                       // 18c: 38686829
	strb	w9, [x10]                          // 190: 39000149
	b.eq	.Lo260                             // 194: 54000660
	cbz	x8, .Lo7c                           // 198: b4fff728
	sub	x8, x2, #2                          // 19c: d1000848
	add	x10, x0, x8                         // 1a0: 8b08000a
	tst	x10, #0x7                           // 1a4: f240095f
	ldrb	w9, [x1, x8]                       // 1a8: 38686829
	strb	w9, [x10]                          // 1ac: 39000149
	b.eq	.Lo260                             // 1b0: 54000580
	cbz	x8, .Lo7c                           // 1b4: b4fff648
	sub	x8, x2, #3                          // 1b8: d1000c48
	add	x10, x0, x8                         // 1bc: 8b08000a
	tst	x10, #0x7                           // 1c0: f240095f
	ldrb	w9, [x1, x8]                       // 1c4: 38686829
	strb	w9, [x10]                          // 1c8: 39000149
	b.eq	.Lo260                             // 1cc: 540004a0
	cbz	x8, .Lo7c                           // 1d0: b4fff568
	sub	x8, x2, #4                          // 1d4: d1001048
	add	x10, x0, x8                         // 1d8: 8b08000a
	tst	x10, #0x7                           // 1dc: f240095f
	ldrb	w9, [x1, x8]                       // 1e0: 38686829
	strb	w9, [x10]                          // 1e4: 39000149
	b.eq	.Lo260                             // 1e8: 540003c0
	cbz	x8, .Lo7c                           // 1ec: b4fff488
	sub	x8, x2, #5                          // 1f0: d1001448
	add	x10, x0, x8                         // 1f4: 8b08000a
	tst	x10, #0x7                           // 1f8: f240095f
	ldrb	w9, [x1, x8]                       // 1fc: 38686829
	strb	w9, [x10]                          // 200: 39000149
	b.eq	.Lo260                             // 204: 540002e0
	cbz	x8, .Lo7c                           // 208: b4fff3a8
	sub	x8, x2, #6                          // 20c: d1001848
	add	x10, x0, x8                         // 210: 8b08000a
	tst	x10, #0x7                           // 214: f240095f
	ldrb	w9, [x1, x8]                       // 218: 38686829
	strb	w9, [x10]                          // 21c: 39000149
	b.eq	.Lo260                             // 220: 54000200
	cbz	x8, .Lo7c                           // 224: b4fff2c8
	sub	x8, x2, #7                          // 228: d1001c48
	add	x10, x0, x8                         // 22c: 8b08000a
	tst	x10, #0x7                           // 230: f240095f
	ldrb	w9, [x1, x8]                       // 234: 38686829
	strb	w9, [x10]                          // 238: 39000149
	b.eq	.Lo260                             // 23c: 54000120
	cbz	x8, .Lo7c                           // 240: b4fff1e8
	sub	x2, x2, #8                          // 244: d1002042
	ldrb	w8, [x1, x2]                       // 248: 38626828
	strb	w8, [x0, x2]                       // 24c: 38226808
	b	.Lo264                                // 250: 14000005
.Lo254:
	mov	x8, x2                              // 254: aa0203e8
	mov	x9, x0                              // 258: aa0003e9
	b	.Lo2c4                                // 25c: 1400001a
.Lo260:
	mov	x2, x8                              // 260: aa0803e2
.Lo264:
	cmp	x2, #8                              // 264: f100205f
	b.lo	.Lo58                              // 268: 54ffef83
	sub	x9, x1, #8                          // 26c: d1002029
	sub	x10, x0, #8                         // 270: d100200a
.Lo274:
	ldr	x11, [x9, x2]                       // 274: f862692b
	sub	x8, x2, #8                          // 278: d1002048
	cmp	x8, #7                              // 27c: f1001d1f
	str	x11, [x10, x2]                      // 280: f822694b
	mov	x2, x8                              // 284: aa0803e2
	b.hi	.Lo274                             // 288: 54ffff68
	b	.Lo5c                                 // 28c: 17ffff74
.Lo290:
	mov	x1, x10                             // 290: aa0a03e1
	b	.Lo2c4                                // 294: 1400000c
.Lo298:
	add	x1, x1, #2                          // 298: 91000821
	b	.Lo2c4                                // 29c: 1400000a
.Lo2a0:
	add	x1, x1, #3                          // 2a0: 91000c21
	b	.Lo2c4                                // 2a4: 14000008
.Lo2a8:
	add	x1, x1, #4                          // 2a8: 91001021
	b	.Lo2c4                                // 2ac: 14000006
.Lo2b0:
	add	x1, x1, #5                          // 2b0: 91001421
	b	.Lo2c4                                // 2b4: 14000004
.Lo2b8:
	add	x1, x1, #6                          // 2b8: 91001821
	b	.Lo2c4                                // 2bc: 14000002
.Lo2c0:
	add	x1, x1, #7                          // 2c0: 91001c21
.Lo2c4:
	cmp	x8, #8                              // 2c4: f100211f
	b.lo	.Lo38                              // 2c8: 54ffeb83
.Lo2cc:
	ldr	x10, [x1], #8                       // 2cc: f840842a
	sub	x8, x8, #8                          // 2d0: d1002108
	cmp	x8, #7                              // 2d4: f1001d1f
	str	x10, [x9], #8                       // 2d8: f800852a
	b.hi	.Lo2cc                             // 2dc: 54ffff88
	b	.Lo38                                 // 2e0: 17ffff56
	.size memmove, .-memmove
