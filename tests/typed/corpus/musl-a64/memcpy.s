# musl 1.2.5 src/string/memcpy.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): reject (ldp/stp of w registers through the borrowed pointers in the copy loops; tails n&8 .. n&1 as on RISC-V)
# Expected now (after running the checker): reject: S2, 15 non-nested pairs among the back-edge targets 0x19c-0x1b4 (the misaligned cases share tail blocks reached backwards), as on RISC-V. Not annotated further. After that: ldp/stp w through the borrowed pointers in the copy loops (0xdc), and the tails n&8 .. n&1 (tbz) as on RISC-V.
#! expect memcpy: reject loop-inv
#: fn memcpy [d, s, n]
#:   in     x0: int(d), x1: int(s), x2: u64(n)
#:   borrow d |-> bytes[n] rw
#:   borrow s |-> bytes[n] ro
#:   out    x0: int(d)
#:   stack  0
	.section .text.memcpy,"ax",@progbits
	.globl memcpy
	.p2align 2
	.type memcpy,@function
memcpy:
	tst	x1, #0x3                            // 0: f240043f
	b.eq	.Lo84                              // 4: 54000400
	cbz	x2, .Lo84                           // 8: b40003e2
	mov	x8, x1                              // c: aa0103e8
	mov	x9, x0                              // 10: aa0003e9
	sub	x10, x2, #1                         // 14: d100044a
	ldrb	w11, [x8], #1                      // 18: 3840150b
	tst	x8, #0x3                            // 1c: f240051f
	strb	w11, [x9], #1                      // 20: 3800152b
	b.eq	.Lo90                              // 24: 54000360
	cbz	x10, .Lo90                          // 28: b400034a
	add	x8, x1, #2                          // 2c: 91000828
	ldrb	w11, [x1, #1]                      // 30: 3940042b
	add	x9, x0, #2                          // 34: 91000809
	sub	x10, x2, #2                         // 38: d100084a
	tst	x8, #0x3                            // 3c: f240051f
	strb	w11, [x0, #1]                      // 40: 3900040b
	b.eq	.Lo90                              // 44: 54000260
	cbz	x10, .Lo90                          // 48: b400024a
	add	x8, x1, #3                          // 4c: 91000c28
	ldrb	w11, [x1, #2]                      // 50: 3940082b
	add	x9, x0, #3                          // 54: 91000c09
	sub	x10, x2, #3                         // 58: d1000c4a
	tst	x8, #0x3                            // 5c: f240051f
	strb	w11, [x0, #2]                      // 60: 3900080b
	b.eq	.Lo90                              // 64: 54000160
	cbz	x10, .Lo90                          // 68: b400014a
	add	x8, x1, #4                          // 6c: 91001028
	ldrb	w11, [x1, #3]                      // 70: 39400c2b
	add	x9, x0, #4                          // 74: 91001009
	sub	x10, x2, #4                         // 78: d100104a
	strb	w11, [x0, #3]                      // 7c: 39000c0b
	b	.Lo90                                 // 80: 14000004
.Lo84:
	mov	x10, x2                             // 84: aa0203ea
	mov	x9, x0                              // 88: aa0003e9
	mov	x8, x1                              // 8c: aa0103e8
.Lo90:
	ands	x11, x9, #0x3                      // 90: f240052b
	b.eq	.Lo11c                             // 94: 54000440
	cmp	x10, #32                            // 98: f100815f
	b.lo	.Lo198                             // 9c: 540007e3
	cmp	x11, #3                             // a0: f1000d7f
	b.eq	.Lo154                             // a4: 54000580
	cmp	x11, #2                             // a8: f100097f
	b.eq	.Lo1b8                             // ac: 54000860
	cmp	x11, #1                             // b0: f100057f
	b.ne	.Lo198                             // b4: 54000721
	ldr	w11, [x8], #16                      // b8: b841050b
	add	x14, x9, #3                         // bc: 91000d2e
	sub	x10, x10, #3                        // c0: d1000d4a
	lsr	w12, w11, #8                        // c4: 53087d6c
	lsr	w13, w11, #16                       // c8: 53107d6d
	strb	w11, [x9]                          // cc: 3900012b
	strb	w12, [x9, #1]                      // d0: 3900052c
	strb	w13, [x9, #2]                      // d4: 3900092d
	mov	x9, x14                             // d8: aa0e03e9
.Lodc:
	ldp	w12, w13, [x8, #-12]                // dc: 297eb50c
	sub	x10, x10, #16                       // e0: d100414a
	cmp	x10, #16                            // e4: f100415f
	extr	w15, w12, w11, #24                 // e8: 138b618f
	ldp	w14, w11, [x8, #-4]                 // ec: 297fad0e
	extr	w12, w13, w12, #24                 // f0: 138c61ac
	add	x8, x8, #16                         // f4: 91004108
	extr	w13, w14, w13, #24                 // f8: 138d61cd
	extr	w14, w11, w14, #24                 // fc: 138e616e
	stp	w15, w12, [x9]                      // 100: 2900312f
	stp	w13, w14, [x9, #8]                  // 104: 2901392d
	add	x9, x9, #16                         // 108: 91004129
	b.hi	.Lodc                              // 10c: 54fffe88
	sub	x8, x8, #13                         // 110: d1003508
	tbz	w10, #4, .Lo19c                     // 114: 3620044a
	b	.Lo200                                // 118: 1400003a
.Lo11c:
	cmp	x10, #16                            // 11c: f100415f
	b.lo	.Lo19c                             // 120: 540003e3
.Lo124:
	ldr	w11, [x8]                           // 124: b940010b
	sub	x10, x10, #16                       // 128: d100414a
	ldur	x12, [x8, #4]                      // 12c: f840410c
	cmp	x10, #15                            // 130: f1003d5f
	ldr	w13, [x8, #12]                      // 134: b9400d0d
	add	x8, x8, #16                         // 138: 91004108
	str	w11, [x9]                           // 13c: b900012b
	stur	x12, [x9, #4]                      // 140: f800412c
	str	w13, [x9, #12]                      // 144: b9000d2d
	add	x9, x9, #16                         // 148: 91004129
	b.hi	.Lo124                             // 14c: 54fffec8
	b	.Lo19c                                // 150: 14000013
.Lo154:
	ldr	w11, [x8], #16                      // 154: b841050b
	sub	x10, x10, #1                        // 158: d100054a
	strb	w11, [x9], #1                      // 15c: 3800152b
.Lo160:
	ldp	w12, w13, [x8, #-12]                // 160: 297eb50c
	sub	x10, x10, #16                       // 164: d100414a
	cmp	x10, #18                            // 168: f100495f
	extr	w15, w12, w11, #8                  // 16c: 138b218f
	ldp	w14, w11, [x8, #-4]                 // 170: 297fad0e
	extr	w12, w13, w12, #8                  // 174: 138c21ac
	add	x8, x8, #16                         // 178: 91004108
	extr	w13, w14, w13, #8                  // 17c: 138d21cd
	extr	w14, w11, w14, #8                  // 180: 138e216e
	stp	w15, w12, [x9]                      // 184: 2900312f
	stp	w13, w14, [x9, #8]                  // 188: 2901392d
	add	x9, x9, #16                         // 18c: 91004129
	b.hi	.Lo160                             // 190: 54fffe88
	sub	x8, x8, #15                         // 194: d1003d08
.Lo198:
	tbnz	w10, #4, .Lo200                    // 198: 3720034a
.Lo19c:
	tbnz	w10, #3, .Lo238                    // 19c: 371804ea
.Lo1a0:
	tbnz	w10, #2, .Lo244                    // 1a0: 3710052a
.Lo1a4:
	tbnz	w10, #1, .Lo250                    // 1a4: 3708056a
.Lo1a8:
	tbz	w10, #0, .Lo1b4                     // 1a8: 3600006a
.Lo1ac:
	ldrb	w8, [x8]                           // 1ac: 39400108
	strb	w8, [x9]                           // 1b0: 39000128
.Lo1b4:
	ret                                     // 1b4: d65f03c0
.Lo1b8:
	ldr	w11, [x8], #16                      // 1b8: b841050b
	sub	x10, x10, #2                        // 1bc: d100094a
	strh	w11, [x9], #2                      // 1c0: 7800252b
.Lo1c4:
	ldp	w12, w13, [x8, #-12]                // 1c4: 297eb50c
	sub	x10, x10, #16                       // 1c8: d100414a
	cmp	x10, #17                            // 1cc: f100455f
	extr	w15, w12, w11, #16                 // 1d0: 138b418f
	ldp	w14, w11, [x8, #-4]                 // 1d4: 297fad0e
	extr	w12, w13, w12, #16                 // 1d8: 138c41ac
	add	x8, x8, #16                         // 1dc: 91004108
	extr	w13, w14, w13, #16                 // 1e0: 138d41cd
	extr	w14, w11, w14, #16                 // 1e4: 138e416e
	stp	w15, w12, [x9]                      // 1e8: 2900312f
	stp	w13, w14, [x9, #8]                  // 1ec: 2901392d
	add	x9, x9, #16                         // 1f0: 91004129
	b.hi	.Lo1c4                             // 1f4: 54fffe88
	sub	x8, x8, #14                         // 1f8: d1003908
	tbz	w10, #4, .Lo19c                     // 1fc: 3627fd0a
.Lo200:
	ldrb	w11, [x8]                          // 200: 3940010b
	ldur	x12, [x8, #1]                      // 204: f840110c
	ldur	w13, [x8, #9]                      // 208: b840910d
	strb	w11, [x9]                          // 20c: 3900012b
	ldurh	w11, [x8, #13]                    // 210: 7840d10b
	stur	x12, [x9, #1]                      // 214: f800112c
	ldrb	w12, [x8, #15]                     // 218: 39403d0c
	stur	w13, [x9, #9]                      // 21c: b800912d
	add	x13, x9, #16                        // 220: 9100412d
	add	x8, x8, #16                         // 224: 91004108
	sturh	w11, [x9, #13]                    // 228: 7800d12b
	strb	w12, [x9, #15]                     // 22c: 39003d2c
	mov	x9, x13                             // 230: aa0d03e9
	tbz	w10, #3, .Lo1a0                     // 234: 361ffb6a
.Lo238:
	ldp	w11, w12, [x8], #8                  // 238: 28c1310b
	stp	w11, w12, [x9], #8                  // 23c: 2881312b
	tbz	w10, #2, .Lo1a4                     // 240: 3617fb2a
.Lo244:
	ldr	w11, [x8], #4                       // 244: b840450b
	str	w11, [x9], #4                       // 248: b800452b
	tbz	w10, #1, .Lo1a8                     // 24c: 360ffaea
.Lo250:
	ldrh	w11, [x8], #2                      // 250: 7840250b
	strh	w11, [x9], #2                      // 254: 7800252b
	tbnz	w10, #0, .Lo1ac                    // 258: 3707faaa
	b	.Lo1b4                                // 25c: 17ffffd6
	.size memcpy, .-memcpy
