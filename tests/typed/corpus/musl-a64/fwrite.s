# musl 1.2.5 src/stdio/fwrite.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): reject (the length is size*nmemb, not a linear index: the call to __fwritex cannot lend b; as on RISC-V)
# Expected now (after running the checker): reject call-sig at 0x78: clang inlined __fwritex, and blr x8 calls f->write, a pointer loaded from the FILE (no candidate list). With interval loops S2 came first (7 non-nested pairs); with natural loops the only loop is 0x98. RISC-V: call-cap first (size*nmemb is not linear), which here is not reached.
#! expect fwrite: reject call-sig
#: unsafe fn __lockfile [f]
#:   in     x0: int(f)
#:   borrow f |-> bytes[232] rw
#:   where  8 | f
#:   out    x0: int
#: unsafe fn __unlockfile [f]
#:   in     x0: int(f)
#:   borrow f |-> bytes[232] rw
#:   where  8 | f
#: extern fn __towrite [f]
#:   in     x0: int(f)
#:   borrow f |-> bytes[232] rw
#:   where  8 | f
#:   out    x0: int
#:   stack  0
#: extern fn memcpy [d, s, n]
#:   in     x0: int(d), x1: int(s), x2: u64(n)
#:   borrow d |-> bytes[n] rw
#:   borrow s |-> bytes[n] ro
#:   out    x0: int(d)
#:   stack  0
#: fn fwrite [b, size, nmemb, f, len]
#:   in     x0: int(b), x1: int(size), x2: int(nmemb), x3: int(f)
#:   borrow b |-> bytes[len] ro
#:   borrow f |-> bytes[232] rw
#:   where  8 | f
#:   out    x0: int
#:   stack  80
# len should be size*nmemb; v0 index expressions are linear, so len is left unrelated.
	.section .text.fwrite,"ax",@progbits
	.globl fwrite
	.p2align 2
	.type fwrite,@function
fwrite:
	stp	x30, x27, [sp, #-80]!               // 0: a9bb6ffe
	stp	x26, x25, [sp, #16]                 // 4: a90167fa
	cmp	x1, #0                              // 8: f100003f
	stp	x24, x23, [sp, #32]                 // c: a9025ff8
	mov	x23, x0                             // 10: aa0003f7
	stp	x22, x21, [sp, #48]                 // 14: a90357f6
	mov	x21, x3                             // 18: aa0303f5
	stp	x20, x19, [sp, #64]                 // 1c: a9044ff4
	mov	x22, x2                             // 20: aa0203f6
	mov	x19, x1                             // 24: aa0103f3
	ldr	w8, [x3, #140]                      // 28: b9408c68
	csel	x20, xzr, x2, eq                   // 2c: 9a8203f4
	tbnz	w8, #31, .Lo48                     // 30: 37f800c8
	mov	x0, x21                             // 34: aa1503e0
	bl	__lockfile                           // 38: 94000000
	cmp	w0, #0                              // 3c: 7100001f
	cset	w26, eq                            // 40: 1a9f17fa
	b	.Lo4c                                 // 44: 14000002
.Lo48:
	mov	w26, #1                             // 48: 5280003a
.Lo4c:
	mul	x22, x22, x19                       // 4c: 9b137ed6
	ldr	x8, [x21, #32]                      // 50: f94012a8
	cbz	x8, .Lo108                          // 54: b40005a8
.Lo58:
	ldr	x0, [x21, #40]                      // 58: f94016a0
	sub	x8, x8, x0                          // 5c: cb000108
	cmp	x8, x22                             // 60: eb16011f
	b.hs	.Lo88                              // 64: 54000122
	ldr	x8, [x21, #72]                      // 68: f94026a8
	mov	x0, x21                             // 6c: aa1503e0
	mov	x1, x23                             // 70: aa1703e1
	mov	x2, x22                             // 74: aa1603e2
	blr	x8                                  // 78: d63f0100
	mov	x25, x0                             // 7c: aa0003f9
	tbnz	w26, #0, .Loe0                     // 80: 3700031a
	b	.Lo148                                // 84: 14000031
.Lo88:
	ldr	w8, [x21, #144]                     // 88: b94092a8
	tbnz	w8, #31, .Lo120                    // 8c: 37f804a8
	mov	x27, xzr                            // 90: aa1f03fb
	add	x8, x23, x22                        // 94: 8b1602e8
.Lo98:
	#: inv [j, l] x27: int(j), x22: int(l) where 0 <= j + l, j <= 0 decreases l + j
	cmn	x22, x27                            // 98: ab1b02df
	b.eq	.Lo120                             // 9c: 54000420
	add	x9, x8, x27                         // a0: 8b1b0109
	sub	x27, x27, #1                        // a4: d100077b
	ldurb	w9, [x9, #-1]                     // a8: 385ff129
	cmp	w9, #10                             // ac: 7100293f
	b.ne	.Lo98                              // b0: 54ffff41
	add	x8, x22, x27                        // b4: 8b1b02c8
	ldr	x9, [x21, #72]                      // b8: f94026a9
	add	x24, x8, #1                         // bc: 91000518
	mov	x0, x21                             // c0: aa1503e0
	mov	x1, x23                             // c4: aa1703e1
	mov	x2, x24                             // c8: aa1803e2
	blr	x9                                  // cc: d63f0120
	mov	x25, x0                             // d0: aa0003f9
	cmp	x0, x24                             // d4: eb18001f
	b.hs	.Lo164                             // d8: 54000462
	tbz	w26, #0, .Lo148                     // dc: 3600037a
.Loe0:
	cmp	x25, x22                            // e0: eb16033f
	b.eq	.Loec                              // e4: 54000040
.Loe8:
	udiv	x20, x25, x19                      // e8: 9ad30b34
.Loec:
	mov	x0, x20                             // ec: aa1403e0
	ldp	x20, x19, [sp, #64]                 // f0: a9444ff4
	ldp	x22, x21, [sp, #48]                 // f4: a94357f6
	ldp	x24, x23, [sp, #32]                 // f8: a9425ff8
	ldp	x26, x25, [sp, #16]                 // fc: a94167fa
	ldp	x30, x27, [sp], #80                 // 100: a8c56ffe
	ret                                     // 104: d65f03c0
.Lo108:
	mov	x0, x21                             // 108: aa1503e0
	bl	__towrite                            // 10c: 94000000
	cbz	w0, .Lo15c                          // 110: 34000260
	mov	x25, xzr                            // 114: aa1f03f9
	tbnz	w26, #0, .Loe0                     // 118: 3707fe5a
	b	.Lo148                                // 11c: 1400000b
.Lo120:
	mov	x24, xzr                            // 120: aa1f03f8
	mov	x25, x22                            // 124: aa1603f9
.Lo128:
	mov	x1, x23                             // 128: aa1703e1
	mov	x2, x25                             // 12c: aa1903e2
	bl	memcpy                               // 130: 94000000
	ldr	x8, [x21, #40]                      // 134: f94016a8
	add	x8, x8, x25                         // 138: 8b190108
	add	x25, x24, x25                       // 13c: 8b190319
	str	x8, [x21, #40]                      // 140: f90016a8
	tbnz	w26, #0, .Loe0                     // 144: 3707fcfa
.Lo148:
	mov	x0, x21                             // 148: aa1503e0
	bl	__unlockfile                         // 14c: 94000000
	cmp	x25, x22                            // 150: eb16033f
	b.ne	.Loe8                              // 154: 54fffca1
	b	.Loec                                 // 158: 17ffffe5
.Lo15c:
	ldr	x8, [x21, #32]                      // 15c: f94012a8
	b	.Lo58                                 // 160: 17ffffbe
.Lo164:
	add	x8, x23, x22                        // 164: 8b1602e8
	mvn	x25, x27                            // 168: aa3b03f9
	add	x8, x8, x27                         // 16c: 8b1b0108
	ldr	x0, [x21, #40]                      // 170: f94016a0
	add	x23, x8, #1                         // 174: 91000517
	b	.Lo128                                // 178: 17ffffec
	.size fwrite, .-fwrite
