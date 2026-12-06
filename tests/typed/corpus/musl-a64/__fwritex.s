# musl 1.2.5 src/stdio/fwrite.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): reject profile (f->write is called through a register; as on RISC-V)
# Expected now (after running the checker): reject profile, as predicted: f->write is called through a register (br/blr of a loaded pointer). The message names a jump table; here the br is an indirect tail call.
#! expect __fwritex: reject profile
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
#: fn __fwritex [b, l, f]
#:   in     x0: int(b), x1: int(l), x2: int(f)
#:   borrow b |-> bytes[l] ro
#:   borrow f |-> bytes[232] rw
#:   where  8 | f
#:   out    x0: int(r)
#:   where  0 <= r <= l
#:   stack  64
	.section .text.__fwritex,"ax",@progbits
	.globl __fwritex
	.p2align 2
	.type __fwritex,@function
__fwritex:
	str	x30, [sp, #-64]!                    // 0: f81c0ffe
	stp	x22, x21, [sp, #32]                 // 4: a90257f6
	ldr	x8, [x2, #32]                       // 8: f9401048
	stp	x20, x19, [sp, #48]                 // c: a9034ff4
	mov	x19, x2                             // 10: aa0203f3
	mov	x20, x1                             // 14: aa0103f4
	mov	x21, x0                             // 18: aa0003f5
	stp	x24, x23, [sp, #16]                 // 1c: a9015ff8
	cbz	x8, .Loc4                           // 20: b4000528
.Lo24:
	ldr	x0, [x19, #40]                      // 24: f9401660
	sub	x8, x8, x0                          // 28: cb000108
	cmp	x8, x20                             // 2c: eb14011f
	b.hs	.Lo58                              // 30: 54000142
	ldr	x3, [x19, #72]                      // 34: f9402663
	mov	x0, x19                             // 38: aa1303e0
	mov	x1, x21                             // 3c: aa1503e1
	mov	x2, x20                             // 40: aa1403e2
	ldp	x20, x19, [sp, #48]                 // 44: a9434ff4
	ldp	x22, x21, [sp, #32]                 // 48: a94257f6
	ldp	x24, x23, [sp, #16]                 // 4c: a9415ff8
	ldr	x30, [sp], #64                      // 50: f84407fe
	br	x3                                   // 54: d61f0060
.Lo58:
	ldr	w8, [x19, #144]                     // 58: b9409268
	tbnz	w8, #31, .Lod8                     // 5c: 37f803e8
	mov	x23, xzr                            // 60: aa1f03f7
	mov	x24, x21                            // 64: aa1503f8
.Lo68:
	cmp	x20, x23                            // 68: eb17029f
	b.eq	.Lod8                              // 6c: 54000360
	add	x8, x24, x20                        // 70: 8b140308
	add	x23, x23, #1                        // 74: 910006f7
	sub	x24, x24, #1                        // 78: d1000718
	ldurb	w8, [x8, #-1]                     // 7c: 385ff108
	cmp	w8, #10                             // 80: 7100291f
	b.ne	.Lo68                              // 84: 54ffff21
	sub	x8, x20, x23                        // 88: cb170288
	ldr	x9, [x19, #72]                      // 8c: f9402669
	add	x22, x8, #1                         // 90: 91000516
	mov	x0, x19                             // 94: aa1303e0
	mov	x1, x21                             // 98: aa1503e1
	mov	x2, x22                             // 9c: aa1603e2
	blr	x9                                  // a0: d63f0120
	cmp	x0, x22                             // a4: eb16001f
	b.lo	.Lof8                              // a8: 54000283
	sub	x8, x23, #1                         // ac: d10006e8
	add	x9, x24, x20                        // b0: 8b140309
	add	x21, x9, #1                         // b4: 91000535
	ldr	x0, [x19, #40]                      // b8: f9401660
	mov	x20, x8                             // bc: aa0803f4
	b	.Lodc                                 // c0: 14000007
.Loc4:
	mov	x0, x19                             // c4: aa1303e0
	bl	__towrite                            // c8: 94000000
	cbz	w0, .Lo10c                          // cc: 34000200
	mov	x0, xzr                             // d0: aa1f03e0
	b	.Lof8                                 // d4: 14000009
.Lod8:
	mov	x22, xzr                            // d8: aa1f03f6
.Lodc:
	mov	x1, x21                             // dc: aa1503e1
	mov	x2, x20                             // e0: aa1403e2
	bl	memcpy                               // e4: 94000000
	ldr	x8, [x19, #40]                      // e8: f9401668
	add	x0, x22, x20                        // ec: 8b1402c0
	add	x8, x8, x20                         // f0: 8b140108
	str	x8, [x19, #40]                      // f4: f9001668
.Lof8:
	ldp	x20, x19, [sp, #48]                 // f8: a9434ff4
	ldp	x22, x21, [sp, #32]                 // fc: a94257f6
	ldp	x24, x23, [sp, #16]                 // 100: a9415ff8
	ldr	x30, [sp], #64                      // 104: f84407fe
	ret                                     // 108: d65f03c0
.Lo10c:
	ldr	x8, [x19, #32]                      // 10c: f9401268
	b	.Lo24                                 // 110: 17ffffc5
	.size __fwritex, .-__fwritex
