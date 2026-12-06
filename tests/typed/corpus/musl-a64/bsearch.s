# musl 1.2.5 src/stdlib/bsearch.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): reject (blr of a parameter: blr only with a candidate list; RISC-V: reject profile)
# Expected now (after running the checker): reject call-sig at 0x44: blr x19 calls the comparator parameter, which no candidate list names (RISC-V: reject profile). First runs: with interval loops the back edges 0x48 -> 0x2c and 0x5c -> 0x34 gave non-nested intervals (S2); with natural loops (added after the first run) 0x34 is the head and 0x2c a join, and the count needed u64(n).
#! expect bsearch: reject call-sig
#: fn bsearch [k, b, n, w, len]
#:   in     x0: int(k), x1: int(b), x2: u64(n), x3: int(w)
#:   borrow b |-> bytes[len] ro
#:   out    x0: int
#:   stack  64
	.section .text.bsearch,"ax",@progbits
	.globl bsearch
	.p2align 2
	.type bsearch,@function
bsearch:
	stp	x30, x25, [sp, #-64]!               // 0: a9bc67fe
	stp	x24, x23, [sp, #16]                 // 4: a9015ff8
	stp	x22, x21, [sp, #32]                 // 8: a90257f6
	stp	x20, x19, [sp, #48]                 // c: a9034ff4
	cbz	x2, .Lo60                           // 10: b4000282
	mov	x19, x4                             // 14: aa0403f3
	mov	x20, x3                             // 18: aa0303f4
	mov	x22, x2                             // 1c: aa0203f6
	mov	x23, x1                             // 20: aa0103f7
	mov	x21, x0                             // 24: aa0003f5
	b	.Lo34                                 // 28: 14000003
.Lo2c:
	#: join [m] x21: int(k), x20: int(w), x25: int(m) where 0 <= m
	mov	x22, x25                            // 2c: aa1903f6
	cbz	x22, .Lo60                          // 30: b4000196
.Lo34:
	#: inv [m] x21: int(k), x20: int(w), x22: int(m) where 1 <= m decreases m
	lsr	x25, x22, #1                        // 34: d341fed9
	mov	x0, x21                             // 38: aa1503e0
	madd	x24, x25, x20, x23                 // 3c: 9b145f38
	mov	x1, x24                             // 40: aa1803e1
	blr	x19                                 // 44: d63f0260
	tbnz	w0, #31, .Lo2c                     // 48: 37ffff20
	cbz	w0, .Lo64                           // 4c: 340000c0
	mvn	x8, x25                             // 50: aa3903e8
	add	x23, x24, x20                       // 54: 8b140317
	add	x22, x22, x8                        // 58: 8b0802d6
	cbnz	x22, .Lo34                         // 5c: b5fffed6
.Lo60:
	mov	x24, xzr                            // 60: aa1f03f8
.Lo64:
	mov	x0, x24                             // 64: aa1803e0
	ldp	x20, x19, [sp, #48]                 // 68: a9434ff4
	ldp	x22, x21, [sp, #32]                 // 6c: a94257f6
	ldp	x24, x23, [sp, #16]                 // 70: a9415ff8
	ldp	x30, x25, [sp], #64                 // 74: a8c467fe
	ret                                     // 78: d65f03c0
	.size bsearch, .-bsearch
