# Info-ZIP unzip 6.0 crc32 rewritten with crc32x/crc32b (benchmarks/optimization/unzip/asm/crc32_x.s,
# the same code and annotations), and crcmix, a straight-line use of all eight CRC32/CRC32C
# forms: the CRC32 instructions are in the profile (no memory access; Rd gets an unknown word).
#! expect crc32: accept
#! expect crcmix: accept
#: fn crcmix
#:   in     x0: int, x1: int
#:   out    x0: int
#:   stack  0
	.text
	.arch	armv8-a+crc
	.globl	crcmix
	.p2align	2
	.type	crcmix,@function
crcmix:
	crc32b	w0, w0, w1
	crc32h	w0, w0, w1
	crc32w	w2, w0, w1
	crc32x	w0, w2, x1
	crc32cb	w0, w0, w1
	crc32ch	w0, w0, w1
	crc32cw	w3, w0, w1
	crc32cx	w0, w3, x1
	ret
.Lfunc_end_crcmix:
	.size	crcmix, .Lfunc_end_crcmix-crcmix
#: extern fn get_crc_table
#:   out    x0: int
#:   stack  4096
#: fn crc32 [ρ, n]
#:   in     x0: int, x1: int(ρ), x2: int(n)
#:   borrow ρ ↦ bytes[n] ro
#:   where  0 ≤ n
#:   out    x0: int
#:   stack  4144
	.arch	armv8-a+crc
	.globl	crc32
	.p2align	2
	.type	crc32,@function
crc32:
	cbz	x1, .Lnull
	stp	x29, x30, [sp, #-48]!
	str	x21, [sp, #16]
	stp	x20, x19, [sp, #32]
	mov	x29, sp
	mov	x19, x2
	mov	x20, x1
	mov	x21, x0
	bl	get_crc_table
	mvn	w8, w21
	cmp	x19, #8
	b.lo	.Ltail
.Lloop8:
	#: inv [k] x20: int(ρ + n − k), x19: int(k) where 8 ≤ k ≤ n decreases k
	ldr	x9, [x20], #8
	sub	x19, x19, #8
	crc32x	w8, w8, x9
	cmp	x19, #7
	b.hi	.Lloop8
.Ltail:
	#: join [k] x20: int(ρ + n − k), x19: int(k) where 0 ≤ k ≤ n, k ≤ 7
	cbz	x19, .Ldone
.Lloop1:
	#: inv [k] x20: int(ρ + n − k), x19: int(k) where 1 ≤ k ≤ n decreases k
	ldrb	w9, [x20], #1
	subs	x19, x19, #1
	crc32b	w8, w8, w9
	b.ne	.Lloop1
.Ldone:
	mvn	w0, w8
	ldp	x20, x19, [sp, #32]
	ldr	x21, [sp, #16]
	ldp	x29, x30, [sp], #48
	ret
.Lnull:
	mov	x0, xzr
	ret
.Lfunc_end:
	.size	crc32, .Lfunc_end-crc32
