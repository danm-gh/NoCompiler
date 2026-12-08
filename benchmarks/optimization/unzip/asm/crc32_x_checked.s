// Info-ZIP unzip 6.0 crc32(crc, buf, len) with the AArch64 CRC32 instructions, checked at run
// time like Tacit Research's rewrite: equal to the compiled C (crc32.c) whatever table
// get_crc_table() returns.
//
// The C keeps the CRC in a 32-bit z_uint4 and updates it per byte as
//   c = (uint32) tab[(c ^ b) & 0xff] ^ (c >> 8),
// so only the low 32 bits of each 8-byte entry matter. With c < 256 and b = 0 that update is
// tab[c] itself, and crc32b computes the same update for the standard table; so the table
// gives the same result as the instruction for every input iff, for all i < 256,
//   low32(tab[i]) == crc32b(i, 0).
// On a call that sees a table it has not checked, crc32 checks those 256 entries. If all match,
// it records the table's address in crc32_tab_ok (the flag) and uses crc32x/crc32b;
// otherwise it runs the table-driven byte loop of the C. Later calls with the same address
// skip the check (4 extra instructions). As in Tacit's version, the flag assumes the table
// is not written after the check while its address stays the same (make_crc_table builds it
// once; a new allocation after free_crc_table is checked again only if its address differs).
// Same frame and get_crc_table call as crc32_x.s.
//
// Typed-assembly annotations (docs/reference/syntax.md): get_crc_table is a contract that returns
// a 2 KiB table it hands over (it mallocs the table: the Heap token) and uses at most 4 KiB of stack; the flag
// is a static 8-byte word.
#: extern fn get_crc_table []
#:   borrow Heap
#:   out    x0: int(τ)
#:   give   τ ↦ bytes[2048] rw
#:   where  0 ≤ τ, τ + 2048 ≤ 2^64, 8 ∣ τ
#:   stack  4096
#: fn crc32 [ρ, n]
#:   in     x0: int, x1: int(ρ), x2: int(n)
#:   borrow ρ ↦ bytes[n] ro, @crc32_tab_ok ↦ bytes[8] rw, Heap
#:   where  0 ≤ n
#:   out    x0: int
#:   stack  4144
	.text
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
	adrp	x9, crc32_tab_ok
	ldr	x10, [x9, :lo12:crc32_tab_ok]
	cmp	x10, x0
	b.eq	.Lfast
	mov	x11, xzr
.Lcheck:
	#: inv [i] x11: int(i) where 0 ≤ i ≤ 255 decreases 256 − i
	ldr	x12, [x0, x11, lsl #3]
	crc32b	w13, w11, wzr
	cmp	w12, w13
	b.ne	.Lslow
	add	x11, x11, #1
	cmp	x11, #256
	b.lo	.Lcheck
	str	x0, [x9, :lo12:crc32_tab_ok]
.Lfast:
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
.Lslow:
	cbz	x19, .Ldone
.Lslow1:
	#: inv [k] x20: int(ρ + n − k), x19: int(k) where 1 ≤ k ≤ n decreases k
	ldrb	w9, [x20], #1
	eor	w10, w8, w9
	and	x10, x10, #0xff
	ldr	x10, [x0, x10, lsl #3]
	eor	w8, w10, w8, lsr #8
	subs	x19, x19, #1
	b.ne	.Lslow1
	b	.Ldone
.Lnull:
	mov	x0, xzr
	ret
.Lfunc_end:
	.size	crc32, .Lfunc_end-crc32

	.bss
	.p2align	3
	.globl	crc32_tab_ok
	.type	crc32_tab_ok,@object
crc32_tab_ok:
	.xword	0
	.size	crc32_tab_ok, 8
