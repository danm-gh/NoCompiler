# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# static const int tab[8] = {1,2,3,4,5,6,7,8};
# int get(unsigned i){ return i < 8 ? tab[i] : 0; }
# the table under an assembler-local label (.Ltab, as constant pools are): not in the symbol table, so its address comes from the linked adrp and :lo12:
#! expect get: accept
	.text
	.globl	get
	.p2align	2
#: fn get [j, i]
#:   in     x0: int(j)
#:   where  4294967296 ∣ j − i, 0 ≤ i < 4294967296
#:   out    x0: int
#:   stack  0
get:
	cmp	w0, #7
	b.hi	.LBB0_2
	adrp	x8, .Ltab
	add	x8, x8, :lo12:.Ltab
	ldr	w0, [x8, w0, uxtw #2]
	ret
.LBB0_2:
	mov	w0, wzr
	ret
	.type	.Ltab,@object
	.section	.rodata.cst32,"aM",@progbits,32
	.p2align	2
.Ltab:
	.word	1
	.word	2
	.word	3
	.word	4
	.word	5
	.word	6
	.word	7
	.word	8
	.size	.Ltab, 32
