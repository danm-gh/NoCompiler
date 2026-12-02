# clang 15 -O1 -fno-builtin --target=aarch64-unknown-elf of the C in the comment, annotated
# (tokens: calls on own capabilities, decisions.md A64-23). malloc and free with the note's
# contracts (as tests/typed/corpus/note_malloc.s on RISC-V); the caller allocates, writes, frees.
# long use_heap(void){ long *p = malloc(32); if (!p) return -1; p[0] = 0; p[3] = 7;
#   free(p); return 0; }
#! expect malloc: assumed
#! expect free: assumed
#! expect use_heap: accept
#: unsafe fn malloc [n]
#:   in     x0: int(n)
#:   borrow Heap
#:   where  0 ≤ n < 2^64
#:   out    x0: int(p)
#:   give   p ≠ 0 ⇒ p ↦ bytes[n] rw heap
#:   where  0 ≤ p < 2^64, 16 ∣ p
#:   stack  64
#: unsafe fn free [p, n]
#:   in     x0: int(p)
#:   take   p ↦ bytes[n] rw heap
#:   borrow Heap
#:   stack  64
#: fn use_heap []
#:   borrow Heap
#:   out    x0: int
#:   stack  80
	.text
	.globl	malloc
	.p2align	2
	.type	malloc,@function
malloc:
	mov	x0, xzr
	ret
	.size	malloc, .-malloc
	.globl	free
	.p2align	2
	.type	free,@function
free:
	ret
	.size	free, .-free
	.globl	use_heap
	.p2align	2
	.type	use_heap,@function
use_heap:
	stp	x29, x30, [sp, #-16]!
	mov	w0, #32
	mov	x29, sp
	bl	malloc
	cbz	x0, .LBB0_2
	mov	w8, #7
	str	xzr, [x0]
	str	x8, [x0, #24]
	bl	free
	mov	x0, xzr
	ldp	x29, x30, [sp], #16
	ret
.LBB0_2:
	mov	x0, #-1
	ldp	x29, x30, [sp], #16
	ret
.Lfunc_end0:
	.size	use_heap, .Lfunc_end0-use_heap
