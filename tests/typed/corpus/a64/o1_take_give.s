# clang 15 -O1 --target=aarch64-unknown-elf of the C in the comment, annotated (A-8: take/give
# without tokens). `rest` takes a buffer and gives back all but its first 16 bytes; `pass`
# hands a buffer it took to `sink`, which keeps it (a tail call).
# char *rest(char *p){ return p + 16; }
# void sink(char *p, long n);
# void pass(char *p, long n){ sink(p, n); }
#! expect rest: accept
#! expect sink: assumed
#! expect pass: accept
#: fn rest [ρ, n]
#:   in     x0: int(ρ)
#:   take   ρ ↦ bytes[n] rw
#:   where  16 ≤ n
#:   out    x0: int(ρ + 16)
#:   give   ρ + 16 ↦ bytes[n − 16] rw
#:   stack  0
#: unsafe fn sink [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   take   ρ ↦ bytes[n] rw
#:   where  0 ≤ n
#:   stack  0
#: fn pass [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   take   ρ ↦ bytes[n] rw
#:   where  0 ≤ n
#:   stack  0
	.text
	.globl	rest
	.p2align	2
	.type	rest,@function
rest:
	add	x0, x0, #16
	ret
.Lfunc_end0:
	.size	rest, .Lfunc_end0-rest

	.globl	sink
	.p2align	2
	.type	sink,@function
sink:
	ret
.Lfunc_end2:
	.size	sink, .Lfunc_end2-sink

	.globl	pass
	.p2align	2
	.type	pass,@function
pass:
	b	sink
.Lfunc_end1:
	.size	pass, .Lfunc_end1-pass
