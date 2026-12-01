# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# int sign_bit(const int *p, long i){ if (i < 0) return 0; return p[i]; }
# tbnz on bit 63; the caller promises i < n (-O2 the same)
#! expect sign_bit: accept
	.text
#: fn sign_bit [ρ, n, i]
#:   in     x0: int(ρ), x1: i64(i)
#:   borrow ρ ↦ bytes[4n] ro
#:   where  i < n
#:   out    x0: int
#:   stack  0
sign_bit:
	tbnz	x1, #63, .LBB3_2
	ldr	w0, [x0, x1, lsl #2]
	ret
.LBB3_2:
	mov	w0, wzr
	ret
