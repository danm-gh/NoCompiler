# a shifted or (2n | p) is not followed: no bound on n
#! expect orr_shifted: reject mem-bounds
	.text
#: fn orr_shifted [p, n]
#:   in     x0: int(p), x1: u64(n)
#:   borrow p ↦ bytes[n] ro
#:   where  p + n < 18446744073709551616
#:   out    x0: int
#:   stack  0
orr_shifted:
	mov	x8, x0
	mov	x0, xzr
	cbz	x1, .Lorr_shifted
	orr	w9, w8, w1, lsl #1
	and	x9, x9, #0x7
	cbnz	x9, .Lorr_shifted
	ldr	x0, [x8]
.Lorr_shifted:
	ret
