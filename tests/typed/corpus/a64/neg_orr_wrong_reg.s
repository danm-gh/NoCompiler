# the test or's p with itself: n is not known to be >= 8
#! expect orr_wrong_reg: reject mem-bounds
	.text
#: fn orr_wrong_reg [p, n]
#:   in     x0: int(p), x1: u64(n)
#:   borrow p ↦ bytes[n] ro
#:   where  p + n < 18446744073709551616
#:   out    x0: int
#:   stack  0
orr_wrong_reg:
	mov	x8, x0
	mov	x0, xzr
	cbz	x1, .Lorr_wrong_reg
	orr	w9, w8, w8
	and	x9, x9, #0x7
	cbnz	x9, .Lorr_wrong_reg
	ldr	x0, [x8]
.Lorr_wrong_reg:
	ret
