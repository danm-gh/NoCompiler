# (n | p) & 3 == 0 gives n >= 4 only: the 8-byte load may leave the range
#! expect orr_mask4: reject mem-bounds
	.text
#: fn orr_mask4 [p, n]
#:   in     x0: int(p), x1: u64(n)
#:   borrow p ↦ bytes[n] ro
#:   where  p + n < 18446744073709551616
#:   out    x0: int
#:   stack  0
orr_mask4:
	mov	x8, x0
	mov	x0, xzr
	cbz	x1, .Lorr_mask4
	orr	w9, w1, w8
	and	x9, x9, #0x3
	cbnz	x9, .Lorr_mask4
	ldr	x0, [x8]
.Lorr_mask4:
	ret
