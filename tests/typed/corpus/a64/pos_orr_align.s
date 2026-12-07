# (n | p) & 7 == 0 and n != 0: n >= 8, so an 8-byte load at p is in range (bytemuck cast)
#! prove certs
#! expect orr_w_align: accept
#! expect orr_x_align: accept
	.text
#: fn orr_w_align [p, n]
#:   in     x0: int(p), x1: u64(n)
#:   borrow p ↦ bytes[n] ro
#:   where  p + n < 18446744073709551616
#:   out    x0: int
#:   stack  0
orr_w_align:
	mov	x8, x0
	mov	x0, xzr
	cbz	x1, .LBB0_2
	orr	w9, w1, w8
	and	x9, x9, #0x7
	cbnz	x9, .LBB0_2
	ldr	x0, [x8]
.LBB0_2:
	ret
#: fn orr_x_align [p, n]
#:   in     x0: int(p), x1: u64(n)
#:   borrow p ↦ bytes[n] ro
#:   where  p + n < 18446744073709551616
#:   out    x0: int
#:   stack  0
orr_x_align:
	mov	x8, x0
	mov	x0, xzr
	cbz	x1, .LBB1_2
	orr	x9, x8, x1
	and	x9, x9, #0x7
	cbnz	x9, .LBB1_2
	ldr	x0, [x8]
.LBB1_2:
	ret
