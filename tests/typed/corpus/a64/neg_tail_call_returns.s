# the last call's callee may return: execution would fall off the end
#! expect ring_get_ret: reject cfg
	.text
#: extern fn ring_get_ret_panic
#:   out    x0: int
#:   stack  4096
#: fn ring_get_ret [p]
#:   in     x0: int(p)
#:   borrow p ↦ bytes[80] ro
#:   where  8 ∣ p
#:   out    x0: int
#:   stack  4112
ring_get_ret:
	mov	x8, x0
	ldr	x0, [x0, #8]
	cmp	x0, #7
	b.hi	.Lring_get_ret
	add	x8, x8, x0, lsl #3
	ldr	x0, [x8, #16]
	ret
.Lring_get_ret:
	str	x30, [sp, #-16]!
	mov	w1, #8
	bl	ring_get_ret_panic
