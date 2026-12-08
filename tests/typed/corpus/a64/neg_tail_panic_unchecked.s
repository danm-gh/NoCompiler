# index 8 passes the test (b.hi on 8): reads one word past the end; a function ending in a call to a callee that does not return (panic_bounds_check: exit condition false)
#! expect ring_get_nochk: reject mem-bounds
	.text
#: extern fn ring_get_nochk_panic
#:   out    x0: int
#:   where  false
#:   stack  4096
#: fn ring_get_nochk [p]
#:   in     x0: int(p)
#:   borrow p ↦ bytes[80] ro
#:   where  8 ∣ p
#:   out    x0: int
#:   stack  4112
ring_get_nochk:
	mov	x8, x0
	ldr	x0, [x0, #8]
	cmp	x0, #8
	b.hi	.Lring_get_nochk
	add	x8, x8, x0, lsl #3
	ldr	x0, [x8, #16]
	ret
.Lring_get_nochk:
	str	x30, [sp, #-16]!
	mov	w1, #8
	bl	ring_get_nochk_panic
