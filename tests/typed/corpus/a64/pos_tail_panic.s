# a function ending in a call to a callee that does not return (panic_bounds_check: exit condition false)
#! expect ring_get: accept
	.text
#: extern fn ring_get_panic
#:   out    x0: int
#:   where  false
#:   stack  4096
	.globl	ring_get_panic
	.type	ring_get_panic,@function
ring_get_panic:
	mov	x0, #101
	mov	x8, #93
	svc	#0
	b	ring_get_panic
.Lpanic_end:
	.size	ring_get_panic, .Lpanic_end-ring_get_panic
#: fn ring_get [p]
#:   in     x0: int(p)
#:   borrow p ↦ bytes[80] ro
#:   where  8 ∣ p
#:   out    x0: int
#:   stack  4112
ring_get:
	mov	x8, x0
	ldr	x0, [x0, #8]
	cmp	x0, #7
	b.hi	.Lring_get
	add	x8, x8, x0, lsl #3
	ldr	x0, [x8, #16]
	ret
.Lring_get:
	str	x30, [sp, #-16]!
	mov	w1, #8
	bl	ring_get_panic
