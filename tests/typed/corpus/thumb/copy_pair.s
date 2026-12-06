# Typed Thumb-2 example: copy two 32-bit words between borrowed buffers (matches fixtures/armv7em).
#! target thumb
#! expect copy_pair: accept
#: fn copy_pair [dst, src]
#:   in     r0: int(dst), r1: int(src)
#:   borrow dst ↦ bytes[8] rw, src ↦ bytes[8] ro
#:   where  4 ∣ dst, 4 ∣ src
#:   stack  0
	.syntax unified
	.thumb
	.text
	.globl copy_pair
	.thumb_func
	.type copy_pair,%function
copy_pair:
	ldrd r2, r1, [r1]
	strd r2, r1, [r0]
	bx lr
	.size copy_pair, .-copy_pair
