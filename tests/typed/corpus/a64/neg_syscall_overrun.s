# A-12 negative: sys_write of o2_syscall writing one byte more than the borrowed buffer.
#! expect sys_write: reject mem-bounds
#: fn sys_write [fd, b, n]
#:   in     x0: int(fd), x1: int(b), x2: int(n)
#:   borrow b ↦ bytes[n] ro
#:   where  0 ≤ n < 2^64 − 1
#:   out    x0: int
#:   stack  0
	.text
	.globl	sys_write
	.p2align	2
	.type	sys_write,@function
sys_write:
	mov	w8, #64
	add	x2, x2, #1
	svc	#0
	ret
	.size	sys_write, .-sys_write
