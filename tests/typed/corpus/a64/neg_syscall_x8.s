# A-12 negative: the call number comes in as an argument, so x8 is not a known constant.
#! expect sys_any: reject syscall
#: fn sys_any [k]
#:   in     x0: int(k)
#:   out    x0: int
#:   stack  0
	.text
	.globl	sys_any
	.p2align	2
	.type	sys_any,@function
sys_any:
	mov	x8, x0
	svc	#0
	ret
	.size	sys_any, .-sys_any
