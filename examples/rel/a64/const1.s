// M1 (review-a64-trusted-base.md): typed functions whose outputs contradict (x0 = 1 against
// x0 = 2). With `--outs ''` nothing would be compared; the driver adds both signatures'
// output registers and the theorem checks it (outsOk), so the pair must be rejected.
	.text
	.globl	cst
	.p2align	2
#: fn cst []
#:   out    x0: int(1)
#:   stack  0
cst:
	mov	x0, #1
	ret
	.size	cst, .-cst
