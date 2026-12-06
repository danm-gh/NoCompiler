#: fn main []
#:   stack 0
#:   exits
#: fn bump [x]
#:   in x0: int(x)
#:   out x0: int
#:   stack 0
#: fn helper [x]
#:   in x0: int(x)
#:   out x0: int
#:   stack 0
.text
.globl main, bump, helper
.type main,%function
main:
 mov x0, #5
 bl bump
 mov x8, #93
 svc #0
.size main, .-main
.type bump,%function
bump:
 lsl x0, x0, #1
 b helper
.size bump, .-bump
.type helper,%function
helper:
 add x0, x0, #1
 ret
.size helper, .-helper
