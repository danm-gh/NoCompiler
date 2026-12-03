// The same sum with its accumulator in a stack slot or a register.
.text
.globl spill
.type spill, %function
spill:
    sub sp, sp, #16
    str x0, [sp]
    cbz x1, .Lspill_exit
.Lspill_loop:
    ldr x0, [sp]
    add x0, x0, x1
    str x0, [sp]
    subs x1, x1, #1
    b.ne .Lspill_loop
.Lspill_exit:
    ldr x0, [sp]
    add sp, sp, #16
    ret
.size spill, .-spill

.globl reg
.type reg, %function
reg:
    cbz x1, .Lreg_exit
.Lreg_loop:
    add x0, x0, x1
    subs x1, x1, #1
    b.ne .Lreg_loop
.Lreg_exit:
    ret
.size reg, .-reg
