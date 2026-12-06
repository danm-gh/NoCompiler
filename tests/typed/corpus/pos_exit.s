#! expect f: accept
#: fn f [] stack 0 exits
f:
    li   a0, 0
    li   a7, 93
    ecall
