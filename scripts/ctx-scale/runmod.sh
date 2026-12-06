#!/bin/bash
# sequential build of the generated modules; one lean process at a time
D=$1; M=$2; S=/tmp/claude-1000/s/030117300161/scratchpad/s300
cd /home/ec2-user/Dev/nc-A-replace/lean
LEANBIN=/home/ec2-user/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
LP=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$LP:$S/libout:$D/out"
mkdir -p $D/out/Big $S/libout/Big
log=$D/log.txt; : > $log
bl() { [ -f $S/libout/Big/$1.olean ] && return; ( cd $S/lib && /usr/bin/time -f "$1 maxrss_kb=%M elapsed=%e" $LEANBIN --root=. -o $S/libout/Big/$1.olean Big/$1.lean ) >> $log 2>&1 || { echo "FAIL $1" >> $log; exit 1; }; }
b() { ( cd $D && /usr/bin/time -f "$1 maxrss_kb=%M elapsed=%e" $LEANBIN --root=. -o $S/libout/Big/$1.olean Big/$1.lean ) >> $log 2>&1 || { echo "FAIL $1" >> $log; exit 1; }; }
bl ReplaceCtx; bl CtxSeg; bl Toy
for j in $(seq 0 $((M-1))); do b Seg$j; done
b Table
for j in $(seq 0 $((M-1))); do b Chk$j; done
b Final
echo DONE >> $log
