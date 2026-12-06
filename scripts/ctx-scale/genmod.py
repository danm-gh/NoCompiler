#!/usr/bin/env python3
"""Multi-module scaling run of the segmented context table (Rel/ReplaceCtxSeg) on the 32-bit toy
lowering (v4/oom-log.md, 2026-12-06 05:09-06:15: 293 x 1024 = 300,032 rows).

  genmod.py S n per OUT     # S segments of n rows, `per` segments per module, into OUT/Big/
  runmod.sh OUT M           # builds Seg*, Table, Chk*, Final one lean process at a time

The library modules Big/{ReplaceCtx,CtxSeg,Toy} are copies of NoCompiler.Rel.ReplaceCtx,
NoCompiler.Rel.ReplaceCtxSeg and RelTests.CtxScale.Toy (imports renamed), so the run needs only
the project's built oleans for their imports. Edit S= in runmod.sh to point at the work dir.
"""
import sys, os
# genmod.py S n per outdir : S segments of n rows, `per` segments per module
S, n, per, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
base = 0x1000; N = S * n
os.makedirs(out + "/Big", exist_ok=True)
def tree(ix, leaf):
    if not ix: return ".nil"
    if len(ix) == 1: return f"(.leaf {leaf(ix[0])})"
    return f"(.node {tree(ix[0::2], leaf)} {tree(ix[1::2], leaf)})"
def ins(j): return "(TI.jmp 0)" if j == N - 1 else f"(TI.addi 1 1 {j % 1000})"
def st(ks):
    if not ks: return ".leaf"
    m = len(ks) // 2
    return f"(.node seg{ks[m]} {st(ks[:m])} {st(ks[m+1:])})"
def allp(ks, f):
    if not ks: return "trivial"
    m = len(ks) // 2
    return f"⟨{f(ks[m])}, {allp(ks[:m], f)}, {allp(ks[m+1:], f)}⟩"
M = (S + per - 1) // per
hdr = "set_option maxRecDepth 1000000\nnamespace Big\nopen NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace RelTests.CtxScale\n"
for j in range(M):
    L = ["import RelTests.CtxScale.Toy", hdr]
    for k in range(j*per, min(S, (j+1)*per)):
        b = base + 4*n*k
        L.append(f"def code{k} : ITree TI := {tree(list(range(n)), lambda i: ins(k*n+i))}")
        L.append(f"def seg{k} : Seg toy Unit := {{ base := 0x{b:x}, n := {n}, rows := {tree(list(range(n)), lambda i: '()')}, codeL := codeOf 0x{b:x} code{k}, codeR := codeOf 0x{b:x} code{k} }}")
    L.append("end Big")
    open(f"{out}/Big/Seg{j}.lean", "w").write("\n".join(L) + "\n")
ks = list(range(S))
L = [f"import Big.Seg{j}" for j in range(M)] + [hdr,
 f"def dom : BitVec 32 → Bool := fun p => decide (0x{base:x} ≤ p.toNat ∧ p.toNat < {base+4*N})",
 f"def tree : STree toy Unit := {st(ks)}",
 "def T : SegTable toy Unit := { t := tree, g := 4, dec := fun _ => allAb, dflt := fun _ => allAb, entry := fun _ => false, domL := dom, domR := dom }",
 "def code : BitVec 32 → Option TI := fun p =>\n  match tree.find 4 p with\n  | some (s, _) => s.codeL p\n  | none => none",
 "end Big"]
open(f"{out}/Big/Table.lean", "w").write("\n".join(L) + "\n")
for j in range(M):
    L = ["import Big.Table", hdr]
    for k in range(j*per, min(S, (j+1)*per)):
        L.append(f"theorem ok{k} : T.segOk regs seg{k} = true ∧ T.codeOk code code seg{k} = true :=\n  ⟨by decide +kernel, by decide +kernel⟩")
    L.append("end Big")
    open(f"{out}/Big/Chk{j}.lean", "w").write("\n".join(L) + "\n")
L = [f"import Big.Chk{j}" for j in range(M)] + [hdr,
 f"theorem fit : T.t.All fun s => T.g * s.n < 2 ^ 32 := {allp(ks, lambda k: 'by decide')}",
 f"theorem rows : Ctx.RowsOk T.cert code code regs :=\n  T.rowsOk_of_segsB fit {allp(ks, lambda k: f'ok{k}')}",
 """theorem sim {P : Perm 32} :
    RelSim (Ctx.step toy code P) (Ctx.step toy code P) (Ctx.inX (L := toy) dom (fun _ => true))
      (Ctx.inX (L := toy) dom (fun _ => true)) (Ctx.Inv T.cert (fun _ => true) (fun _ => True) (fun _ => False))
      (Ctx.Inv T.cert (fun _ => true) (fun _ => True) (fun _ => False)) :=
  Ctx.relSim T.cert rows (fun r => List.mem_finRange r)
    (fun _ _ _ _ _ _ _ e _ => by cases e <;> simp [MissesRd])
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ h _ => by simp [T, SegTable.cert] at h)
    (fun _ _ _ _ h _ => by simp [T, SegTable.cert] at h)
    (fun _ _ _ _ hent _ => by simp [T, SegTable.cert] at hent)
#print axioms sim""", "end Big"]
open(f"{out}/Big/Final.lean", "w").write("\n".join(L) + "\n")
print(M)
