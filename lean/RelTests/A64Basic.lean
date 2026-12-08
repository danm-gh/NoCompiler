import NoCompiler.ISA.AArch64.Rel.Main
import NoCompiler.ISA.AArch64.Rel.SigPre

/-!
AArch64 equivalence, end to end in the kernel: two loops summing `n` words, one walking a
pointer with a count down (clang -O1's shape), the other indexing with a count up and `cmp`.
The certificate is what `A64.Rel.infer` proposes (one cut at the loop bodies). A wrong variant
(index step 2) is rejected with the same certificate.

Source (assembled with `clang --target=aarch64-unknown-elf`, linked `ld.lld --no-relax`):
```
	.text
	.globl sumL
	.p2align 2
sumL:
	cbz	x1, .LBB0_3
	mov	x8, x0
	mov	x0, xzr
.LBB0_2:
	ldr	x9, [x8], #8
	subs	x1, x1, #1
	add	x0, x9, x0
	b.ne	.LBB0_2
	ret
.LBB0_3:
	mov	x0, xzr
	ret
	.globl sumR
	.p2align 2
sumR:
	cbz	x1, .LR3
	mov	x8, #0
	mov	x9, #0
.LR2:
	ldr	x10, [x0, x8, lsl #3]
	add	x8, x8, #1
	add	x9, x9, x10
	cmp	x1, x8
	b.ne	.LR2
	mov	x0, x9
	ret
.LR3:
	mov	x0, #0
	ret
```
-/
namespace RelTests.A64Basic
open NoCompiler NoCompiler.Rel NoCompiler.A64.Rel

def code : Code := ⟨0x210120#64, #[0xb4000101#32, 0xaa0003e8#32, 0xaa1f03e0#32, 0xf8408509#32, 0xf1000421#32, 0x8b000120#32, 0x54ffffa1#32, 0xd65f03c0#32, 0xaa1f03e0#32, 0xd65f03c0#32, 0xb4000141#32, 0xd2800008#32, 0xd2800009#32, 0xf868780a#32, 0x91000508#32, 0x8b0a0129#32, 0xeb08003f#32, 0x54ffff81#32, 0xaa0903e0#32, 0xd65f03c0#32, 0xd2800000#32, 0xd65f03c0#32]⟩
/-- The right side with `add x8, x8, #2`. -/
def codeW : Code := ⟨0x210120#64, #[0xb4000101#32, 0xaa0003e8#32, 0xaa1f03e0#32, 0xf8408509#32, 0xf1000421#32, 0x8b000120#32, 0x54ffffa1#32, 0xd65f03c0#32, 0xaa1f03e0#32, 0xd65f03c0#32, 0xb4000141#32, 0xd2800008#32, 0xd2800009#32, 0xf868780a#32, 0x91000908#32, 0x8b0a0129#32, 0xeb08003f#32, 0x54ffff81#32, 0xaa0903e0#32, 0xd65f03c0#32, 0xd2800000#32, 0xd65f03c0#32]⟩
def DL : Dom := [(0x210120, 40)]
def DR : Dom := [(0x210148, 48)]

def X : Cert := { outs := [0], zone := 0, fuel := 4096, search := false, table := [],   pre := [],   cuts := [{ pcL := 0x21012c#64, pcR := 0x210154#64, kL := 1, kR := 1, vars := [32, 33], mem := 1, regsL := [(0, (.var 32)), (1, (.var 33)), (8, (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.var 0) (.rop NoCompiler.ROp.mul (.lit 0x8#64) (.var 1))) (.rop NoCompiler.ROp.mul (.lit 0xfffffffffffffff8#64) (.var 33)))), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       regsR := [(0, (.var 0)), (1, (.var 1)), (8, (.rop NoCompiler.ROp.add (.var 1) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 33)))), (9, (.var 32)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       facts := [], slotsL := [], slotsR := [], baseR := false, baseC := false, retL := false, stepL := true, stepR := true, carry := [], uniL := [], uniR := [] }] }

theorem chk : A64.Rel.check code DL 0x210120 code DR 0x210148 X = true := by decide +kernel

/-- sumL and sumR: from the same entry state, finished runs return to the same place with the
    same x0, the same callee-saved registers and the same memory outside the (empty) zone. -/
theorem sum_equiv : A64.Rel.PartialEquiv code DL 0x210120 code DR 0x210148 (A64.Rel.Pre X) (obsOf X) :=
  check_sound (cL := code) (cR := code) (DL := DL) (DR := DR) (eL := 0x210120) (eR := 0x210148)
    (X := X) chk

theorem wrong_rejected : A64.Rel.check code DL 0x210120 codeW DR 0x210148 X = false := by decide +kernel

/-- M1 (review-a64-trusted-base.md): `equiv_of_sig` takes its observation from the certificate,
    so it checks that the certificate compares every output the signatures promise (`outsOk`).
    Two signatures promising `x0 = 1` and `x0 = 2` with a certificate comparing nothing
    (`--outs ''`) fail it; comparing x0 passes it (and the relational check then fails). -/
def sig1 : Typed.Sig := { params := [], inRegs := [], outRegs := [(0, Typed.IExpr.lit 1)] }
def sig2 : Typed.Sig := { params := [], inRegs := [], outRegs := [(0, Typed.IExpr.lit 2)] }

theorem outs_none_rejected : A64.Rel.outsOk sig1 sig2 { X with outs := [] } = false := by decide +kernel
theorem outs_x0_ok : A64.Rel.outsOk sig1 sig2 X = true := by decide +kernel
theorem zone_too_big : A64.Rel.outsOk sig1 sig2 { X with zone := 16 } = false := by decide +kernel

end RelTests.A64Basic
