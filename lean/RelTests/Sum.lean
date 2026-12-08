import NoCompiler.Rel.Checker.Soundness
/-!
# Relational checker: a loop

`sumL` is the note's `sum` (README): a counter `a1` that runs down to zero and a pointer `a0`
that runs up. `sumR` keeps only pointers: `a1 := ρ + 8n` (`sh3add`) and the loop runs while
`a0 ≠ a1`. The loop heads are the cut; the certificate below is what `Rel.infer` proposed (see
`lean/scripts/relcheck.py`), unedited:

* left `a0 = ρ + 8n − 8k`, `a1 = k`, `a2 = acc`, right `a0` the same pointer, `a1 = ρ + 8n`;
* facts: `n ≤ 2^61` (from the entry: the buffer `8n` fits the address space), `k ≠ 0`, `k ≤ n`.

The loop tests differ (`k − 1 ≠ 0` against `8 − 8k ≠ 0` modulo 2^64); the facts make them agree,
which the Presburger procedure decides. `sumW` strides by 16 and is rejected.
-/
namespace RelTests.Sum
open NoCompiler NoCompiler.Rel

def sumL : Code := ⟨0x1000#64, #[0x00000613#32, 0x00058c63#32, 0x00053683#32, 0x00c68633#32, 0xfff58593#32, 0x00850513#32, 0xfe0598e3#32, 0x00060513#32, 0x00008067#32]⟩
def DsumL : Dom := [(0x1000, 36)]
--
def sumR : Code := ⟨0x2000#64, #[0x00000613#32, 0x00058c63#32, 0x20a5e5b3#32, 0x00053683#32, 0x00850513#32, 0x00d60633#32, 0xfeb51ae3#32, 0x00060513#32, 0x00008067#32]⟩
def DsumR : Dom := [(0x2000, 36)]
--
def sumW : Code := ⟨0x2000#64, #[0x00000613#32, 0x00058c63#32, 0x20a5e5b3#32, 0x00053683#32, 0x01050513#32, 0x00d60633#32, 0xfeb51ae3#32, 0x00060513#32, 0x00008067#32]⟩
def DsumW : Dom := [(0x2000, 36)]

def cert : Cert :=
  { outs := [10], zone := 0,
    pre := [(.bnot (.br .bltu (.lit 0x2000000000000000#64) (.var 11)))],
    cuts := [
      { pcL := 0x1008#64, pcR := 0x200c#64, vars := [43, 44], mem := 1,
        regsL := [(1, (.var 1)),
          (10, (.rop .add (.rop .add (.var 10) (.rop .mul (.lit 0x8#64) (.var 11)))
            (.rop .mul (.lit 0xfffffffffffffff8#64) (.var 43)))), (11, (.var 43)), (12, (.var 44))],
        regsR := [(1, (.var 1)),
          (10, (.rop .add (.rop .add (.var 10) (.rop .mul (.lit 0x8#64) (.var 11)))
            (.rop .mul (.lit 0xfffffffffffffff8#64) (.var 43)))),
          (11, (.rop .add (.var 10) (.rop .mul (.lit 0x8#64) (.var 11)))), (12, (.var 44))],
        facts := [(.bnot (.br .bltu (.lit 0x2000000000000000#64) (.var 11))),
          (.bnot (.br .beq (.var 43) (.lit 0x0#64))), (.bnot (.br .bltu (.var 11) (.var 43)))] }] }

theorem sum_ok : check sumL DsumL 0x1000 sumR DsumR 0x2000 cert = true := by decide +kernel

/-- From every state that enters both with `n ≤ 2^61`, two finished runs return the same `a0`
    and leave memory the same. -/
theorem sum_equiv : PartialEquiv sumL DsumL 0x1000 sumR DsumR 0x2000 cert.Pre cert.obs :=
  check_sound sum_ok

/-- The wrong stride: the same certificate fails. -/
example : check sumL DsumL 0x1000 sumW DsumW 0x2000 cert = false := by decide +kernel

/-- Without the entry bound the loop tests cannot be matched (`8k − 8` wraps). -/
example : check sumL DsumL 0x1000 sumR DsumR 0x2000
    { cert with pre := [], cuts := cert.cuts.map fun C => { C with facts := C.facts.drop 1 } } = false := by
  decide +kernel

end RelTests.Sum
