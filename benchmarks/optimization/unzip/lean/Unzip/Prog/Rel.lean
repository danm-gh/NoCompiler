import Unzip.Prog.Cert
import Unzip.Equiv

/-!
# unzip's `.text`: the two programs and their relation

The two programs are the instructions of `.text` (from `main`) in the two linked files
(`cWL`, `cWR`; the same outside crc32) on the lowered AArch64 machine (`Ctx.step`, the
permission-checked step the context checker uses). Memory may differ in crc32's bytes (`Zc`).
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace NoCompiler.Unzip

attribute [local instance] IsaLowering.decR

/-- crc32's bytes in the original (`0x21cb0c ..< 0x21cc30`): where the two memories differ. -/
def Zc (a : Word) : Prop := 0x21cb0c ≤ a.toNat ∧ a.toNat < 0x21cc30

abbrev P : Shared.Perm 64 := Shared.Perm.top 64
abbrev live : Arm64.State → Bool := NoCompiler.Rel.ReplaceCtxA64.live
/-- The original's and the patched program's steps. -/
abbrev SW := Ctx.step L cWL P
abbrev SWR := Ctx.step L cWR P
abbrev inL := Ctx.inX (L := L) T.cert.domL live
abbrev inR := Ctx.inX (L := L) T.cert.domR live

/-- The states the original reaches from `l0`. -/
inductive Reached (l0 : Arm64.State) : Arm64.State → Prop
  | start : Reached l0 l0
  | step {l l' : Arm64.State} : Reached l0 l → SW l l' → Reached l0 l'

theorem Reached.run {l0 l l' : Arm64.State} {D : Arm64.State → Prop} (h : Reached l0 l)
    (run : Run SW D l l') : Reached l0 l' := by
  induction run with
  | done => exact h
  | step _ hs _ ih => exact ih (h.step hs)

/-- The relation between the two programs. -/
abbrev Rel (l0 : Arm64.State) := Ctx.Inv T.cert live (Reached l0) Zc

/-- What the context needs at a region entry `e`: the two regions' runs from related states. -/
def RegionOk (l0 : Arm64.State) (e : Word) : Prop :=
  ∀ l r : Arm64.State, Rel l0 l r → l.pc = e → inL l → ∃ DL DR : Arm64.State → Prop, DL l ∧
    (∀ u, DL u → inL u) ∧ (∀ u, DR u → inR u) ∧
    ∀ l' : Arm64.State, Run SW DL l l' → ∃ r' : Arm64.State, Run SWR DR r r' ∧ Rel l0 l' r'

/-- The obligations on the original, each over the states it reaches from `l0`. -/
structure Hyps (l0 : Arm64.State) : Prop where
  /-- H-miss: no shared instruction loads a byte of crc32. -/
  miss : ∀ l i ops, Reached l0 l → T.cert.cov l.pc = true → cWL l.pc = some i →
    L.lower i = some ops → ∀ e ∈ (MOp.run L.I ops (L.view l)).2, MissesRd Zc e
  /-- H-exit: a declared exit (a return of `unzip`, tail-called by `main`) leaves `.text`. -/
  exit : ∀ l l', Reached l0 l → T.cert.cov l.pc = true → T.cert.ret l.pc = true → SW l l' →
    inText l'.pc = false
  /-- H-cfi: a dynamic jump lands on one of its declared targets. -/
  cfi : ∀ l l', Reached l0 l → T.cert.cov l.pc = true → (T.cert.jt l.pc).isEmpty = false →
    SW l l' → l'.pc ∈ T.cert.jt l.pc
  /-- H-crc-ret: crc32 is entered with a return address among its five call sites. -/
  crcRet : ∀ l, Reached l0 l → l.pc = 0x21cb0c#64 → rg l 30#5 ∈ returnSites
  /-- H-crc-loop: at the loop region's entry (after `get_crc_table`) x0 holds the CRC table, the
      saved return address is one of the call sites, and the frame and the buffer miss crc32's
      bytes. -/
  crcLoop : ∀ l, Reached l0 l → l.pc = 0x21cb30#64 → TableOk l.mem (rg l 0#5) ∧
    l.mem.read64 (l.sp + 8#64) ∈ returnSites ∧ Off Zc l.sp 48 ∧ Off Zc (rg l 20#5) (rg l 19#5).toNat

end NoCompiler.Unzip.Prog
