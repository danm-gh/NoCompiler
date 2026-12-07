import Unzip.Prog.Cert
import Unzip.Equiv
import Unzip.Prog.NoLoad
import Unzip.Prog.KMiss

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
abbrev inL := Ctx.inX (L := L) C.domL live
abbrev inR := Ctx.inX (L := L) C.domR live

/-- A set of the original's states closed under its steps: the states it reaches from `main`
    (`Reached`), or (the whole process, `Proc.lean`) those the process reaches with its image
    loaded. The relation and the obligations are over such a set. -/
def Closed (G : Arm64.State → Prop) : Prop := ∀ l l', G l → SW l l' → G l'

theorem Closed.run {G : Arm64.State → Prop} (hc : Closed G) {l l' : Arm64.State}
    {D : Arm64.State → Prop} (h : G l) (run : Run SW D l l') : G l' := by
  induction run with
  | done => exact h
  | step _ hs _ ih => exact ih (hc _ _ h hs)

/-- The states the original reaches from `l0`. -/
inductive Reached (l0 : Arm64.State) : Arm64.State → Prop
  | start : Reached l0 l0
  | step {l l' : Arm64.State} : Reached l0 l → SW l l' → Reached l0 l'

theorem Reached.closed (l0 : Arm64.State) : Closed (Reached l0) := fun _ _ h hs => h.step hs

/-- The relation between the two programs. -/
abbrev Rel (G : Arm64.State → Prop) := Ctx.Inv C live G Zc

/-- What the context needs at a region entry `e`: the two regions' runs from related states. -/
def RegionOk (G : Arm64.State → Prop) (e : Word) : Prop :=
  ∀ l r : Arm64.State, Rel G l r → l.pc = e → inL l → ∃ DL DR : Arm64.State → Prop, DL l ∧
    (∀ u, DL u → inL u) ∧ (∀ u, DR u → inR u) ∧
    ∀ l' : Arm64.State, Run SW DL l l' → ∃ r' : Arm64.State, Run SWR DR r r' ∧ Rel G l' r'

/-- The obligations on the original, each over the states of `G`. -/
structure Hyps (G : Arm64.State → Prop) : Prop where
  /-- H-miss: no shared load reads a byte of crc32 (only instructions whose lowering has a
      load: the others read nothing, `missesRd_noLoad`; and not at a load from a known `adrp`
      page, which the kernel decides, `kmiss_sound`). -/
  miss : ∀ l i ops, G l → C.cov l.pc = true → kmissOk l.pc = false → cWL l.pc = some i →
    L.lower i = some ops → hasLoad ops = true →
    ∀ e ∈ (MOp.run L.I ops (L.view l)).2, MissesRd Zc e
  /-- H-exit: a declared exit (a return of `unzip`, tail-called by `main`) leaves `.text`. -/
  exit : ∀ l l', G l → C.cov l.pc = true → C.ret l.pc = true → SW l l' →
    inText l'.pc = false
  /-- H-cfi: a dynamic jump lands on one of its declared targets. -/
  cfi : ∀ l l', G l → C.cov l.pc = true → (C.jt l.pc).isEmpty = false →
    SW l l' → l'.pc ∈ C.jt l.pc
  /-- H-crc-loop: at the loop region's entry (after `get_crc_table`) x0 holds the CRC table, the
      saved return address is one of the call sites, and the frame and the buffer miss crc32's
      bytes. -/
  crcLoop : ∀ l, G l → l.pc = 0x21cb30#64 → TableOk l.mem (rg l 0#5) ∧
    l.mem.read64 (l.sp + 8#64) ∈ returnSites ∧ Off Zc l.sp 48 ∧ Off Zc (rg l 20#5) (rg l 19#5).toNat

end NoCompiler.Unzip.Prog
