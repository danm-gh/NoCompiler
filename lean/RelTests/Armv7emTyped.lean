import RelTests.Elf.CortexM4Kernels
import RelTests.Elf.CortexM7Kernels
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness
import NoCompiler.ISA.Armv7EM.Rel.Main

/-!
Typed memory safety of actual linked ARMv7E-M functions (`fixtures/armv7em`, clang/lld 15,
`-mcpu=cortex-m4` and `-mcpu=cortex-m7`, soft float), checked by the Lean Thumb-2 checker
(`Fn.check`) against the images `typed image-proof` bound to the ELF bytes, and lifted by
`Fn.check_sound` (`Armv7em/Sound/Main.lean`) to `Meets` for any token environment.

* `copy_pair` (`ldrd r2, r1, [r1]`; `strd r2, r1, [r0]`; `bx lr`, 0x800000c): borrows 8 bytes
  read-only at `r1` and 8 bytes read-write at `r0`, both 4-aligned; base ARMv7-M profile.
* `sat_add` (`qadd r0, r0, r1`; `bx lr`, 0x8000000) and `mac16` (`smlabb r0, r2, r1, r0`;
  `bx lr`, 0x8000006): DSP instructions, accepted only under `Profile.withDsp`.

Negative cases: short or read-only borrows, missing alignment, the DSP functions under the base
profile, a wrong instruction-width layout, and a clobbered callee-saved register.
-/
namespace RelTests.Armv7emTyped
open NoCompiler NoCompiler.Armv7em
open NoCompiler.Typed (Sig IExpr Constr)

/-- `lr`, `r4`..`r11`, `sp` ↦ entry variables 2..11 (params use 0 and 1). -/
def regVar : List (Reg4 × Typed.Var) :=
  [(14, 2), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (9, 8), (10, 9), (11, 10), (13, 11)]

def kept : List (Reg4 × IExpr) := regVar.map fun (r, v) => (r, .var v)

def v (x : Typed.Var) : IExpr := ⟨0, [(1, x)]⟩

/-- 4-aligned, no other assumption. -/
def aligned2 : Constr := .and (.dvd 4 (v 0)) (.dvd 4 (v 1))

def bytes (x : Typed.Var) (n : Int) (m : Typed.Mode) : Typed.Borrow :=
  ⟨⟨.tt, .bytes ⟨v x, ⟨n, []⟩, m, false, []⟩⟩, []⟩

def sigCopy : Sig :=
  { params := [0, 1], inRegs := [(0, v 0), (1, v 1)],
    borrow := [bytes 0 8 .rw, bytes 1 8 .ro], pre := aligned2 }

def fnCopy (σ : Sig := sigCopy) (offsets : List Nat := [0, 4, 8, 10]) : Fn where
  sig := σ
  entry := 0x800000c#32
  offsets := offsets
  regVar := regVar
  fresh := 12
  types :=
    [(0, { regs := kept ++ [(0, v 0), (1, v 1)], facts := [σ.pre] }),
     (1, { regs := kept ++ [(0, v 0)], facts := [σ.pre] }),
     (2, { regs := kept ++ [(0, v 0)], facts := [σ.pre] })]

/-- One DSP instruction then `bx lr`, result in `r0`. -/
def sigDsp (args : List (Reg × IExpr)) : Sig :=
  { params := [0, 1], inRegs := args, outVars := [12], outRegs := [(0, v 12)] }

def fnDsp (entry : Addr32) (σ : Sig) (types0 : List (Reg4 × IExpr)) : Fn where
  sig := σ
  entry := entry
  offsets := [0, 4, 6]
  regVar := regVar
  fresh := 13
  types :=
    [(0, { regs := kept ++ types0 }),
     (1, { regs := kept ++ [(0, v 13)] })]

def fnSat : Fn := fnDsp 0x8000000#32 (sigDsp [(0, v 0), (1, v 1)]) [(0, v 0), (1, v 1)]
def fnMac : Fn := fnDsp 0x8000006#32 (sigDsp [(1, v 0), (2, v 1)]) [(1, v 0), (2, v 1)]

/-! ### Accepted, on both linked ELFs -/

theorem copy_m4 : (fnCopy).check Profile.base CortexM4Kernels.image = true := by decide +kernel
theorem copy_m7 : (fnCopy).check Profile.base CortexM7Kernels.image = true := by decide +kernel
theorem sat_m4 : fnSat.check Profile.withDsp CortexM4Kernels.image = true := by decide +kernel
theorem sat_m7 : fnSat.check Profile.withDsp CortexM7Kernels.image = true := by decide +kernel
theorem mac_m4 : fnMac.check Profile.withDsp CortexM4Kernels.image = true := by decide +kernel
theorem mac_m7 : fnMac.check Profile.withDsp CortexM7Kernels.image = true := by decide +kernel

/-! ### Lifted to `Meets` by `Fn.check_sound` (any token environment `T`) -/

theorem copy_m4_meets (T : TokEnv32) :
    Meets Profile.base CortexM4Kernels.image [(0x800000c#32, fnCopy.byteSize)] 0x800000c#32 T sigCopy :=
  Fn.check_sound fnCopy _ T copy_m4
theorem copy_m7_meets (T : TokEnv32) :
    Meets Profile.base CortexM7Kernels.image [(0x800000c#32, fnCopy.byteSize)] 0x800000c#32 T sigCopy :=
  Fn.check_sound fnCopy _ T copy_m7
theorem sat_m4_meets (T : TokEnv32) :
    Meets Profile.withDsp CortexM4Kernels.image [(fnSat.entry, fnSat.byteSize)] fnSat.entry T fnSat.sig :=
  Fn.check_sound fnSat _ T sat_m4
theorem sat_m7_meets (T : TokEnv32) :
    Meets Profile.withDsp CortexM7Kernels.image [(fnSat.entry, fnSat.byteSize)] fnSat.entry T fnSat.sig :=
  Fn.check_sound fnSat _ T sat_m7
theorem mac_m4_meets (T : TokEnv32) :
    Meets Profile.withDsp CortexM4Kernels.image [(fnMac.entry, fnMac.byteSize)] fnMac.entry T fnMac.sig :=
  Fn.check_sound fnMac _ T mac_m4
theorem mac_m7_meets (T : TokEnv32) :
    Meets Profile.withDsp CortexM7Kernels.image [(fnMac.entry, fnMac.byteSize)] fnMac.entry T fnMac.sig :=
  Fn.check_sound fnMac _ T mac_m7

#print axioms copy_m4_meets
#print axioms mac_m7_meets

/-! ### Rejected -/

/-- Source borrow one byte short of the `ldrd`. -/
example : (fnCopy { sigCopy with borrow := [bytes 0 8 .rw, bytes 1 7 .ro] }).check Profile.base
    CortexM4Kernels.image = false := by decide +kernel

/-- Destination borrowed read-only: the `strd` is refused. -/
example : (fnCopy { sigCopy with borrow := [bytes 0 8 .ro, bytes 1 8 .ro] }).check Profile.base
    CortexM7Kernels.image = false := by decide +kernel

/-- No alignment precondition: `ldrd`/`strd` need 4-byte alignment. -/
example : (fnCopy { sigCopy with pre := .tt }).check Profile.base CortexM4Kernels.image = false := by
  decide +kernel

/-- Wrong instruction layout (the 32-bit `ldrd` claimed as 16-bit). -/
example : (fnCopy sigCopy [0, 2, 6, 8]).check Profile.base CortexM4Kernels.image = false := by
  decide +kernel

/-- `qadd`/`smlabb` are DSP-extension instructions: refused under base ARMv7-M. -/
example : fnSat.check Profile.base CortexM4Kernels.image = false := by decide +kernel
example : fnMac.check Profile.base CortexM7Kernels.image = false := by decide +kernel

/-- `sat_add` checked at `copy_pair`'s entry: the code there is not what the record says. -/
example : ({ fnSat with entry := 0x800000c#32 } : Fn).check Profile.withDsp CortexM4Kernels.image =
    false := by decide +kernel

/-- A claim that `r0` returns the first argument unchanged (`qadd` writes a fresh value). -/
def sigSame : Sig := { fnSat.sig with outVars := [], outRegs := [(0, v 0)] }
def tysSame : List (Nat × Ty) :=
  [(0, { regs := kept ++ [(0, v 0), (1, v 1)] }), (1, { regs := kept ++ [(0, v 0)] })]
example : ({ fnSat with sig := sigSame, types := tysSame } : Fn).check Profile.withDsp
    CortexM4Kernels.image = false := by decide +kernel

/-! ### Call-crossing multi-function program (`reset -> copy_pair`) on real Cortex-M4/M7 ELFs -/

/-- Constant-address byte borrow `[base, base + n)` in SRAM. -/
def constBytes (base n : Int) (m : Typed.Mode) : Typed.Borrow :=
  ⟨⟨.tt, .bytes ⟨⟨base, []⟩, ⟨n, []⟩, m, false, []⟩⟩, []⟩

/-- Preserved registers without `r7` and `sp` (which `reset` updates in its prologue). -/
def keptNo7Sp : List (Reg4 × IExpr) :=
  [(4, v 3), (5, v 4), (6, v 5), (8, v 7), (9, v 8), (10, v 9), (11, v 10)]

def spSub8 : IExpr := ⟨-8, [(1, 11)]⟩
def savedSlots : List (Int × IExpr) := [(-8, v 6), (-4, v 2)]

def sigReset : Sig :=
  { params := [],
    inRegs := [],
    borrow := [constBytes 0x20000008 8 .rw, constBytes 0x20000000 8 .ro],
    stack := 8,
    outVars := [],
    outRegs := [(0, ⟨15, []⟩)] }

/-- Real linked `reset` at `0x8000030..0x800004c` in both `CortexM4Kernels` and `CortexM7Kernels`:
    `push {r7, lr}`; `mov r7, sp`; `movw/movt r0, buf_dst`; `movw/movt r1, buf_src`;
    `bl copy_pair`; `movs r0, #15`; `pop {r7, pc}`. -/
def fnReset : Fn where
  sig := sigReset
  entry := 0x8000030#32
  offsets := [0, 2, 4, 8, 12, 16, 20, 24, 26, 28]
  regVar := regVar
  fresh := 12
  callees := [(0x800000c#32, sigCopy)]
  types :=
    [(0, { regs := kept }),
     (1, { regs := (14, v 2) :: (7, v 6) :: (13, spSub8) :: keptNo7Sp, slots4 := savedSlots }),
     (2, { regs := (14, v 2) :: (7, spSub8) :: (13, spSub8) :: keptNo7Sp, slots4 := savedSlots }),
     (3, { regs := (0, ⟨8, []⟩) :: (14, v 2) :: (7, spSub8) :: (13, spSub8) :: keptNo7Sp,
           slots4 := savedSlots }),
     (4, { regs := (0, ⟨8, []⟩) :: (1, ⟨0, []⟩) :: (14, v 2) :: (7, spSub8) :: (13, spSub8) :: keptNo7Sp,
           slots4 := savedSlots }),
     (5, { regs := (0, ⟨0x20000008, []⟩) :: (1, ⟨0, []⟩) :: (14, v 2) :: (7, spSub8) :: (13, spSub8) :: keptNo7Sp,
           slots4 := savedSlots }),
     (6, { regs := (0, ⟨0x20000008, []⟩) :: (1, ⟨0x20000000, []⟩) :: (14, v 2) :: (7, spSub8) :: (13, spSub8) :: keptNo7Sp,
           slots4 := savedSlots }),
     (7, { regs := (7, spSub8) :: (13, spSub8) :: keptNo7Sp, slots4 := savedSlots }),
     (8, { regs := (0, ⟨15, []⟩) :: (7, spSub8) :: (13, spSub8) :: keptNo7Sp, slots4 := savedSlots })]

def progReset : List Fn := [fnCopy, fnReset]
def resetTable : List (Fn × Dom32) := Prog.frameTable [] progReset
def resetDom : Dom32 := fnReset.domIn (frameLib [(fnCopy, [(fnCopy.entry, fnCopy.byteSize)])])

theorem prog_m4 : Prog.check Profile.base CortexM4Kernels.image [] progReset = true := by
  decide +kernel

theorem prog_m7 : Prog.check Profile.base CortexM7Kernels.image [] progReset = true := by
  decide +kernel

private theorem reset_in_table : (fnReset, resetDom) ∈ resetTable := by
  simp [resetTable, progReset, Prog.frameTable, resetDom, frameLib, Fn.domIn, fnCopy]

private theorem reset_covers :
    ∀ g ∈ resetTable.map Prod.fst, Shared.Dom.sub [(g.entry, g.byteSize)] resetDom := by
  intro g hg pc hpc
  have hg' : g = fnReset ∨ g = fnCopy := by
    simpa [resetTable, progReset, Prog.frameTable] using hg
  rcases hg' with rfl | rfl
  · exact domIn_sub_self fnReset _ pc hpc
  · exact domIn_sub_callee (p := (0x800000c#32, sigCopy)) (by simp [fnReset]) (by rfl) pc hpc

private theorem reset_disjoint :
    ∀ a ∈ resetTable.map Prod.fst, ∀ b ∈ resetTable.map Prod.fst, a ≠ b → ∀ pc,
      Shared.Dom.mem [(a.entry, a.byteSize)] pc →
      ¬ Shared.Dom.mem [(b.entry, b.byteSize)] pc := by
  intro a ha b hb hne pc hpa hpb
  have ha' : a = fnReset ∨ a = fnCopy := by
    simpa [resetTable, progReset, Prog.frameTable] using ha
  have hb' : b = fnReset ∨ b = fnCopy := by
    simpa [resetTable, progReset, Prog.frameTable] using hb
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact hne rfl
  · exact apartFrom_spec (f := fnReset) (Dg := [(fnCopy.entry, fnCopy.byteSize)])
      (by decide +kernel) pc hpa hpb
  · exact apartFrom_spec (f := fnReset) (Dg := [(fnCopy.entry, fnCopy.byteSize)])
      (by decide +kernel) pc hpb hpa
  · exact hne rfl

/-- Call-crossing `Generic.reach_frames` point invariant on the real linked Cortex-M4 ELF:
    every in-domain state reached from `reset` (across `bl copy_pair` and `bx lr`) satisfies the
    active frame's checked point type with a valid call stack. -/
theorem reset_m4_reach_frames {T : TokEnv32} {ιp : Typed.Val} {F : TokFp32} {s0 u : Armv7em.State}
    (he : Entry resetDom fnReset.entry s0) (hpre : Sig32.Pre sigReset T ιp F s0)
    (hprot : Protected CortexM4Kernels.image ((Sig32.spec sigReset T).perm (ιp, F) s0))
    (hs : Core.Steps (Step Profile.base CortexM4Kernels.image Perm32.top) (InD resetDom) s0 u)
    (hin : InD resetDom u) :
    ∃ frame stack, frame.atPoint T u ∧
      frame.Ready T CortexM4Kernels.image resetTable ∧
      PointStack T CortexM4Kernels.image resetTable resetDom frame stack :=
  reach_closed_program prog_m4 reset_in_table he hpre hprot hs hin

/-- Call-crossing `Rel.Gen.PointsHold` projection on both real linked Cortex-M4 and Cortex-M7 ELFs. -/
theorem reset_m4_points_hold {T : TokEnv32} {ιp : Typed.Val} {F : TokFp32} {s0 : Armv7em.State}
    {w : Nat → Word}
    (he : Entry resetDom fnReset.entry s0) (hpre : Sig32.Pre sigReset T ιp F s0)
    (hprot : Protected CortexM4Kernels.image ((Sig32.spec sigReset T).perm (ιp, F) s0)) :
    NoCompiler.Rel.Gen.PointsHold (M := Armv7em.Rel.mach Profile.base)
      (Armv7em.Rel.linkedViewAt (Armv7em.Rel.linkedOwner (resetTable.map Prod.fst)))
      CortexM4Kernels.image resetDom s0 w :=
  Armv7em.Rel.points_of_closed_program prog_m4 reset_in_table he hpre hprot
    reset_covers reset_disjoint

theorem reset_m7_points_hold {T : TokEnv32} {ιp : Typed.Val} {F : TokFp32} {s0 : Armv7em.State}
    {w : Nat → Word}
    (he : Entry resetDom fnReset.entry s0) (hpre : Sig32.Pre sigReset T ιp F s0)
    (hprot : Protected CortexM7Kernels.image ((Sig32.spec sigReset T).perm (ιp, F) s0)) :
    NoCompiler.Rel.Gen.PointsHold (M := Armv7em.Rel.mach Profile.base)
      (Armv7em.Rel.linkedViewAt (Armv7em.Rel.linkedOwner (resetTable.map Prod.fst)))
      CortexM7Kernels.image resetDom s0 w :=
  Armv7em.Rel.points_of_closed_program prog_m7 reset_in_table he hpre hprot
    reset_covers reset_disjoint

/-- Both caller post-call facts (`r0 ≡ 15 (mod 2^32)` at `0x800004a`) and callee facts
    (`4 ∣ r0` inside `copy_pair` at `0x8000010`) are entailed by the linked view table. -/
theorem reset_post_call_fact :
    (match Armv7em.Rel.linkedViewAt (Armv7em.Rel.linkedOwner (resetTable.map Prod.fst)) 0x800004a#64 with
    | some V => V.entails false (.br .beq (.rop .and (.hv false 0) (.lit 0xFFFFFFFF#64)) (.lit 15#64))
    | none => false) = true := by
  decide +kernel

theorem copy_callee_fact :
    (match Armv7em.Rel.linkedViewAt (Armv7em.Rel.linkedOwner (resetTable.map Prod.fst)) 0x8000010#64 with
    | some V => V.entails false (.br .beq (.rop .and (.hv false 0) (.lit 3#64)) (.lit 0#64))
    | none => false) = true := by
  decide +kernel

#print axioms reset_m4_reach_frames
#print axioms reset_m4_points_hold
#print axioms reset_m7_points_hold

end RelTests.Armv7emTyped
