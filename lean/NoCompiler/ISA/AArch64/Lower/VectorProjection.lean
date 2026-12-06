import NoCompiler.ISA.AArch64.Machine

namespace NoCompiler.A64.Lower

/-- The pure vector evaluator cannot see memory, scalar registers or PC. -/
def vectorInput (s : Arm64.State) : Arm64.State :=
  { vregs := s.vregs, fpsr := s.fpsr, pstate := s.pstate, status := s.status }

def vectorResult (s output : Arm64.State) : Arm64.State :=
  { s with
    vregs := output.vregs
    fpsr := output.fpsr
    pstate := output.pstate
    status := output.status }

theorem exception_not_running (msg : String) : Arm64.ExecStatus.Exception msg ≠ .Running := by
  intro h
  cases h

theorem vector_write (s : Arm64.State) (hs : s.status = .Running) (rd : Arm64.VReg) (v : BitVec 128) :
    (s.writeVReg128 rd v).advancePC =
      let out := ((vectorInput s).writeVReg128 rd v).advancePC
      if out.status = .Running then (vectorResult s out).advancePC else vectorResult s out := by
  simp only [vectorInput, vectorResult, Arm64.State.writeVReg128, Arm64.State.advancePC, hs, ↓reduceIte]

theorem vector_apply (s : Arm64.State) (hs : s.status = .Running) (rd : Arm64.VReg)
    (v : Except String (BitVec 128)) :
    Arm64.applySimdResult s rd v =
      let out := Arm64.applySimdResult (vectorInput s) rd v
      if out.status = .Running then (vectorResult s out).advancePC else vectorResult s out := by
  cases v with
  | error msg => simp [Arm64.applySimdResult, vectorResult, vectorInput, exception_not_running]
  | ok v => exact vector_write s hs rd v

theorem vector_apply_sat (s : Arm64.State) (hs : s.status = .Running) (rd : Arm64.VReg)
    (v : Except String (BitVec 128)) (flags : Option (BitVec 32)) :
    Arm64.applySimdSatResult s rd v flags =
      let out := Arm64.applySimdSatResult (vectorInput s) rd v flags
      if out.status = .Running then (vectorResult s out).advancePC else vectorResult s out := by
  cases v with
  | error msg =>
    cases flags <;> simp [Arm64.applySimdSatResult, vectorResult, vectorInput, exception_not_running]
  | ok v =>
    cases flags
    · exact vector_write s hs rd v
    · simp [Arm64.applySimdSatResult, vectorResult, vectorInput, Arm64.State.writeVReg128,
        Arm64.State.advancePC, Arm64.State.orFpsr, hs]

end NoCompiler.A64.Lower
