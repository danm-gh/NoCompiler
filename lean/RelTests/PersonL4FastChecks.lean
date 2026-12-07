import RelTests.PersonL4FastDead
import RelTests.PersonHyps

/-!
# person L4, fast candidate: the checks for H-sys and H-exit

Kernel checks over person-orig's image (read through the file's tree), for `PersonL4FastFull`:
- `noEcK`: no pc of the dead map `deadK` fetches as `ecall` (in parts, as the dead scan), so at
  every reached `ecall` all registers agree and H-sys with dead registers follows from H-sys
  (`sysHypV_of_sysHypM`);
- `exit_scan`: every static successor of requant's 35 words outside the region is a pc whose
  agreeing registers are among the certificate's observed ones (`exitOk`);
- `ret_ok`: so are the return sites of requant's 18 call sites (`retOk`).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace RelTests.PersonL4Fast
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixedElf

/-- The dead-map entry's pc does not fetch as `ecall` in the original. -/
noncomputable def noEcK (p : Word × List NoCompiler.Reg) : Bool := noEcall (fetchG RelTests.PersonL4.getL 0x8341c) p.1

theorem ecIn : deadIn.all noEcK = true := by decide +kernel
theorem ec0 : deadOut0.all noEcK = true := by decide +kernel
theorem ec1 : deadOut1.all noEcK = true := by decide +kernel
theorem ec2 : deadOut2.all noEcK = true := by decide +kernel
theorem ec3 : deadOut3.all noEcK = true := by decide +kernel
theorem ec4 : deadOut4.all noEcK = true := by decide +kernel
theorem ec5 : deadOut5.all noEcK = true := by decide +kernel
theorem ec6 : deadOut6.all noEcK = true := by decide +kernel
theorem ec7 : deadOut7.all noEcK = true := by decide +kernel
theorem ec8 : deadOut8.all noEcK = true := by decide +kernel
theorem ec9 : deadOut9.all noEcK = true := by decide +kernel
theorem ec10 : deadOut10.all noEcK = true := by decide +kernel

theorem ec_all : deadK.all noEcK = true := by
  have h : ∀ f : Word × List NoCompiler.Reg → Bool, deadK.all f = (deadIn ++ deadOut0 ++ deadOut1 ++ deadOut2 ++ deadOut3 ++ deadOut4 ++ deadOut5 ++ deadOut6 ++ deadOut7 ++ deadOut8 ++ deadOut9 ++ deadOut10).all f :=
    fun _ => rfl
  rw [h]
  simp only [List.all_append, ecIn, ec0, ec1, ec2, ec3, ec4, ec5, ec6, ec7, ec8, ec9, ec10, Bool.and_self]

/-- No pc of the dead map is an `ecall` of the original. -/
theorem deadK_noEcall : ∀ p ∈ deadK, RelTests.PersonL4.imgL.fetch p.1 ≠ some (.ordinary, 0x00000073) := by
  intro p hp
  have := List.all_eq_true.mp ec_all p hp
  rw [RelTests.PersonL4.fetchL]
  simpa [noEcK, noEcall] using this

/-- requant's words: static successors outside the region keep the observed registers. -/
theorem exit_scan : NoCompiler.Rel.ReplaceMixed.scan4 (exitOk (fetchG RelTests.PersonL4.getL 0x8341c) [(0x8dbf4, 140)] deadK
    RelTests.PersonRqFastL4.obsV) 0x8dbf4 35 = true := by
  decide +kernel

/-- The return sites of requant's call sites keep the observed registers. -/
theorem ret_ok : retOk deadK RelTests.PersonRqFastL4.obsV RelTests.PersonHyps.callSites = true := by
  decide +kernel

end RelTests.PersonL4Fast
