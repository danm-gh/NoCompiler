import NoCompiler.Deployment.BindRV64
import NoCompiler.ISA.AArch64.Adequacy
import NoCompiler.ISA.AArch64.Rel.Lemmas

/-!
# AArch64 code-image binding (32-bit words) to an ELF image

The same bytes and alignment as RV64 (`rvBind`: 32-bit little-endian words from a 4-aligned base);
the AArch64 memory also carries permissions, so the load assumption adds that the image's
executable bytes are mapped executable (`HoldsExec`). Conclusion: `Code.LoadedA`.
-/
namespace NoCompiler.Deployment.Image
open NoCompiler

/-- The image's executable bytes are mapped executable at load base `lb`. -/
def HoldsExec (img : Image) (lb : Nat) (m : Arm64.Memory) : Prop :=
  ∀ a, img.executable a = true → (img.byte a).isSome = true →
    (m.perm (BitVec.ofNat 64 (lb + a))).x = true

/-- The code bytes are mapped executable at run-time address `lb + base + i`. -/
def ExecMem (cb : CodeBytes) (lb : Nat) (m : Arm64.Memory) : Prop :=
  ∀ i, i < cb.bytes.size → (m.perm (BitVec.ofNat 64 (lb + cb.base + i))).x = true

theorem execMem_of_holds {img : Image} {cb : CodeBytes} {lb : Nat} {m : Arm64.Memory}
    (ok : bindCheck img cb = true) (hx : HoldsExec img lb m) : ExecMem cb lb m := by
  intro i hi
  have ⟨e, b⟩ := bindCheck_byte ok hi
  rw [Nat.add_assoc]
  exact hx _ e (by simp [b])

/-- The words of `c` are in memory, executable, when its bytes are. -/
theorem a64Bytes_loaded {L lb : Nat} {c : Code} {m : Arm64.Memory}
    (hin : InMem (rvBytes L c) lb (A64.Rel.view m)) (hx : ExecMem (rvBytes L c) lb m)
    (al : aligned c.base 4) (hb : c.base = BitVec.ofNat 64 (lb + L)) : c.LoadedA m := by
  have loaded := rvBytes_loaded hin hb
  refine ⟨al, fun pc w fetch => ⟨?_, ?_⟩⟩
  · have := loaded pc w fetch
    unfold read32 at this
    rw [A64.Rel.readLE_view4, BitVec.ofNat_toNat] at this
    simpa using this
  · obtain ⟨i, hi, rfl, _⟩ := fetch_index fetch
    have ex (j : Nat) (hj : j < 4) :
        (m.perm (c.base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j)).x = true := by
      have hk : 4 * i + j < (rvBytes L c).bytes.size := by simp [rvBytes]; omega
      have := hx _ hk
      rw [hb, addr_eq]
      simpa [rvBytes] using this
    have a0 : (m.perm (c.base + BitVec.ofNat 64 (4 * i))).x = true := by simpa using ex 0 (by decide)
    have a1 := ex 1 (by decide)
    have a2 := ex 2 (by decide)
    have a3 := ex 3 (by decide)
    generalize c.base + BitVec.ofNat 64 (4 * i) = p at a0 a1 a2 a3 ⊢
    simp [Arm64.Memory.canExec, Arm64.Memory.allPerm, BitVec.add_assoc, a0, a1, a2, a3]

/-- **AArch64 code-image binding.** -/
theorem a64Bind_loaded {img : Image} {L lb : Nat} {c : Code} {m : Arm64.Memory}
    (ok : rvBind img L c = true) (h : Holds img lb (A64.Rel.view m)) (hx : HoldsExec img lb m)
    (hb : c.base = BitVec.ofNat 64 (lb + L)) : c.LoadedA m := by
  simp only [rvBind, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact a64Bytes_loaded (bindCheck_sound ok.2 h) (execMem_of_holds ok.2 hx) ok.1 hb

end NoCompiler.Deployment.Image
