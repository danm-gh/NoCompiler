import NoCompiler.Rel.ReplaceMixedEntry

/-!
Discharging **H-sys** of the table-free mixed replacement (docs/rel/replacement.md §7, §16).

H-sys (`SysHypM`) asks that at a reached `ecall` the environment answers two states equal but for
memory in `Z` (the replaced bytes) with states equal but for memory in `Z`. It splits into
- a property of the **environment**, independent of the program (`EnvLocal E foot`): the answer
  depends on the registers, the trace and the memory in the call's read footprint `foot` only.
  For any set `S`: two states equal outside `S`, whose footprint misses `S`, are answered with
  states equal outside `S` (the kernel's writes go to the same addresses with the same values).
  `linuxFoot` gives the footprint of the Linux system calls person makes (by `a7`); any other
  call's footprint is the whole memory, so locality says nothing about it.
- a property of the **original's run** (residual **H-sysmiss**, `SysMissHyp`): the footprint of
  every reached `ecall` misses `Z` (the program never hands the kernel a pointer into the 140
  replaced code bytes);
- **checks**: no `ecall` in the region (`noEcall` over its halfwords), the images fetch the same
  outside it (`hfetch`, as in `simM`).
-/
namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched)
open NoCompiler.Rel.ReplaceCtxRV64 (SysEnv)
open NoCompiler.Rel.ReplaceCongrRV64 (AgZ)

/-- **Environment locality** for a footprint `foot` (the bytes the kernel may read for the call
    at a state): states equal outside any `S` that the footprint misses are answered with states
    equal outside `S`. -/
def EnvLocal (E : SysEnv) (foot : NoCompiler.State → Word → Prop) : Prop :=
  ∀ (S : Word → Prop) (u v : NoCompiler.State), AgZ S u v → (∀ x, foot u x → ¬ S x) →
    AgZ S (E.next u) (E.next v)

/-- `x` in the `n` bytes from `a`. -/
def inBytes (a : Word) (n : Nat) (x : Word) : Prop := (x - a).toNat < n

/-- The bytes the Linux kernel may read for the system call at `u` (RV64 numbers, `a7`):
    - none for `read` (63, writes only), `exit` (93), `exit_group` (94), `set_tid_address` (96),
      `set_robust_list` (99), `brk` (214), `munmap` (215), `mmap` (222), `mprotect` (226),
      `getrandom` (278, writes only);
    - `write` (64): the buffer `[a1, a1 + a2)`;
    - `readlinkat` (78) and `newfstatat` (79): the path at `a1`, at most `PATH_MAX` = 4096 bytes;
    - `prlimit64` (261): the new limit, 16 bytes at `a2`;
    - any other call: the whole memory. -/
def linuxFoot (u : NoCompiler.State) (x : Word) : Prop :=
  match (u.reg 17).toNat with
  | 63 | 93 | 94 | 96 | 99 | 214 | 215 | 222 | 226 | 278 => False
  | 64 => inBytes (u.reg 11) (u.reg 12).toNat x
  | 78 | 79 => inBytes (u.reg 11) 4096 x
  | 261 => inBytes (u.reg 12) 16 x
  | _ => True

/-- No halfword of the region `D` fetches as `ecall`. -/
def noEcall (fetch : Word → Option (Width × BitVec 32)) (pc : Word) : Bool :=
  fetch pc != some (.ordinary, 0x00000073)

section
variable (E : SysEnv) (imgL imgR : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- **H-sysmiss** (residual): at a reached running `ecall`, the call's footprint misses `Z`. -/
def SysMissHyp (foot : NoCompiler.State → Word → Prop) (Z : Word → Prop) : Prop :=
  ∀ l, ReachedM E imgL P s0 l → imgL.fetch l.integer.pc = some (.ordinary, 0x00000073) →
    live l → ∀ x, foot l.integer x → ¬ Z x

variable {E imgL imgR P s0}

/-- **H-sys from environment locality**, H-sysmiss, no `ecall` in the region and the images
    fetching the same outside it. -/
theorem sysHyp_of_local {foot : NoCompiler.State → Word → Prop} {Z : Word → Prop} {D : Dom}
    (hloc : EnvLocal E foot) (hmiss : SysMissHyp E imgL P s0 foot Z)
    (hno : ∀ pc, D.mem pc → noEcall imgL.fetch pc = true)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc) :
    SysHypM E imgL imgR P s0 Z := by
  intro l r l' reach hf ag st
  rcases st with sm | ⟨_, hl, rfl⟩
  · exact absurd hf sm.notSyscall
  · have hD : ¬ D.mem l.integer.pc := fun hD => by
      have := hno _ hD
      simp [noEcall, hf] at this
    obtain ⟨agz, hfp⟩ := agm_iff.mp ag
    refine ⟨{r with integer := E.next r.integer}, .inr ⟨?_, ?_, rfl⟩, ?_⟩
    · rw [← agm_pc ag, ← hfetch _ hD]; exact hf
    · rw [← agm_exit ag]; exact hl
    · exact agm_iff.mpr ⟨hloc Z _ _ agz (hmiss l reach hf hl), hfp⟩

end

end NoCompiler.Rel.ReplaceMixed
