import NoCompiler.Rel.Replacement.Mixed.Entry

/-!
Discharging **H-sys** of the table-free mixed replacement (docs/implementation/replacement-notes.md §7, §16).

H-sys (`SysHypM`) asks that at a reached `ecall` the environment answers two states equal but for
memory in `Z` (the replaced bytes) with states equal but for memory in `Z`. It splits into
- an **environment assumption**, independent of the program (`EnvLocal E foot`): the answer
  depends on the registers, the trace and the memory in the call's read footprint `foot` only.
  For any set `S`: two states equal outside `S`, whose footprint misses `S`, are answered with
  states equal outside `S` (the kernel's writes go to the same addresses with the same values).
  `linuxFoot` gives the footprint of the Linux system calls person makes (by `a7`); any other
  call's footprint is the whole memory, so locality says nothing about it.
- a property of the **original's run** (**H-sysmiss**, input contract, `SysMissHyp`): the footprint of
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

/-- **Environment locality** (environment assumption): for a footprint `foot` (the bytes the
    kernel may read for the call at a state), states equal outside any `S` that the footprint
    misses are answered with states equal outside `S`. **The environment's answer depends only on
    the registers, the trace and the memory the call reads.** -/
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

/-- **H-sysmiss** (input contract): at a reached running `ecall`, the call's footprint misses
    `Z`. **No system call of the original program reads the replaced function's code.** -/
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

/-! ## Environment locality is satisfiable: a kernel that performs writes

`writeEnv` answers `write` by writing the whole buffer (at most `maxRW` bytes), `read` with an
error, `exit`/`exit_group` by exiting, and every other call with `-ENOSYS`. It agrees with `Sys`
(`SysEnv.valid`) and is local for `linuxFoot` (`writeEnv_local`), so `EnvLocal E linuxFoot` does
not make a theorem vacuous. -/

/-- Two integer states equal but for memory in `S`, by components. -/
theorem agz_iff {S : Word → Prop} {u v : NoCompiler.State} :
    AgZ S u v ↔ u.regs = v.regs ∧ u.pc = v.pc ∧ u.trace = v.trace ∧ u.exit = v.exit ∧
      ∀ x, ¬ S x → u.mem x = v.mem x := by
  constructor
  · intro ag
    have ha := ag.aux
    simp only [RV64.Lower.view, Prod.mk.injEq] at ha
    refine ⟨funext fun r => ?_, ag.pc, ha.2.1, ha.2.2, fun x h => ag.mem x h⟩
    by_cases h0 : r = 0
    · subst h0; exact ha.1
    · have := ag.reg (some r) rfl
      simp only [RV64.Lower.view, Option.elim] at this
      simpa [State.reg, h0] using this
  · rintro ⟨hr, hp, ht, he, hm⟩
    refine ⟨fun r _ => ?_, fun _ _ => rfl, hm, hp, ?_⟩
    · cases r <;> simp [RV64.Lower.view, State.reg, hr]
    · simp [RV64.Lower.view, hr, ht, he]

theorem readBytes_congr {m m' : Word → Byte} : ∀ {a : Word} {n : Nat},
    (∀ k, k < n → m (a + BitVec.ofNat 64 k) = m' (a + BitVec.ofNat 64 k)) →
    readBytes m a n = readBytes m' a n
  | _, 0, _ => rfl
  | a, n + 1, h => by
    simp only [readBytes, List.cons.injEq]
    refine ⟨by simpa using h 0 (by omega), readBytes_congr fun k hk => ?_⟩
    have := h (k + 1) (by omega)
    rwa [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

/-- The bytes `write` sends. -/
def wlen (u : NoCompiler.State) : Nat := min (u.reg Reg.a2).toNat maxRW

/-- The answer of `writeEnv`. -/
def writeNext (u : NoCompiler.State) : NoCompiler.State :=
  if u.reg Reg.a7 = sysWrite then
    (u.sysRet (BitVec.ofNat 64 (wlen u))).emit
      (.write (u.reg Reg.a0 &&& 0xffffffff#64) (readBytes u.mem (u.reg Reg.a1) (wlen u)))
  else if u.reg Reg.a7 = sysRead then u.sysRet (-(BitVec.ofNat 64 1))
  else if u.reg Reg.a7 = sysExit ∨ u.reg Reg.a7 = sysExitGroup then
    (u.halt (u.reg Reg.a0)).emit (.exit (u.reg Reg.a0))
  else u.sysRet (-(BitVec.ofNat 64 38))

theorem sys_a7 {u t : NoCompiler.State} (h : Sys u t) :
    u.reg Reg.a7 = sysWrite ∨ u.reg Reg.a7 = sysRead ∨ u.reg Reg.a7 = sysExit ∨
      u.reg Reg.a7 = sysExitGroup := by
  cases h with
  | writeOk _ h => exact .inl h
  | writeErr _ h => exact .inl h
  | readOk _ h => exact .inr (.inl h)
  | readErr _ h => exact .inr (.inl h)
  | exit h => rcases h with h | h <;> simp [h]

/-- The kernel that performs writes. -/
def writeEnv : SysEnv where
  next := writeNext
  valid u := by
    rintro ⟨t, ht⟩
    unfold writeNext
    by_cases hw : u.reg Reg.a7 = sysWrite
    · rw [if_pos hw]
      refine Sys.writeOk _ hw (Nat.min_le_left _ _) (Nat.min_le_right _ _) fun h => ?_
      simp only [wlen, maxRW]; omega
    · rw [if_neg hw]
      by_cases hr : u.reg Reg.a7 = sysRead
      · rw [if_pos hr]; exact Sys.readErr 1 hr (Nat.le_refl _) (by decide)
      · rw [if_neg hr]
        by_cases he : u.reg Reg.a7 = sysExit ∨ u.reg Reg.a7 = sysExitGroup
        · rw [if_pos he]; exact Sys.exit he
        · exfalso
          rcases sys_a7 ht with h | h | h | h
          · exact hw h
          · exact hr h
          · exact he (.inl h)
          · exact he (.inr h)

/-- **`writeEnv` is local for `linuxFoot`.** -/
theorem writeEnv_local : EnvLocal writeEnv linuxFoot := by
  intro S u v ag hf
  obtain ⟨hr, hp, ht, he, hm⟩ := agz_iff.mp ag
  have hreg : ∀ r, u.reg r = v.reg r := fun r => by simp [State.reg, hr]
  show AgZ S (writeNext u) (writeNext v)
  unfold writeNext
  simp only [← hreg]
  have h0 : Reg.a0 ≠ 0 := by decide
  have hst : ∀ (w : Word), AgZ S (u.sysRet w) (v.sysRet w) := fun w => by
    refine agz_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [State.sysRet, State.setReg, State.setPc, h0, hr, hp, ht, he] <;> exact hm
  by_cases hw : u.reg Reg.a7 = sysWrite
  · simp only [if_pos hw]
    have hb : readBytes u.mem (u.reg Reg.a1) (wlen u) = readBytes v.mem (u.reg Reg.a1) (wlen u) := by
      apply readBytes_congr
      intro k hk
      apply hm
      apply hf
      have h64 : (u.reg 17).toNat = 64 := by
        have : u.reg Reg.a7 = 64 := hw
        rw [show (17 : Reg) = Reg.a7 from rfl, this]; rfl
      simp only [linuxFoot, h64, inBytes]
      have : wlen u ≤ (u.reg Reg.a2).toNat := Nat.min_le_left _ _
      have hk' : k < 2 ^ 64 := by simp only [wlen, maxRW] at hk; omega
      rw [show u.reg Reg.a1 + BitVec.ofNat 64 k - u.reg Reg.a1 = BitVec.ofNat 64 k by bv_omega]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk']
      exact Nat.lt_of_lt_of_le hk this
    have hwl : wlen u = wlen v := by simp [wlen, hreg]
    rw [← hwl, hb]
    obtain ⟨a, b, c, d, e⟩ := agz_iff.mp (hst (BitVec.ofNat 64 (wlen u)))
    exact agz_iff.mpr ⟨a, b, by simp [State.emit, State.sysRet, State.setReg, State.setPc, h0, ht], d, e⟩
  · simp only [if_neg hw]
    by_cases hrd : u.reg Reg.a7 = sysRead
    · simp only [if_pos hrd]; exact hst _
    · simp only [if_neg hrd]
      split
      · refine agz_iff.mpr ⟨hr, hp, ?_, ?_, hm⟩ <;> simp [State.emit, State.halt, ht]
      · exact hst _

end NoCompiler.Rel.ReplaceMixed
