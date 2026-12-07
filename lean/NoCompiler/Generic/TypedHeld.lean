import NoCompiler.Typed.Checker.Base

/-!
M6 (option 2): the held capabilities of the shared typed state, for the 64-bit typed checkers
(RV64 `Inv`, AArch64 `OwnOk`). Each ISA's invariant states its capability list with these
predicates — valid in memory, exclusive ones apart from the others, inside a permission, inside
a region (the stack rule differs per ISA) — and the lemmas here carry them through what both
checkers do to the list: refine it (subtyping, `capSub`), keep part of it, change the
valuation, or rewrite a capability in place with the same footprint.
-/
namespace NoCompiler.Generic.Typed
open NoCompiler.Typed

/-- Every held capability is valid in memory `m`. -/
abbrev CapsValid (T : TokEnv) (caps : List HCap) (ι : Val) (F : TokFp) (m : Word → Byte) : Prop :=
  ∀ c ∈ caps, c.cap.valid T ι F m

/-- An exclusive capability shares no byte with another one. -/
abbrev CapsSep (caps : List HCap) (ι : Val) (F : TokFp) : Prop :=
  ∀ c ∈ caps, ∀ d ∈ caps, c.id ≠ d.id → c.cap.exclusive = true →
    ∀ x, c.cap.fp ι F x → ¬ d.cap.fp ι F x

/-- Every byte of a held capability is readable, and writable when the capability is exclusive. -/
abbrev CapsPerm (caps : List HCap) (ι : Val) (F : TokFp) (rd wr : Word → Prop) : Prop :=
  ∀ c ∈ caps, ∀ x, c.cap.fp ι F x → rd x ∧ (c.cap.exclusive = true → wr x)

/-- Every byte of a held capability satisfies `Q` (e.g. outside the stack). -/
abbrev CapsIn (caps : List HCap) (ι : Val) (F : TokFp) (Q : Word → Prop) : Prop :=
  ∀ c ∈ caps, ∀ x, c.cap.fp ι F x → Q x

/-- `c'` (under `ι'`) refines `c` (under `ι`): same id and exclusivity, a smaller footprint,
    and valid whenever `c` is. -/
def CapRefines (T : TokEnv) (F : TokFp) (ι ι' : Val) (c c' : HCap) : Prop :=
  c.id = c'.id ∧ c'.cap.exclusive = c.cap.exclusive ∧
    (∀ x, c'.cap.fp ι' F x → c.cap.fp ι F x) ∧
    (∀ m, c.cap.valid T ι F m → c'.cap.valid T ι' F m)

/-- Every capability of `caps'` comes from one of `caps` with the same id and exclusivity and a
    smaller footprint (validity aside). -/
abbrev FpRefines (F : TokFp) (ι ι' : Val) (caps caps' : List HCap) : Prop :=
  ∀ c' ∈ caps', ∃ c ∈ caps, c.id = c'.id ∧ c'.cap.exclusive = c.cap.exclusive ∧
    (∀ x, c'.cap.fp ι' F x → c.cap.fp ι F x)

/-- Every capability of `caps'` refines one of `caps`. -/
abbrev Refines (T : TokEnv) (F : TokFp) (ι ι' : Val) (caps caps' : List HCap) : Prop :=
  ∀ c' ∈ caps', ∃ c ∈ caps, CapRefines T F ι ι' c c'

section
variable {T : TokEnv} {F : TokFp} {ι ι' : Val} {caps caps' : List HCap}

theorem Refines.fp (hr : Refines T F ι ι' caps caps') : FpRefines F ι ι' caps caps' :=
  fun c' hc' => let ⟨c, hc, h1, h2, h3, _⟩ := hr c' hc'; ⟨c, hc, h1, h2, h3⟩

theorem CapsValid.refine {m : Word → Byte} (h : CapsValid T caps ι F m)
    (hr : Refines T F ι ι' caps caps') : CapsValid T caps' ι' F m := by
  intro c' hc'
  obtain ⟨c, hc, -, -, -, hv⟩ := hr c' hc'
  exact hv _ (h c hc)

theorem CapsSep.refine (h : CapsSep caps ι F) (hr : FpRefines F ι ι' caps caps') :
    CapsSep caps' ι' F := by
  intro c' hc' d' hd' hne hex x hx hy
  obtain ⟨c, hc, hic, hec, hfc⟩ := hr c' hc'
  obtain ⟨d, hd, hid, -, hfd⟩ := hr d' hd'
  exact h c hc d hd (by rw [hic, hid]; exact hne) (hec ▸ hex) x (hfc x hx) (hfd x hy)

theorem CapsPerm.refine {rd wr : Word → Prop} (h : CapsPerm caps ι F rd wr)
    (hr : FpRefines F ι ι' caps caps') : CapsPerm caps' ι' F rd wr := by
  intro c' hc' x hx
  obtain ⟨c, hc, -, hec, hfc⟩ := hr c' hc'
  obtain ⟨h1, h2⟩ := h c hc x (hfc x hx)
  exact ⟨h1, fun he => h2 (hec ▸ he)⟩

theorem CapsIn.refine {Q : Word → Prop} (h : CapsIn caps ι F Q)
    (hr : FpRefines F ι ι' caps caps') : CapsIn caps' ι' F Q := by
  intro c' hc' x hx
  obtain ⟨c, hc, -, -, hfc⟩ := hr c' hc'
  exact h c hc x (hfc x hx)

/-- Each capability refines itself. -/
theorem CapRefines.rfl' (c : HCap) : CapRefines T F ι ι c c :=
  ⟨rfl, rfl, fun _ h => h, fun _ h => h⟩

/-- A sublist refines the list. -/
theorem Refines.sub (hs : ∀ c ∈ caps', c ∈ caps) : Refines T F ι ι caps caps' :=
  fun c hc => ⟨c, hs c hc, CapRefines.rfl' c⟩

/-- Capabilities that agree on their variables refine each other. -/
theorem Refines.congr (hc : ∀ c ∈ caps, (∀ x, c.cap.fp ι' F x → c.cap.fp ι F x) ∧
    ∀ m, c.cap.valid T ι F m → c.cap.valid T ι' F m) : Refines T F ι ι' caps caps :=
  fun c hm => ⟨c, hm, rfl, rfl, (hc c hm).1, (hc c hm).2⟩

end

/-- A capability rewritten in place (`upd`) with the same id, exclusivity and footprint. -/
theorem FpRefines.map {F : TokFp} {ι : Val} {caps : List HCap} {upd : HCap → HCap}
    (hu : ∀ d ∈ caps, (upd d).id = d.id ∧ (upd d).cap.exclusive = d.cap.exclusive ∧
      (∀ x, (upd d).cap.fp ι F x → d.cap.fp ι F x)) :
    FpRefines F ι ι caps (caps.map upd) := by
  intro c' hc'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc'
  obtain ⟨h1, h2, h3⟩ := hu d hd
  exact ⟨d, hd, h1.symm, h2, h3⟩

/-- The ids of a list rewritten in place stay distinct. -/
theorem nodup_map_ids {caps : List HCap} {upd : HCap → HCap}
    (hu : ∀ d ∈ caps, (upd d).id = d.id) (hn : (caps.map (·.id)).Nodup) :
    ((caps.map upd).map (·.id)).Nodup := by
  have : (caps.map upd).map (·.id) = caps.map (·.id) := by
    rw [List.map_map]; exact List.map_congr_left (fun d hd => hu d hd)
  rw [this]; exact hn

/-- A store whose bytes are all in the exclusive capability `c` keeps every other capability
    valid: they share no byte with `c`. -/
theorem CapsValid.store_apart {T : TokEnv} {F : TokFp} {ι : Val} {caps : List HCap}
    {m m' : Word → Byte} (hv : CapsValid T caps ι F m) (hsep : CapsSep caps ι F) {c : HCap}
    (hc : c ∈ caps) (hex : c.cap.exclusive = true)
    (hm : ∀ x, ¬ c.cap.fp ι F x → m' x = m x) :
    ∀ d ∈ caps, d.id ≠ c.id → d.cap.valid T ι F m' := fun d hd hne =>
  Shared.CapW.valid_congr (k := 8) (by decide) (hv d hd)
    (fun x hx => (hm x fun hcx => hsep c hc d hd (Ne.symm hne) hex x hcx hx).symm)

end NoCompiler.Generic.Typed
