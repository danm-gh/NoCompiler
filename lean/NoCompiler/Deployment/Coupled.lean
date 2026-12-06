import NoCompiler.Deployment.LinuxRV64

/-!
# Coupled Linux `execve` handoffs (L4, plan v4 P0-8; RV64 static `ET_EXEC` first)

Two processes, the original ELF and the candidate, started by `execve` from **coupled** inputs:
the same argument and environment strings, the same `AT_RANDOM` bytes, the same register file and
the same layout choice (stack bounds, `sp`, string area, random area, slack bytes, extra mappings),
and auxiliary vectors with the same tags in the same order whose values may differ only at the
tags the ELF itself determines (`AT_PHDR`, `AT_PHNUM`, `AT_ENTRY`). This is the equal-layout scope:
no claim is made over all ASLR choices.

`coupled_initial`: the two initial RV64 states have equal registers, start at their ELF's entry,
and their memories agree at every address where the two ELF images agree (in particular outside
both images, and on unchanged code and data), except the value words of the auxiliary entries
whose values differ (`AuxValueWord`). The loader-built memory is `Linux.memory`: the ELF bytes
over the initial stack and the platform mappings (Deployment/Linux.lean).
-/
namespace NoCompiler.Deployment.Linux
open NoCompiler

/-- Auxiliary-vector tags whose values the ELF determines (`requiredAux`): `AT_PHDR`, `AT_PHNUM`,
    `AT_ENTRY`. Only these may differ between coupled handoffs. -/
def elfTags : List Word := [3, 5, 9]

/-- Coupled inputs and layouts (ISA-free part of `Coupled`). -/
structure LayoutCoupled (inL inR : Input) (lL lR : Layout) : Prop where
  input : inL = inR
  stackLo : lL.stackLo = lR.stackLo
  stackHi : lL.stackHi = lR.stackHi
  sp : lL.sp = lR.sp
  strings : lL.strings = lR.strings
  random : lL.random = lR.random
  slack : lL.slack = lR.slack
  mappings : lL.mappings = lR.mappings
  auxTags : lL.auxiliary.map Prod.fst = lR.auxiliary.map Prod.fst
  auxValues : ∀ j, j < lL.auxiliary.length →
    lL.auxiliary[j]?.map Prod.snd ≠ lR.auxiliary[j]?.map Prod.snd →
      (lL.auxiliary[j]?.map Prod.fst).any (· ∈ elfTags)

/-- Coupled inputs and layout choices of two RV64 handoffs: also the same register file. -/
structure Coupled (inL inR : Input) (cL cR : LinuxRV64.Choice) : Prop
    extends LayoutCoupled inL inR cL.toLayout cR.toLayout where
  registers : cL.registers = cR.registers

/-- The words above `argc` before the auxiliary vector: argv, NULL, envp, NULL. -/
def vecPrefix (input : Input) (layout : Layout) : List Byte :=
  let (argv, envStart) := stringAddresses layout.strings input.argv
  let (envp, _) := stringAddresses envStart input.envp
  argv.flatMap wordBytes ++ wordBytes 0 ++ envp.flatMap wordBytes ++ wordBytes 0

def auxBytes (layout : Layout) : List Byte :=
  (auxEntries layout).flatMap fun p => wordBytes p.1 ++ wordBytes p.2

theorem vectors_eq (input : Input) (layout : Layout) :
    vectors input layout = vecPrefix input layout ++ auxBytes layout := by
  simp only [vectors, vecPrefix, auxBytes, List.append_assoc]

/-- The address of the auxiliary vector (its first tag word). -/
def auxBase (input : Input) (layout : Layout) : Word :=
  layout.sp + 8 + BitVec.ofNat 64 (vecPrefix input layout).length

/-- `x` is a byte of the value word of an auxiliary entry whose value differs between the two
    layouts (with the left layout's addresses: coupled layouts have the same). -/
def AuxValueWord (input : Input) (lL lR : Layout) (x : Word) : Prop :=
  ∃ j r, r < 8 ∧ (auxEntries lL)[j]?.map Prod.snd ≠ (auxEntries lR)[j]?.map Prod.snd ∧
    x = auxBase input lL + BitVec.ofNat 64 (16 * j + 8 + r)

/-! ## Pointwise congruence of the stack writes -/

theorem writeBytes_congr {m₁ m₂ : Word → Byte} {x : Word} :
    ∀ {a : Word} {l₁ l₂ : List Byte}, l₁.length = l₂.length →
      (∀ i, i < l₁.length → a + BitVec.ofNat 64 i = x → l₁[i]? = l₂[i]?) → m₁ x = m₂ x →
      writeBytes m₁ a l₁ x = writeBytes m₂ a l₂ x
  | _, [], [], _, _, hm => hm
  | a, b₁ :: t₁, b₂ :: t₂, hl, hi, hm => by
    simp only [writeBytes]
    by_cases hx : x = a
    · subst hx
      simp only [↓reduceIte]
      have := hi 0 (by simp) (by simp)
      simpa using this
    · simp only [hx, ↓reduceIte]
      refine writeBytes_congr (by simpa using hl) (fun i hi' he => ?_) hm
      have := hi (i + 1) (by simp; omega) (by
        rw [← he, BitVec.add_assoc]; congr 1
        rw [show (1 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm])
      simpa using this

theorem writeLE_congr {m₁ m₂ : Word → Byte} {x : Word} (a : Word) (v n : Nat) (hm : m₁ x = m₂ x) :
    writeLE m₁ a v n x = writeLE m₂ a v n x := by
  induction n generalizing a v with
  | zero => exact hm
  | succ n ih =>
    simp only [Shared.writeLE]
    split
    · rfl
    · exact ih _ _

/-! ## The auxiliary bytes, 16 per entry -/

theorem flatMap16_getElem? {α} (f : α → List Byte) (hf : ∀ p, (f p).length = 16) :
    ∀ (l : List α) (k : Nat), (l.flatMap f)[k]? = (l[k / 16]?).bind fun p => (f p)[k % 16]?
  | [], k => by simp
  | p :: l, k => by
    rw [List.flatMap_cons]
    by_cases hk : k < 16
    · rw [List.getElem?_append_left (by rw [hf]; exact hk)]
      simp [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
    · rw [List.getElem?_append_right (by rw [hf]; omega), hf, flatMap16_getElem? f hf l]
      have e1 : (k - 16) / 16 = k / 16 - 1 := by omega
      have e2 : (k - 16) % 16 = k % 16 := by omega
      rw [e1, e2]
      obtain ⟨q, hq⟩ : ∃ q, k / 16 = q + 1 := ⟨k / 16 - 1, by omega⟩
      simp [hq]

theorem wordBytes_length (w : Word) : (wordBytes w).length = 8 := by simp [wordBytes]

theorem entryBytes_length (p : Word × Word) : (wordBytes p.1 ++ wordBytes p.2).length = 16 := by
  simp [wordBytes_length]

theorem flatMap16_length {α} (f : α → List Byte) (hf : ∀ p, (f p).length = 16) :
    ∀ l : List α, (l.flatMap f).length = 16 * l.length
  | [] => by simp
  | p :: l => by rw [List.flatMap_cons, List.length_append, hf, flatMap16_length f hf l]; simp; omega

theorem auxBytes_length {lL lR : Layout} (h : lL.auxiliary.map Prod.fst = lR.auxiliary.map Prod.fst) :
    (auxBytes lL).length = (auxBytes lR).length := by
  have hl : lL.auxiliary.length = lR.auxiliary.length := by
    simpa using congrArg List.length h
  simp only [auxBytes, flatMap16_length _ entryBytes_length, auxEntries, List.length_append, hl]

/-- Where coupled auxiliary bytes differ, the byte is in the value word of an entry whose value
    differs. -/
theorem auxBytes_diff {lL lR : Layout} (h : lL.auxiliary.map Prod.fst = lR.auxiliary.map Prod.fst)
    {k : Nat} (hk : (auxBytes lL)[k]? ≠ (auxBytes lR)[k]?) :
    8 ≤ k % 16 ∧ (auxEntries lL)[k / 16]?.map Prod.snd ≠ (auxEntries lR)[k / 16]?.map Prod.snd := by
  have tags : (auxEntries lL).map Prod.fst = (auxEntries lR).map Prod.fst := by
    simp [auxEntries, h]
  simp only [auxBytes, flatMap16_getElem? _ entryBytes_length] at hk
  have tagAt : ((auxEntries lL)[k / 16]?).map Prod.fst = ((auxEntries lR)[k / 16]?).map Prod.fst := by
    rw [← List.getElem?_map, ← List.getElem?_map, tags]
  cases eL : (auxEntries lL)[k / 16]? <;> cases eR : (auxEntries lR)[k / 16]? <;>
    simp_all
  rename_i pL pR
  obtain ⟨tL, vL⟩ := pL
  obtain ⟨tR, vR⟩ := pR
  simp only at tagAt
  subst tagAt
  by_cases hr : k % 16 < 8
  · exfalso; apply hk
    rw [List.getElem?_append_left (by rw [wordBytes_length]; exact hr),
      List.getElem?_append_left (by rw [wordBytes_length]; exact hr)]
  · refine ⟨by omega, fun hv => hk ?_⟩
    subst hv; rfl

/-! ## The coupled initial memory -/

theorem vecPrefix_congr {input : Input} {lL lR : Layout} (hs : lL.strings = lR.strings) :
    vecPrefix input lL = vecPrefix input lR := by
  simp [vecPrefix, hs]

/-- The stack bytes of coupled handoffs agree except in differing auxiliary value words. -/
theorem stackMemory_coupled {input : Input} {lL lR : Layout}
    (hsp : lL.sp = lR.sp) (hs : lL.strings = lR.strings) (hr : lL.random = lR.random)
    (hk : lL.slack = lR.slack) (ht : lL.auxiliary.map Prod.fst = lR.auxiliary.map Prod.fst)
    {x : Word} (hx : ¬ AuxValueWord input lL lR x) :
    stackMemory input lL x = stackMemory input lR x := by
  simp only [stackMemory]
  rw [hsp]
  apply writeLE_congr
  rw [vectors_eq, vectors_eq, ← vecPrefix_congr hs, ← hsp]
  apply writeBytes_congr
  · simp [auxBytes_length ht]
  · intro i _ he
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_ge i (vecPrefix input lL).length with hlt | hp
    · exact hne (by rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt])
    rw [List.getElem?_append_right hp, List.getElem?_append_right hp] at hne
    obtain ⟨h8, hv⟩ := auxBytes_diff ht hne
    apply hx
    refine ⟨(i - (vecPrefix input lL).length) / 16,
      (i - (vecPrefix input lL).length) % 16 - 8, by omega, hv, ?_⟩
    have e : i = (vecPrefix input lL).length + (16 * ((i - (vecPrefix input lL).length) / 16) + 8 +
        ((i - (vecPrefix input lL).length) % 16 - 8)) := by omega
    rw [← he, auxBase, BitVec.add_assoc (lL.sp + 8), ← BitVec.ofNat_add, ← e]
  · rw [hr, hk, hs]

/-- **Coupled handoffs start in agreeing memories**: equal wherever the two ELF images give the
    same byte (outside both, or unchanged), except the value words of differing auxv entries. -/
theorem memory_coupled {elfL elfR : Elf} {inL inR : Input} {lL lR : Layout}
    (h : LayoutCoupled inL inR lL lR) {x : Word} (hb : elfL.byte x = elfR.byte x)
    (hx : ¬ AuxValueWord inL lL lR x) :
    memory elfL inL lL x = memory elfR inR lR x := by
  simp only [memory, Elf.overlay, hb]
  congr 1
  rw [← h.input]
  simp only [initialBacking, stackContains, Layout.backing, Layout.mappingAt, h.stackLo, h.stackHi,
    h.mappings, h.slack]
  by_cases hc : decide (lR.stackLo ≤ x.toNat ∧ x.toNat < lR.stackHi) = true <;>
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
  exact stackMemory_coupled h.sp h.strings h.random h.slack h.auxTags hx

/-- **L4 entry (RV64)**: two `execve` handoffs from coupled inputs start with equal registers, at
    their ELF's entry, with memories that agree wherever the ELF images agree, except the value
    words of the ELF-determined auxv entries (`AT_PHDR`, `AT_PHNUM`, `AT_ENTRY`) that differ. -/
theorem coupled_initial {elfL elfR : Elf} {inL inR : Input} {cL cR : LinuxRV64.Choice}
    (h : Coupled inL inR cL cR) :
    (LinuxRV64.initial elfL inL cL).regs = (LinuxRV64.initial elfR inR cR).regs ∧
    (LinuxRV64.initial elfL inL cL).pc = elfL.entry ∧
    (LinuxRV64.initial elfR inR cR).pc = elfR.entry ∧
    ∀ x, elfL.byte x = elfR.byte x → ¬ AuxValueWord inL cL.toLayout cR.toLayout x →
      (LinuxRV64.initial elfL inL cL).mem x = (LinuxRV64.initial elfR inR cR).mem x := by
  refine ⟨?_, rfl, rfl, fun x hb hx => memory_coupled h.toLayoutCoupled hb hx⟩
  simp only [LinuxRV64.initial, h.registers, h.sp]

/-- An auxv value word that differs is one of the ELF-determined tags. -/
theorem auxValueWord_tag {inL inR : Input} {lL lR : Layout} (h : LayoutCoupled inL inR lL lR)
    {x : Word} (hx : AuxValueWord inL lL lR x) :
    ∃ (j : Nat) (t : Word), (auxEntries lL)[j]?.map Prod.fst = some t ∧ t ∈ elfTags := by
  obtain ⟨j, r, _, hv, _⟩ := hx
  have hl : lL.auxiliary.length = lR.auxiliary.length := by
    simpa using congrArg List.length h.auxTags
  simp only [auxEntries] at hv ⊢
  by_cases hj : j < lL.auxiliary.length
  · have hv' : lL.auxiliary[j]?.map Prod.snd ≠ lR.auxiliary[j]?.map Prod.snd := by
      rwa [List.getElem?_append_left hj, List.getElem?_append_left (by omega)] at hv
    have t := h.auxValues j hj hv'
    rw [List.getElem?_eq_getElem hj] at t
    refine ⟨j, lL.auxiliary[j].1, ?_, by simpa using t⟩
    rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]; rfl
  · exfalso; apply hv
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl]

end NoCompiler.Deployment.Linux
