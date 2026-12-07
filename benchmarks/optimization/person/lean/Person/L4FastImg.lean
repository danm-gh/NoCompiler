import Person.Orig
import Person.RqFastL4Defs

/-!
# person L4, fast candidate: the files and images

person-orig with requant's 140 bytes at `0x8dbf4` (file offset `0x7cbf4`) replaced by the fast
candidate padded to 140 bytes (`examples/rel/requant_fast_pad.s`: the 76-byte candidate and 16
`nop`s after its `ret`). The original's side (the file's tree, its image, its segments) is
`Person.Orig`'s; here the candidate's bytes, image and the facts that relate the two, as
there.
-/

set_option maxRecDepth 100000

namespace Person.L4Fast
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open Person.Orig (origTree bytesL bytesL_size elfL segs textSeg fo imgL getL fetchL seg_text
  page_eq byteL imgL_size patch_ok)
open Person.RqFastL4 (codeL codeR fnL fnR)

/-- The candidate's 140 bytes: `codeR`'s words, little-endian. -/
def candBytes : List UInt8 :=
  codeR.words.toList.flatMap fun w =>
    [UInt8.ofNat w.toNat, UInt8.ofNat (w.toNat / 256), UInt8.ofNat (w.toNat / 65536),
      UInt8.ofNat (w.toNat / 16777216)]

theorem candBytes_length : candBytes.length = 140 := by decide

noncomputable def elfR : Elf := patchElf elfL fo candBytes

noncomputable def imgR : RV64Mixed.Image := textImage elfR.bytes 0x8341c 0x7241c 0x5974c

/-- Byte `j` of the candidate's text. -/
noncomputable def getR (j : Nat) : Option Byte :=
  if j < 0x5974c then
    (if fo ≤ 0x7241c + j ∧ 0x7241c + j < fo + 140 then candBytes[0x7241c + j - fo]?
     else if 0x7241c + j < 1000336 then getP 17 origTree (0x7241c + j) else none).map toByte
  else none

theorem hs : fo + candBytes.length ≤ elfL.bytes.size := by
  rw [candBytes_length]; show _ ≤ bytesL.size; rw [bytesL_size]; decide

theorem imgR_get : (fun j => imgR.bytes[j]?) = getR := by
  funext j
  simp only [imgR, textImage_get, elfR, patchElf]
  rw [patch_get hs, candBytes_length]
  simp only [elfL, bytesL, treeBytes_get, Person.Orig.origSize_eq, getR]

theorem fetchR : imgR.fetch = fetchG getR 0x8341c := by
  rw [fetch_eq_fetchG, imgR_get]; rfl

theorem bindL : bindB imgL codeL = true := by
  rw [bindB_eq, fetchL]; decide +kernel

theorem bindR : bindB imgR codeR = true := by
  rw [bindB_eq, fetchR]; decide +kernel

theorem region_eq : Person.RqFastL4.fnL.domIn (Typed.Prog.env [] []) = [(0x8dbf4, 140)] := by
  decide +kernel

theorem region_mem (pc : Word) :
    (regionDL fnL []).mem pc ↔ (pc - 0x8dbf4).toNat < 140 := by
  rw [show regionDL fnL [] = [(0x8dbf4, 140)] from region_eq]; simp [Shared.Dom.mem]

/-- The fetch that straddles the region's start. -/
theorem fetch_before : fetchG getL 0x8341c 0x8dbf2 = fetchG getR 0x8341c 0x8dbf2 := by
  decide +kernel

theorem getL_getR {j : Nat} (h : ¬ (0xa7d8 ≤ j ∧ j < 0xa864)) : getL j = getR j := by
  unfold getL getR
  rw [if_neg (show ¬ (fo ≤ 0x7241c + j ∧ 0x7241c + j < fo + 140) by simp only [fo]; omega)]

/-- **The two images fetch the same outside the region.** -/
theorem hfetch (pc : Word) (h : ¬ (regionDL fnL []).mem pc) : imgL.fetch pc = imgR.fetch pc := by
  rw [region_mem] at h
  rw [fetchL, fetchR]
  by_cases he : pc = 0x8dbf2
  · subst he; exact fetch_before
  by_cases ha : aligned pc 2
  · apply fetchG_congr
    intro k hk
    apply getL_getR
    simp only [aligned] at ha
    intro ⟨h1, h2⟩
    have hb : ((pc - 0x8341c).toNat) + k < 0xa864 := h2
    apply h
    bv_omega
  · simp [fetchG, ha]

theorem bytesR_size : elfR.bytes.size = 1000336 := by
  show (bytesL.data.toList.take fo ++ candBytes ++ bytesL.data.toList.drop (fo + candBytes.length)).toArray.size = _
  have := bytesL_size
  have hl : bytesL.data.toList.length = bytesL.size :=
    (by simp : bytesL.data.toList.length = bytesL.data.size).trans rfl
  simp only [List.size_toArray, List.length_append, List.length_take, List.length_drop, hl, this,
    candBytes_length]
  decide

theorem seg_textR (x : Word) (h1 : 0x8341c ≤ x.toNat) (h2 : x.toNat < 0x8341c + 0x5974c) :
    elfR.segmentAt x = some textSeg := by
  have h := seg_text x h1 h2
  unfold Elf.segmentAt at h ⊢
  rw [show elfL.segments = segs from rfl, page_eq] at h
  rw [show elfR.segments = segs from rfl, show elfR.page = linux4K from rfl]
  exact h

theorem byteR (i : Nat) (hi : i < 0x5974c) :
    elfR.byte (0x8341c + BitVec.ofNat 64 i) =
      (textImage elfR.bytes 0x8341c 0x7241c 0x5974c).bytes[i]? :=
  textImage_byte (elf := elfR) (base := 0x8341c) (off := 0x7241c) (n := 0x5974c) (s := textSeg)
    (fun x h1 h2 => seg_textR x h1 h2) rfl (by decide)
    (by rw [show elfR.page = linux4K from rfl]; decide) (by rw [show elfR.page = linux4K from rfl]; decide)
    (by decide) (by rw [bytesR_size]; decide) hi

theorem imgR_size : imgR.bytes.size = 0x5974c :=
  textImage_size _ _ _ _ (by rw [bytesR_size]; decide)

/-- The replaced code bytes. -/
abbrev Z (x : Word) : Prop := inRegion 0x8dbf4 0x8dc80 x.toNat = true

theorem entry_eq : elfL.entry = elfR.entry := rfl

theorem same_bytes (x : Word) (hx : ¬ Z x) : elfL.byte x = elfR.byte x := by
  refine byte_patch (candBytes_length ▸ patch_ok) hs x ?_
  rw [candBytes_length]
  intro h; apply hx
  simp only [Z, inRegion, decide_eq_true_eq]; omega

theorem noFp_ok : noFpR fnR = true := by decide +kernel

/-! Negatives -/

/-- The candidate's image does not hold the original's words. -/
example : bindB imgR codeL = false := by
  rw [bindB_eq, fetchR]; decide +kernel

/-- The original's image does not hold the candidate's words. -/
example : bindB imgL codeR = false := by
  rw [bindB_eq, fetchL]; decide +kernel

/-- Inside the region the two images fetch differently (`hfetch` holds only outside it): the
    first words agree (`max a3, a2, zero`), the second do not (`sllw` vs `lui`). -/
example : fetchG getL 0x8341c 0x8dbf8 ≠ fetchG getR 0x8341c 0x8dbf8 := by decide +kernel

end Person.L4Fast
