import Unzip.Prog.Table

/-!
# The context certificate of unzip's `.text`

`T` is the table (`gen/ctx.py`): rows (`tree`), the declared targets of the dynamic jumps
(`jtTree`), the declared exits (`exits`: returns into libc), and the region entries: crc32's
first instruction (the `cbz` whose target differs), the pc after `bl get_crc_table`, and the
bitfield moves whose destination may differ (`bfEntries`, one instruction each). At a pc
without a row x9 and x10 may differ (at a bitfield entry: what `bfMask` says). `cWL`/`cWR` are
the two programs' instructions in `.text`, read from the segments.
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Shared NoCompiler.Rel.Replace

def T : SegTable L Nat where
  t := tree
  g := 4
  dec := dec
  dflt := fun q => dec ((bfMask.lookup q).getD x9x10)
  entry := fun q => q == 0x21cb0c#64 || q == 0x21cb30#64 || bfEntries.contains q
  domL := inText
  domR := inText
  ret := fun q => exits.contains q
  out := dec x9x10
  jt := jtTree.find
  ar := fun x => match x with | .running => 1 | .value _ => 1 | _ => 0

/-- The instruction of the original (`cWL`) and of the patched program (`cWR`) at a pc of `.text`
    from `main` on. -/
def cWL (p : Word) : Option Arm64.Instr :=
  match tree.find 4 p with
  | some (s, _) => s.codeL p
  | none => none

def cWR (p : Word) : Option Arm64.Instr :=
  match tree.find 4 p with
  | some (s, _) => s.codeR p
  | none => none

/-- Known values the rows prove (`Ctx.Cert.kvIn`): at crc32's entry x30 is one of the five return
    sites, set by the `bl` before it. -/
def kvInF (q : Word) : List (NoCompiler.A64.Lower.Slot × List Word) :=
  if q = 0x21cb0c#64 then [(.gpr 30#5, returnSites)] else []

/-- The context certificate: the table's, with the known return address at crc32's entry
    (`kvIn`) and the `adrp` pages known at the pcs after them (`kv`, `kvTree`).
    (`SegTable` has neither; `segOkC` is `SegTable.segOk` for this certificate.) -/
def C : Ctx.Cert L := { T.cert with kvIn := kvInF, kv := kvTree.find }

/-- Where the region proofs and the environment start (crc32's return sites, the re-entry
    points, the pc after crc32's first instruction, `main`, the pc after each bitfield move):
    no known values there. -/
def kvNilAt : List Word := returnSites ++ reentry ++ [0x21cb10#64, 0x21b404#64] ++ bfEntries.map (· + 4#64)

theorem kvNil_ok : kvNilAt.all (fun q => (kvTree.find q).isEmpty) = true := by decide +kernel

theorem kv_nil_of {q : Word} (h : q ∈ kvNilAt) : C.kv q = [] := by
  have := List.all_eq_true.mp kvNil_ok q h
  exact List.isEmpty_iff.mp this

theorem kv_ret {q : Word} (h : q ∈ returnSites) : C.kv q = [] :=
  kv_nil_of (by simp [kvNilAt, h])
theorem kv_reentry {q : Word} (h : q ∈ reentry) : C.kv q = [] :=
  kv_nil_of (by simp [kvNilAt, h])
theorem kv_cb10 : C.kv 0x21cb10#64 = [] := kv_nil_of (by simp [kvNilAt])
theorem kv_main : C.kv 0x21b404#64 = [] := kv_nil_of (by simp [kvNilAt])
theorem kv_bf {e : Word} (h : e ∈ bfEntries) : C.kv (e + 4#64) = [] :=
  kv_nil_of (by simp only [kvNilAt, List.mem_append, List.mem_map]; exact .inr ⟨e, h, rfl⟩)

/-- `SegTable.segOk` for `C`. -/
def segOkC (s : Seg L Nat) : Bool :=
  (List.range s.n).all fun i =>
    (s.rows.get i).isNone || Ctx.rowOk C s.codeL s.codeR regs (s.base + BitVec.ofNat 64 (4 * i))

/-- `SegTable.rowsOk_of_segsB` for `C` (the same proof). -/
theorem rowsOk_of_segsC
    (hseg : T.t.All fun s => 4 * s.n < 2 ^ 64 ∧ segOkC s = true ∧ T.codeOk cWL cWR s = true) :
    Ctx.RowsOk C cWL cWR regs := by
  intro p hp
  change (T.row p).isSome = true at hp
  simp only [Option.isSome_iff_exists] at hp
  obtain ⟨r, hr⟩ := hp
  unfold SegTable.row at hr
  split at hr
  · rename_i s i hf
    obtain ⟨⟨hf0, hs, hc⟩, hi⟩ := STree.find_some hseg hf
    obtain ⟨hoff, hin⟩ := Seg.idx_some hi
    have hpe : p = s.base + BitVec.ofNat 64 (4 * i) := by
      have hlt : 4 * i < 2 ^ 64 := by omega
      have e : p - s.base = BitVec.ofNat 64 (4 * i) := by
        apply BitVec.eq_of_toNat_eq
        rw [hoff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rfl
      rw [← e, BitVec.add_comm, BitVec.sub_add_cancel]
    have row := List.all_eq_true.mp hs i (List.mem_range.mpr hin)
    rw [hr] at row
    simp only [Option.isNone_some, Bool.false_or] at row
    obtain ⟨hcl, hcr⟩ := T.codeAgrees_of hc i hin
    change cWL (s.base + BitVec.ofNat 64 (4 * i)) = s.codeL (s.base + BitVec.ofNat 64 (4 * i)) at hcl
    change cWR (s.base + BitVec.ofNat 64 (4 * i)) = s.codeR (s.base + BitVec.ofNat 64 (4 * i)) at hcr
    rw [hpe]
    unfold Ctx.rowOk at row ⊢
    rw [hcl, hcr]
    exact row
  · cases hr

theorem All.leaf' {P : Seg L Nat → Prop} : (STree.leaf : STree L Nat).All P := trivial

theorem All.node' {P : Seg L Nat → Prop} {s : Seg L Nat} {l r : STree L Nat} (h : P s)
    (hl : l.All P) (hr : r.All P) : (STree.node s l r).All P := ⟨h, hl, hr⟩

theorem All.imp {P Q : Seg L Nat → Prop} (h : ∀ s, P s → Q s) :
    ∀ {t : STree L Nat}, t.All P → t.All Q
  | .leaf, _ => trivial
  | .node _ _ _, ⟨h0, hl, hr⟩ => ⟨h _ h0, All.imp h hl, All.imp h hr⟩

end NoCompiler.Unzip.Prog
