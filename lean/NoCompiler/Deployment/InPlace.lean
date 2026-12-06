import NoCompiler.Deployment.Coupled
import NoCompiler.Deployment.CoupledA64

/-!
# In-place replacement (L2): two ELF files equal outside a region

`Elf.sameOutside L R lo hi` checks two parsed Linux images (`Deployment/ELF.lean`): the same page
rules, the same `PT_LOAD` segments (addresses, offsets, sizes, flags), the same entry and program
header table, and at every address of every mapped page outside `[lo, hi)` the same byte. The
check makes one pass over the file bytes behind each segment's pages; `sameOutside_sound` turns it into the statement for every
address. With coupled handoffs and equal auxiliary vectors, `coupled_inplace` says the two
initial RV64 states differ at most in the bytes of `[lo, hi)`.
-/
namespace NoCompiler.Deployment

def Segment.key (s : Segment) : Nat × Nat × Nat × Nat × Nat :=
  (s.address, s.fileOffset, s.fileSize, s.memorySize, s.flags)

theorem Segment.key_inj {s t : Segment} (h : s.key = t.key) : s = t := by
  cases s; cases t; simp only [Segment.key, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; rfl

theorem Segment.map_key_inj : ∀ {l m : List Segment}, l.map Segment.key = m.map Segment.key → l = m
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | s :: l, t :: m, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [Segment.key_inj h.1, Segment.map_key_inj h.2]

/-- Whether `a` lies in `[lo, hi)`. -/
def inRegion (lo hi a : Nat) : Bool := decide (lo ≤ a ∧ a < hi)

/-- `l` and `r` agree at each of their first `n` positions whose address (`a` onward) is outside
    `[lo, hi)`. One pass over the two lists. -/
def agreeFrom (lo hi : Nat) : List UInt8 → List UInt8 → Nat → Nat → Bool
  | _, _, _, 0 => true
  | l, r, a, n+1 => (inRegion lo hi a || l.head? == r.head?) && agreeFrom lo hi l.tail r.tail (a+1) n

theorem agreeFrom_sound {lo hi : Nat} : ∀ {n : Nat} {l r : List UInt8} {a : Nat},
    agreeFrom lo hi l r a n = true → ∀ k, k < n → inRegion lo hi (a+k) = true ∨ l[k]? = r[k]?
  | 0, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n+1, l, r, a, h, k, hk => by
    simp only [agreeFrom, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    cases k with
    | zero =>
      rcases h.1 with h1 | h1
      · exact .inl (by simpa using h1)
      · right; cases l <;> cases r <;> simp_all
    | succ k =>
      rcases agreeFrom_sound h.2 k (by omega) with h2 | h2
      · exact .inl (by rw [show a + (k+1) = a + 1 + k by omega]; exact h2)
      · right; cases l <;> cases r <;> simp_all

/-- The file offset of the first byte of `s`'s first page (`Elf.byte`). -/
def Segment.fileBase (s : Segment) (page : PageRules) : Nat :=
  s.fileOffset - s.address % page.size

/-- The two images agree outside `[lo, hi)`: page rules, segments, entry, program headers, file
    size, and the file bytes behind every address of the mapped pages. -/
def Elf.sameOutside (L R : Elf) (lo hi : Nat) : Bool :=
  L.page.size == R.page.size && L.page.userLimit == R.page.userLimit &&
  L.segments.map Segment.key == R.segments.map Segment.key &&
  L.entry == R.entry && L.phdr == R.phdr && L.phnum == R.phnum &&
  L.bytes.size == R.bytes.size &&
  L.segments.all fun s =>
    agreeFrom lo hi (L.bytes.data.toList.drop (s.fileBase L.page))
      (R.bytes.data.toList.drop (s.fileBase L.page)) (s.pageStart L.page)
      (s.pageEnd L.page - s.pageStart L.page)

/-- An in-place patch preserves the loader's page geometry and segment map. -/
theorem Elf.sameOutside_layout {L R : Elf} {lo hi : Nat} (ok : L.sameOutside R lo hi = true) :
    L.page = R.page ∧ L.segments = R.segments := by
  simp only [Elf.sameOutside, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hu⟩, hseg⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ok
  refine ⟨?_, Segment.map_key_inj hseg⟩
  cases hL : L.page
  cases hR : R.page
  rw [hL, hR] at hs hu
  simp_all

theorem Elf.sameOutside_sound {L R : Elf} {lo hi : Nat} (ok : L.sameOutside R lo hi = true) :
    L.entry = R.entry ∧ L.phdr = R.phdr ∧ L.phnum = R.phnum ∧
    ∀ x : Word, inRegion lo hi x.toNat = false →
      L.byte x = R.byte x ∧ L.readable x = R.readable x ∧ L.writable x = R.writable x ∧
        L.executable x = R.executable x := by
  obtain ⟨hpage, hsegs⟩ := Elf.sameOutside_layout ok
  simp only [Elf.sameOutside, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, he⟩, hp⟩, hn⟩, -⟩, hall⟩ := ok
  have hat : ∀ x, L.segmentAt x = R.segmentAt x := by
    intro x; simp only [Elf.segmentAt, hpage, hsegs]
  refine ⟨he, hp, hn, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · cases hsx : L.segmentAt x with
    | none =>
      have hr : R.segmentAt x = none := (hat x) ▸ hsx
      simp only [Elf.byte, hsx, hr]
    | some s =>
      have hr : R.segmentAt x = some s := (hat x) ▸ hsx
      have hs' : s ∈ L.segments := List.mem_reverse.mp (List.mem_of_find?_eq_some hsx)
      have hc := List.find?_some hsx
      simp only [Segment.pagesContain, decide_eq_true_eq] at hc
      have k := agreeFrom_sound (hall s hs') (x.toNat - s.pageStart L.page) (by omega)
      have ha : s.pageStart L.page + (x.toNat - s.pageStart L.page) = x.toNat := by omega
      rw [ha, hx] at k
      have hd : L.bytes.data[s.fileBase L.page + (x.toNat - s.pageStart L.page)]? =
          R.bytes.data[s.fileBase L.page + (x.toNat - s.pageStart L.page)]? := by
        rcases k with k | k
        · exact absurd k (by decide)
        · simpa [← Array.getElem?_toList, List.getElem?_drop] using k
      simp only [Elf.byte, hsx, hr, ← hpage]
      simp only [Segment.fileBase] at hd
      rw [hd]
  · simp only [Elf.readable, hat x]
  · simp only [Elf.writable, hat x]
  · simp only [Elf.executable, hat x]

namespace Linux

/-- **In-place L4 entry (RV64)**: coupled handoffs of two images equal outside `[lo, hi)`, with
    the same auxiliary vector, start with equal registers and `pc` and with memories equal at
    every address outside `[lo, hi)`. -/
theorem coupled_inplace {elfL elfR : Elf} {inL inR : Input} {cL cR : LinuxRV64.Choice} {lo hi : Nat}
    (h : Coupled inL inR cL cR) (same : elfL.sameOutside elfR lo hi = true)
    (aux : cL.auxiliary = cR.auxiliary) :
    (LinuxRV64.initial elfL inL cL).regs = (LinuxRV64.initial elfR inR cR).regs ∧
    (LinuxRV64.initial elfL inL cL).pc = (LinuxRV64.initial elfR inR cR).pc ∧
    ∀ x : Word, inRegion lo hi x.toNat = false →
      (LinuxRV64.initial elfL inL cL).mem x = (LinuxRV64.initial elfR inR cR).mem x := by
  obtain ⟨he, -, -, hb⟩ := Elf.sameOutside_sound same
  obtain ⟨hr, hpcL, hpcR, hmem⟩ := coupled_initial (elfL := elfL) (elfR := elfR) h
  refine ⟨hr, by rw [hpcL, hpcR, he], fun x hx => hmem x (hb x hx).1 ?_⟩
  rintro ⟨j, r, -, hv, -⟩
  simp only [auxEntries, aux] at hv
  exact hv rfl

/-- **In-place L4 entry (AArch64)**: coupled handoffs of two images equal outside `[lo, hi)`, with
    the same auxiliary vector, start in states equal except memory, and the memories have the same
    bytes and permissions at every address outside `[lo, hi)`. -/
theorem coupled_inplace_a64 {elfL elfR : Elf} {inL inR : Input} {cL cR : LinuxA64.Choice}
    {lo hi : Nat} (h : CoupledA64 inL inR cL cR) (same : elfL.sameOutside elfR lo hi = true)
    (aux : cL.auxiliary = cR.auxiliary) :
    (∀ m, { LinuxA64.initial elfL inL cL with mem := m } =
      { LinuxA64.initial elfR inR cR with mem := m }) ∧
    ∀ x : Word, inRegion lo hi x.toNat = false →
      (LinuxA64.initial elfL inL cL).mem.read8 x = (LinuxA64.initial elfR inR cR).mem.read8 x ∧
      (LinuxA64.initial elfL inL cL).mem.rawPerm x = (LinuxA64.initial elfR inR cR).mem.rawPerm x := by
  obtain ⟨he, -, -, hb⟩ := Elf.sameOutside_sound same
  obtain ⟨-, -, -, hmem, hperm⟩ := coupled_initial_a64 (elfL := elfL) (elfR := elfR) h
  refine ⟨fun m => ?_, fun x hx => ⟨hmem x (hb x hx).1 ?_, hperm x (hb x hx).2.1 (hb x hx).2.2.1
    (hb x hx).2.2.2⟩⟩
  · simp only [LinuxA64.initial, h.machineState, h.sp, he]
  rintro ⟨j, r, -, hv, -⟩
  simp only [auxEntries, aux] at hv
  exact hv rfl

end Linux
end NoCompiler.Deployment
