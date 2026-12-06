import NoCompiler.Deployment.ELF

/-!
A checked view of file bytes with a numerical size and an accessor that can skip
whole chunks. The loader still receives the original `ByteArray`.
-/
namespace NoCompiler.Deployment

structure ChunkedBytes where
  bytes : ByteArray
  size : Nat
  at? : Nat → Option UInt8
  size_eq : bytes.size = size
  at_eq : ∀ i, bytes.data[i]? = at? i

namespace ChunkedBytes

/-- Decode only the selected byte of the little-endian packed literal. -/
def packed (size bits : Nat) : ChunkedBytes where
  bytes := ⟨((List.range size).map fun i => UInt8.ofNat (bits >>> (8*i))).toArray⟩
  size := size
  at? := fun i => if i < size then some (UInt8.ofNat (bits >>> (8*i))) else none
  size_eq := by simp [← ByteArray.size_data]
  at_eq := by
    intro i
    rw [← Array.getElem?_toList]
    simp only [List.getElem?_map]
    by_cases h : i < size
    · have hi : i < (List.range size).length := by simpa using h
      rw [List.getElem?_eq_getElem hi, List.getElem_range]
      simp [h]
    · have hi : (List.range size).length ≤ i := by simpa using Nat.le_of_not_gt h
      rw [List.getElem?_eq_none hi]
      simp [h]

/-- Construct a larger view with a proof that each read selects the correct child. -/
def appendSized (leftSize rightSize : Nat) (l r : ChunkedBytes)
    (hl : l.size = leftSize) (hr : r.size = rightSize) : ChunkedBytes where
  bytes := ⟨l.bytes.data ++ r.bytes.data⟩
  size := leftSize + rightSize
  at? := fun i => if i < leftSize then l.at? i else r.at? (i-leftSize)
  size_eq := by
    change (l.bytes.data ++ r.bytes.data).size = leftSize + rightSize
    rw [Array.size_append, ByteArray.size_data, ByteArray.size_data, l.size_eq, r.size_eq, hl, hr]
  at_eq := by
    intro i
    rw [Array.getElem?_append]
    simp only [ByteArray.size_data, l.size_eq, hl, l.at_eq, r.at_eq]

def readLE (c : ChunkedBytes) (offset : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ((c.at? offset).getD 0).toNat + 256 * readLE c (offset+1) n

theorem readBytesLE_eq (c : ChunkedBytes) (off n : Nat) :
    readBytesLE c.bytes off n = c.readLE off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => simp only [readBytesLE, readLE, c.at_eq, ih]

/-- The kernel checks only the size expression and the bytes the parser reads. -/
theorem parsedFor (c : ChunkedBytes) {page : PageRules} {machine : Nat} {headers : ElfHeaders}
    (parsed : parseElfHeaders page machine c.size c.readLE = some headers) :
    (headers.toElf c.bytes page machine).ParsedFor page machine :=
  headers.parsedFor c.size_eq (fun i n _ => c.readBytesLE_eq i n) parsed

end ChunkedBytes
end NoCompiler.Deployment
