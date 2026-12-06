import NoCompiler.Rel.Composition.ImageStep
import NoCompiler.Typed.Checker.Bytes
import NoCompiler.ISA.RV64.Mem
import NoCompiler.Typed.Checker.Soundness.Ret

/-! A reusable RV64 memcpy leaf for the three-instruction, four-byte path.
The contract is deliberately keyed by decoded code and the concrete ABI.
Other implementations and sizes need independent evidence. -/

namespace NoCompiler.Rel.Runtime.Memcpy

/-- Four-byte implementation using t0 as the only general-purpose scratch. -/
structure WordLeaf (c : Code) (entry : Word) : Prop where
  load : c.instr entry = some (.load .lwu 5 11 0)
  store : c.instr (entry + 4) = some (.store .sw 10 5 0)
  ret : c.instr (entry + 8) = some (.jalr 0 1 0)

/-- Exact instruction literals, checked through the same Code.fetch interface
as linked image certificates. No symbol name or instruction digest is trusted. -/
theorem WordLeaf.ofWords {c : Code} {entry : Word} {l s r : BitVec 32}
    (loadFetch : c.fetch entry = some l)
    (storeFetch : c.fetch (entry + 4) = some s)
    (retFetch : c.fetch (entry + 8) = some r)
    (loadDecode : decode l = some (.load .lwu 5 11 0))
    (storeDecode : decode s = some (.store .sw 10 5 0))
    (retDecode : decode r = some (.jalr 0 1 0)) : WordLeaf c entry :=
  ⟨by rw [Code.instr, loadFetch]; exact loadDecode,
    by rw [Code.instr, storeFetch]; exact storeDecode,
    by rw [Code.instr, retFetch]; exact retDecode⟩

structure WordAccess (P : Perm) (s : State) : Prop where
  count : s.reg 12 = 4
  read : P.canRead (s.reg 11) 4
  write : P.canWrite (s.reg 10) 4
  readAligned : aligned (s.reg 11) 4
  writeAligned : aligned (s.reg 10) 4
  returnAligned : aligned (s.reg 1) 4

structure WordPost (s t : State) : Prop where
  returnPc : t.pc = s.reg 1
  live : t.exit = none
  dst : t.reg 10 = s.reg 10
  copied : readLE t.mem (s.reg 10) 4 = readLE s.mem (s.reg 11) 4
  memoryFrame : ∀ a, ¬ (⟨s.reg 10, 4⟩ : Region).mem a → t.mem a = s.mem a
  registerFrame : ∀ r, r ≠ 5 → t.reg r = s.reg r
  trace : t.trace = s.trace

theorem WordLeaf.run {c : Code} {entry : Word} {P : Perm} {D : Dom} {s : State}
    (image : WordLeaf c entry) (pc : s.pc = entry) (live : s.exit = none)
    (access : WordAccess P s)
    (loadInside : D.mem entry) (storeInside : D.mem (entry + 4)) (retInside : D.mem (entry + 8))
    (returnOutside : ¬ D.mem (s.reg 1)) :
    Exec c P D (WordPost s) s := by
  let v := loadVal .lwu s.mem (s.reg 11)
  let a := (s.setReg 5 v).setPc (entry + 4)
  let b := (a.setMem (writeLE s.mem (s.reg 10) v.toNat 4)).setPc (entry + 8)
  let t := b.setPc (s.reg 1)
  have src : ea s 11 0 = s.reg 11 := BitVec.add_zero _
  apply Reach.exec_step (i := .load .lwu 5 11 0) (pc ▸ loadInside) live (pc ▸ image.load)
  · change P.canRead (ea s 11 0) 4
    rw [src]
    exact access.read
  have first : exec (.load .lwu 5 11 0) s = some a := by
    simp only [exec, src, LdOp.width, ite_eq_left access.readAligned, pc] <;> rfl
  rw [first, Reach.opt_some]
  have dest : ea a 10 0 = s.reg 10 := BitVec.add_zero _
  apply Reach.exec_step (s := a) (i := .store .sw 10 5 0) storeInside live image.store
  · change P.canWrite (ea a 10 0) 4
    rw [dest]
    exact access.write
  have second : exec (.store .sw 10 5 0) a = some b := by
    have next : a.pc + 4 = entry + 8 := by change entry+4+4 = _; bv_omega
    simp only [exec, dest, StOp.width, ite_eq_left access.writeAligned, next] <;> rfl
  rw [second, Reach.opt_some]
  apply Reach.exec_step (s := b) (i := .jalr 0 1 0) retInside live image.ret trivial
  have third : exec (.jalr 0 1 0) b = some t := by
    have address : ((b.reg 1 + (0 : BitVec 12).signExtend 64) &&& ~~~1) = s.reg 1 := by
      change (s.reg 1 + 0#64 &&& ~~~1) = s.reg 1
      rw [BitVec.add_zero]
      exact NoCompiler.Typed.and_not_one_of_aligned _ access.returnAligned
    simp only [exec, jumpTo, address, ite_eq_left access.returnAligned] <;> rfl
  rw [third, Reach.opt_some]
  refine .done ⟨.inl returnOutside, rfl, live, rfl, ?_, ?_, ?_, rfl⟩
  · have bound := Shared.readLE_lt s.mem (s.reg 11) 4
    have exactWord : v.toNat = readLE s.mem (s.reg 11) 4 := by
      unfold v
      change (BitVec.ofNat 64 (readLE s.mem (s.reg 11) 4)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change readLE (writeLE s.mem (s.reg 10) v.toNat 4) (s.reg 10) 4 = _
    rw [readLE_writeLE_same _ _ _ (by decide), exactWord, Nat.mod_eq_of_lt bound]
  · intro addr outside
    exact writeLE_of_not_mem (r := ⟨s.reg 10, 4⟩)
      (by change (s.reg 10 - s.reg 10).toNat + 4 ≤ 4; rw [BitVec.sub_self]; decide) outside
  · intro r keep
    change (s.setReg 5 v).reg r = s.reg r
    exact State.reg_setReg_other _ _ _ _ keep

end NoCompiler.Rel.Runtime.Memcpy
