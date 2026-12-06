import NoCompiler.Deployment.Linux.Handoff
import NoCompiler.Deployment.AArch64
import NoCompiler.ISA.AArch64.Rel.Lemmas

/-! AArch64 adapter for the common Linux/ELF layout. This entry constructor initializes integer registers, NZCV and the user TLS
register as in the native Linux exec handoff, along with PC, SP and mapped
memory. The choice still supplies OS state outside this loader slice. A handler must meet the current SVC contract. -/
namespace NoCompiler.Deployment.LinuxA64

def machine : Nat := 183

/-- Page geometry for the supported 4 KiB, 48-bit native target profile. -/
def pageRules : PageRules := ⟨4096, 2^48⟩

structure Choice extends Linux.Layout where
  machineState : Arm64.State

def bytePerm (elf : Elf) (layout : Linux.Layout) (a : Word) : Option Arm64.Perm :=
  let r := Linux.pageRead elf layout a
  let w := Linux.pageWrite elf layout a
  let x := Linux.pageExec elf layout a
  if r || w || x || (layout.mappingAt a).isSome then some ⟨r,w,x,false,Linux.stackContains layout a⟩ else none

def memory (elf : Elf) (input : Linux.Input) (layout : Linux.Layout) : Arm64.Memory :=
  Arm64.Memory.ofFn (Linux.memory elf input layout) (bytePerm elf layout)

def initial (elf : Elf) (input : Linux.Input) (choice : Choice) : Arm64.State :=
  { choice.machineState with
    regs := Arm64.RegFile.empty
    pstate := Arm64.PState.zero
    tpidrEl0 := 0
    oracleIdx := 0
    sp := choice.sp
    pc := elf.entry
    mem := memory elf input choice.toLayout
    status := .Running
    trace := [] }

def target (policy : Linux.Policy) (elf : Elf) : Target Linux.Input Choice Arm64.State :=
  ⟨fun a w => elf.ParsedFor pageRules machine ∧ Linux.Legal policy elf a w.toLayout, initial elf⟩

/-- Obligations on a Linux handoff projected into the AArch64 machine state.
    The permission map is checked separately from the backing bytes. -/
def ProjectedHandoff (policy : Linux.Policy) (elf : Elf) (input : Linux.Input) (s : Arm64.State) : Prop :=
  elf.ParsedFor pageRules machine ∧ s.pc = elf.entry ∧ s.trace = [] ∧ s.status = .Running ∧
    s.regs = Arm64.RegFile.empty ∧ s.pstate = Arm64.PState.zero ∧ s.tpidrEl0 = 0 ∧ s.oracleIdx = 0 ∧
    ∃ layout, Linux.Legal policy elf input layout ∧ s.sp = layout.sp ∧
      Linux.LoadedBytes elf input layout s.mem.read8 ∧ s.mem.rawPerm = bytePerm elf layout ∧
      s.mem = Arm64.Memory.ofFn s.mem.read8 s.mem.rawPerm

theorem representsHandoffs (policy : Linux.Policy) (elf : Elf) :
    (target policy elf).RepresentsHandoffs (ProjectedHandoff policy elf) := by
  rintro input s ⟨parsed, pc, trace, status, regs, pstate, tls, oracle, layout, legal, sp, bytes, perms, normalized⟩
  refine ⟨⟨layout,s⟩, ⟨parsed,legal⟩, ?_⟩
  have backing := bytes.eq_memory
  have mem : s.mem = memory elf input layout := by
    rw [normalized, backing, perms]
    rfl
  cases s
  simp_all [target, initial]

theorem canExecByte {elf : Elf} {input : Linux.Input} {layout : Linux.Layout} {a : Word}
    (h : elf.executable a = true) : ((memory elf input layout).perm a).x = true := by
  simp [memory, bytePerm, Arm64.Memory.ofFn, Arm64.Memory.perm, Arm64.Perm.rwx, Linux.pageExec, h, Option.x]

theorem mapped {elf : Elf} {input : Linux.Input} {layout : Linux.Layout} {grant : Perm}
    (rd : ∀ a, grant.readable a → Linux.pageRead elf layout a = true)
    (wr : ∀ a, grant.writable a → Linux.pageWrite elf layout a = true) :
    NoCompiler.A64.Mapped grant (memory elf input layout) := by
  constructor
  · intro a h
    simp [memory, bytePerm, Arm64.Memory.ofFn, Arm64.Memory.canRead, Arm64.Memory.allPerm,
      Arm64.Memory.allNoLazyFree, Arm64.Memory.isLazyFree, Arm64.Memory.perm, Arm64.Perm.rwx,
      Option.r, rd a h]
  · intro a h
    have data := wr a h
    have noExec : Linux.pageExec elf layout a = false := by
      cases hx : Linux.pageExec elf layout a <;> simp [Linux.pageWrite, hx] at data ⊢
    simp [memory, bytePerm, Arm64.Memory.ofFn, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
      Arm64.Memory.perm, Arm64.Perm.rwx, Option.w, Option.x, wr a h, noExec]

theorem loaded {elf : Elf} {c : Code} (ok : codeCheck elf c = true)
    (input : Linux.Input) (layout : Linux.Layout) :
    c.LoadedA (memory elf input layout) := by
  refine ⟨codeCheck_aligned ok, ?_⟩
  intro pc w fetch
  have bytes := codeCheck_loaded ok (Linux.initialBacking input layout) pc w fetch
  have byteSize : fetchMem (Linux.memory elf input layout) pc =
      (memory elf input layout).read32 pc := by
    unfold fetchMem read32
    change (BitVec.ofNat 64 (readLE (NoCompiler.A64.Rel.view (memory elf input layout)) pc 4)).setWidth 32 = _
    rw [NoCompiler.A64.Rel.readLE_view4, BitVec.ofNat_toNat]
    simp
  refine ⟨byteSize.symm.trans bytes, ?_⟩
  have ex (j : Nat) (hj : j < 4) : ((memory elf input layout).perm (pc+BitVec.ofNat 64 j)).x = true := by
    have code := codeCheck_exec ok (fetch_byte_mem fetch hj)
    simp only [Elf.execByte,Bool.and_eq_true] at code
    exact canExecByte code.1
  have a0 : ((memory elf input layout).perm pc).x = true := by simpa using ex 0 (by decide)
  have a1 := ex 1 (by decide)
  have a2 := ex 2 (by decide)
  have a3 := ex 3 (by decide)
  simp [Arm64.Memory.canExec, Arm64.Memory.allPerm, BitVec.add_assoc, a0, a1, a2, a3]

theorem argc {policy : Linux.Policy} {elf : Elf} {input : Linux.Input} {layout : Linux.Layout}
    (legal : Linux.Legal policy elf input layout) :
    (memory elf input layout).read64 layout.sp = BitVec.ofNat 64 input.argv.length := by
  have h := Linux.argc legal
  unfold read64 at h
  change BitVec.ofNat 64 (readLE (NoCompiler.A64.Rel.view (memory elf input layout)) layout.sp 8) = _ at h
  rw [NoCompiler.A64.Rel.readLE_view8, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  exact h

theorem ready {policy : Linux.Policy} {elf : Elf} {c : Code} {grant : Linux.Input → Arm64.State → Perm}
    (parsed : elf.ParsedFor pageRules machine) (ok : codeCheck elf c = true)
    (fits : ∀ a w, Linux.Legal policy elf a w.toLayout →
      Linux.GrantFits elf w.toLayout (grant a (initial elf a w))) :
    elf.ParsedFor pageRules machine ∧ AArch64.Ready (target policy elf) c grant := by
  refine ⟨parsed, ?_⟩
  refine ⟨?_,?_,?_⟩
  · intro a w _
    exact loaded ok a w.toLayout
  · intro a w legal
    exact mapped (fun _ rd => (fits a w legal.2).pageReadable rd)
      (fun _ wr => (fits a w legal.2).pageWritable wr)
  · intro a w legal addr wr inside
    have h := (fits a w legal.2).pageWritable wr
    have x := codeCheck_exec ok inside
    simp only [Elf.execByte,Bool.and_eq_true] at x
    simp [Linux.pageWrite,Linux.pageExec,x.1] at h

end NoCompiler.Deployment.LinuxA64
