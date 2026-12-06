import NoCompiler.Deployment.Linux.Handoff
import NoCompiler.Deployment.RV64

namespace NoCompiler.Deployment.LinuxRV64

def machine : Nat := 243

/-- Page geometry for the supported 4 KiB, 48-bit native target profile. -/
def pageRules : PageRules := linux4K

structure Choice extends Linux.Layout where
  registers : Reg → Word

def initial (elf : Elf) (input : Linux.Input) (choice : Choice) : State :=
  { regs := State.upd choice.registers Reg.sp choice.sp
    pc := elf.entry
    mem := Linux.memory elf input choice.toLayout
    trace := []
    exit := none }

def target (policy : Linux.Policy) (elf : Elf) : Target Linux.Input Choice State :=
  ⟨fun a w => elf.ParsedFor pageRules machine ∧ Linux.Legal policy elf a w.toLayout, initial elf⟩

/-- Obligations on a Linux handoff projected into the RV64 machine state. -/
def ProjectedHandoff (policy : Linux.Policy) (elf : Elf) (input : Linux.Input) (s : State) : Prop :=
  elf.ParsedFor pageRules machine ∧ s.pc = elf.entry ∧ s.trace = [] ∧ s.exit = none ∧
    ∃ layout, Linux.Legal policy elf input layout ∧ s.regs Reg.sp = layout.sp ∧
      Linux.LoadedBytes elf input layout s.mem

theorem representsHandoffs (policy : Linux.Policy) (elf : Elf) :
    (target policy elf).RepresentsHandoffs (ProjectedHandoff policy elf) := by
  rintro input s ⟨parsed, pc, trace, exit, layout, legal, sp, bytes⟩
  refine ⟨⟨layout,s.regs⟩, ⟨parsed,legal⟩, ?_⟩
  have regs : State.upd s.regs Reg.sp layout.sp = s.regs := by
    funext r
    by_cases hr : r = Reg.sp
    · simp [State.upd, hr, sp]
    · simp [State.upd, hr]
  have mem := bytes.eq_memory
  cases s
  simp_all [target, initial]

theorem initial_sp (elf : Elf) (input : Linux.Input) (choice : Choice) :
    (initial elf input choice).reg Reg.sp = choice.sp := rfl

theorem stack_ra_arbitrary (elf : Elf) (input : Linux.Input) (choice : Choice) :
    (initial elf input choice).reg Reg.ra = choice.registers Reg.ra := rfl

def pages (elf : Elf) (w : Choice) : RV64.Pages :=
  ⟨fun a => Linux.pageRead elf w.toLayout a = true,
   fun a => Linux.pageWrite elf w.toLayout a = true,
   fun a => Linux.pageExec elf w.toLayout a = true,
   fun a write exec => by simp [Linux.pageWrite,exec] at write⟩

theorem ready {policy : Linux.Policy} {elf : Elf} {c : Code} {grant : Linux.Input → State → Perm}
    (parsed : elf.ParsedFor pageRules machine) (ok : codeCheck elf c = true)
    (fits : ∀ a w, Linux.Legal policy elf a w.toLayout →
      Linux.GrantFits elf w.toLayout (grant a (initial elf a w))) :
    elf.ParsedFor pageRules machine ∧ RV64.Ready (target policy elf) c (fun _ => pages elf) grant := by
  refine ⟨parsed, ?_⟩
  refine ⟨codeCheck_aligned ok,?_,?_,fun a w h => ⟨fun _ rd => (fits a w h.2).pageReadable rd,
    fun _ wr => (fits a w h.2).pageWritable wr⟩⟩
  · intro a w _
    exact codeCheck_loaded ok (Linux.initialBacking a w.toLayout)
  · intro a w _ addr inCode
    have good := codeCheck_exec ok inCode
    simp only [Elf.execByte,Bool.and_eq_true] at good
    simp [pages, Linux.pageExec, good.1]

end NoCompiler.Deployment.LinuxRV64
