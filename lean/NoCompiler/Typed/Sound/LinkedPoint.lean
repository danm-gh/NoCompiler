import NoCompiler.Typed.Sound.PointStep
import NoCompiler.Typed.Sound.Prog
import NoCompiler.Generic.Point

namespace NoCompiler.Typed

/-- A resolved call retains the body, signature and exact checker domain. -/
inductive LinkedCallee (T : TokEnv) (table : List (Fn × Dom)) :
    {α : Type} → Dom → Word → Spec α → Prop where
  | body {f D} (member : (f, D) ∈ table) : LinkedCallee T table D f.entry (f.sig.spec T)

structure PointFrame where
  fn : Fn
  domain : Dom
  entry : State
  args : Val × TokFp

def PointFrame.framed (a : PointFrame) (T : TokEnv) (s : State) : Prop :=
  ∀ x, ¬ ((a.fn.sig.spec T).perm a.args a.entry).writable x → s.mem x = a.entry.mem x

def PointFrame.atPoint (a : PointFrame) (T : TokEnv) (s : State) : Prop :=
  a.fn.PtInv T a.args a.entry s ∧ a.framed T s

def PointFrame.returned (a : PointFrame) (T : TokEnv) (s : State) : Prop :=
  a.fn.Finished T a.domain a.args a.entry s ∧ a.framed T s

structure PointFrame.Ready (a : PointFrame) (T : TokEnv) (table : List (Fn × Dom)) : Prop where
  member : (a.fn, a.domain) ∈ table
  entry : Entry a.domain a.fn.entry a.entry
  pre : (a.fn.sig.spec T).pre a.args a.entry

/-- A tail-call continuation can return again at the same machine state.
    The pending stack records that case without adding a machine step. -/
inductive PointStack (T : TokEnv) (table : List (Fn × Dom)) (D : Dom) :
    PointFrame → List PointFrame → Prop where
  | root {a} (exit : ∀ s, a.returned T s → Final D s) : PointStack T table D a []
  | pending {a caller rest} (ready : caller.Ready T table)
      (resume : ∀ s, a.returned T s → caller.returned T s ∨ caller.atPoint T s)
      (below : PointStack T table D caller rest) :
      PointStack T table D a (caller :: rest)

theorem PointStack.unwind {T : TokEnv} {table : List (Fn × Dom)} {D : Dom}
    {a : PointFrame} {stack : List PointFrame} {s : State}
    (pending : PointStack T table D a stack) (returned : a.returned T s)
    (inD : D.mem s.pc ∧ s.exit = none) :
    ∃ b next, b.atPoint T s ∧ b.Ready T table ∧ PointStack T table D b next := by
  induction pending with
  | root finish =>
    rcases finish s returned with outside | halted
    · exact False.elim (outside inD.1)
    · exact False.elim (halted inD.2)
  | pending ready resume below ih =>
    rcases resume s returned with finished | point
    · exact ih finished
    · exact ⟨_, _, point, ready, below⟩

private theorem exec_successor {c : Code} {P Q : Perm} {s u v : State} {i : Instr}
    (decode : c.instr s.pc = some i) (executed : exec i s = some u)
    (actual : Step c Q s v) : u = v := by
  cases actual with
  | exec _ hi _ hx => rw [decode] at hi; cases hi; exact Option.some.inj (executed.symm.trans hx)
  | sys _ hi _ _ => rw [hi] at decode; cases decode; rw [exec_ecall] at executed; cases executed

/-- A linked RV64 point advances by the actual instruction or environment step.
    The runner exposes the callee before executing its body. -/
theorem checkedStackStep {c : Code} {T : TokEnv} {table : List (Fn × Dom)} {D : Dom}
    {a : PointFrame} {stack : List PointFrame} {s t : State}
    (bodies : ∀ f d, (f, d) ∈ table → f.check c = true)
    (covers : ∀ f d, (f, d) ∈ table → ∀ k < f.size, d.mem (f.pcOf k))
    (links : ∀ f d, (f, d) ∈ table → ∀ q ∈ f.callees, aligned q.1 4 ∧
      ∃ dg, LinkedCallee T table dg q.1 (q.2.spec T) ∧ dg.sub d ∧
        ∀ j < f.callSpan q.2, ¬ dg.mem (f.pcOf j))
    (ready : a.Ready T table) (stackOk : PointStack T table D a stack)
    (point : a.atPoint T s) (step : Step c Perm.top s t) (inside : D.mem t.pc ∧ t.exit = none) :
    ∃ b next, b.atPoint T t ∧ b.Ready T table ∧ PointStack T table D b next := by
  have progress := (a.fn.pt_sound c T (bodies _ _ ready.member) (covers _ _ ready.member)
    (LinkedCallee T table) (links _ _ ready.member) ready.entry ready.pre).2 s point.1
  have localResult : Step c ((a.fn.sig.spec T).perm a.args a.entry) s t →
      (a.fn.Finished T a.domain a.args a.entry t ∨ a.fn.PtInv T a.args a.entry t) →
      ∃ b next, b.atPoint T t ∧ b.Ready T table ∧ PointStack T table D b next := by
    intro permitted result
    have framed : a.framed T t := fun x hx => (permitted.frame x hx).trans (point.2 x hx)
    rcases result with finished | next
    · exact stackOk.unwind ⟨finished, framed⟩ inside
    · exact ⟨a, stack, ⟨next, framed⟩, ready, stackOk⟩
  rcases progress with finished | advance
  · obtain ⟨_, _, _, _, _, _, hpc, inv, _⟩ := point.1
    rcases finished.1 with outside | halted
    · exact False.elim (outside (hpc ▸ covers _ _ ready.member _ ‹_›))
    · exact False.elim (halted inv.live)
  · cases advance with
    | exec _ live decode allowed executed result =>
      have eq := exec_successor (P := (a.fn.sig.spec T).perm a.args a.entry) decode executed step
      subst t
      exact localResult (.exec live decode allowed executed) result
    | sys _ _ decode _ _ result =>
      cases step with
      | exec _ hi _ hx => rw [decode] at hi; cases hi; rw [exec_ecall] at hx; cases hx
      | sys live _ _ sys =>
        exact localResult (.sys live decode ‹_› sys) (result _ sys)
    | @call α domain targetPC spec _ u instr args hd live decode isCall allowed executed target entry pre sub loans resume =>
      have eq := exec_successor (P := (a.fn.sig.spec T).perm a.args a.entry) decode executed step
      subst t
      cases target with
      | body member =>
        rename_i f
        let b : PointFrame := ⟨f, domain, u, args⟩
        have bReady : b.Ready T table := ⟨member, entry, pre⟩
        have bp := (f.pt_sound c T (bodies _ _ member) (covers _ _ member)
          (LinkedCallee T table) (links _ _ member) entry pre).1
        refine ⟨b, a :: stack, ⟨bp, fun _ _ => rfl⟩, bReady, .pending ready ?_ stackOk⟩
        intro v returned
        have framed : a.framed T v := fun x hx =>
          (returned.2 x (fun hw => hx (loans.2 x hw))).trans
            (((Step.exec live decode allowed executed).frame x hx).trans (point.2 x hx))
        rcases resume v returned.1.2 returned.2 with finished | next
        · exact .inl ⟨finished, framed⟩
        · exact .inr ⟨next, framed⟩

/-- Concrete finite-prefix closure, with a fresh argument and stack witness per call. -/
theorem reach_linked_points {c : Code} {D : Dom} {T : TokEnv}
    {table : List (Fn × Dom)} {root : PointFrame} {u : State}
    (rootDomain : root.domain = D) (ready : root.Ready T table)
    (bodies : ∀ f d, (f, d) ∈ table → f.check c = true)
    (covers : ∀ f d, (f, d) ∈ table → ∀ k < f.size, d.mem (f.pcOf k))
    (links : ∀ f d, (f, d) ∈ table → ∀ q ∈ f.callees, aligned q.1 4 ∧
      ∃ dg, LinkedCallee T table dg q.1 (q.2.spec T) ∧ dg.sub d ∧
        ∀ j < f.callSpan q.2, ¬ dg.mem (f.pcOf j))
    (steps : Core.Steps (Step c Perm.top) (fun s => D.mem s.pc) root.entry u) :
    Generic.PtInv (fun s => D.mem s.pc) (fun s => s.exit = none →
      ∃ a stack, a.atPoint T s ∧ a.Ready T table ∧ PointStack T table D a stack) u := by
  have point := (root.fn.pt_sound c T (bodies _ _ ready.member) (covers _ _ ready.member)
    (LinkedCallee T table) (links _ _ ready.member) ready.entry ready.pre).1
  refine Generic.reach_inv (fun _ _ => ⟨root, [], ⟨point, fun _ _ => rfl⟩, ready,
    .root fun _ returned => rootDomain ▸ returned.1.1⟩) ?_ steps
  intro s t _ step before inside live
  obtain ⟨_, _, _, liveFrom⟩ := step.instrOk
  obtain ⟨a, stack, point, ready, pending⟩ := before liveFrom
  exact checkedStackStep bodies covers links ready pending point step ⟨inside, live⟩

/-- The linker remembers the checker environment at each definition. -/
def frameEnv (table : List (Fn × Dom)) : Env :=
  table.map fun (f, d) => (f.entry, f.sig, d)

def Prog.frameTable (table : List (Fn × Dom)) : List Fn → List (Fn × Dom)
  | [] => table
  | f :: fs => frameTable ((f, f.domIn (frameEnv table)) :: table) fs

structure LinkedTable (c : Code) (T : TokEnv) (table : List (Fn × Dom)) : Prop where
  bodies : ∀ f d, (f, d) ∈ table → f.check c = true
  covers : ∀ f d, (f, d) ∈ table → ∀ k < f.size, d.mem (f.pcOf k)
  links : ∀ f d, (f, d) ∈ table → ∀ q ∈ f.callees, aligned q.1 4 ∧
    ∃ dg, LinkedCallee T table dg q.1 (q.2.spec T) ∧ dg.sub d ∧
      ∀ j < f.callSpan q.2, ¬ dg.mem (f.pcOf j)

private theorem LinkedCallee.cons {T : TokEnv} {table : List (Fn × Dom)} {p : Fn × Dom}
    {α : Type} {D : Dom} {pc : Word} {spec : Spec α} (old : LinkedCallee T table D pc spec) :
    LinkedCallee T (p :: table) D pc spec := by
  cases old with
  | body member => exact .body (List.mem_cons_of_mem _ member)

theorem Prog.frameTable_sound {c : Code} {T : TokEnv} :
    ∀ (table : List (Fn × Dom)) (fs : List Fn),
      Prog.check c (frameEnv table) fs = true → LinkedTable c T table →
      LinkedTable c T (Prog.frameTable table fs)
  | _, [], _, prior => prior
  | table, f :: fs, checked, prior => by
    simp only [Prog.check, Bool.and_eq_true] at checked
    obtain ⟨⟨⟨body, _⟩, calls⟩, rest⟩ := checked
    let env := frameEnv table
    let D := f.domIn env
    have structureOk : f.structOk = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp body).1).1
    apply Prog.frameTable_sound ((f, D) :: table) fs rest
    constructor
    · intro g d member
      rcases List.mem_cons.1 member with equal | old
      · cases equal; exact body
      · exact prior.bodies g d old
    · intro g d member k hk
      rcases List.mem_cons.1 member with equal | old
      · cases equal; exact Dom.mem_head (f.pcOf_mem (Fn.structOk_spec structureOk) hk)
      · exact prior.covers g d old k hk
    · intro g d member p hp
      rcases List.mem_cons.1 member with equal | old
      · cases equal
        have call := List.all_eq_true.1 calls p hp
        change (match env.lookup p.1 with
          | some (σ, Dg) => decide (σ = p.2) && f.apartFrom Dg (f.callSpan p.2) &&
            decide (p.1.toNat % 4 = 0)
          | none => false) = true at call
        cases lookup : env.lookup p.1 with
        | none => rw [lookup] at call; cases call
        | some value =>
          obtain ⟨sig, dg⟩ := value
          rw [lookup] at call
          simp only [Bool.and_eq_true, decide_eq_true_eq] at call
          obtain ⟨⟨rfl, apart⟩, align⟩ := call
          have found := lookup_mem lookup
          obtain ⟨⟨callee, cd⟩, linked, identifiers⟩ := List.mem_map.1 found
          change (callee.entry, callee.sig, cd) = (p.1, p.2, dg) at identifiers
          have ⟨pcEq, remaining⟩ := Prod.mk.inj identifiers
          have ⟨sigEq, domainEq⟩ := Prod.mk.inj remaining
          subst dg
          have witness : LinkedCallee T table cd p.1 (p.2.spec T) := by
            rw [← pcEq, ← sigEq]
            exact .body linked
          refine ⟨align, cd, witness.cons, ?_, fun j hj => Fn.apart_sound apart hj⟩
          intro x hx
          unfold Shared.Dom.mem at hx ⊢
          obtain ⟨r, hr, test⟩ := List.any_eq_true.1 hx
          refine List.any_eq_true.2 ⟨r, List.mem_cons_of_mem _
            (List.mem_flatMap.2 ⟨p, hp, ?_⟩), test⟩
          rw [lookup]
          exact hr
      · obtain ⟨align, dg, callee, sub, apart⟩ := prior.links g d old p hp
        exact ⟨align, dg, callee.cons, sub, apart⟩

theorem Prog.closed_frameTable_sound {c : Code} {T : TokEnv} {fs : List Fn}
    (checked : Prog.check c [] fs = true) : LinkedTable c T (Prog.frameTable [] fs) :=
  Prog.frameTable_sound [] fs checked (by
    constructor <;> intro _ _ h <;> cases h)

theorem reach_closed_points {c : Code} {T : TokEnv} {fs : List Fn} {root : PointFrame} {u : State}
    (checked : Prog.check c [] fs = true)
    (ready : root.Ready T (Prog.frameTable [] fs))
    (steps : Core.Steps (Step c Perm.top) (fun s => root.domain.mem s.pc) root.entry u) :
    Generic.PtInv (fun s => root.domain.mem s.pc) (fun s => s.exit = none →
      ∃ a stack, a.atPoint T s ∧ a.Ready T (Prog.frameTable [] fs) ∧
        PointStack T (Prog.frameTable [] fs) root.domain a stack) u := by
  have table := Prog.closed_frameTable_sound (T := T) checked
  exact reach_linked_points rfl ready table.bodies table.covers table.links steps

end NoCompiler.Typed
