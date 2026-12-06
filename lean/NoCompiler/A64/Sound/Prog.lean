import NoCompiler.A64.Sound.Main

/-
A whole AArch64 program: its functions, callees first, each checked against
the library of the ones before it and the external ones (`Prog.check`). Every function then
meets its signature with the memory frame on its domain, given the external ones meet theirs.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

theorem apartFrom_sound {f : Fn} {Dg : Dom} (h : f.apartFrom Dg = true) :
    ∀ j < f.size, ¬ Dg.mem (f.pcOf j) := by
  intro j hj hm
  unfold Shared.Dom.mem at hm
  obtain ⟨r, hr, hlt⟩ := List.any_eq_true.1 hm
  have := List.all_eq_true.1 h r hr
  simp only [decide_eq_true_eq] at this hlt
  obtain ⟨h1, h2⟩ := this
  have e : (f.pcOf j - r.1).toNat = (f.entry - r.1).toNat + 4 * j := by
    unfold Fn.pcOf
    rw [show f.entry + BitVec.ofNat 64 (4 * j) - r.1 = (f.entry - r.1) + BitVec.ofNat 64 (4 * j) by
      bv_omega]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  omega

/-- What a library promises: each function in it meets its signature with the frame. -/
def Lib.Ok (c : Code) (T : TokEnv) (L : Lib) : Prop := ∀ q ∈ L, MeetsFA c q.2.2 q.1 T q.2.1

/-- Resolve the same domain selected by the checked call rule. -/
def linkedTarget (table : List (Fn × Dom)) (target : Word) (sig : Sig) (D : Dom) : Prop :=
  ∃ f, (f, D) ∈ table ∧ f.entry = target ∧ f.sig = sig

theorem callsOk_soundWith {resolved : Word → Sig → Dom → Prop} {f : Fn} {c : Code} {T : TokEnv} {L : Lib} (hL : L.Ok c T)
    (h : f.callsOk L = true)
    (resolve : ∀ q ∈ L, resolved q.1 q.2.1 q.2.2) :
    f.CalleesWith c (f.domIn L) T resolved := by
  intro p hp
  have := List.all_eq_true.1 h p hp
  cases hl : L.lookup p.1 with
  | none => rw [hl] at this; cases this
  | some q =>
    obtain ⟨σ, Dg⟩ := q
    rw [hl] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨rfl, hap⟩ := this
    refine ⟨Dg, hL _ (lookup_mem hl), fun x hx => ?_, apartFrom_sound hap, resolve _ (lookup_mem hl)⟩
    unfold Shared.Dom.mem at hx ⊢
    obtain ⟨r, hr, hlt⟩ := List.any_eq_true.1 hx
    refine List.any_eq_true.2 ⟨r, ?_, hlt⟩
    unfold Fn.domIn
    refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨p, hp, ?_⟩)
    rw [hl]; exact hr

theorem callsOk_sound {f : Fn} {c : Code} {T : TokEnv} {L : Lib} (hL : L.Ok c T)
    (h : f.callsOk L = true) : f.CalleesOk c (f.domIn L) T :=
  callsOk_soundWith hL h (fun _ _ => trivial)

/-- **A checked program**: every function in the library after it meets its signature with
    the memory frame, given the library before it does (the external functions). -/
theorem Prog.check_sound (c : Code) (T : TokEnv) :
    ∀ (L : Lib) (fs : List Fn), Prog.check c L fs = true → L.Ok c T → (Prog.lib L fs).Ok c T
  | _, [], _, hL => hL
  | L, f :: fs, h, hL => by
    simp only [Prog.check, Bool.and_eq_true] at h
    obtain ⟨⟨hf, hc⟩, hrest⟩ := h
    have hm : MeetsFA c (f.domIn L) f.entry T f.sig :=
      f.check_soundA c T (fun x hx => by
        unfold Shared.Dom.mem at hx ⊢
        obtain ⟨r, hr, hlt⟩ := List.any_eq_true.1 hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        exact List.any_eq_true.2 ⟨_, List.mem_cons_self .., hlt⟩) (callsOk_sound hL hc) hf
    refine Prog.check_sound c T _ fs hrest (fun q hq => ?_)
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hm
    · exact hL q hq

theorem Prog.lib_sub : ∀ (L : Lib) (fs : List Fn) {q}, q ∈ L → q ∈ Prog.lib L fs
  | _, [], _, h => h
  | L, f :: fs, _, h => Prog.lib_sub _ fs (List.mem_cons_of_mem _ h)

theorem Prog.lib_mem : ∀ (L : Lib) (fs : List Fn) {f : Fn}, f ∈ fs →
    ∃ D, (f.entry, f.sig, D) ∈ Prog.lib L fs
  | _, [], _, h => by cases h
  | L, g :: fs, f, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, Prog.lib_sub _ fs (List.mem_cons_self ..)⟩
    · exact Prog.lib_mem _ fs h

/-- A function of a checked program meets its signature with the frame on its domain. -/
theorem Prog.meets_of_mem {c : Code} {T : TokEnv} {L : Lib} {fs : List Fn} {f : Fn}
    (hc : Prog.check c L fs = true) (hL : L.Ok c T) (hf : f ∈ fs) :
    ∃ D, MeetsFA c D f.entry T f.sig := by
  obtain ⟨D, hD⟩ := Prog.lib_mem L fs hf
  exact ⟨D, Prog.check_sound c T L fs hc hL _ hD⟩

theorem Lib.ok_nil (c : Code) (T : TokEnv) : Lib.Ok c T [] := fun _ h => nomatch h

/-- Preserve checked bodies together with their exact library domains. -/
def frameLib (table : List (Fn × Dom)) : Lib :=
  table.map fun (f, d) => (f.entry, f.sig, d)

def Prog.frameTable (table : List (Fn × Dom)) : List Fn → List (Fn × Dom)
  | [] => table
  | f :: fs => frameTable ((f, f.domIn (frameLib table)) :: table) fs

theorem Prog.frameTable_sound (c : Code) (T : TokEnv) :
    ∀ (table : List (Fn × Dom)) (fs : List Fn), Prog.check c (frameLib table) fs = true →
      (frameLib table).Ok c T →
      (∀ f d, (f, d) ∈ table → f.check c = true) →
      (∀ f d, (f, d) ∈ table → f.CalleesWith c d T (linkedTarget table)) →
      (∀ f d, (f, d) ∈ Prog.frameTable table fs → f.check c = true) ∧
      (∀ f d, (f, d) ∈ Prog.frameTable table fs →
        f.CalleesWith c d T (linkedTarget (Prog.frameTable table fs)))
  | table, [], _, _, bodies, links => ⟨bodies, links⟩
  | table, f :: fs, checked, libOk, bodies, links => by
    simp only [Prog.check, Bool.and_eq_true] at checked
    obtain ⟨⟨body, calls⟩, rest⟩ := checked
    let D := f.domIn (frameLib table)
    have inside : Shared.Dom.sub [(f.entry, 4 * f.size)] D := by
      intro pc h
      unfold Shared.Dom.mem at h ⊢
      obtain ⟨r, hr, hlt⟩ := List.any_eq_true.1 h
      simp only [List.mem_singleton] at hr
      subst r
      exact List.any_eq_true.2 ⟨_, List.mem_cons_self .., hlt⟩
    have meets := f.check_soundA c T inside (callsOk_sound libOk calls) body
    have resolved := callsOk_soundWith (resolved := linkedTarget table) libOk calls (by
      intro q hq
      obtain ⟨⟨g, d⟩, hgd, rfl⟩ := List.mem_map.1 hq
      exact ⟨g, hgd, rfl, rfl⟩)
    let next := (f, D) :: table
    exact Prog.frameTable_sound c T next fs rest
      (fun q hq => by
        rcases List.mem_cons.1 hq with rfl | old
        · exact meets
        · exact libOk q old)
      (fun g d hm => by
        rcases List.mem_cons.1 hm with equal | old
        · cases equal; exact body
        · exact bodies g d old)
      (fun g d hm p hp => by
        have valid : g.CalleesWith c d T (linkedTarget table) := by
          rcases List.mem_cons.1 hm with equal | old
          · cases equal; exact resolved
          · exact links g d old
        obtain ⟨d', callee, sub, apart, h, member, target, sig⟩ := valid p hp
        exact ⟨d', callee, sub, apart, h, List.mem_cons_of_mem _ member, target, sig⟩)

theorem Prog.closed_frameTable_sound {c : Code} {T : TokEnv} {fs : List Fn}
    (checked : Prog.check c [] fs = true) :
    (∀ f d, (f, d) ∈ Prog.frameTable [] fs → f.check c = true) ∧
    (∀ f d, (f, d) ∈ Prog.frameTable [] fs →
      f.CalleesWith c d T (linkedTarget (Prog.frameTable [] fs))) :=
  Prog.frameTable_sound c T [] fs checked (Lib.ok_nil c T)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)

end NoCompiler.A64
