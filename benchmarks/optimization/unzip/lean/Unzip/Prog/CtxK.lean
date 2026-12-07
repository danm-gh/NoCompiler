import NoCompiler.Rel.Replacement.Context

/-!
# The context check with known values at the loads

`relSimOn`/`relSim` of `Rel/Replacement/Context.lean`, verbatim but for one premise: `hmiss` also
gets the known values the rows prove at the pc (`KHolds (C.kv pc)`, in scope where it is used).
With it the kernel decides H-miss at the loads whose base register holds an `adrp` page
(`Unzip/Prog/KMiss.lean`). No change to the checker; the benchmark's copy (upstreaming the
premise would remove it).
-/
namespace NoCompiler.Rel.Replace.Ctx.K
open NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace NoCompiler.Rel.Replace.Ctx

variable {w : Nat} {L : IsaLowering w}
attribute [local instance] IsaLowering.decR

variable [DecidableEq L.Instr] (C : Cert L) {codeL codeR : BitVec w → Option L.Instr}
  {regs : List L.R} {P : Perm w} {live : L.A → Bool} {G : L.State → Prop} {Z : BitVec w → Prop}

theorem relSimOn {stepL stepR : L.State → L.State → Prop} {hand : BitVec w → Bool}
    (hok : RowsOk C codeL codeR regs) (hregs : ∀ r, r ∈ regs)
    (hsL : ∀ s t, C.cov (pcOf L s) = true → inX C.domL live s → hand (pcOf L s) = false →
      (stepL s t ↔ step L codeL P s t))
    (hsR : ∀ s t, C.cov (pcOf L s) = true → inX C.domR live s → hand (pcOf L s) = false →
      (stepR s t ↔ step L codeR P s t))
    (hmiss : ∀ l i ops, G l → C.cov (pcOf L l) = true → inX C.domL live l →
      KHolds (C.kv (pcOf L l)) (L.view l) →
      codeL (pcOf L l) = some i → L.lower i = some ops →
      ∀ e ∈ (MOp.run L.I ops (L.view l)).2, MissesRd Z e)
    (hG : ∀ l l', G l → C.cov (pcOf L l) = true → inX C.domL live l → stepL l l' → G l')
    (hret : ∀ l l', G l → C.cov (pcOf L l) = true → inX C.domL live l → C.ret (pcOf L l) = true →
      stepL l l' → C.domL (pcOf L l') = false ∧ C.domR (pcOf L l') = false ∧
        (∀ r, (C.agr (pcOf L l')).1 r = true → C.out.1 r = true) ∧
        (∀ f, (C.agr (pcOf L l')).2 f = true → C.out.2 f = true))
    (hjt : ∀ l l', G l → C.cov (pcOf L l) = true → inX C.domL live l →
      (C.jt (pcOf L l)).isEmpty = false → stepL l l' → pcOf L l' ∈ C.jt (pcOf L l))
    (hreg : ∀ l r, Inv C live G Z l r → C.cov (pcOf L l) = false → C.entry (pcOf L l) = true →
      inX C.domL live l → ∃ DL DR : L.State → Prop, DL l ∧ (∀ u, DL u → inX C.domL live u) ∧
        (∀ u, DR u → inX C.domR live u) ∧
        ∀ l', Run stepL DL l l' → ∃ r', Run stepR DR r r' ∧ Inv C live G Z l' r')
    (hsys : ∀ l r l', Inv C live G Z l r → C.cov (pcOf L l) = true → hand (pcOf L l) = true →
      inX C.domL live l → stepL l l' → ∃ r', stepR r r' ∧ ¬ stepR r r ∧
        MAgree (C.agr (pcOf L l')).1 (C.agr (pcOf L l')).2 Z (L.view l') (L.view r') ∧ Pt C live l')
    (har : ∀ x vs f a, C.ar x ≤ (L.I.opSem x vs f a).1.length := by intros; exact Nat.zero_le _) :
    RelSim stepL stepR (inX C.domL live) (inX C.domR live) (Inv C live G Z) (Inv C live G Z) where
  dom := fun l r ⟨_, ag, pt⟩ => by
    by_cases hl : live (L.view l).aux = true
    · exact inX_iff C ag (pt hl).1
    · have hr : ¬ live (L.view r).aux = true := by rw [← ag.aux]; exact hl
      exact ⟨fun h => absurd h.2 hl, fun h => absurd h.2 hr⟩
  final := fun _ _ h _ => h
  seg := by
    intro l r inv hin
    obtain ⟨g, ag, pt⟩ := inv
    obtain ⟨ok, kv⟩ := pt hin.2
    cases hp : C.cov (pcOf L l)
    case true =>
      have hinR : inX C.domR live r := (inX_iff C ag ok).mp hin
      cases hh : hand (pcOf L l)
      case true =>
        -- a handoff to the environment (a system call): `hsys`
        refine ⟨(· = l), fun u => u = r ∧ ¬ stepR r r, rfl, fun u e => e ▸ hin,
          fun u ⟨e, _⟩ => e ▸ hinR, fun l' run => ?_⟩
        have hs := (Core.Run.single run).1
        obtain ⟨r', hst, hself, ag', pt'⟩ := hsys l r l' ⟨g, ag, pt⟩ hp hh hin hs
        refine ⟨r', .step ⟨rfl, hself⟩ hst (.done ?_), hG l l' g hp hin hs, ag', pt'⟩
        rintro ⟨e, _⟩
        subst e
        exact hself hst
      -- a shared instruction: one step on each side
      have row := hok _ hp
      have kv' := kv
      generalize hpp : pcOf L l = p at row hp ag ok kv'
      have hpr : pcOf L r = p := by rw [← hpp]; exact ag.pc.symm
      simp only [rowOk, Bool.and_eq_true] at row
      obtain ⟨⟨hdL, _⟩, row⟩ := row
      split at row
      · next i j hci hcj =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at row
        obtain ⟨eij, row⟩ := row
        subst eij
        split at row
        · next ops hl =>
          -- the right step and the agreement after it, common to every kind of row
          have hkv : KHolds (C.kv p) (L.view l) := (kv' hdL).1
          have key : ∀ l', stepL l l' → step L codeL P l l' ∧ ∃ t', step L codeR P r t' ∧
              (∀ a, postList C.ar true (C.agr p).1 (C.agr p).2 ops = some a →
                MAgree a.1 a.2 Z (L.view l') (L.view t')) ∧
              KHolds (kvList (some p) (C.kv p) ops).2 (L.view l') ∧
              (MOp.run L.I ops (L.view l)).1 = .ok (L.view l') := by
            intro l' hs
            have hs' := (hsL l l' (hpp ▸ hp) hin (hpp ▸ hh)).mp hs
            refine ⟨hs', ?_⟩
            obtain ⟨i', hci', hok', he⟩ := hs'
            rw [hpp, hci] at hci'
            cases hci'
            have miss := hmiss l i ops g (hpp ▸ hp) hin (hpp ▸ hkv) (hpp ▸ hci) hl
            have hrun := run_ok_of_exec hl he
            have hk := (run_kv L.I ops (pk := some p) (fun q e => by
              cases e; exact hpp) hkv hrun).2
            cases hpost : postList C.ar true (C.agr p).1 (C.agr p).2 ops with
            | none => simp [hpost] at row
            | some a =>
              obtain ⟨ev, res⟩ := Lowered.exec_congr L C.ar har hl hpost ag miss
              rcases res with ⟨hn, _⟩ | ⟨s', t', hs', ht', ag'⟩
              · rw [he] at hn; cases hn
              rw [he] at hs'
              cases hs'
              refine ⟨t', ⟨i, by rw [hpr]; exact hcj,
                (Lowered.instrOk_congr L P hl ev hrun (run_ok_of_exec hl ht')).mp hok', ht'⟩,
                fun a' ha' => ?_, hk, hrun⟩
              cases ha'
              exact ag'
          -- the one-step segment, given the relation after the step
          have one : (∀ l', stepL l l' → ∀ t', step L codeR P r t' →
              (∀ a, postList C.ar true (C.agr p).1 (C.agr p).2 ops = some a →
                MAgree a.1 a.2 Z (L.view l') (L.view t')) →
              KHolds (kvList (some p) (C.kv p) ops).2 (L.view l') →
              (MOp.run L.I ops (L.view l)).1 = .ok (L.view l') → Inv C live G Z l' t') →
              ∃ DL DR : L.State → Prop, DL l ∧ (∀ u, DL u → inX C.domL live u) ∧
                (∀ u, DR u → inX C.domR live u) ∧
                ∀ l', Run stepL DL l l' → ∃ r', Run stepR DR r r' ∧ Inv C live G Z l' r' := by
            intro post
            refine ⟨(· = l), fun u => u = r ∧ ¬ stepR r r, rfl,
              fun u e => e ▸ hin, fun u ⟨e, _⟩ => e ▸ hinR, fun l' run => ?_⟩
            have hs := (Core.Run.single run).1
            obtain ⟨_, t', hst, ag', hk, hrun⟩ := key l' hs
            have hcovR : C.cov (pcOf L r) = true := by rw [hpr]; exact hp
            have hhR : hand (pcOf L r) = false := by rw [hpr, ← hpp]; exact hh
            have hsR' := (hsR r t' hcovR hinR hhR).mpr hst
            refine ⟨t', ?_, post l' hs t' hst ag' hk hrun⟩
            by_cases hself : stepR r r
            · have : t' = r := step_det hst ((hsR r r hcovR hinR hhR).mp hself)
              subst this
              exact .done (fun h => h.2 hself)
            · refine .step ⟨rfl, hself⟩ hsR' (.done ?_)
              rintro ⟨e, _⟩
              subst e
              exact hself hsR'
          split at row
          · next a ss hpost hsucc =>
            apply one
            intro l' hs t' _ ag' hk hrun
            have hpc' : pcOf L l' ∈ ss :=
              run_pc L.I ops hsucc (by
                show (L.view l).pc ∈ [p]
                rw [← hpp]; exact List.mem_singleton_self _) hrun
            have chk := List.all_eq_true.mp row _ hpc'
            simp only [Bool.and_eq_true] at chk
            obtain ⟨⟨⟨okq, subq⟩, kvq⟩, kinq⟩ := chk
            obtain ⟨sr, sf⟩ := subAb_sound hregs subq
            exact ⟨hG l l' g (hpp ▸ hp) hin hs, (ag' a hpost).mono sr sf,
              fun _ => ⟨okq, fun _ => ⟨kvSub_sound kvq hk, kinSub_sound kinq hk⟩⟩⟩
          · next a hpost hsucc =>
            -- a declared return (`hret`) or a declared target set (`hjt`)
            simp only [Bool.or_eq_true, Bool.and_eq_true] at row
            apply one
            intro l' hs t' _ ag' hk _
            have g' := hG l l' g (hpp ▸ hp) hin hs
            rcases row with ⟨hretp, subo⟩ | ⟨hne, hall⟩
            · obtain ⟨hdl, hdr, hsr, hsf⟩ := hret l l' g (hpp ▸ hp) hin (hpp ▸ hretp) hs
              obtain ⟨sr, sf⟩ := subAb_sound hregs subo
              exact ⟨g', ((ag' a hpost).mono sr sf).mono hsr hsf,
                fun _ => ⟨by simp [okPt, hdl, hdr], fun h => by rw [hdl] at h; cases h⟩⟩
            · have hmem := hjt l l' g (hpp ▸ hp) hin (by rw [hpp]; simpa using hne) hs
              rw [hpp] at hmem
              have chk := List.all_eq_true.mp hall _ hmem
              simp only [Bool.and_eq_true] at chk
              obtain ⟨⟨⟨okq, subq⟩, kvq⟩, kinq⟩ := chk
              obtain ⟨sr, sf⟩ := subAb_sound hregs subq
              exact ⟨g', (ag' a hpost).mono sr sf,
                fun _ => ⟨okq, fun _ => ⟨kvSub_sound kvq hk, kinSub_sound kinq hk⟩⟩⟩
          · cases row
        · cases row
      · cases row
    case false =>
      -- a region entry
      have hent : C.entry (pcOf L l) = true := by
        simp only [okPt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
        rcases ok.1 with (h | h) | h
        · rw [hp] at h; cases h
        · exact h
        · rw [hin.1] at h; cases h
      exact hreg l r ⟨g, ag, pt⟩ hp hent hin

theorem relSim (hok : RowsOk C codeL codeR regs) (hregs : ∀ r, r ∈ regs)
    (hmiss : ∀ l i ops, G l → C.cov (pcOf L l) = true → KHolds (C.kv (pcOf L l)) (L.view l) →
      codeL (pcOf L l) = some i → L.lower i = some ops →
      ∀ e ∈ (MOp.run L.I ops (L.view l)).2, MissesRd Z e)
    (hG : ∀ l l', G l → C.cov (pcOf L l) = true → step L codeL P l l' → G l')
    (hret : ∀ l l', G l → C.cov (pcOf L l) = true → C.ret (pcOf L l) = true →
      step L codeL P l l' → C.domL (pcOf L l') = false ∧ C.domR (pcOf L l') = false ∧
        (∀ r, (C.agr (pcOf L l')).1 r = true → C.out.1 r = true) ∧
        (∀ f, (C.agr (pcOf L l')).2 f = true → C.out.2 f = true))
    (hjt : ∀ l l', G l → C.cov (pcOf L l) = true → (C.jt (pcOf L l)).isEmpty = false →
      step L codeL P l l' → pcOf L l' ∈ C.jt (pcOf L l))
    (hreg : ∀ l r, Inv C live G Z l r → C.cov (pcOf L l) = false → C.entry (pcOf L l) = true →
      inX C.domL live l → ∃ DL DR : L.State → Prop, DL l ∧ (∀ u, DL u → inX C.domL live u) ∧
        (∀ u, DR u → inX C.domR live u) ∧
        ∀ l', Run (step L codeL P) DL l l' → ∃ r', Run (step L codeR P) DR r r' ∧ Inv C live G Z l' r')
    (har : ∀ x vs f a, C.ar x ≤ (L.I.opSem x vs f a).1.length := by intros; exact Nat.zero_le _) :
    RelSim (step L codeL P) (step L codeR P) (inX C.domL live) (inX C.domR live)
      (Inv C live G Z) (Inv C live G Z) :=
  K.relSimOn C (hand := fun _ => false) hok hregs (fun _ _ _ _ _ => Iff.rfl)
    (fun _ _ _ _ _ => Iff.rfl)
    (fun l i ops g c _ k => hmiss l i ops g c k) (fun l l' g c _ => hG l l' g c)
    (fun l l' g c _ => hret l l' g c) (fun l l' g c _ => hjt l l' g c) hreg
    (fun _ _ _ _ _ h => by cases h) har

end NoCompiler.Rel.Replace.Ctx.K
