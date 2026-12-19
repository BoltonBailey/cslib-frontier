/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Ports
import CslibFrontier.Tactic.SuppCases

/-!
# Internal Single-Step Support Classification for `roCommitSim`

Internal helpers shared by `ROCommitment.Certificates` and `ROCommitment.Realize`:
classifies every supported transition of `roCommitSim` (`SimStepCase`) and proves
`lt_two_pow_dyadic`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.SimStepCase`: nine-branch support classification
  covering every transition of `roCommitSim saltBits outBits`.

## Main results

* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.lt_two_pow_dyadic`: every value in the support of
  `dyadicSample bits κ` is strictly below `2 ^ bits κ`.
* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.roCommitSim_step_cases`: every supported
  single-step transition of `roCommitSim` falls into `SimStepCase`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ROCommitmentInternal

open Cslib.Probability Turing.MultiTapeTM

/-- Every sample in the support of `dyadicSample bits κ` is strictly below `2 ^ bits κ`. -/
theorem lt_two_pow_dyadic {bits : ℕ → ℕ} {κ y : ℕ}
    (hy : y ∈ (dyadicSample bits κ).eval.support) : y < 2 ^ bits κ := by
  by_contra h
  rw [PMF.mem_support_iff, eval_dyadicSample_apply] at hy
  simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hy

/-- Single-step support classification for `roCommitSim saltBits outBits`. -/
inductive SimStepCase (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : ROCommitRoutedQ) (s : ROCommitSimState) (r : ROCommitRoutedR)
    (s' : ROCommitSimState) : Prop
  | stay (hr : (roCommitRealNetPort.reply r).length ≤ 4) (hs : s' = s)
  | oldCommit (h : ℕ) (hsc : s.simCommit = some h)
      (hr : r = .inr (.inl (.commitMsg (some h)))) (hs : s' = s)
  | newCommit (h : ℕ) (hsc : s.simCommit = none) (hh : h < 2 ^ outBits κ)
      (hr : r = .inr (.inl (.commitMsg (some h)))) (hs : s' = { s with simCommit := some h })
  | oldOpen (o : ROCommitQuery) (hso : s.simOpen = some o)
      (hr : r = .inr (.inl (.openMsg (some o)))) (hs : s' = s)
  | newOpen (b : Bool) (rv h : ℕ) (hso : s.simOpen = none) (hrv : rv < 2 ^ saltBits κ)
      (hh : s.simCommit = some h ∨ s.simCommit = none ∧ h < 2 ^ outBits κ)
      (hr : r = .inr (.inl (.openMsg (some (b, rv)))))
      (hs : s' = ⟨((b, rv), h) :: s.cache, some h, some (b, rv), s.recState, s.extracted⟩)
  | delCommit (c : ℕ) (hq : q = .inr (.inl (.deliverCommit c))) (hwait : s.recState = .waiting)
      (sc' : Option ℕ) (rs' : ROCommitSimRec) (ex' : Option Bool)
      (hsc : sc' = s.simCommit ∨ s.simCommit = none ∧ ∃ h < 2 ^ outBits κ, sc' = some h)
      (hrs : rs' = .waiting ∨ rs' = .committed c ∧ ((0 : Fin 2) ∈ C ∨ sc' = some c))
      (hr : r = .inr (.inl .ack)) (hs : s' = ⟨s.cache, sc', s.simOpen, rs', ex'⟩)
  | delOpenReveal (b : Bool) (rv hRec : ℕ) (h0 : (0 : Fin 2) ∉ C)
      (hrec : s.recState = .committed hRec) (hso : s.simOpen = none) (hrv : rv < 2 ^ saltBits κ)
      (rs' : ROCommitSimRec) (hrs : rs' = .committed hRec ∨ rs' = .opened)
      (hr : r = .inr (.inl .ack))
      (hs : s' = ⟨((b, rv), hRec) :: s.cache, s.simCommit, some (b, rv), rs', s.extracted⟩)
  | closeRec (hRec : ℕ) (hrec : s.recState = .committed hRec)
      (hr : r = .inr (.inl .ack)) (hs : s' = { s with recState := .opened })
  | roEval (rq : ROCommitQuery) (v : ℕ) (ca' : List (ROCommitQuery × ℕ)) (rs' : ROCommitSimRec)
      (hqL : (encNat rq.2).length ≤ (roCommitRealNetPort.query q).length)
      (hm : (v, ca') ∈ (memoize (fun _ => (dyadicSample outBits κ).eval) rq s.cache).support)
      (hrs : rs' = s.recState ∨ (∃ hRec, s.recState = .committed hRec) ∧ rs' = .opened)
      (hr : r = .inr (.inl .ack) ∨ r = .inr (.inr (.inl (some v))) ∨ r = .inr (.inr (.inr v)))
      (hs : s' = ⟨ca', s.simCommit, s.simOpen, rs', s.extracted⟩)

private abbrev idSpec := probOracleSpec (netSpec ComIdealNetQ ComIdealNetR)

private theorem stayP {sb ob : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : ROCommitRoutedQ}
    {s : ROCommitSimState} {r : ROCommitRoutedR} {y : ROCommitRoutedR × ROCommitSimState}
    (hr : (roCommitRealNetPort.reply r).length ≤ 4)
    (hy : y ∈ OracleComp.support (spec := idSpec) (pure (r, s))) :
    SimStepCase sb ob κ C q s y.1 y.2 :=
  OracleComp.eq_of_mem_supportWith_pure hy ▸ .stay hr rfl

private theorem supp_lt {bits : ℕ → ℕ} {κ v : ℕ}
    (h : v ∈ OracleComp.supportWith (fun _ => Set.univ)
      (ProbOracleComp.sample (spec := netSpec ComIdealNetQ ComIdealNetR) (dyadicSample bits κ))) :
    v < 2 ^ bits κ :=
  lt_two_pow_dyadic (by rwa [← ProbOracleComp.support_sample])

private theorem supp_ro {ob : ℕ → ℕ} {κ : ℕ} {rq : ROCommitQuery} {s : ROCommitSimState}
    {z : ℕ × ROCommitSimState} (h : z ∈ OracleComp.support ((simROEval ob κ rq).run s)) :
    ∃ ca', (z.1, ca') ∈ (memoize (fun _ => (dyadicSample ob κ).eval) rq s.cache).support ∧
      z.2 = { s with cache := ca' } := by
  rcases z with ⟨v, s'⟩
  supp_cases h [simROEval, StateT.run] with ⟨⟨_, ca'⟩, hm, rfl, rfl⟩
  change (v, ca') ∈ OracleComp.support (ProbOracleComp.sample _) at hm
  rw [ProbOracleComp.support_sample, ProbComp.eval_memoize] at hm
  exact ⟨ca', hm, rfl⟩

private theorem supp_ro_pure {sb ob : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : ROCommitRoutedQ}
    {rq : ROCommitQuery} {s : ROCommitSimState} {wrap : ℕ → ROCommitRoutedR}
    {y : ROCommitRoutedR × ROCommitSimState}
    (hqL : (encNat rq.2).length ≤ (roCommitRealNetPort.query q).length)
    (hw : ∀ v, wrap v = .inr (.inl .ack) ∨ wrap v = .inr (.inr (.inl (some v))) ∨
      wrap v = .inr (.inr (.inr v)))
    (hy : y ∈ OracleComp.support (spec := idSpec)
      ((simROEval ob κ rq).run s >>= fun z => pure (wrap z.1, z.2))) :
    SimStepCase sb ob κ C q s y.1 y.2 := by
  supp_cases hy with ⟨⟨v, _⟩, hs₁, rfl⟩
  obtain ⟨ca', hm, rfl⟩ := supp_ro hs₁
  exact .roEval rq v ca' s.recState hqL hm (.inl rfl) (hw v) rfl

private theorem step_read_aux {sb ob : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : ROCommitRoutedQ}
    {s : ROCommitSimState} {y : ROCommitRoutedR × ROCommitSimState} {α : Type}
    (opt : Option α) (rNone : ROCommitRoutedR) (rSome : α → ROCommitRoutedR)
    {prog : ProbOracleComp (netSpec ComIdealNetQ ComIdealNetR) (ROCommitRoutedR × ROCommitSimState)}
    (hy : y ∈ OracleComp.support (spec := idSpec) prog)
    (hrNone : (roCommitRealNetPort.reply rNone).length ≤ 4)
    (heq0 : (0 : Fin 2) ∈ C → prog = pure (rNone, s))
    (heqSome : (0 : Fin 2) ∉ C → ∀ a, opt = some a → prog = pure (rSome a, s))
    (hSome : ∀ a, opt = some a → SimStepCase sb ob κ C q s (rSome a) s)
    (hNone : (0 : Fin 2) ∉ C → opt = none → y ∈ OracleComp.support (spec := idSpec) prog →
      SimStepCase sb ob κ C q s y.1 y.2) :
    SimStepCase sb ob κ C q s y.1 y.2 := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · rw [heq0 h0] at hy
    exact stayP hrNone hy
  cases hopt : opt with
  | some a =>
    supp_cases hy [heqSome h0 a hopt]
    exact hSome a hopt
  | none =>
    exact hNone h0 hopt hy

private theorem step_readCommit (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : ROCommitSimState) {y : ROCommitRoutedR × ROCommitSimState}
    (hy : y ∈ OracleComp.support
      (((roCommitSim sb ob κ C).handle (.inr (.inl .readCommit))).run s)) :
    SimStepCase sb ob κ C (.inr (.inl .readCommit)) s y.1 y.2 := by
  refine step_read_aux s.simCommit (.inr (.inl (.commitMsg none)))
    (fun h => .inr (.inl (.commitMsg (some h)))) hy (by decide)
    (fun h0 => by simp [roCommitSim, StateT.run, h0])
    (fun h0 h hsc => by simp [roCommitSim, StateT.run, h0, hsc])
    (fun h hsc => .oldCommit h hsc rfl rfl)
    fun h0 hsc h1 => ?_
  supp_cases h1 [roCommitSim, StateT.run, h0, hsc] with ⟨res, _, h2⟩
  rcases res with _ | (_ | _) <;> try exact stayP (by decide) h2
  supp_cases h2 with ⟨h, hh, rfl⟩
  exact .newCommit h hsc (supp_lt hh) rfl rfl

private theorem step_readOpen (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : ROCommitSimState) {y : ROCommitRoutedR × ROCommitSimState}
    (hy : y ∈ OracleComp.support
      (((roCommitSim sb ob κ C).handle (.inr (.inl .readOpen))).run s)) :
    SimStepCase sb ob κ C (.inr (.inl .readOpen)) s y.1 y.2 := by
  refine step_read_aux s.simOpen (.inr (.inl (.openMsg none)))
    (fun o => .inr (.inl (.openMsg (some o)))) hy (by decide)
    (fun h0 => by simp [roCommitSim, StateT.run, h0])
    (fun h0 o hso => by simp [roCommitSim, StateT.run, h0, hso])
    (fun o hso => .oldOpen o hso rfl rfl)
    fun h0 hso h1 => ?_
  supp_cases h1 [roCommitSim, StateT.run, h0, hso] with ⟨res, _, h2⟩
  rcases res with _ | (_ | (_ | b)) <;> try exact stayP (by decide) h2
  cases hsc : s.simCommit with
  | some h =>
    supp_cases h2 [hsc] with ⟨rv, hrv, rfl⟩
    exact .newOpen b rv h hso (supp_lt hrv) (.inl hsc) rfl rfl
  | none =>
    supp_cases h2 [hsc] with ⟨h, hh, rv, hrv, rfl⟩
    exact .newOpen b rv h hso (supp_lt hrv) (.inr ⟨hsc, supp_lt hh⟩) rfl rfl

private theorem step_delCommit (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (c : ℕ)
    (s : ROCommitSimState) {y : ROCommitRoutedR × ROCommitSimState}
    (hy : y ∈ OracleComp.support
      (((roCommitSim sb ob κ C).handle (.inr (.inl (.deliverCommit c)))).run s)) :
    SimStepCase sb ob κ C (.inr (.inl (.deliverCommit c))) s y.1 y.2 := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · supp_cases hy [roCommitSim, StateT.run, h1, ↓reduceIte]
    exact .stay (by simp [ro_commit_simps]) rfl
  cases hrs : s.recState with
  | committed _ | opened =>
    supp_cases hy [roCommitSim, StateT.run, h1, hrs, ↓reduceIte]
    exact .stay (by simp [ro_commit_simps]) rfl
  | waiting =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · supp_cases hy [roCommitSim, StateT.run, h1, hrs, h0, ↓reduceIte] with ⟨_, _, _, _, rfl⟩
      exact .delCommit c rfl hrs _ _ _ (.inl rfl) (.inr ⟨rfl, .inl h0⟩) rfl rfl
    cases hsc : s.simCommit with
    | some h =>
      supp_cases hy [roCommitSim, StateT.run, h1, hrs, h0, hsc, ↓reduceIte] with
        ⟨hch, _, _, rfl⟩ | ⟨_, rfl⟩
      · exact .delCommit c rfl hrs s.simCommit (.committed c) s.extracted (.inl rfl)
          (.inr ⟨rfl, .inr (hch ▸ hsc)⟩) rfl (by simp only [hsc, hch])
      · exact .stay (by simp [ro_commit_simps]) rfl
    | none =>
      supp_cases hy [roCommitSim, StateT.run, h1, hrs, h0, hsc, ↓reduceIte] with ⟨res, _, h2⟩
      rcases res with _ | (_ | _) <;> try exact stayP (by decide) h2
      supp_cases h2 with ⟨h, hh, ⟨hch, _, _, rfl⟩ | ⟨_, rfl⟩⟩
      · exact .delCommit c rfl hrs (some h) (.committed c) s.extracted
          (.inr ⟨hsc, h, supp_lt hh, rfl⟩) (.inr ⟨rfl, .inr (hch ▸ rfl)⟩) rfl (by simp only [hch])
      · exact .delCommit c rfl hrs (some h) .waiting s.extracted
          (.inr ⟨hsc, h, supp_lt hh, rfl⟩) (.inl rfl) rfl rfl

private theorem step_delOpen (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (o : ROCommitQuery)
    (s : ROCommitSimState) {y : ROCommitRoutedR × ROCommitSimState}
    (hy : y ∈ OracleComp.support
      (((roCommitSim sb ob κ C).handle (.inr (.inl (.deliverOpen o)))).run s)) :
    SimStepCase sb ob κ C (.inr (.inl (.deliverOpen o))) s y.1 y.2 := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · supp_cases hy [roCommitSim, StateT.run, h1, ↓reduceIte]
    exact .stay (by simp [ro_commit_simps]) rfl
  cases hrs : s.recState with
  | waiting | opened =>
    supp_cases hy [roCommitSim, StateT.run, h1, hrs, ↓reduceIte]
    exact .stay (by simp [ro_commit_simps]) rfl
  | committed hRec =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · supp_cases hy [roCommitSim, StateT.run, h1, hrs, h0, ↓reduceIte] with ⟨⟨v, _⟩, hs₁, h2⟩
      obtain ⟨ca', hm, rfl⟩ := supp_ro hs₁
      have hqL := length_encNat_le_roCommitRealNetPort_deliverOpen o
      rcases h2 with ⟨hc, _, _, _, _, rfl⟩ | ⟨_, rfl⟩
      · exact .roEval o v ca' .opened hqL hm (.inr ⟨⟨hRec, hrs⟩, rfl⟩) (.inl rfl)
          (by simp only [hc.2])
      · exact .roEval o v ca' s.recState hqL hm (.inl rfl) (.inl rfl) rfl
    cases hso : s.simOpen with
    | some o' =>
      supp_cases hy [roCommitSim, StateT.run, h1, hrs, h0, hso, ↓reduceIte] with
        ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
      · exact .closeRec hRec hrs rfl (by simp only [hso])
      · exact .stay (by simp [ro_commit_simps]) rfl
    | none =>
      supp_cases hy [roCommitSim, StateT.run, h1, hrs, h0, hso, ↓reduceIte] with ⟨res, _, h2⟩
      rcases res with _ | (_ | (_ | b)) <;> try exact stayP (by decide) h2
      supp_cases h2 with ⟨rv, hrv, ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩⟩
      · exact .delOpenReveal b rv hRec h0 hrs hso (supp_lt hrv) .opened (.inr rfl) rfl rfl
      · exact .delOpenReveal b rv hRec h0 hrs hso (supp_lt hrv) (.committed hRec) (.inl rfl) rfl rfl

/-- Every supported single-step transition of `roCommitSim` falls into `SimStepCase`. -/
theorem roCommitSim_step_cases (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : ROCommitRoutedQ) (s : ROCommitSimState) {y : ROCommitRoutedR × ROCommitSimState}
    (hy : y ∈ OracleComp.support (((roCommitSim saltBits outBits κ C).handle q).run s)) :
    SimStepCase saltBits outBits κ C q s y.1 y.2 := by
  rcases q with _ | ((_ | _ | c | o) | (⟨i, rq⟩ | rq))
  · exact stayP (by decide) hy
  · exact step_readCommit saltBits outBits κ C s hy
  · exact step_readOpen saltBits outBits κ C s hy
  · exact step_delCommit saltBits outBits κ C c s hy
  · exact step_delOpen saltBits outBits κ C o s hy
  · dsimp only [roCommitSim, StateT.run] at hy
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy
    · exact supp_ro_pure (length_encNat_le_roCommitRealNetPort_roParty i rq)
        (fun _ => .inr (.inl rfl)) hy
    · exact stayP (by decide) hy
  · exact supp_ro_pure (length_encNat_le_roCommitRealNetPort_roBack rq)
      (fun _ => .inr (.inr rfl)) hy

end Cslib.Crypto.Protocols.UC.ROCommitmentInternal

end
