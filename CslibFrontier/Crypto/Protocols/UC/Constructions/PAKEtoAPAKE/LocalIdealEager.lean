/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealEagerSteps
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Hop 1: Exact Equivalence of Ideal Local Execution and Eager-File Ideal Game

This module assembles `eval_idealLocal_eq_idealEager`: exact `0`-error equality between the lazy
simulator execution `idealLocalStep false` and the eager-file ideal game `idealEagerStep`,
dispatched over the per-operation step simulations in `LocalIdealEagerSteps.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_idealLocal_eq_idealEager`: exact output-distribution
  equality between `ProbOracleComp.runWith (idealLocalStep false ...)` and
  `ProbOracleComp.runWith (idealEagerStep ...)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-- Hop 1: exact `0`-error equivalence between the ideal local execution
`ProbOracleComp.runWith (idealLocalStep false ...)` and the eager-file ideal game
`ProbOracleComp.runWith (idealEagerStep ...)`. -/
theorem eval_idealLocal_eq_idealEager (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (ProbOracleComp.runWith
      (idealLocalStep false saltLen outLen keyLen kcLen κ C)
      (Z κ z) (idealLocalInit κ C)).map Prod.fst =
    (ProbOracleComp.runWith
      (idealEagerStep saltLen outLen keyLen kcLen κ C)
      (Z κ z) eagerIdealInit).map Prod.fst := by
  have hstep (q st) (hinv : IdealLocalInv κ C st) :
      (∀ a st', (a, st') ∈ (idealLocalStep false saltLen outLen keyLen kcLen κ C q st).support →
        IdealLocalInv κ C st') ∧
      (idealLocalStep false saltLen outLen keyLen kcLen κ C q st).bind
          (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
        (eagerRelate saltLen outLen κ st).bind
          (idealEagerStep saltLen outLen keyLen kcLen κ C q) := by
    rcases st with ⟨s, f⟩
    rcases q with ⟨i, x⟩ | ⟨⟨_, _⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
    · by_cases hiC : i ∈ C
      · simp only [idealLocalStep, hiC, ↓reduceIte]
        exact eagerRelate_pure_noop hinv fun _ _ => by simp [idealEagerStep, hiC]
      · cases x with
        | storePwdFile _ _ => exact idealLocalStep_sim_storePwdFile _ _ _ _ _ _ _ hiC _ _ _ _ hinv
        | serverSession _ _ => exact idealLocalStep_sim_serverSession _ _ _ _ _ _ _ hiC _ _ _ _ hinv
        | clientSession _ _ _ =>
          exact idealLocalStep_sim_clientSession _ _ _ _ _ _ _ hiC _ _ _ _ _ hinv
        | compromiseFile _ =>
          simp only [idealLocalStep, hiC, ↓reduceIte, fapakeStaticOnInput]
          exact eagerRelate_pure_noop hinv fun _ _ => by simp [idealEagerStep, hiC]
        | poll _ =>
          simp only [idealLocalStep, hiC, ↓reduceIte, fapakeStaticOnInput, fapakeOnInput,
            hinv.isCorrupt_eq_false hiC, Bool.false_eq_true]
          exact eagerRelate_pure_noop hinv fun _ _ => by simp [idealEagerStep, hiC, buildEagerState]
    · simp only [idealLocalStep, pakeToApakeSim, StateT.run, ProbOracleComp.runWith_pure,
        PMF.pure_map]
      exact eagerRelate_pure_noop hinv fun _ _ => rfl
    · cases nq with
      | readPwdFile u => exact idealLocalStep_sim_outerRead _ _ _ _ _ _ _ (.inl ⟨u, rfl⟩) _ _ hinv
      | readServerSalt u =>
        exact idealLocalStep_sim_outerRead _ _ _ _ _ _ _ (.inr (.inl ⟨u, rfl⟩)) _ _ hinv
      | readServerConfirm u =>
        exact idealLocalStep_sim_outerRead _ _ _ _ _ _ _ (.inr (.inr (.inl ⟨u, rfl⟩))) _ _ hinv
      | readClientConfirm u =>
        exact idealLocalStep_sim_outerRead _ _ _ _ _ _ _ (.inr (.inr (.inr ⟨u, rfl⟩))) _ _ hinv
      | deliverSalt _ _ => exact idealLocalStep_sim_deliverSalt _ _ _ _ _ _ _ _ _ _ hinv
      | deliverServerConfirm _ _ =>
        exact idealLocalStep_sim_deliverServerConfirm _ _ _ _ _ _ _ _ _ _ hinv
      | deliverClientConfirm _ _ =>
        exact idealLocalStep_sim_deliverClientConfirm _ _ _ _ _ _ _ _ _ _ hinv
    · fin_cases j
      · rcases sq with ⟨_, _⟩ | bq
        · simp only [idealLocalStep, pakeToApakeSim, StateT.run, ProbOracleComp.runWith_pure,
            PMF.pure_map]
          exact eagerRelate_pure_noop hinv fun _ _ => rfl
        · cases bq with
          | listSessions => exact idealLocalStep_sim_pakeRead _ _ _ _ _ _ _ (.inl rfl) _ _ hinv
          | readSession s' p =>
            exact idealLocalStep_sim_pakeRead _ _ _ _ _ _ _ (.inr ⟨s', p, rfl⟩) _ _ hinv
          | testPwd _ p _ =>
            rcases eq_or_ne p 0 with rfl | hp0
            · exact idealLocalStep_sim_pakeTestPwdServer _ _ _ _ _ _ _ _ _ _ hinv
            · exact idealLocalStep_sim_pakeTestPwdClient _ _ _ _ _ _ _ _ hp0 _ _ _ hinv
          | newKey _ _ _ => exact idealLocalStep_sim_pakeNewKey _ _ _ _ _ _ _ _ _ _ _ hinv
      · exact idealLocalStep_sim_ro _ _ _ _ _ _ _ _ _ hinv
  have hinit : eagerRelate saltLen outLen κ (idealLocalInit κ C) = PMF.pure eagerIdealInit := by
    simp only [eagerRelate, idealLocalInit, List.map_nil, List.filter_nil, sampleMissingFiles,
      PMF.pure_map]
    rfl
  simpa only [hinit, PMF.pure_bind] using ProbOracleComp.runWith_map_fst_simulation_of_invariant
    (idealLocalStep false saltLen outLen keyLen kcLen κ C)
    (idealEagerStep saltLen outLen keyLen kcLen κ C) (eagerRelate saltLen outLen κ)
    (IdealLocalInv κ C) (fun q st hinv => (hstep q st hinv).1)
    (fun q st hinv => (hstep q st hinv).2) (Z κ z) (idealLocalInit κ C) (idealLocalInit_inv κ C)

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
