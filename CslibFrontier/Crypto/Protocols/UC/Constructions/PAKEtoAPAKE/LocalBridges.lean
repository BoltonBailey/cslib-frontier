/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalStep
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Tactic.SuppCases

/-!
# Exact Local-RO Bridges for `PAKE-to-aPAKE`

This module establishes the zero-error structural bridges between the local programmable-RO
`PAKE-to-aPAKE` protocol variants (`pakeToApakeLocalProtocol` vs. `pakeToApakeStaticProtocol`) and
their ideal functionalities (`fapakeUniform` vs. `fapakeStaticUniform`):

1. When both parties are corrupted (`C = {0, 1}`), the real protocol and `(fapake, pakeToApakeSim)`
   have identical execution distributions for every environment.
2. When the server is statically corrupted (`C = {0}`)—the primary aPAKE threat model—or whenever
   the environment satisfies `NoCompromiseLocalEnv`, `allowEnvCompromise = true` (`fapakeUniform`)
   and `allowEnvCompromise = false` (`fapakeStaticUniform`) have identical distributions on both
   the real and ideal sides.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_pakeToApakeLocal_corruptBoth`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_pakeToApakeStatic_corruptBoth`: exact
  zero-error realization when both parties are corrupted (`C = {0, 1}`).
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_pakeToApakeLocal_eq_static_of_corruptServer`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_fapake_eq_static_of_corruptServer`: exact
  equivalence on `C = {0}` for every environment `Z`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_pakeToApakeLocal_eq_static_of_noCompromise`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_fapake_eq_static_of_noCompromise`: exact
  equivalence for every `C` and every `NoCompromiseLocalEnv` environment `Z`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-! ### 1. Both-corrupted (`C = {0, 1}`) exact realization -/

/-- State projection for the both-corrupted (`C = {0, 1}`) exact coupling. -/
private def corruptBothRep (κ : ℕ) (st : RealLocalState) :
    PAKEtoAPAKESimState × APAKEState (List Bool) :=
  ({ secParam := κ, serverCorrupt := true, clientCorrupt := true, roCache := st.ro },
   { secParam := κ, serverCorrupt := true, clientCorrupt := true })

/-- State invariant for the both-corrupted (`C = {0, 1}`) exact coupling. -/
private def CorruptBothInv (κ : ℕ) (st : RealLocalState) : Prop :=
  st.proto = { secParam := κ, serverCorrupt := true, clientCorrupt := true } ∧
  st.pake = { secParam := κ, corrupt0 := true, corrupt1 := true }

/-- Under `C = {0, 1}` with empty file/session tables, `simEvalLocalRO` agrees exactly with
`memoize` on `st.ro`. -/
private theorem simEvalLocalRO_corruptBoth (allowEnvCompromise : Bool)
    (saltLen outLen keyLen : ℕ → ℕ) (κ : ℕ) (hq : PAKEtoAPAKEHashQuery) (st : RealLocalState) :
    ProbOracleComp.runWith (fapakeRoutedKernel allowEnvCompromise keyLen {0, 1})
      (simEvalLocalRO saltLen outLen hq (corruptBothRep κ st).1) (corruptBothRep κ st).2 =
    (memoize (fun _ => BitString.uniformList (outLen κ)) hq st.ro).map fun (v, ro') =>
      ((v, (corruptBothRep κ { st with ro := ro' }).1),
        (corruptBothRep κ { st with ro := ro' }).2) := by
  dsimp only [corruptBothRep]
  unfold simEvalLocalRO memoize
  cases hlk : st.ro.lookup hq with
  | some v =>
    simp only [ProbOracleComp.runWith_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
  | none =>
    simp only [↓reduceIte, simEnsureFile, PAKEtoAPAKESimState.getFile,
      List.lookup_nil, queryIdealBackdoor, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, fapakeRoutedKernel, fapakeOnBackdoor,
      APAKEState.getFile, Option.map_none, ProbComp.eval_pure, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_sample, BitString.eval_uniformBits, PMF.pure_map,
      PMF.pure_bind, PMF.bind_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.map_bind]
    rfl

/-- Subroutine-port step agreement under `C = {0, 1}`. -/
private theorem realLocalStepSub_corruptBoth (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (st : RealLocalState) (hinv : CorruptBothInv κ st) :
    (∀ r st', (r, st') ∈ (realLocalStepSub outLen keyLen kcLen κ {0, 1} j sq st).support →
      CorruptBothInv κ st') ∧
    (realLocalStepSub outLen keyLen kcLen κ {0, 1} j sq st).map
        (fun x => (x.1, corruptBothRep κ x.2)) =
      idealLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ {0, 1}
        (.inr (.inr (.sub j sq))) (corruptBothRep κ st) := by
  obtain ⟨hp, hpk⟩ := hinv
  have hmem : ∀ i : Fin 2, i ∈ ({0, 1} : Finset (Fin 2)) := by
    intro i
    fin_cases i <;> decide
  fin_cases j
  · rcases sq with ⟨i, px⟩ | bq
    · simp only [realLocalStepSub, idealLocalStep, pakeToApakeSim, StateT.run,
        ProbOracleComp.runWith_pure, PMF.pure_map]
      exact ⟨fun _ _ hm => by
        supp_cases hm
        exact ⟨hp, hpk⟩, trivial⟩
    · cases bq with
      | listSessions =>
        simp only [realLocalStepSub, idealLocalStep, pakeToApakeSim, simHandlePakeBackdoor,
          simSyncServerOrder, queryIdealBackdoor, StateT.run, hpk, fpakeOnBackdoor,
          PAKEState.sessionViews, List.map_nil, ProbComp.eval_pure, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, fapakeRoutedKernel, fapakeOnBackdoor,
          APAKEState.sessionViews, ProbOracleComp.runWith_pure,
          PAKEtoAPAKESimState.flushServerKeys, List.foldl_nil, PMF.pure_map, PMF.pure_bind,
          corruptBothRep]
        exact ⟨fun _ _ hm => by
          supp_cases hm
          exact ⟨hp, rfl⟩, trivial⟩
      | readSession sid p | testPwd sid p _ | newKey sid p _ =>
        rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;>
          (simp only [realLocalStepSub, idealLocalStep, pakeToApakeSim, simHandlePakeBackdoor,
            simEnsureServer, PAKEtoAPAKESimState.getClient, List.lookup_nil, Option.map_none,
            StateT.run, hpk, fpakeOnBackdoor, PAKEState.getView, PAKEState.getRecord,
            ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
            PMF.pure_map, PMF.pure_bind, corruptBothRep, one_ne_zero, ↓reduceIte]
           exact ⟨fun _ _ hm => by
             supp_cases hm
             exact ⟨hp, rfl⟩, trivial⟩)
  · have hro_wrap : ∀ (hq : PAKEtoAPAKEHashQuery)
        (mk : List Bool → RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
        (∀ r st', (r, st') ∈ ((memoize (fun _ => BitString.uniformList (outLen κ)) hq st.ro).map
            fun (v, ro') => (mk v, { st with ro := ro' })).support → CorruptBothInv κ st') ∧
        ((memoize (fun _ => BitString.uniformList (outLen κ)) hq st.ro).map
            fun (v, ro') => (mk v, { st with ro := ro' })).map
            (fun x => (x.1, corruptBothRep κ x.2)) =
          (ProbOracleComp.runWith (fapakeRoutedKernel allowEnvCompromise keyLen {0, 1})
            (do
              let r ← simEvalLocalRO saltLen outLen hq (corruptBothRep κ st).1
              pure (mk r.1, r.2))
            (corruptBothRep κ st).2).map fun x => (x.1.1, x.1.2, x.2) := by
      intro hq mk
      simp only [ProbOracleComp.runWith_bind,
        simEvalLocalRO_corruptBoth allowEnvCompromise saltLen outLen keyLen κ hq st,
        PMF.bind_map, PMF.map_bind, PMF.map_comp]
      refine ⟨fun _ _ hm => ?_, ?_⟩
      · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨⟨v, ro'⟩, _, _, rfl⟩
        exact ⟨hp, hpk⟩
      · change PMF.bind (memoize _ hq st.ro) _ = PMF.bind (memoize _ hq st.ro) _
        congr 1
        funext ⟨v, ro'⟩
        dsimp only [Function.comp]
        rw [ProbOracleComp.runWith_pure, PMF.pure_map]
    rcases sq with ⟨i, hq⟩ | hq
    · simpa only [realLocalStepSub, idealLocalStep, pakeToApakeSim, hmem i, ↓reduceIte,
        StateT.run] using hro_wrap hq (fun v => .inr (.inr ⟨1, .inl (some v)⟩))
    · simpa only [realLocalStepSub, idealLocalStep, pakeToApakeSim, StateT.run] using
        hro_wrap hq (fun v => .inr (.inr ⟨1, .inr v⟩))

/-- Exact zero-error local-RO realization when both parties are corrupted (`C = {0, 1}`), holding
for both `allowEnvCompromise = true` (`pakeToApakeLocalProtocol` vs. `fapakeUniform`) and
`allowEnvCompromise = false` (`pakeToApakeStaticProtocol` vs. `fapakeStaticUniform`). -/
private theorem eval_exec_pakeToApake_corruptBoth (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen)
        (pakeToApakeSubProtocols outLen keyLen kcLen))
      (dummyAdversary 2 _ _) {0, 1} Z κ z).eval =
    (exec (selectFapake allowEnvCompromise keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) {0, 1} Z κ z).eval := by
  rw [eval_exec_pakeToApakeLocal_eq_runWith, eval_exec_fapake_sim_eq_runWith]
  have hmem : ∀ i : Fin 2, i ∈ ({0, 1} : Finset (Fin 2)) := by
    intro i
    fin_cases i <;> decide
  have h0 : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  have hstep : ∀ q st, CorruptBothInv κ st →
      (∀ r st', (r, st') ∈ (realLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ
          {0, 1} q st).support → CorruptBothInv κ st') ∧
      (realLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ {0, 1} q st).map
          (fun x => (x.1, corruptBothRep κ x.2)) =
        idealLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ {0, 1} q
          (corruptBothRep κ st) := by
    intro q st hinv
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
    · simp only [realLocalStep, realLocalStepParty, idealLocalStep, hmem i, ↓reduceIte,
        PMF.pure_map]
      exact ⟨fun _ _ hm => by
        supp_cases hm
        exact hinv, trivial⟩
    · simp only [realLocalStep, idealLocalStep, pakeToApakeSim, StateT.run,
        ProbOracleComp.runWith_pure, PMF.pure_map]
      exact ⟨fun _ _ hm => by
        supp_cases hm
        exact hinv, trivial⟩
    · obtain ⟨hp, hpk⟩ := hinv
      cases nq with
      | readPwdFile uid =>
        have hstep1 : idealLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ {0, 1}
            (.inr (.inr (.outer (.readPwdFile uid)))) (corruptBothRep κ st) =
            PMF.pure (.inr (.inl (.pwdFile none)), corruptBothRep κ st) := by
          simp only [idealLocalStep, pakeToApakeSim, simHandleOuterNet, simEnsureFile,
            queryIdealBackdoor, PAKEtoAPAKESimState.getFile, List.lookup_nil, StateT.run,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, fapakeRoutedKernel,
            fapakeOnBackdoor, APAKEState.getFile, ProbComp.eval_pure, ProbOracleComp.runWith_pure,
            PMF.pure_map, PMF.pure_bind, corruptBothRep, Option.map_none, ↓reduceIte]
        rw [hstep1]
        simp only [realLocalStep, realLocalStepOuterNet, hp, PAKEtoAPAKEState.getFile,
          List.lookup_nil, PMF.pure_map]
        exact ⟨fun _ _ hm => by
          supp_cases hm
          exact ⟨hp, hpk⟩, trivial⟩
      | readServerSalt _ | deliverSalt _ _ | readServerConfirm _ | readClientConfirm _
      | deliverServerConfirm _ _ | deliverClientConfirm _ _ =>
        simp only [realLocalStep, realLocalStepOuterNet, idealLocalStep, pakeToApakeSim,
          simHandleOuterNet, h0, h1, ↓reduceIte, StateT.run, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind, corruptBothRep]
        exact ⟨fun _ _ hm => by
          supp_cases hm
          exact ⟨hp, hpk⟩, trivial⟩
    · exact realLocalStepSub_corruptBoth allowEnvCompromise saltLen outLen keyLen kcLen κ j sq st
        hinv
  exact ProbOracleComp.runWith_map_fst_of_invariant
    (realLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ {0, 1})
    (idealLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ {0, 1})
    (corruptBothRep κ) (CorruptBothInv κ)
    (fun q st hi r st' hm => (hstep q st hi).1 r st' hm)
    (fun q st hi => (hstep q st hi).2)
    (Z κ z) (realLocalInit κ {0, 1}) ⟨rfl, rfl⟩

/-- Exact zero-error local-RO realization of unmodified `fapakeUniform` on `C = {0, 1}`. -/
theorem eval_exec_pakeToApakeLocal_corruptBoth (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (dummyAdversary 2 _ _) {0, 1} Z κ z).eval =
    (exec (fapakeUniform keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) {0, 1} Z κ z).eval :=
  eval_exec_pakeToApake_corruptBoth true saltLen outLen keyLen kcLen Z κ z

/-- Exact zero-error local-RO realization of `fapakeStaticUniform` on `C = {0, 1}`. -/
theorem eval_exec_pakeToApakeStatic_corruptBoth (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
      (dummyAdversary 2 _ _) {0, 1} Z κ z).eval =
    (exec (fapakeStaticUniform keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) {0, 1} Z κ z).eval :=
  eval_exec_pakeToApake_corruptBoth false saltLen outLen keyLen kcLen Z κ z

/-! ### 2. Server-corrupted (`C = {0}`) exact equivalence (`fapake` vs. `fapakeStatic`) -/

/-- On `C = {0}`, `pakeToApakeLocalProtocol` (`allowEnvCompromise = true`) and
`pakeToApakeStaticProtocol` (`allowEnvCompromise = false`) have identical distributions for every
environment `Z` (since `0 ∈ C` already blocks honest-server `compromiseFile`). -/
theorem eval_exec_pakeToApakeLocal_eq_static_of_corruptServer
    (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (dummyAdversary 2 _ _) {0} Z κ z).eval =
    (exec (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
      (dummyAdversary 2 _ _) {0} Z κ z).eval := by
  rw [pakeToApakeLocalProtocol, pakeToApakeStaticProtocol,
    eval_exec_pakeToApakeLocal_eq_runWith, eval_exec_pakeToApakeLocal_eq_runWith]
  congr 1
  have hstep : realLocalStep true saltLen outLen keyLen kcLen κ {0} =
      realLocalStep false saltLen outLen keyLen kcLen κ {0} := by
    funext q st
    rcases q with ⟨i, x⟩ | nq
    · cases x with
      | compromiseFile uid =>
        dsimp only [realLocalStep, realLocalStepParty]
        by_cases hi : i ∈ ({0} : Finset (Fin 2))
        · simp only [hi, ↓reduceIte]
        · have hi0 : i ≠ 0 := fun h => hi (h.symm ▸ Finset.mem_singleton_self 0)
          simp only [hi, hi0, ↓reduceIte, decide_false, Bool.and_false]
      | storePwdFile _ _ | serverSession _ _ | clientSession _ _ _ | poll _ => rfl
    · rcases nq with _ | ⟨nq | ⟨j, sq⟩⟩ <;> rfl
  rw [hstep]

/-- `fapakeRoutedKernel true` preserves `serverCorrupt = true` on `C = {0}`. -/
private theorem fapakeRoutedKernel_preserves_serverCorrupt (keyLen : ℕ → ℕ)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
    (f : APAKEState (List Bool)) (hf : f.serverCorrupt = true)
    (r : APAKEIdealNetSpec q) (f' : APAKEState (List Bool))
    (hm : (r, f') ∈ (fapakeRoutedKernel true keyLen {0} q f).support) :
    f'.serverCorrupt = true := by
  rcases q with ⟨i, x⟩ | bq
  · dsimp only [fapakeRoutedKernel] at hm
    by_cases hi : i ∈ ({0} : Finset (Fin 2))
    · simp only [hi, ↓reduceIte] at hm
      supp_cases hm
      exact (fapakeOnInput_preserves_serverCorrupt i x f).trans hf
    · simp only [hi, ↓reduceIte] at hm
      supp_cases hm
      exact hf
  · dsimp only [fapakeRoutedKernel] at hm
    simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨⟨br, f''⟩, hbp, _, rfl⟩
    exact (fapakeOnBackdoor_preserves_serverCorrupt (fun k => BitString.uniformBits (keyLen k))
      bq f hbp).trans hf

/-- On `C = {0}`, `fapakeUniform` and `fapakeStaticUniform` paired with `pakeToApakeSim` have
identical distributions for every environment `Z`. -/
theorem eval_exec_fapake_eq_static_of_corruptServer
    (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (fapakeUniform keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) {0} Z κ z).eval =
    (exec (fapakeStaticUniform keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) {0} Z κ z).eval := by
  change (exec (selectFapake true keyLen).toProtocol _ {0} Z κ z).eval =
    (exec (selectFapake false keyLen).toProtocol _ {0} Z κ z).eval
  rw [eval_exec_fapake_sim_eq_runWith, eval_exec_fapake_sim_eq_runWith]
  have hf_eq : ∀ q f, f.serverCorrupt = true →
      fapakeRoutedKernel true keyLen {0} q f = fapakeRoutedKernel false keyLen {0} q f := by
    intro q f hf
    rcases q with ⟨i, x⟩ | bq
    · dsimp only [fapakeRoutedKernel]
      by_cases hi : i ∈ ({0} : Finset (Fin 2))
      · simp only [hi, ↓reduceIte, Bool.false_eq_true, fapakeStaticOnInput_eq_of_serverCorrupt hf]
      · simp only [hi, ↓reduceIte]
    · rfl
  have hrun_eq : ∀ {α : Type} (prog : ProbOracleComp APAKEIdealNetSpec α)
      (f : APAKEState (List Bool)), f.serverCorrupt = true →
      ProbOracleComp.runWith (fapakeRoutedKernel true keyLen {0}) prog f =
        ProbOracleComp.runWith (fapakeRoutedKernel false keyLen {0}) prog f := by
    intro α prog f hf
    have h := ProbOracleComp.runWith_map_state_of_invariant
      (fapakeRoutedKernel true keyLen {0}) (fapakeRoutedKernel false keyLen {0})
      id (fun st => st.serverCorrupt = true)
      (fapakeRoutedKernel_preserves_serverCorrupt keyLen)
      (fun q st hst => by
        rw [show (fun x : APAKEIdealNetSpec q × APAKEState (List Bool) => (x.1, id x.2)) = id from
          funext fun ⟨_, _⟩ => rfl, PMF.map_id, hf_eq q st hst]
        rfl)
      prog f hf
    rw [show (fun x : α × APAKEState (List Bool) => (x.1, id x.2)) = id from
      funext fun ⟨_, _⟩ => rfl, PMF.map_id] at h
    exact h
  exact ProbOracleComp.runWith_map_fst_of_invariant
    (idealLocalStep true saltLen outLen keyLen kcLen κ {0})
    (idealLocalStep false saltLen outLen keyLen kcLen κ {0})
    id (fun st => st.2.serverCorrupt = true)
    (fun q ⟨s, f⟩ hf r ⟨s', f'⟩ hm => by
      rcases q with ⟨i, x⟩ | aq
      · dsimp only [idealLocalStep] at hm
        by_cases hi : i ∈ ({0} : Finset (Fin 2))
        · simp only [hi, ↓reduceIte] at hm
          supp_cases hm
          exact hf
        · simp only [hi, ↓reduceIte] at hm
          supp_cases hm
          exact (fapakeOnInput_preserves_serverCorrupt i x f).trans hf
      · dsimp only [idealLocalStep] at hm
        simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨⟨⟨r', s''⟩, f''⟩, hsup, _, hEq⟩
        cases hEq
        exact ProbOracleComp.runWith_invariant (fapakeRoutedKernel true keyLen {0})
          (fun st => st.serverCorrupt = true)
          (fapakeRoutedKernel_preserves_serverCorrupt keyLen) _ f hf _ f'' hsup)
    (fun q ⟨s, f⟩ hf => by
      rw [show (fun x : PAKEtoAPAKELocalExecSpec q ×
            (PAKEtoAPAKESimState × APAKEState (List Bool)) =>
          (x.1, id x.2)) = id from funext fun ⟨_, _⟩ => rfl, PMF.map_id]
      rcases q with ⟨i, x⟩ | aq
      · dsimp only [idealLocalStep]
        by_cases hi : i ∈ ({0} : Finset (Fin 2))
        · simp only [hi, ↓reduceIte]
          rfl
        · simp only [hi, ↓reduceIte, Bool.false_eq_true, id_eq,
            fapakeStaticOnInput_eq_of_serverCorrupt hf]
      · dsimp only [idealLocalStep]
        rw [hrun_eq _ f hf]
        rfl)
    (Z κ z) (idealLocalInit κ {0}) rfl

/-! ### 3. `NoCompromiseLocalEnv` exact equivalence (`fapake` vs. `fapakeStatic`) -/

/-- On any `NoCompromiseLocalEnv` environment, `pakeToApakeLocalProtocol` and
`pakeToApakeStaticProtocol` have identical distributions for every `C : Finset (Fin 2)`. -/
theorem eval_exec_pakeToApakeLocal_eq_static_of_noCompromise
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (C : Finset (Fin 2))
    {Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)}
    (hZ : NoCompromiseLocalEnv Z) (κ : ℕ) (z : List Bool) :
    (exec (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (dummyAdversary 2 _ _) C Z κ z).eval =
    (exec (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
      (dummyAdversary 2 _ _) C Z κ z).eval := by
  rw [pakeToApakeLocalProtocol, pakeToApakeStaticProtocol,
    eval_exec_pakeToApakeLocal_eq_runWith, eval_exec_pakeToApakeLocal_eq_runWith]
  congr 1
  refine (hZ κ z).runWith_congr (fun q st hq => ?_) (realLocalInit κ C)
  rcases q with ⟨i, x⟩ | nq
  · cases x with
    | compromiseFile uid =>
      by_cases hi : i = 0
      · subst hi
        exact False.elim hq
      · dsimp only [realLocalStep, realLocalStepParty]
        by_cases hic : i ∈ C <;> simp only [hic, hi, ↓reduceIte, decide_false, Bool.and_false]
    | storePwdFile _ _ | serverSession _ _ | clientSession _ _ _ | poll _ => rfl
  · rcases nq with _ | ⟨nq | ⟨j, sq⟩⟩ <;> rfl

/-- Predicate selecting ideal backdoor queries (excluding party-input queries). -/
private def IsIdealBackdoorQ : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)) → Prop
  | .inl _ => False
  | .inr _ => True

private theorem queryIdealBackdoor_queries_backdoor (bq : APAKEBackQ (List Bool)) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (queryIdealBackdoor (fun q => ProbOracleComp.query q) bq) :=
  OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) fun _ => .pure _

/-- `simEnsureFile` only issues ideal backdoor queries. -/
private theorem simEnsureFile_queries_backdoor (saltLen outLen : ℕ → ℕ)
    (uid : APAKEUserId) (st : PAKEtoAPAKESimState) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (simEnsureFile saltLen outLen (fun q => ProbOracleComp.query q) uid st) := by
  unfold simEnsureFile
  split
  · exact .pure _
  · refine (queryIdealBackdoor_queries_backdoor _).bind fun br => ?_
    repeat' split
    all_goals first
      | exact .pure _
      | exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ =>
          (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => .pure _

/-- `simEnsureServer` only issues ideal backdoor queries. -/
private theorem simEnsureServer_queries_backdoor (saltLen outLen : ℕ → ℕ)
    (sid : PAKESessionId) (st : PAKEtoAPAKESimState) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid st) := by
  unfold simEnsureServer
  split_ifs
  · exact .pure _
  · split
    · exact .pure _
    · refine (queryIdealBackdoor_queries_backdoor _).bind fun br => ?_
      repeat' split
      all_goals first
        | exact .pure _
        | exact (simEnsureFile_queries_backdoor saltLen outLen _ _).bind fun _ => .pure _

/-- `simEvalLocalRO` only issues ideal backdoor queries. -/
private theorem simEvalLocalRO_queries_backdoor (saltLen outLen : ℕ → ℕ)
    (hq : PAKEtoAPAKEHashQuery) (st : PAKEtoAPAKESimState) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (simEvalLocalRO saltLen outLen hq st) := by
  unfold simEvalLocalRO
  repeat' split
  all_goals first
    | exact .pure _
    | exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => .pure _
    | (refine (simEnsureFile_queries_backdoor saltLen outLen _ _).bind fun ⟨mf, s₁⟩ => ?_
       repeat' split
       all_goals first
         | exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => .pure _
         | (refine (queryIdealBackdoor_queries_backdoor _).bind fun br => ?_
            repeat' split
            all_goals first
              | exact .pure _
              | exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => .pure _))

/-- `simHandleOuterNet` only issues ideal backdoor queries. -/
private theorem simHandleOuterNet_queries_backdoor (saltLen outLen : ℕ → ℕ)
    (nq : PAKEtoAPAKENetQ) (s : PAKEtoAPAKESimState) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (simHandleOuterNet saltLen outLen (fun q => ProbOracleComp.query q) nq s) := by
  cases nq <;> dsimp only [simHandleOuterNet]
  all_goals repeat' split
  all_goals first
    | exact .pure _
    | exact (simEnsureFile_queries_backdoor saltLen outLen _ _).bind fun _ => .pure _
    | exact (queryIdealBackdoor_queries_backdoor _).bind fun _ => .pure _
    | exact (simEnsureServer_queries_backdoor saltLen outLen _ _).bind fun _ =>
        (queryIdealBackdoor_queries_backdoor _).bind fun _ => .pure _
    | (refine (queryIdealBackdoor_queries_backdoor _).bind fun br => ?_
       repeat' split
       all_goals exact .pure _)
    | (refine (simEnsureServer_queries_backdoor saltLen outLen _ _).bind fun ⟨msv, _⟩ => ?_
       repeat' split
       all_goals first
         | exact .pure _
         | exact (queryIdealBackdoor_queries_backdoor _).bind fun _ => .pure _)

/-- `simHandlePakeBackdoor` only issues ideal backdoor queries. -/
private theorem simHandlePakeBackdoor_queries_backdoor (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (bq : PAKEBackQ PAKEKeyBundle) (s : PAKEtoAPAKESimState) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (simHandlePakeBackdoor saltLen outLen keyLen kcLen
        (fun q => ProbOracleComp.query q)
        (fun uid salt rw st => pure (findHashPreimage uid salt rw st.roCache)) bq s) := by
  have hpre : ∀ (sid : PAKESessionId) (p : Fin 2) (mpw : Option (List Bool))
      (mkSome : Option APAKEBackR → PAKEBackR × PAKEtoAPAKESimState)
      (mkNone : PAKEBackR × PAKEtoAPAKESimState),
      ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
        (do
          let mpw' ← (pure mpw : ProbOracleComp APAKEIdealNetSpec (Option (List Bool)))
          match mpw' with
          | some pw =>
            let br ← queryIdealBackdoor (fun q => ProbOracleComp.query q) (.testPwd sid p pw)
            pure (mkSome br)
          | none => pure mkNone) := by
    intro sid p mpw mkSome mkNone
    refine OracleComp.QueriesSatisfy.bind (.pure _) fun mpw' => ?_
    cases mpw' with
    | some _ => exact (queryIdealBackdoor_queries_backdoor _).bind fun _ => .pure _
    | none => exact .pure _
  cases bq <;> dsimp only [simHandlePakeBackdoor, simSyncServerOrder]
  all_goals repeat' split
  all_goals first
    | exact .pure _
    | exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => .pure _
    | exact ((queryIdealBackdoor_queries_backdoor _).bind fun _ => .pure _).bind fun _ => .pure _
    | exact (simEnsureServer_queries_backdoor saltLen outLen _ _).bind fun _ => .pure _
    | exact hpre _ _ _ _ _
    | (refine (simEnsureServer_queries_backdoor saltLen outLen _ _).bind fun ⟨msv, _⟩ => ?_
       repeat' split
       all_goals first
         | exact .pure _
         | exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => .pure _
         | exact hpre _ _ _ _ _)
    | (refine (simEnsureFile_queries_backdoor saltLen outLen _ _).bind fun ⟨mf, _⟩ => ?_
       repeat' split
       all_goals first
         | exact hpre _ _ _ _ _
         | exact (queryIdealBackdoor_queries_backdoor _).bind fun _ => .pure _)

/-- Every handle call of `pakeToApakeSim` only issues ideal backdoor queries. -/
private theorem pakeToApakeSim_queries_backdoor (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (aq : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ) (s : PAKEtoAPAKESimState) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (((pakeToApakeSim saltLen outLen keyLen kcLen κ C).handle aq).run s) := by
  rcases aq with ⟨i, x⟩ | ⟨nq | ⟨j, sq⟩⟩
  · exact .pure _
  · dsimp only [pakeToApakeSim, StateT.run]
    exact (simHandleOuterNet_queries_backdoor saltLen outLen nq s).bind fun _ => .pure _
  · fin_cases j
    · rcases sq with ⟨i, px⟩ | bq
      · exact .pure _
      · dsimp only [pakeToApakeSim, StateT.run]
        exact (simHandlePakeBackdoor_queries_backdoor saltLen outLen keyLen kcLen bq s).bind
          fun _ => .pure _
    · rcases sq with ⟨i, hq⟩ | hq
      · dsimp only [pakeToApakeSim, StateT.run]
        split_ifs
        · exact (simEvalLocalRO_queries_backdoor saltLen outLen hq s).bind fun _ => .pure _
        · exact .pure _
      · dsimp only [pakeToApakeSim, StateT.run]
        exact (simEvalLocalRO_queries_backdoor saltLen outLen hq s).bind fun _ => .pure _

/-- On any `NoCompromiseLocalEnv` environment, `fapakeUniform` and `fapakeStaticUniform` paired
with `pakeToApakeSim` have identical distributions for every `C : Finset (Fin 2)`. -/
theorem eval_exec_fapake_eq_static_of_noCompromise
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (C : Finset (Fin 2))
    {Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)}
    (hZ : NoCompromiseLocalEnv Z) (κ : ℕ) (z : List Bool) :
    (exec (fapakeUniform keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) C Z κ z).eval =
    (exec (fapakeStaticUniform keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) C Z κ z).eval := by
  change (exec (selectFapake true keyLen).toProtocol _ C Z κ z).eval =
    (exec (selectFapake false keyLen).toProtocol _ C Z κ z).eval
  rw [eval_exec_fapake_sim_eq_runWith, eval_exec_fapake_sim_eq_runWith]
  congr 1
  refine (hZ κ z).runWith_congr (fun q ⟨s, f⟩ hq => ?_) (idealLocalInit κ C)
  rcases q with ⟨i, x⟩ | aq
  · dsimp only [idealLocalStep]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte, Bool.false_eq_true]
      have hnc : ∀ u, i = 0 → x ≠ .compromiseFile u := by
        intro u hi0 hx
        subst hi0
        subst hx
        exact hq
      rw [fapakeStaticOnInput_eq_of_noCompromise f i x hnc]
  · dsimp only [idealLocalStep]
    congr 1
    refine (pakeToApakeSim_queries_backdoor saltLen outLen keyLen kcLen κ C aq s).runWith_congr
      (fun r f' hr => ?_) f
    rcases r with ⟨_, _⟩ | bq
    · exact False.elim hr
    · rfl

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
