/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalStep
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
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

private theorem corruptBoth_pure_step {α : Type} {κ : ℕ} {a : α} {st : RealLocalState}
    (hinv : CorruptBothInv κ st) :
    (∀ r st', (r, st') ∈ (PMF.pure (a, st)).support → CorruptBothInv κ st') ∧ True := by
  refine ⟨fun _ _ hm => ?_, trivial⟩
  supp_cases hm
  exact hinv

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
  | some v => simp only [runWith_norm, pmf_norm]
  | none =>
    simp only [↓reduceIte, simEnsureFile, PAKEtoAPAKESimState.getFile,
      List.lookup_nil, queryIdealBackdoor, fapakeRoutedKernel, fapakeOnBackdoor,
      APAKEState.getFile, Option.map_none, BitString.eval_uniformBits, runWith_norm, pmf_norm]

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
    · simp only [realLocalStepSub, idealLocalStep, pakeToApakeSim, StateT.run, runWith_norm,
        pmf_norm]
      exact corruptBoth_pure_step ⟨hp, hpk⟩
    · cases bq with
      | listSessions =>
        simp only [realLocalStepSub, idealLocalStep, pakeToApakeSim, simHandlePakeBackdoor,
          simSyncServerOrder, queryIdealBackdoor, StateT.run, hpk, fpakeOnBackdoor,
          PAKEState.sessionViews, List.map_nil, fapakeRoutedKernel, fapakeOnBackdoor,
          APAKEState.sessionViews, PAKEtoAPAKESimState.flushServerKeys, List.foldl_nil,
          corruptBothRep, runWith_norm, pmf_norm]
        exact corruptBoth_pure_step (st := ⟨st.proto, _, st.ro⟩) ⟨hp, rfl⟩
      | readSession sid p | testPwd sid p _ | newKey sid p _ =>
        rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;>
          (simp only [realLocalStepSub, idealLocalStep, pakeToApakeSim, simHandlePakeBackdoor,
            simEnsureServer, PAKEtoAPAKESimState.getClient, List.lookup_nil, Option.map_none,
            StateT.run, hpk, fpakeOnBackdoor, PAKEState.getView, PAKEState.getRecord,
            corruptBothRep, one_ne_zero, ↓reduceIte, runWith_norm, pmf_norm]
           exact corruptBoth_pure_step (st := ⟨st.proto, _, st.ro⟩) ⟨hp, rfl⟩)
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
      simp only [simEvalLocalRO_corruptBoth allowEnvCompromise saltLen outLen keyLen κ hq st,
        runWith_norm, pmf_norm]
      refine ⟨fun _ _ hm => ?_, rfl⟩
      supp_cases hm
      exact ⟨hp, hpk⟩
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
    (exec (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen)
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
      exact corruptBoth_pure_step hinv
    · simp only [realLocalStep, idealLocalStep, pakeToApakeSim, StateT.run, runWith_norm, pmf_norm]
      exact corruptBoth_pure_step hinv
    · obtain ⟨hp, hpk⟩ := hinv
      cases nq with
      | readPwdFile uid =>
        simp only [realLocalStep, realLocalStepOuterNet, idealLocalStep, pakeToApakeSim,
          simHandleOuterNet, simEnsureFile, queryIdealBackdoor, PAKEtoAPAKEState.getFile,
          PAKEtoAPAKESimState.getFile, List.lookup_nil, StateT.run, fapakeRoutedKernel,
          fapakeOnBackdoor, APAKEState.getFile, corruptBothRep, hp, Option.map_none, ↓reduceIte,
          runWith_norm, pmf_norm]
        exact corruptBoth_pure_step ⟨hp, hpk⟩
      | readServerSalt _ | deliverSalt _ _ | readServerConfirm _ | readClientConfirm _
      | deliverServerConfirm _ _ | deliverClientConfirm _ _ =>
        simp only [realLocalStep, realLocalStepOuterNet, idealLocalStep, pakeToApakeSim,
          simHandleOuterNet, h0, h1, ↓reduceIte, StateT.run, corruptBothRep, runWith_norm, pmf_norm]
        exact corruptBoth_pure_step ⟨hp, hpk⟩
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

/-- Predicate selecting ideal backdoor queries (excluding party-input queries). -/
private def IsIdealBackdoorQ : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)) → Prop
  | .inl _ => False
  | .inr _ => True

@[local grind .] private theorem queriesSatisfy_pure {α : Type} (a : α) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (pure a : ProbOracleComp APAKEIdealNetSpec α) :=
  .pure a

@[local grind .] private theorem queriesSatisfy_sample {α : Type} (p : ProbComp α) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (ProbOracleComp.sample (spec := APAKEIdealNetSpec) p) :=
  ProbOracleComp.QueriesSatisfy.sample p

@[local grind <=] private theorem queriesSatisfy_bind {α β : Type}
    {m : ProbOracleComp APAKEIdealNetSpec α} {f : α → ProbOracleComp APAKEIdealNetSpec β}
    (hm : ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ m)
    (hf : ∀ x, ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ (f x)) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ (m >>= f) :=
  hm.bind hf

@[local grind .] private theorem queryIdealBackdoor_queries_backdoor (bq : APAKEBackQ (List Bool)) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (queryIdealBackdoor (fun q => ProbOracleComp.query q) bq) :=
  OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) fun _ => .pure _

/-- `simEnsureFile` only issues ideal backdoor queries. -/
@[local grind .] private theorem simEnsureFile_queries_backdoor (saltLen outLen : ℕ → ℕ)
    (uid : APAKEUserId) (st : PAKEtoAPAKESimState) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (simEnsureFile saltLen outLen (fun q => ProbOracleComp.query q) uid st) := by
  unfold simEnsureFile
  grind

/-- `simEnsureServer` only issues ideal backdoor queries. -/
@[local grind .] private theorem simEnsureServer_queries_backdoor (saltLen outLen : ℕ → ℕ)
    (sid : PAKESessionId) (st : PAKEtoAPAKESimState) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid st) := by
  unfold simEnsureServer
  grind

/-- `simEvalLocalRO` only issues ideal backdoor queries. -/
@[local grind .] private theorem simEvalLocalRO_queries_backdoor (saltLen outLen : ℕ → ℕ)
    (hq : PAKEtoAPAKEHashQuery) (st : PAKEtoAPAKESimState) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (simEvalLocalRO saltLen outLen hq st) := by
  unfold simEvalLocalRO
  grind

/-- `simHandleOuterNet` only issues ideal backdoor queries. -/
@[local grind .] private theorem simHandleOuterNet_queries_backdoor (saltLen outLen : ℕ → ℕ)
    (nq : PAKEtoAPAKENetQ) (s : PAKEtoAPAKESimState) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (simHandleOuterNet saltLen outLen (fun q => ProbOracleComp.query q) nq s) := by
  cases nq <;> dsimp only [simHandleOuterNet] <;> grind

/-- `simHandlePakeBackdoor` only issues ideal backdoor queries. -/
@[local grind .] private theorem simHandlePakeBackdoor_queries_backdoor
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (bq : PAKEBackQ PAKEKeyBundle)
    (s : PAKEtoAPAKESimState) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (simHandlePakeBackdoor saltLen outLen keyLen kcLen
        (fun q => ProbOracleComp.query q)
        (fun uid salt rw st => pure (findHashPreimage uid salt rw st.roCache)) bq s) := by
  cases bq <;> dsimp only [simHandlePakeBackdoor, simSyncServerOrder] <;> grind (gen := 12)

/-- Every handle call of `pakeToApakeSim` only issues ideal backdoor queries. -/
private theorem pakeToApakeSim_queries_backdoor (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (aq : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ) (s : PAKEtoAPAKESimState) :
    ProbOracleComp.QueriesSatisfy IsIdealBackdoorQ
      (((pakeToApakeSim saltLen outLen keyLen kcLen κ C).handle aq).run s) := by
  rcases aq with ⟨i, x⟩ | ⟨nq | ⟨j, sq⟩⟩
  · exact .pure _
  · dsimp only [pakeToApakeSim, StateT.run]
    grind
  · fin_cases j <;> rcases sq with ⟨_, _⟩ | _ <;> dsimp only [pakeToApakeSim, StateT.run] <;> grind

private theorem runWith_pakeToApakeSim_fapake_eq_static (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (aq : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) :
    ProbOracleComp.runWith (fapakeRoutedKernel true keyLen C)
        (((pakeToApakeSim saltLen outLen keyLen kcLen κ C).handle aq).run s) f =
      ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (((pakeToApakeSim saltLen outLen keyLen kcLen κ C).handle aq).run s) f := by
  refine (pakeToApakeSim_queries_backdoor saltLen outLen keyLen kcLen κ C aq s).runWith_congr
    (fun r _ hr => ?_) f
  rcases r with ⟨_, _⟩ | bq
  · exact False.elim hr
  · rfl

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
        rw [runWith_pakeToApakeSim_fapake_eq_static]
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
    rw [runWith_pakeToApakeSim_fapake_eq_static]

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
