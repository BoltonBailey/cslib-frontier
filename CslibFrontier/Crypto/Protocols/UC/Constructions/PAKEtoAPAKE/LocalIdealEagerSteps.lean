/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealEagerBase
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Hop 1 Per-Operation Step Simulations (`idealLocalStep false` → `idealEagerStep`)

This module proves the per-operation Hop 1 step simulations relating `idealLocalStep false` and
`idealEagerStep` through `eagerRelate`, across honest party inputs (`storePwdFile`, `serverSession`,
`clientSession`), outer-network queries (`readPwdFile`, `readServerSalt`, `readServerConfirm`,
`readClientConfirm`, `deliverSalt`, `deliverServerConfirm`, `deliverClientConfirm`), `fpake`
backdoor queries (`listSessions`, `readSession`, `testPwd`, `newKey`), and local random-oracle
queries.

`LocalIdealEager.lean` combines these step simulations into `eval_idealLocal_eq_idealEager`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalStep_sim_storePwdFile`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalStep_sim_serverSession`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalStep_sim_clientSession`: party-input steps.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalStep_sim_outerRead`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalStep_sim_deliverSalt`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalStep_sim_deliverServerConfirm`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalStep_sim_deliverClientConfirm`: outer-network
  steps.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalStep_sim_pakeRead`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalStep_sim_pakeTestPwdServer`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalStep_sim_pakeTestPwdClient`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalStep_sim_pakeNewKey`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalStep_sim_ro`: sub-functionality steps.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc upsertAssoc_eq_append_of_notMem
  nodup_map_fst_upsertAssoc)

/-! ### 1. Shared private helpers and `fapake` backdoor subroutines -/

private theorem sampleMissingFiles_setRecord_eq (saltLen outLen : ℕ → ℕ) (κ : ℕ)
    (s₁ : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) (p : Fin 2)
    (sid : PAKESessionId) (rec' : APAKESessionRecord (List Bool)) :
    sampleMissingFiles saltLen outLen κ (f.setRecord p sid rec')
        (baseFileFn s₁ (f.setRecord p sid rec'))
        (((f.setRecord p sid rec').files.map Prod.fst).filter fun u => (s₁.getFile u).isNone) =
      sampleMissingFiles saltLen outLen κ f (baseFileFn s₁ f)
        ((f.files.map Prod.fst).filter fun u => (s₁.getFile u).isNone) :=
  sampleMissingFiles_congr_f saltLen outLen κ
    (f₁ := f.setRecord p sid rec') (f₂ := f) (fun _ _ => rfl) _

private theorem sampleMissingFiles_of_files_eq (saltLen outLen : ℕ → ℕ) (κ : ℕ)
    (s₁ s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) (hfiles : s₁.files = s.files) :
    sampleMissingFiles saltLen outLen κ f (baseFileFn s₁ f)
        ((f.files.map Prod.fst).filter fun u => (s₁.getFile u).isNone) =
      sampleMissingFiles saltLen outLen κ f (baseFileFn s f)
        ((f.files.map Prod.fst).filter fun u => (s.getFile u).isNone) := by
  have hget : ∀ u, s₁.getFile u = s.getFile u := fun u => by
    simp [PAKEtoAPAKESimState.getFile, hfiles]
  have hbase : baseFileFn s₁ f = baseFileFn s f := by
    funext u
    simp [baseFileFn, hget u]
  simp only [hget, hbase]

private theorem flushServerKeys_pakeOrder_setRecord_new (s : PAKEtoAPAKESimState)
    (f : APAKEState (List Bool)) (p : Fin 2) (sid : PAKESessionId)
    (rec : APAKESessionRecord (List Bool))
    (hnotmem : PAKESessionKey.mk p sid ∉ f.sessions.map Prod.fst) :
    (s.flushServerKeys (f.setRecord p sid rec).sessionViews).pakeOrder =
      if p = 0 then
        if PAKESessionKey.mk 0 sid ∈ (s.flushServerKeys f.sessionViews).pakeOrder then
          (s.flushServerKeys f.sessionViews).pakeOrder
        else (s.flushServerKeys f.sessionViews).pakeOrder ++ [PAKESessionKey.mk 0 sid]
      else (s.flushServerKeys f.sessionViews).pakeOrder := by
  have hsess : (f.setRecord p sid rec).sessions =
      f.sessions ++ [(PAKESessionKey.mk p sid, rec)] :=
    upsertAssoc_eq_append_of_notMem _ _ f.sessions hnotmem
  have hviews : (f.setRecord p sid rec).sessionViews.map Prod.fst =
      f.sessionViews.map Prod.fst ++ [PAKESessionKey.mk p sid] := by
    simp [APAKEState.sessionViews, hsess]
  rw [foldl_flushServerKeys_pakeOrder_eq, foldl_flushServerKeys_pakeOrder_eq, hviews,
    List.foldl_append]
  by_cases hp : p = 0
  · subst hp
    simp
  · simp [hp]

private theorem simAbort_step {saltLen outLen keyLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s₁ : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hi : IdealLocalInv κ C (s₁, f)) (sid : PAKESessionId) (p : Fin 2)
    (hs0 : p = 0 → (s₁.getServer sid).isSome = true) :
    (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (do let _ ← queryIdealBackdoor (fun q => ProbOracleComp.query q) (.abort sid p)
            return (PAKEtoAPAKENetR.ack true, s₁)) f).map fun ((r, s'), f') =>
          ((Sum.inr (Sum.inl r) : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
           (s', f'))).support → IdealLocalInv κ C st') ∧
    ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (do let _ ← queryIdealBackdoor (fun q => ProbOracleComp.query q) (.abort sid p)
            return (PAKEtoAPAKENetR.ack true, s₁)) f).map fun ((r, s'), f') =>
          ((Sum.inr (Sum.inl r) : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
           (s', f'))).bind
        (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
      (eagerRelate saltLen outLen κ (s₁, f)).map fun e =>
        (.inr (.inl (.ack true)), e.applyAbort sid p) := by
  simp only [ProbOracleComp.runWith_bind, eval_queryIdealBackdoor_runWith, fapakeOnBackdoor,
    ProbOracleComp.runWith_pure]
  cases hrec : f.getRecord p sid with
  | none =>
    rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
    refine eagerRelate_pure_step hi ?_
    simp only [eagerRelate, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun fn => by
      simp [Function.comp_apply, EagerIdealState.applyAbort, buildEagerState, hrec])
  | some rec =>
    by_cases hnone : rec.outcome.isNone
    · simp only [hnone, ↓reduceIte]
      rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
      refine eagerRelate_pure_step
        (idealLocalInv_setRecord_existing hi hrec (rec' := { rec with outcome := some .abort }) rfl)
        ?_
      simp only [eagerRelate, PMF.map_comp, sampleMissingFiles_setRecord_eq]
      refine congrArg (PMF.map · _) (funext fun fn => ?_)
      simp only [Function.comp_apply, EagerIdealState.applyAbort]
      rw [buildEagerState_setRecord_eq p sid _ (by simp [hrec]) hs0]
      simp [buildEagerState, hrec, hnone]
    · simp only [hnone]
      rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
      have hne : rec.outcome ≠ none := fun h => by rw [h] at hnone; exact hnone rfl
      refine eagerRelate_pure_step hi ?_
      simp only [eagerRelate, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun fn => by
        simp [Function.comp_apply, EagerIdealState.applyAbort, buildEagerState, hrec, hne])

private theorem simConfirmAct_step {saltLen outLen keyLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s sMarked : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    {updE : EagerIdealState → EagerIdealState}
    (sid : PAKESessionId) (p : Fin 2) (accept : Prop) [Decidable accept]
    (chosen? : Option (List Bool))
    (hiM : IdealLocalInv κ C (sMarked, f))
    (hs0M : p = 0 → (sMarked.getServer sid).isSome = true)
    (hrelM : eagerRelate saltLen outLen κ (sMarked, f) =
      (eagerRelate saltLen outLen κ (s, f)).map updE) :
    (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (do
          let _ ← queryIdealBackdoor (fun q => ProbOracleComp.query q)
            (if accept then .newKey sid p chosen? else .abort sid p)
          return (PAKEtoAPAKENetR.ack true, sMarked)) f).map fun ((r, s'), f') =>
        ((Sum.inr (Sum.inl r) : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
         (s', f'))).support → IdealLocalInv κ C st') ∧
    ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (do
          let _ ← queryIdealBackdoor (fun q => ProbOracleComp.query q)
            (if accept then .newKey sid p chosen? else .abort sid p)
          return (PAKEtoAPAKENetR.ack true, sMarked)) f).map fun ((r, s'), f') =>
        ((Sum.inr (Sum.inl r) : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
         (s', f'))).bind
      (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind fun e =>
        if accept then
          ((updE e).applyNewKey keyLen κ C sid p chosen?).map fun e' =>
            (.inr (.inl (.ack true)), e')
        else PMF.pure (.inr (.inl (.ack true)), (updE e).applyAbort sid p) := by
  by_cases hacc : accept
  · simp only [hacc, ↓reduceIte]
    let ack : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR := .inr (.inl (.ack true))
    have hrhs := congrArg (PMF.bind · fun e =>
      (e.applyNewKey keyLen κ C sid p chosen?).map (ack, ·)) hrelM
    simp only [PMF.bind_map, Function.comp_def] at hrhs
    rw [← hrhs]
    simp only [ProbOracleComp.runWith_bind, eval_queryIdealBackdoor_runWith, fapakeOnBackdoor,
      ProbOracleComp.runWith_pure]
    cases hrec : f.getRecord p sid with
    | none =>
      rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
      exact eagerRelate_pure_noop hiM fun _ _ => by
        simp [EagerIdealState.applyNewKey, buildEagerState, hrec, ack]
    | some rec =>
      by_cases hsome : rec.outcome.isSome
      · simp only [hsome, ↓reduceIte]
        rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
        exact eagerRelate_pure_noop hiM fun _ _ => by
          simp [EagerIdealState.applyNewKey, buildEagerState, hrec, hsome, ack]
      · have hsomeF : rec.outcome.isSome = false := Bool.eq_false_iff.mpr hsome
        simp only [hsomeF, Bool.false_eq_true, ↓reduceIte]
        have hfix : ∀ out,
            (match rec.status with
              | .compromised => some (chosen?.elim APAKEOutput.abort APAKEOutput.key)
              | .interrupted => some APAKEOutput.abort
              | .fresh => f.freshPartnerOutcome p sid rec) = some out →
            (∀ r st', (r, st') ∈ (PMF.pure
                (ack, (sMarked, f.setRecord p sid { rec with outcome := some out }))).support →
                IdealLocalInv κ C st') ∧
              (PMF.pure (ack, (sMarked, f.setRecord p sid { rec with outcome := some out }))).bind
                (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
              (eagerRelate saltLen outLen κ (sMarked, f)).bind fun e =>
                (e.applyNewKey keyLen κ C sid p chosen?).map (ack, ·) := by
          intro out hfo
          refine eagerRelate_pure_step
            (idealLocalInv_setRecord_existing hiM hrec (rec' := { rec with outcome := some out })
              rfl) ?_
          simp only [eagerRelate, PMF.map_comp, PMF.bind_map, sampleMissingFiles_setRecord_eq]
          change PMF.bind _ _ = PMF.bind _ _
          refine PMF.bind_congr_on_support _ _ _ fun fn hfn => ?_
          dsimp only [Function.comp_apply, EagerIdealState.applyNewKey]
          rw [buildEagerState_setRecord_eq p sid _ (by simp [hrec]) hs0M]
          simp only [show (buildEagerState sMarked f fn).fSessions (PAKESessionKey.mk p sid) =
              some rec from hrec, hsomeF, Bool.false_eq_true, ↓reduceIte]
          cases hst' : rec.status with
          | compromised | interrupted =>
            simp only [hst', Option.some.injEq] at hfo
            subst hfo
            simp [PMF.pure_map]
          | fresh =>
            simp only [hst'] at hfo
            simp only [buildEagerState_freshPartnerOutcome_eq hiM hfn p sid rec, hfo, PMF.pure_map]
        cases hst : rec.status with
        | compromised | interrupted =>
          rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
          simpa [hst] using hfix _ (by simp [hst])
        | fresh =>
          cases hfo : f.freshPartnerOutcome p sid rec with
          | some out =>
            rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
            simpa [hst] using hfix out (by simp [hst, hfo])
          | none =>
            rw [hiM.fSecParam]
            simp only [ProbComp.eval_bind, BitString.eval_uniformBits, ProbComp.eval_pure, pmf_norm]
            refine ⟨fun _ _ hm => ?_, ?_⟩
            · supp_cases hm
              simpa [hst] using idealLocalInv_setRecord_existing hiM hrec
                (rec' := { rec with outcome := some (.key _) }) rfl
            · simp only [eagerRelate, PMF.bind_map, PMF.map_comp, sampleMissingFiles_setRecord_eq]
              simp_rw [PMF.map]
              rw [PMF.bind_comm]
              refine PMF.bind_congr_on_support _ _ _ fun fn hfn => ?_
              dsimp only [Function.comp_apply, EagerIdealState.applyNewKey]
              simp only [show (buildEagerState sMarked f fn).fSessions (PAKESessionKey.mk p sid) =
                  some rec from hrec, hsomeF, Bool.false_eq_true, ↓reduceIte, hst,
                buildEagerState_freshPartnerOutcome_eq hiM hfn p sid rec, hfo, PMF.bind_map]
              pmf_swap with k
              simp only [Function.comp_apply]
              rw [buildEagerState_setRecord_eq p sid _ (by simp [hrec]) hs0M]
  · simp only [hacc, ↓reduceIte]
    have hab := simAbort_step (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen)
      hiM sid p hs0M
    refine ⟨hab.1, ?_⟩
    rw [hab.2, hrelM, PMF.map_comp]
    rfl

private theorem simTestResult_fail {saltLen outLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s₁ s' : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    {updE : EagerIdealState → EagerIdealState}
    {rhs : EagerIdealState →
      PMF (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × EagerIdealState)}
    (hi' : IdealLocalInv κ C (s', f))
    (hrel : eagerRelate saltLen outLen κ (s', f) =
      (eagerRelate saltLen outLen κ (s₁, f)).map updE)
    (hrhs : ∀ fn ∈ (sampleMissingFiles saltLen outLen κ f (baseFileFn s₁ f)
        ((f.files.map Prod.fst).filter fun u => (s₁.getFile u).isNone)).support,
        rhs (buildEagerState s₁ f fn) =
          PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩),
            updE (buildEagerState s₁ f fn))) :
    (∀ r st', (r, st') ∈ (PMF.pure ((Sum.inr (Sum.inr ⟨0, Sum.inr (PAKEBackR.testResult false)⟩) :
      RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), (s', f))).support →
      IdealLocalInv κ C st') ∧
    (PMF.pure ((Sum.inr (Sum.inr ⟨0, Sum.inr (PAKEBackR.testResult false)⟩) :
      RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), (s', f))).bind
      (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
      (eagerRelate saltLen outLen κ (s₁, f)).bind rhs := by
  refine eagerRelate_pure_step hi' ?_
  rw [hrel, PMF.map_comp]
  simp only [eagerRelate, PMF.bind_map, PMF.map_comp]
  change PMF.bind _ _ = PMF.bind _ _
  refine PMF.bind_congr_on_support _ _ _ fun fn hfn => ?_
  exact (hrhs fn hfn).symm

private theorem simTestPwd_step {saltLen outLen keyLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s₁ : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hi : IdealLocalInv κ C (s₁, f)) (sid : PAKESessionId) (p : Fin 2) (pwGuess : List Bool)
    (updS : Bool → PAKEtoAPAKESimState) (updE : Bool → EagerIdealState → EagerIdealState)
    (hs0 : p = 0 → (s₁.getServer sid).isSome = true)
    (hupdInv : ∀ ok f', IdealLocalInv κ C (s₁, f') → IdealLocalInv κ C (updS ok, f'))
    (hupdRel : ∀ ok f',
      eagerRelate saltLen outLen κ (updS ok, f') =
        (eagerRelate saltLen outLen κ (s₁, f')).map (updE ok)) :
    (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (do
          let br ← queryIdealBackdoor (fun q => ProbOracleComp.query q) (.testPwd sid p pwGuess)
          let ok := match br with | some (.testResult b) => b | _ => false
          return (PAKEBackR.testResult ok, updS ok)) f).map
        fun ((r, s'), f') =>
          ((Sum.inr (Sum.inr ⟨0, Sum.inr r⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), (s', f'))).support →
      IdealLocalInv κ C st') ∧
    ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (do
          let br ← queryIdealBackdoor (fun q => ProbOracleComp.query q) (.testPwd sid p pwGuess)
          let ok := match br with | some (.testResult b) => b | _ => false
          return (PAKEBackR.testResult ok, updS ok)) f).map
        fun ((r, s'), f') =>
          ((Sum.inr (Sum.inr ⟨0, Sum.inr r⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), (s', f'))).bind
        (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
      (eagerRelate saltLen outLen κ (s₁, f)).map fun e =>
        let (ok, e₁) := e.applyTestPwd sid p pwGuess
        (.inr (.inr ⟨0, .inr (.testResult ok)⟩), updE ok e₁) := by
  let rhsTP (e : EagerIdealState) :
      PMF (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × EagerIdealState) :=
    let (ok, e₁) := e.applyTestPwd sid p pwGuess
    PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩), updE ok e₁)
  simp only [ProbOracleComp.runWith_bind, eval_queryIdealBackdoor_runWith, fapakeOnBackdoor,
    ProbOracleComp.runWith_pure]
  cases hrec : f.getRecord p sid with
  | none =>
    rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
    exact simTestResult_fail (rhs := rhsTP) (hupdInv false f hi) (hupdRel false f) fun fn _ => by
      simp [rhsTP, EagerIdealState.applyTestPwd, buildEagerState, hrec]
  | some rec =>
    by_cases hguard : (rec.status == .fresh && rec.outcome.isNone) = true
    · simp only [hguard, ↓reduceIte]
      cases hsp : f.sessionPassword p rec with
      | none =>
        rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
        refine simTestResult_fail (rhs := rhsTP) (hupdInv false f hi) (hupdRel false f)
          fun fn hfn => ?_
        have hsp' := buildEagerState_sessionPassword_eq hfn p rec
        dsimp only [rhsTP, EagerIdealState.applyTestPwd]
        simp only [show (buildEagerState s₁ f fn).fSessions (PAKESessionKey.mk p sid) =
            some rec from hrec, hguard, ↓reduceIte, hsp', hsp]
      | some pw =>
        rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
        let ok := pwGuess == pw
        let st' : PAKEStatus := if ok then .compromised else .interrupted
        let f' := f.setRecord p sid { rec with status := st' }
        have hf' := idealLocalInv_setRecord_existing hi hrec
          (rec' := { rec with status := st' }) rfl
        refine eagerRelate_pure_step (hupdInv ok f' hf') ?_
        rw [hupdRel ok f', PMF.map_comp]
        dsimp only [f']
        simp only [eagerRelate, sampleMissingFiles_setRecord_eq, PMF.map_comp]
        refine PMF.map_congr_on_support _ _ _ fun fn hfn => ?_
        have hsp' := buildEagerState_sessionPassword_eq hfn p rec
        dsimp only [Function.comp_apply, EagerIdealState.applyTestPwd]
        rw [buildEagerState_setRecord_eq p sid _ (by simp [hrec]) hs0]
        simp only [show (buildEagerState s₁ f fn).fSessions (PAKESessionKey.mk p sid) =
            some rec from hrec, hguard, ↓reduceIte, hsp', hsp]
        rfl
    · have hguardF : (rec.status == .fresh && rec.outcome.isNone) = false :=
        Bool.eq_false_iff.mpr hguard
      simp only [hguardF, Bool.false_eq_true, ↓reduceIte]
      rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
      exact simTestResult_fail (rhs := rhsTP) (hupdInv false f hi) (hupdRel false f) fun fn _ => by
        dsimp only [rhsTP, EagerIdealState.applyTestPwd]
        simp only [show (buildEagerState s₁ f fn).fSessions (PAKESessionKey.mk p sid) =
            some rec from hrec, hguardF, Bool.false_eq_true, ↓reduceIte]

private theorem bind_outer_notServerCorrupt_ensureServer_step {saltLen outLen keyLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) (sid : PAKESessionId) (defR : PAKEtoAPAKENetR)
    (prog : Option SimServerRec × PAKEtoAPAKESimState →
      ProbOracleComp APAKEIdealNetSpec (PAKEtoAPAKENetR × PAKEtoAPAKESimState))
    (rhs : EagerIdealState →
      PMF (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × EagerIdealState))
    (hcor : (0 : Fin 2) ∈ C → ∀ fn ∈ (sampleMissingFiles saltLen outLen κ f (baseFileFn s f)
        ((f.files.map Prod.fst).filter fun u => (s.getFile u).isNone)).support,
        rhs (buildEagerState s f fn) = PMF.pure (.inr (.inl defR), buildEagerState s f fn))
    (hstep : (0 : Fin 2) ∉ C → ∀ msv s₁ f₁,
      ((msv, s₁), f₁) ∈ (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s) f).support →
      (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (prog (msv, s₁)) f₁).map fun ((r, s'), f') =>
            ((Sum.inr (Sum.inl r) : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
             (s', f'))).support → IdealLocalInv κ C st') ∧
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C) (prog (msv, s₁)) f₁).map
          fun ((r, s'), f') =>
            ((Sum.inr (Sum.inl r) : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
             (s', f'))).bind (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
        (eagerRelate saltLen outLen κ (s₁, f₁)).bind rhs) :
    (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (if s.serverCorrupt then pure (defR, s)
         else simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s >>= prog)
        f).map fun ((r, s'), f') =>
          ((Sum.inr (Sum.inl r) : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
           (s', f'))).support → IdealLocalInv κ C st') ∧
    ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (if s.serverCorrupt then pure (defR, s)
         else simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s >>= prog)
        f).map fun ((r, s'), f') =>
          ((Sum.inr (Sum.inl r) : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
           (s', f'))).bind (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind rhs := by
  split_ifs with hsc
  · have h0 : (0 : Fin 2) ∈ C := hinv.serverCorrupt_iff.mp hsc
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact eagerRelate_pure_noop hinv (hcor h0)
  · have h0 : (0 : Fin 2) ∉ C := mt hinv.serverCorrupt_iff.mpr hsc
    exact bind_simEnsureServer_step (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen)
      hinv sid (fun r => (Sum.inr (Sum.inl r) :
        RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)) prog rhs (hstep h0)

private theorem bind_pake_ensureServer_some_step {saltLen outLen keyLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) (sid : PAKESessionId) (noneR : PAKEBackR)
    (prog : Option SimServerRec × PAKEtoAPAKESimState →
      ProbOracleComp APAKEIdealNetSpec (PAKEBackR × PAKEtoAPAKESimState))
    (rhs : EagerIdealState →
      PMF (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × EagerIdealState))
    (hnoneProg : ∀ s₁, prog (none, s₁) = pure (noneR, s₁))
    (hnone : ∀ (s₁ : PAKEtoAPAKESimState) (fn : APAKEUserId → Option (List Bool × SimFileRec)),
      (if (0 : Fin 2) ∈ C then none else (buildEagerState s₁ f fn).simServers sid) = none →
      rhs (buildEagerState s₁ f fn) =
        PMF.pure (.inr (.inr ⟨0, .inr noneR⟩), buildEagerState s₁ f fn))
    (hsome : ∀ (sv : SimServerRec) (s₁ : PAKEtoAPAKESimState),
      IdealLocalInv κ C (s₁, f) → (0 : Fin 2) ∉ C → s₁.getServer sid = some sv →
      (∀ fn, (buildEagerState s₁ f fn).simServers sid = some sv) →
      (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (prog (some sv, s₁)) f).map fun ((r, s'), f') =>
            ((Sum.inr (Sum.inr ⟨0, .inr r⟩) :
              RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), (s', f'))).support →
        IdealLocalInv κ C st') ∧
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C) (prog (some sv, s₁)) f).map
          fun ((r, s'), f') =>
            ((Sum.inr (Sum.inr ⟨0, .inr r⟩) :
              RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), (s', f'))).bind
        (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
        (eagerRelate saltLen outLen κ (s₁, f)).bind rhs) :
    (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s >>= prog) f).map
        fun ((r, s'), f') =>
          ((Sum.inr (Sum.inr ⟨0, .inr r⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), (s', f'))).support →
      IdealLocalInv κ C st') ∧
    ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s >>= prog) f).map
        fun ((r, s'), f') =>
          ((Sum.inr (Sum.inr ⟨0, .inr r⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), (s', f'))).bind
      (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind rhs := by
  refine bind_simEnsureServer_step (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen)
    hinv sid (fun r => (Sum.inr (Sum.inr ⟨0, .inr r⟩) :
      RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    prog rhs fun msv s₁ f₁ hm1 => ?_
  obtain ⟨hf1, hi1, hsm, hsv1⟩ := simEnsureServer_support hinv sid hm1
  subst f₁
  have hmsv := buildEagerState_simServers_of_ensureServer hinv hm1
  cases msv with
  | none =>
    rw [hnoneProg s₁]
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact eagerRelate_pure_noop hi1 fun fn _ => hnone s₁ fn (hmsv fn)
  | some sv =>
    have h0 : (0 : Fin 2) ∉ C := fun h0c => by simp [h0c] at hsm
    exact hsome sv s₁ hi1 h0 (hsv1 sv rfl) (fun fn => by simpa [h0] using hmsv fn)

private theorem simClientExtract_step {saltLen outLen keyLen kcLen : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {s₁ : PAKEtoAPAKESimState} {f₁ : APAKEState (List Bool)}
    (hi1 : IdealLocalInv κ C (s₁, f₁)) (sid : PAKESessionId) (p : Fin 2) (hp0 : p ≠ 0)
    (rwGuess : List Bool) (cl : SimClientRec) (hcl1 : s₁.getClient sid = some cl)
    (hfr : (cl.pakeStatus == .fresh && cl.pakeBundle.isNone) = true)
    (hnoimp : ∀ fn ∈ (sampleMissingFiles saltLen outLen κ f₁ (baseFileFn s₁ f₁)
        ((f₁.files.map Prod.fst).filter fun u => (s₁.getFile u).isNone)).support,
        (0 : Fin 2) ∈ C → ∀ pw sf, fn cl.uid = some (pw, sf) →
          (sf.salt == cl.salt && sf.rw == rwGuess) = false) :
    let prog :=
      match findHashPreimage cl.uid cl.salt rwGuess s₁.roCache with
      | some pwGuess => do
        let br ← queryIdealBackdoor (fun q => ProbOracleComp.query q) (.testPwd sid 1 pwGuess)
        let ok := match br with | some (.testResult b) => b | _ => false
        let st : PAKEStatus := if ok then .compromised else .interrupted
        return (PAKEBackR.testResult ok, s₁.setClient sid { cl with pakeStatus := st })
      | none =>
        pure (PAKEBackR.testResult false, s₁.setClient sid { cl with pakeStatus := .interrupted })
    (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        prog f₁).map fun ((r, s'), f') =>
          ((Sum.inr (Sum.inr ⟨0, Sum.inr r⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), (s', f'))).support →
      IdealLocalInv κ C st') ∧
    ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C) prog f₁).map
        fun ((r, s'), f') =>
          ((Sum.inr (Sum.inr ⟨0, Sum.inr r⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), (s', f'))).bind
        (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
      (eagerRelate saltLen outLen κ (s₁, f₁)).bind
        (idealEagerStep saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess)))))) := by
  cases hpre : findHashPreimage cl.uid cl.salt rwGuess s₁.roCache with
  | none =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    refine simTestResult_fail (idealLocalInv_setClient_same hi1 hcl1 rfl)
      (eagerRelate_setClient s₁ f₁ sid _) fun fn hfn => ?_
    dsimp only [idealEagerStep, buildEagerState]
    simp only [hp0, ↓reduceIte, hcl1, hfr, hpre]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte]
      cases hfn_u : fn cl.uid with
      | none => simp
      | some pwsf => simp [hnoimp fn hfn h0 pwsf.1 pwsf.2 hfn_u]
    · simp [h0]
  | some pwGuess =>
    have htp := simTestPwd_step (saltLen := saltLen) (outLen := outLen)
      (keyLen := keyLen) hi1 sid 1 pwGuess
      (fun ok => s₁.setClient sid
        { cl with pakeStatus := if ok then .compromised else .interrupted })
      (fun ok e => { e with simClients := (Function.update e.simClients sid
        (some { cl with pakeStatus := if ok then .compromised else .interrupted })) })
      (fun h => by cases h)
      (fun ok f' hi' => idealLocalInv_setClient_same hi' hcl1 rfl)
      (fun ok f' => eagerRelate_setClient s₁ f' sid _)
    refine ⟨htp.1, htp.2.trans ?_⟩
    simp only [eagerRelate, PMF.map_comp, PMF.bind_map]
    change PMF.bind _ _ = PMF.bind _ _
    refine PMF.bind_congr_on_support _ _ _ fun fn hfn => ?_
    dsimp only [Function.comp_apply, idealEagerStep, buildEagerState]
    simp only [hp0, ↓reduceIte, hcl1, hfr, hpre]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte]
      cases hfn_u : fn cl.uid with
      | none => rfl
      | some pwsf =>
        simp only [hnoimp fn hfn h0 pwsf.1 pwsf.2 hfn_u, Bool.false_eq_true, ↓reduceIte]
        rfl
    · simp only [h0, ↓reduceIte, Bool.false_eq_true]
      rfl

private theorem simPakeNewKeyDraw_step {saltLen outLen keyLen kcLen : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {s₁ : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hi1 : IdealLocalInv κ C (s₁, f)) (status : PAKEStatus) (chosen? : Option PAKEKeyBundle)
    (updS : PAKEKeyBundle → PAKEtoAPAKESimState)
    (updE : PAKEKeyBundle → EagerIdealState → EagerIdealState)
    (hinvUpd : ∀ b, IdealLocalInv κ C (updS b, f))
    (hrelUpd : ∀ b, eagerRelate saltLen outLen κ (updS b, f) =
      (eagerRelate saltLen outLen κ (s₁, f)).map (updE b)) :
    (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (do
          let b ← match status, chosen? with
            | .compromised, some c => pure c
            | _, _ => ProbOracleComp.sample (sampleKeyBundle keyLen kcLen s₁.secParam)
          return (PAKEBackR.keyDelivered (some { status := status, completed := true }),
            updS b)) f).map fun ((r, s'), f') =>
        ((Sum.inr (Sum.inr ⟨0, Sum.inr r⟩) :
          RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), (s', f'))).support →
      IdealLocalInv κ C st') ∧
    ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (do
          let b ← match status, chosen? with
            | .compromised, some c => pure c
            | _, _ => ProbOracleComp.sample (sampleKeyBundle keyLen kcLen s₁.secParam)
          return (PAKEBackR.keyDelivered (some { status := status, completed := true }),
            updS b)) f).map fun ((r, s'), f') =>
        ((Sum.inr (Sum.inr ⟨0, Sum.inr r⟩) :
          RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), (s', f'))).bind
      (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
      (eagerRelate saltLen outLen κ (s₁, f)).bind fun e =>
        (match status, chosen? with
          | .compromised, some c => PMF.pure c
          | _, _ => (sampleKeyBundle keyLen kcLen κ).eval).map fun b =>
          (.inr (.inr ⟨0, .inr (.keyDelivered (some { status := status, completed := true }))⟩),
           updE b e) := by
  have hdraw_case : ∀ (d : ProbOracleComp APAKEIdealNetSpec PAKEKeyBundle) (pB : PMF PAKEKeyBundle),
      ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C) d f = pB.map (·, f) →
      (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (do
            let b ← d
            return (PAKEBackR.keyDelivered (some { status := status, completed := true }),
              updS b)) f).map fun ((r, s'), f') =>
          ((Sum.inr (Sum.inr ⟨0, Sum.inr r⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), (s', f'))).support →
        IdealLocalInv κ C st') ∧
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (do
            let b ← d
            return (PAKEBackR.keyDelivered (some { status := status, completed := true }),
              updS b)) f).map fun ((r, s'), f') =>
          ((Sum.inr (Sum.inr ⟨0, Sum.inr r⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), (s', f'))).bind
        (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
        (eagerRelate saltLen outLen κ (s₁, f)).bind fun e =>
          pB.map fun b =>
            (.inr (.inr ⟨0, .inr (.keyDelivered (some { status := status, completed := true }))⟩),
             updE b e) := by
    intro d pB hd
    simp only [ProbOracleComp.runWith_bind, hd, ProbOracleComp.runWith_pure, pmf_norm]
    refine ⟨fun _ _ hm => ?_, ?_⟩
    · supp_cases hm
      exact hinvUpd _
    · trans pB.bind fun b =>
        (eagerRelate saltLen outLen κ (s₁, f)).bind fun e =>
          PMF.pure ((Sum.inr (Sum.inr ⟨0, Sum.inr (PAKEBackR.keyDelivered
            (some { status := status, completed := true }))⟩) :
              RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), updE b e)
      · congr 1
        funext b
        rw [hrelUpd b, PMF.map_comp]
        rfl
      · pmf_swap
  have hrun_sample : ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
      (ProbOracleComp.sample (sampleKeyBundle keyLen kcLen s₁.secParam)) f =
      (sampleKeyBundle keyLen kcLen κ).eval.map (·, f) := by
    rw [← bind_pure (ProbOracleComp.sample _), ProbOracleComp.runWith_sample_bind, hi1.simSecParam]
    simp only [ProbOracleComp.runWith_pure]
    rfl
  cases status with
  | compromised =>
    cases chosen? with
    | none => exact hdraw_case _ (sampleKeyBundle keyLen kcLen κ).eval hrun_sample
    | some c =>
      exact hdraw_case (pure c) (PMF.pure c) (by
        rw [ProbOracleComp.runWith_pure]
        exact (PMF.pure_map (·, f) c).symm)
  | interrupted | fresh =>
    cases chosen? <;> exact hdraw_case _ (sampleKeyBundle keyLen kcLen κ).eval hrun_sample

/-! ### 2. Honest party-input step simulations -/

/-- Hop 1 simulation for an honest `.storePwdFile uid pw` input. -/
theorem idealLocalStep_sim_storePwdFile (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (hiC : i ∉ C) (uid : APAKEUserId) (pw : List Bool)
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) (hinv : IdealLocalInv κ C (s, f)) :
    (∀ a st', (a, st') ∈ (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inl (i, .storePwdFile uid pw)) (s, f)).support → IdealLocalInv κ C st') ∧
    (idealLocalStep false saltLen outLen keyLen kcLen κ C (.inl (i, .storePwdFile uid pw))
        (s, f)).bind (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind
        (idealEagerStep saltLen outLen keyLen kcLen κ C (.inl (i, .storePwdFile uid pw))) := by
  have hfcor := hinv.isCorrupt_eq_false hiC
  simp only [idealLocalStep, hiC, ↓reduceIte, fapakeStaticOnInput, fapakeOnInput, hfcor,
    Bool.false_eq_true]
  cases hfu : f.getFile uid with
  | some fr =>
    refine eagerRelate_pure_noop hinv fun fn hfn => ?_
    obtain ⟨sf, hfn_eq, _⟩ := hfu ▸ buildEagerState_files_iff hfn uid
    simp [idealEagerStep, hiC, buildEagerState, hfn_eq]
  | none =>
    have hs_none : s.getFile uid = none := by
      cases hsu : s.getFile uid with
      | none => rfl
      | some sf => exact absurd (hinv.simFileRegistered uid sf hsu) (by simp [hfu])
    let fr : APAKEFileRecord := { password := pw, compromised := f.serverCorrupt }
    let f' := f.setFile uid fr
    have hnotmem : uid ∉ f.files.map Prod.fst :=
      mt List.mem_map.mp fun ⟨p, hp, h⟩ => by simpa [h] using List.lookup_eq_none_iff.mp hfu p hp
    have hfiles_eq : f'.files = f.files ++ [(uid, fr)] :=
      upsertAssoc_eq_append_of_notMem uid fr f.files hnotmem
    have hinv' : IdealLocalInv κ C (s, f') :=
      { hinv with
        filesNodup := nodup_map_fst_upsertAssoc uid fr f.files hinv.filesNodup
        filesCompromised := fun u r hu => by
          simp only [f', APAKEState.getFile, APAKEState.setFile, lookup_upsertAssoc] at hu
          split_ifs at hu with h
          · cases hu
            exact hinv.fServerCorrupt
          · exact hinv.filesCompromised u r hu
        simFileRegistered := fun u sf hu => by
          simp only [f', APAKEState.getFile, APAKEState.setFile, lookup_upsertAssoc]
          split_ifs <;> first | exact hinv.simFileRegistered u sf hu | simp
        fServerValid := fun sid r hr => ⟨(hinv.fServerValid sid r hr).1, by
          simp only [f', APAKEState.getFile, APAKEState.setFile, lookup_upsertAssoc]
          split_ifs <;> first | exact (hinv.fServerValid sid r hr).2 | simp⟩ }
    refine eagerRelate_pure_step hinv' ?_
    simp only [eagerRelate, PMF.map_comp, PMF.bind_map]
    have hfilt : ((f'.files.map Prod.fst).filter fun u => (s.getFile u).isNone) =
        ((f.files.map Prod.fst).filter fun u => (s.getFile u).isNone) ++ [uid] := by
      rw [hfiles_eq, List.map_append, List.filter_append]
      simp [hs_none]
    have hbase : baseFileFn s f' = baseFileFn s f := by
      funext u
      dsimp only [baseFileFn]
      cases hsu : s.getFile u with
      | none => cases f'.getFile u <;> cases f.getFile u <;> rfl
      | some sf =>
        have hne : u ≠ uid := fun h => by simp [h, hs_none] at hsu
        simp [f', APAKEState.getFile, APAKEState.setFile, lookup_upsertAssoc, hne]
    have hsmf_f : sampleMissingFiles saltLen outLen κ f' (baseFileFn s f)
        ((f.files.map Prod.fst).filter fun u => (s.getFile u).isNone) =
        sampleMissingFiles saltLen outLen κ f (baseFileFn s f)
          ((f.files.map Prod.fst).filter fun u => (s.getFile u).isNone) :=
      sampleMissingFiles_congr_f saltLen outLen κ (fun u hu => by
        have hne : u ≠ uid := fun h => hnotmem (h ▸ (List.mem_filter.mp hu).1)
        simp [f', APAKEState.getFile, APAKEState.setFile, lookup_upsertAssoc, hne]) _
    rw [hfilt, hbase, sampleMissingFiles_append_singleton, hsmf_f, PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun fn hfn => ?_
    have h := hfu ▸ buildEagerState_files_iff hfn uid
    simp only [Function.comp_apply, idealEagerStep, hiC, ↓reduceIte, buildEagerState, h,
      PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun salt => ?_)
    rw [PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun rw_val => ?_)
    dsimp only [Function.comp_apply, buildEagerState]
    rw [show (f.setFile uid { password := pw, compromised := f.serverCorrupt }).getFile uid =
        some fr by simp [APAKEState.getFile, APAKEState.setFile, lookup_upsertAssoc, fr]]
    simp only [Option.elim_some, fr]
    refine congrArg (none, ·) ?_
    congr 1
    funext sid'
    cases s.getServer sid' with
    | some _ => rfl
    | none =>
      change (match f.getRecord 0 sid' with
        | some rec => some ({ uid := rec.uid, salt := _ } : SimServerRec)
        | none => none) = _
      cases hr0 : f.getRecord 0 sid' with
      | none => rfl
      | some rec0 =>
        have hne : rec0.uid ≠ uid := fun heq => by
          have hfs := (hinv.fServerValid sid' rec0 hr0).2
          simp [heq, hfu] at hfs
        simp [Function.update_of_ne hne]

/-- Hop 1 simulation for an honest `.serverSession sid uid` input. -/
theorem idealLocalStep_sim_serverSession (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (hiC : i ∉ C)
    (sid : PAKESessionId) (uid : APAKEUserId)
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) (hinv : IdealLocalInv κ C (s, f)) :
    (∀ a st', (a, st') ∈ (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inl (i, .serverSession sid uid)) (s, f)).support → IdealLocalInv κ C st') ∧
    (idealLocalStep false saltLen outLen keyLen kcLen κ C (.inl (i, .serverSession sid uid))
        (s, f)).bind (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind
        (idealEagerStep saltLen outLen keyLen kcLen κ C (.inl (i, .serverSession sid uid))) := by
  have hfcor := hinv.isCorrupt_eq_false hiC
  simp only [idealLocalStep, hiC, ↓reduceIte, fapakeStaticOnInput, fapakeOnInput, hfcor,
    Bool.false_eq_true]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte]
    cases hfu : f.getFile uid with
    | none =>
      refine eagerRelate_pure_noop hinv fun fn hfn => ?_
      have h := hfu ▸ buildEagerState_files_iff hfn uid
      simp [idealEagerStep, hiC, buildEagerState, h]
    | some fr =>
      cases hrec : f.getRecord 0 sid with
      | some _ =>
        refine eagerRelate_pure_noop hinv fun fn hfn => ?_
        obtain ⟨sf, hfn_eq, _⟩ := hfu ▸ buildEagerState_files_iff hfn uid
        simp [idealEagerStep, hiC, buildEagerState, hfn_eq, hrec]
      | none =>
        let rec0 : APAKESessionRecord (List Bool) := { uid := uid, password := none }
        let f' := f.setRecord 0 sid rec0
        have hsv_none : s.getServer sid = none := by
          cases hsv : s.getServer sid with
          | none => rfl
          | some sv =>
            obtain ⟨_, r, hr, _⟩ := hinv.simServerValid sid sv hsv
            rw [hrec] at hr
            cases hr
        have hnotmem : PAKESessionKey.mk 0 sid ∉ f.sessions.map Prod.fst :=
          mt List.mem_map.mp fun ⟨p, hp, h⟩ => by
            simpa [h] using List.lookup_eq_none_iff.mp hrec p hp
        have hinv' : IdealLocalInv κ C (s, f') :=
          { hinv with
            sessionsNodup := nodup_map_fst_upsertAssoc _ _ _ hinv.sessionsNodup
            fServerValid := fun sid' r' hr' => by
              rw [APAKEState.getRecord_setRecord] at hr'
              split_ifs at hr' with hsid
              · cases hr'
                exact ⟨hiC, by change (f.getFile uid).isSome = true; simp [hfu]⟩
              · exact hinv.fServerValid sid' r' hr'
            fClientValid := fun sid' r' hr' => by
              rw [APAKEState.getRecord_setRecord] at hr'
              simp only [show (1 : Fin 2) ≠ 0 by decide, false_and, ↓reduceIte] at hr'
              exact hinv.fClientValid sid' r' hr'
            simServerValid := fun sid' sv' hsv' => by
              obtain ⟨h0', r, hr, ruid, sf, hsf, hsalt⟩ := hinv.simServerValid sid' sv' hsv'
              have hne : sid' ≠ sid := fun h => by simp [h, hsv_none] at hsv'
              exact ⟨h0', r, by simp [f', APAKEState.getRecord_setRecord, hne, hr],
                ruid, sf, hsf, hsalt⟩
            simClientValid := fun sid' cl' hcl' => by
              obtain ⟨h1', r, hr, ruid⟩ := hinv.simClientValid sid' cl' hcl'
              exact ⟨h1', r, by simp [f', APAKEState.getRecord_setRecord, hr], ruid⟩ }
        refine eagerRelate_pure_step hinv' ?_
        simp only [eagerRelate, PMF.map_comp, PMF.bind_map, sampleMissingFiles_setRecord_eq]
        change PMF.bind _ _ = PMF.bind _ _
        refine PMF.bind_congr_on_support _ _ _ fun fn hfn => ?_
        obtain ⟨sf, hfn_eq, _⟩ := hfu ▸ buildEagerState_files_iff hfn uid
        dsimp only [Function.comp_apply, idealEagerStep, buildEagerState]
        simp only [hiC, ↓reduceIte, hfn_eq, hrec]
        refine congrArg PMF.pure (congrArg (none, ·) ?_)
        congr 1
        · exact getRecord_setRecord_eq_update f 0 sid rec0
        · funext sid'
          simp only [APAKEState.getRecord_setRecord, Function.update_apply]
          by_cases hsid : sid' = sid
          · subst hsid
            simp [hsv_none, hfn_eq]
          · simp [hsid]
        · simpa using flushServerKeys_pakeOrder_setRecord_new s f 0 sid rec0 hnotmem
  · simp only [hi0, ↓reduceIte]
    exact eagerRelate_pure_noop hinv fun fn _ => by simp [idealEagerStep, hiC, hi0]

/-- Hop 1 simulation for an honest `.clientSession sid uid pw` input. -/
theorem idealLocalStep_sim_clientSession (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (hiC : i ∉ C)
    (sid : PAKESessionId) (uid : APAKEUserId) (pw : List Bool)
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) (hinv : IdealLocalInv κ C (s, f)) :
    (∀ a st', (a, st') ∈ (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inl (i, .clientSession sid uid pw)) (s, f)).support → IdealLocalInv κ C st') ∧
    (idealLocalStep false saltLen outLen keyLen kcLen κ C (.inl (i, .clientSession sid uid pw))
        (s, f)).bind (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind
        (idealEagerStep saltLen outLen keyLen kcLen κ C (.inl (i, .clientSession sid uid pw))) := by
  have hfcor := hinv.isCorrupt_eq_false hiC
  simp only [idealLocalStep, hiC, ↓reduceIte, fapakeStaticOnInput, fapakeOnInput, hfcor,
    Bool.false_eq_true]
  by_cases hi1 : i = 1
  · subst hi1
    simp only [↓reduceIte]
    cases hrec : f.getRecord 1 sid with
    | some _ =>
      exact eagerRelate_pure_noop hinv fun fn _ => by
        simp [idealEagerStep, hiC, buildEagerState, hrec]
    | none =>
      let rec1 : APAKESessionRecord (List Bool) := { uid := uid, password := some pw }
      let f' := f.setRecord 1 sid rec1
      have hcl_none : s.getClient sid = none := by
        cases hcl : s.getClient sid with
        | none => rfl
        | some cl =>
          obtain ⟨_, r, hr, _⟩ := hinv.simClientValid sid cl hcl
          rw [hrec] at hr
          cases hr
      have hnotmem : PAKESessionKey.mk 1 sid ∉ f.sessions.map Prod.fst :=
        mt List.mem_map.mp fun ⟨p, hp, h⟩ => by
          simpa [h] using List.lookup_eq_none_iff.mp hrec p hp
      have hinv' : IdealLocalInv κ C (s, f') :=
        { hinv with
          sessionsNodup := nodup_map_fst_upsertAssoc _ _ _ hinv.sessionsNodup
          fServerValid := fun sid' r' hr' => by
            rw [APAKEState.getRecord_setRecord] at hr'
            simp only [show (0 : Fin 2) ≠ 1 by decide, false_and, ↓reduceIte] at hr'
            exact hinv.fServerValid sid' r' hr'
          fClientValid := fun sid' r' hr' => by
            rw [APAKEState.getRecord_setRecord] at hr'
            by_cases hsid : sid' = sid
            · subst hsid
              exact hiC
            · simp only [hsid, and_false, ↓reduceIte] at hr'
              exact hinv.fClientValid sid' r' hr'
          simServerValid := fun sid' sv' hsv' => by
            obtain ⟨h0', r, hr, ruid, sf, hsf, hsalt⟩ := hinv.simServerValid sid' sv' hsv'
            exact ⟨h0', r, by simp [f', APAKEState.getRecord_setRecord, hr], ruid, sf, hsf, hsalt⟩
          simClientValid := fun sid' cl' hcl' => by
            obtain ⟨h1', r, hr, ruid⟩ := hinv.simClientValid sid' cl' hcl'
            have hne : sid' ≠ sid := fun h => by rw [h, hcl_none] at hcl'; cases hcl'
            exact ⟨h1', r, by simp [f', APAKEState.getRecord_setRecord, hne, hr], ruid⟩ }
      refine eagerRelate_pure_step hinv' ?_
      simp only [eagerRelate, PMF.map_comp, PMF.bind_map, sampleMissingFiles_setRecord_eq]
      change PMF.bind _ _ = PMF.bind _ _
      refine congrArg (PMF.bind _) (funext fun fn => ?_)
      simp only [Function.comp_apply, idealEagerStep, hiC, ↓reduceIte, buildEagerState, hrec]
      refine congrArg PMF.pure (congrArg (none, ·) ?_)
      congr 1
      · exact getRecord_setRecord_eq_update f 1 sid rec1
      · funext sid'
        have hne : (0 : Fin 2) ≠ 1 := by decide
        simp [APAKEState.getRecord_setRecord, hne]
      · simpa using flushServerKeys_pakeOrder_setRecord_new s f 1 sid rec1 hnotmem
  · simp only [hi1, ↓reduceIte]
    exact eagerRelate_pure_noop hinv fun fn _ => by simp [idealEagerStep, hiC, hi1]

/-! ### 3. Outer-network step simulations -/

/-- Hop 1 simulation for the read-only outer-network queries (`readPwdFile`, `readServerSalt`,
`readServerConfirm`, `readClientConfirm`). -/
theorem idealLocalStep_sim_outerRead (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ)
    (hread : (∃ uid, nq = .readPwdFile uid) ∨ (∃ sid, nq = .readServerSalt sid) ∨
      (∃ sid, nq = .readServerConfirm sid) ∨ (∃ sid, nq = .readClientConfirm sid))
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) (hinv : IdealLocalInv κ C (s, f)) :
    (∀ a st', (a, st') ∈ (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.outer nq))) (s, f)).support → IdealLocalInv κ C st') ∧
    (idealLocalStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer nq))) (s, f)).bind
        (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind
        (idealEagerStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer nq)))) := by
  rw [idealLocalStep_outer_eq]
  have hsrvInner : ∀ (sid : PAKESessionId) (mkR : Option SimServerRec → PAKEtoAPAKENetR)
      (nq' : PAKEtoAPAKENetQ)
      (h0 : (0 : Fin 2) ∉ C)
      (hhon : ∀ e, idealEagerStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.outer nq'))) e = PMF.pure (.inr (.inl (mkR (e.simServers sid))), e))
      msv s₁ f₁
      (hm1 : ((msv, s₁), f₁) ∈ (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s) f).support),
      (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (pure (mkR msv, s₁)) f₁).map fun ((r, s'), f') =>
            ((Sum.inr (Sum.inl r) : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
             (s', f'))).support → IdealLocalInv κ C st') ∧
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C) (pure (mkR msv, s₁)) f₁).map
          fun ((r, s'), f') =>
            ((Sum.inr (Sum.inl r) : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
             (s', f'))).bind (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
        (eagerRelate saltLen outLen κ (s₁, f₁)).bind
          (idealEagerStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer nq')))) := by
    intro sid mkR nq' h0 hhon msv s₁ f₁ hm1
    obtain ⟨hf1, hi1, _⟩ := simEnsureServer_support hinv sid hm1
    subst f₁
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    refine eagerRelate_pure_noop hi1 fun fn _ => ?_
    have hmsv : (buildEagerState s₁ f fn).simServers sid = msv := by
      simpa [h0] using buildEagerState_simServers_of_ensureServer hinv hm1 fn
    rw [hhon, hmsv]
  rcases hread with ⟨uid, rfl⟩ | ⟨sid, rfl⟩ | ⟨sid, rfl⟩ | ⟨sid, rfl⟩
  · dsimp only [simHandleOuterNet]
    split_ifs with hsc
    · have h0 : (0 : Fin 2) ∈ C := hinv.serverCorrupt_iff.mp hsc
      refine bind_simEnsureFile_step (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen)
        hinv uid (fun r => (Sum.inr (Sum.inl r) :
          RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        _ _ fun mf s₁ f₁ hm1 => ?_
      obtain ⟨hf1, hi1, _⟩ := simEnsureFile_support hinv uid hm1
      subst f₁
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      refine eagerRelate_pure_noop hi1 fun fn hfn => ?_
      have hmf := buildEagerState_files_of_ensureFile hinv hm1 hfn
      simp [idealEagerStep, h0, buildEagerState, ← hmf, Option.map_map, Function.comp_def]
    · have h0 : (0 : Fin 2) ∉ C := mt hinv.serverCorrupt_iff.mpr hsc
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      exact eagerRelate_pure_noop hinv fun fn _ => by simp [idealEagerStep, h0]
  · dsimp only [simHandleOuterNet]
    exact bind_outer_notServerCorrupt_ensureServer_step (saltLen := saltLen) (outLen := outLen)
      (keyLen := keyLen) hinv sid (.serverSalt none) _ _
      (fun h0 _ _ => by simp [idealEagerStep, h0])
      (fun h0 => hsrvInner sid (fun msv => .serverSalt (msv.map fun r => (r.uid, r.salt)))
        (.readServerSalt sid) h0 fun e => by simp [idealEagerStep, h0])
  · dsimp only [simHandleOuterNet]
    exact bind_outer_notServerCorrupt_ensureServer_step (saltLen := saltLen) (outLen := outLen)
      (keyLen := keyLen) hinv sid (.confirmTag none) _ _
      (fun h0 _ _ => by simp [idealEagerStep, h0])
      (fun h0 => hsrvInner sid
        (fun msv => .confirmTag (msv.bind fun r => r.pakeBundle.map PAKEKeyBundle.kcS))
        (.readServerConfirm sid) h0 fun e => by simp [idealEagerStep, h0])
  · dsimp only [simHandleOuterNet]
    split_ifs with hcc
    · have h1 : (1 : Fin 2) ∈ C := hinv.clientCorrupt_iff.mp hcc
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      exact eagerRelate_pure_noop hinv fun fn _ => by simp [idealEagerStep, h1]
    · have h1 : (1 : Fin 2) ∉ C := mt hinv.clientCorrupt_iff.mpr hcc
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      exact eagerRelate_pure_noop hinv fun fn _ => by simp [idealEagerStep, h1, buildEagerState]

/-- Hop 1 simulation for the outer-network `.deliverSalt sid salt` query. -/
theorem idealLocalStep_sim_deliverSalt (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (salt : List Bool)
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) (hinv : IdealLocalInv κ C (s, f)) :
    (∀ a st', (a, st') ∈ (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.outer (.deliverSalt sid salt)))) (s, f)).support → IdealLocalInv κ C st') ∧
    (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.outer (.deliverSalt sid salt)))) (s, f)).bind
        (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind
        (idealEagerStep saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.outer (.deliverSalt sid salt))))) := by
  rw [idealLocalStep_outer_eq]
  dsimp only [simHandleOuterNet]
  split_ifs with hcc
  · have h1 : (1 : Fin 2) ∈ C := hinv.clientCorrupt_iff.mp hcc
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact eagerRelate_pure_noop hinv fun _ _ => by simp [idealEagerStep, h1]
  · have h1 : (1 : Fin 2) ∉ C := mt hinv.clientCorrupt_iff.mpr hcc
    cases hcl : s.getClient sid with
    | some cl =>
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      exact eagerRelate_pure_noop hinv fun _ _ => by simp [idealEagerStep, h1, buildEagerState, hcl]
    | none =>
      simp only [ProbOracleComp.runWith_bind, eval_queryIdealBackdoor_runWith, fapakeOnBackdoor,
        ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, ← APAKEState.getView_eq_lookup]
      have hinv0 := idealLocalInv_flushServerKeys hinv
      cases hrec : f.getRecord 1 sid with
      | none =>
        simp only [APAKEState.getView, hrec, Option.map_none, ProbOracleComp.runWith_pure,
          PMF.pure_map]
        refine eagerRelate_pure_step hinv0 ?_
        simp only [eagerRelate, PMF.bind_map, PMF.map_comp,
          sampleMissingFiles_of_files_eq saltLen outLen κ _ s f (flushServerKeys_files _ _)]
        change PMF.bind _ _ = PMF.bind _ _
        refine congrArg (PMF.bind _) (funext fun fn => ?_)
        dsimp only [Function.comp_apply, idealEagerStep, buildEagerState]
        rw [show s.getClient sid = none from hcl]
        simp [h1, hrec, flushServerKeys_idempotent, PAKEtoAPAKESimState.getServer,
          PAKEtoAPAKESimState.getClient]
      | some rec =>
        simp only [APAKEState.getView, hrec, Option.map_some, ProbOracleComp.runWith_pure,
          PMF.pure_map, APAKESessionRecord.toView]
        let r : SimClientRec := { uid := rec.uid, salt := salt }
        let s₂ := ((s.flushServerKeys f.sessionViews).setClient sid r).addPakeKey
          (PAKESessionKey.mk 1 sid)
        have hinv2 : IdealLocalInv κ C (s₂, f) :=
          { hinv0 with
            simSecParam := by simpa [s₂, PAKEtoAPAKESimState.setClient] using hinv.simSecParam
            simServerCorrupt := by
              simpa [s₂, PAKEtoAPAKESimState.setClient] using hinv.simServerCorrupt
            simClientCorrupt := by
              simpa [s₂, PAKEtoAPAKESimState.setClient] using hinv.simClientCorrupt
            simFileRegistered := fun u sf hu => hinv.simFileRegistered u sf
              (by simpa [s₂, PAKEtoAPAKESimState.getFile, PAKEtoAPAKESimState.setClient] using hu)
            simServerValid := fun sid' sv' hsv' => by
              obtain ⟨h0', rec', hr', ruid, sf, hsf, hsalt⟩ := hinv.simServerValid sid' sv'
                (by simpa [s₂, PAKEtoAPAKESimState.getServer, PAKEtoAPAKESimState.setClient]
                    using hsv')
              exact ⟨h0', rec', hr', ruid, sf,
                by simpa [s₂, PAKEtoAPAKESimState.getFile, PAKEtoAPAKESimState.setClient] using hsf,
                hsalt⟩
            simClientValid := fun sid' cl' hcl' => by
              simp only [s₂, PAKEtoAPAKESimState.getClient, PAKEtoAPAKESimState.setClient,
                addPakeKey_clientSessions, flushServerKeys_clientSessions,
                lookup_upsertAssoc] at hcl'
              split_ifs at hcl' with hsid
              · subst hsid
                exact ⟨h1, rec, hrec, (Option.some.inj hcl') ▸ rfl⟩
              · exact hinv.simClientValid sid' cl' hcl' }
        refine eagerRelate_pure_step hinv2 ?_
        simp only [eagerRelate, PMF.bind_map, PMF.map_comp]
        rw [sampleMissingFiles_of_files_eq saltLen outLen κ _ s f
          (by simp [PAKEtoAPAKESimState.setClient])]
        change PMF.bind _ _ = PMF.bind _ _
        refine congrArg (PMF.bind _) (funext fun fn => ?_)
        dsimp only [Function.comp_apply, idealEagerStep, buildEagerState]
        simp only [h1, ↓reduceIte, hcl, hrec]
        refine congrArg PMF.pure (congrArg (_, ·) ?_)
        congr 1
        · simp [PAKEtoAPAKESimState.setClient]
        · funext sid'
          simp [PAKEtoAPAKESimState.getServer, PAKEtoAPAKESimState.setClient]
        · funext sid'
          simp [PAKEtoAPAKESimState.getClient, PAKEtoAPAKESimState.setClient, lookup_upsertAssoc,
            Function.update_apply]
        · rw [flushServerKeys_pakeOrder_of_eq (s := (s.flushServerKeys f.sessionViews).addPakeKey
              (PAKESessionKey.mk 1 sid)) f.sessionViews (by
                dsimp only [PAKEtoAPAKESimState.addPakeKey, PAKEtoAPAKESimState.setClient]
                split_ifs <;> rfl),
            flushServerKeys_addClient]
          dsimp only [PAKEtoAPAKESimState.addPakeKey]
          split_ifs <;> rfl

/-- Hop 1 simulation for the outer-network `.deliverServerConfirm sid tagS` query. -/
theorem idealLocalStep_sim_deliverServerConfirm (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (tagS : List Bool)
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) (hinv : IdealLocalInv κ C (s, f)) :
    (∀ a st', (a, st') ∈ (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.outer (.deliverServerConfirm sid tagS)))) (s, f)).support →
      IdealLocalInv κ C st') ∧
    (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.outer (.deliverServerConfirm sid tagS)))) (s, f)).bind
        (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind
        (idealEagerStep saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.outer (.deliverServerConfirm sid tagS))))) := by
  rw [idealLocalStep_outer_eq]
  dsimp only [simHandleOuterNet]
  split_ifs with hcc
  · have h1 : (1 : Fin 2) ∈ C := hinv.clientCorrupt_iff.mp hcc
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact eagerRelate_pure_noop hinv fun _ _ => by simp [idealEagerStep, h1]
  · have h1 : (1 : Fin 2) ∉ C := mt hinv.clientCorrupt_iff.mpr hcc
    cases hcl : s.getClient sid with
    | none =>
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      exact eagerRelate_pure_noop hinv fun _ _ => by simp [idealEagerStep, h1, buildEagerState, hcl]
    | some cl =>
      rcases cl with ⟨uid, salt, st, bn, conf⟩
      cases conf with
      | true =>
        simp only [↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
        exact eagerRelate_pure_noop hinv fun _ _ => by
          simp [idealEagerStep, h1, buildEagerState, hcl]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases bn with
        | none =>
          simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
          exact eagerRelate_pure_noop hinv fun _ _ => by
            simp [idealEagerStep, h1, buildEagerState, hcl]
        | some b₁ =>
          let clM : SimClientRec := ⟨uid, salt, st, some b₁, true⟩
          have hiM := idealLocalInv_setClient_same hinv hcl (cl' := clM) rfl
          have hrelM := eagerRelate_setClient (saltLen := saltLen) (outLen := outLen) (κ := κ)
            s f sid clM
          cases st with
          | compromised =>
            have hact := simConfirmAct_step (keyLen := keyLen) sid 1 (tagS = b₁.kcS)
              (some b₁.key) hiM (fun h => by cases h) hrelM
            refine ⟨hact.1, hact.2.trans ?_⟩
            simp only [eagerRelate, PMF.bind_map]
            refine congrArg (PMF.bind _) (funext fun fn => ?_)
            dsimp only [Function.comp_apply, idealEagerStep, buildEagerState]
            simp only [h1, ↓reduceIte, hcl, Bool.false_eq_true]
            by_cases htag : tagS = b₁.kcS <;> simp [htag, clM]
          | interrupted =>
            have hab := simAbort_step (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen)
              hiM sid 1 (fun h => by cases h)
            refine ⟨hab.1, ?_⟩
            rw [hab.2, hrelM]
            simp only [eagerRelate, PMF.map_comp, PMF.bind_map]
            exact congrArg (PMF.bind _) (funext fun fn => by
              simp [Function.comp_apply, idealEagerStep, h1, buildEagerState, hcl, clM])
          | fresh =>
            let mkAcc : Option SimServerRec → Bool
              | some sv => match sv.pakeBundle with
                | some b₀ =>
                  decide (sv.pakeStatus = .fresh ∧ sv.uid = uid ∧ sv.salt = salt ∧ tagS = b₀.kcS)
                | none => false
              | none => false
            let rhsM (e : EagerIdealState) :
                PMF (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × EagerIdealState) :=
              if mkAcc (if (0 : Fin 2) ∈ C then none else e.simServers sid) then
                (e.applyNewKey keyLen κ C sid 1 none).map (.inr (.inl (.ack true)), ·)
              else PMF.pure (.inr (.inl (.ack true)), e.applyAbort sid 1)
            have hbind := bind_simEnsureServer_step (saltLen := saltLen) (outLen := outLen)
              (keyLen := keyLen) hiM sid (fun r => (.inr (.inl r) : RoutedNetR _ _))
              (fun (msv, s₁) => do
                let _ ← queryIdealBackdoor (fun q => ProbOracleComp.query q)
                  (if mkAcc msv then .newKey sid 1 none else .abort sid 1)
                return (.ack true, s₁)) rhsM fun msv s₁ f₁ hm1 => by
                obtain ⟨hf1, hi1, _⟩ := simEnsureServer_support hiM sid hm1
                subst f₁
                have hact := simConfirmAct_step (saltLen := saltLen) (outLen := outLen)
                  (keyLen := keyLen) sid 1 (mkAcc msv = true) none hi1 (fun h => by cases h)
                  (updE := id) (PMF.map_id _).symm
                refine ⟨hact.1, hact.2.trans ?_⟩
                simp only [eagerRelate, PMF.bind_map]
                exact PMF.bind_congr_on_support _ _ _ fun fn _ => by
                  simp only [Function.comp_apply, id, rhsM,
                    buildEagerState_simServers_of_ensureServer hiM hm1 fn]
            refine ⟨hbind.1, hbind.2.trans ?_⟩
            rw [hrelM]
            simp only [eagerRelate, PMF.bind_map]
            refine congrArg (PMF.bind _) (funext fun fn => ?_)
            dsimp only [Function.comp_apply, idealEagerStep, rhsM, mkAcc, clM]
            simp only [h1, ↓reduceIte, show (buildEagerState s f fn).simClients sid = _ from hcl,
              Bool.false_eq_true]
            by_cases h0 : (0 : Fin 2) ∈ C
            · simp only [h0, ↓reduceIte, Bool.false_eq_true]
            · simp only [h0, ↓reduceIte]
              refine if_congr ?_ rfl rfl
              cases (buildEagerState s f fn).simServers sid with
              | none => simp
              | some sv => cases hb : sv.pakeBundle <;> simp [hb]

/-- Hop 1 simulation for the outer-network `.deliverClientConfirm sid tagC` query. -/
theorem idealLocalStep_sim_deliverClientConfirm (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (tagC : List Bool)
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) (hinv : IdealLocalInv κ C (s, f)) :
    (∀ a st', (a, st') ∈ (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.outer (.deliverClientConfirm sid tagC)))) (s, f)).support →
      IdealLocalInv κ C st') ∧
    (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.outer (.deliverClientConfirm sid tagC)))) (s, f)).bind
        (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind
        (idealEagerStep saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.outer (.deliverClientConfirm sid tagC))))) := by
  rw [idealLocalStep_outer_eq]
  dsimp only [simHandleOuterNet]
  refine bind_outer_notServerCorrupt_ensureServer_step (saltLen := saltLen) (outLen := outLen)
    (keyLen := keyLen) hinv sid (.ack false) _ _
    (fun h0 _ _ => by simp [idealEagerStep, h0]) fun h0 msv s₁ f₁ hm1 => ?_
  obtain ⟨hf1, hi1, _, hsv1⟩ := simEnsureServer_support hinv sid hm1
  subst f₁
  have hmsv : ∀ fn, (buildEagerState s₁ f fn).simServers sid = msv := fun fn => by
    simpa [h0] using buildEagerState_simServers_of_ensureServer hinv hm1 fn
  cases msv with
  | none =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact eagerRelate_pure_noop hi1 fun fn _ => by simp [idealEagerStep, h0, hmsv fn]
  | some sv =>
    have hget_sv : s₁.getServer sid = some sv := hsv1 sv rfl
    by_cases hconf : sv.confirmed
    · simp only [hconf, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
      exact eagerRelate_pure_noop hi1 fun fn _ => by simp [idealEagerStep, h0, hmsv fn, hconf]
    · have hconfF : sv.confirmed = false := Bool.eq_false_iff.mpr hconf
      simp only [hconfF, Bool.false_eq_true, ↓reduceIte]
      cases hbn : sv.pakeBundle with
      | none =>
        simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
        exact eagerRelate_pure_noop hi1 fun fn _ => by
          simp [idealEagerStep, h0, hmsv fn, hconfF, hbn]
      | some b₀ =>
        rcases sv with ⟨uid, salt, st, bn, conf⟩
        dsimp only at hconfF hbn
        subst hbn hconfF
        let svM : SimServerRec := ⟨uid, salt, st, some b₀, true⟩
        let sMarked := s₁.setServer sid svM
        have hiM := idealLocalInv_setServer_same hi1 hget_sv (sv' := svM) rfl rfl
        have hs0M : (0 : Fin 2) = 0 → (sMarked.getServer sid).isSome = true := fun _ => by
          simp [sMarked, PAKEtoAPAKESimState.getServer, PAKEtoAPAKESimState.setServer,
            lookup_upsertAssoc]
        have hrelM := eagerRelate_setServer (saltLen := saltLen) (outLen := outLen) (κ := κ)
          s₁ f sid svM
        cases st with
        | compromised =>
          have hact := simConfirmAct_step (keyLen := keyLen) sid 0 (tagC = b₀.kcC)
            (some b₀.key) hiM hs0M hrelM
          refine ⟨hact.1, hact.2.trans ?_⟩
          simp only [eagerRelate, PMF.bind_map]
          refine congrArg (PMF.bind _) (funext fun fn => ?_)
          dsimp only [Function.comp_apply, idealEagerStep]
          simp only [h0, ↓reduceIte, hmsv fn, Bool.false_eq_true]
          by_cases htag : tagC = b₀.kcC <;> simp [htag, svM]
        | interrupted =>
          have hab := simAbort_step (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen)
            hiM sid 0 hs0M
          refine ⟨hab.1, hab.2.trans ?_⟩
          rw [hrelM, PMF.map_comp]
          simp only [eagerRelate, PMF.map_comp, PMF.bind_map]
          change PMF.bind _ _ = PMF.bind _ _
          exact congrArg (PMF.bind _) (funext fun fn => by
            simp [Function.comp_apply, idealEagerStep, h0, hmsv fn, svM])
        | fresh =>
          let acceptS : Bool :=
            if sMarked.clientCorrupt then false
            else match sMarked.getClient sid with
              | some cl => match cl.pakeBundle with
                | some b₁ =>
                  decide (cl.pakeStatus = .fresh ∧ cl.uid = uid ∧ cl.salt = salt ∧ tagC = b₁.kcC)
                | none => false
              | none => false
          have hact := simConfirmAct_step (saltLen := saltLen) (outLen := outLen)
            (keyLen := keyLen) sid 0 (acceptS = true) none hiM hs0M hrelM
          refine ⟨hact.1, hact.2.trans ?_⟩
          simp only [eagerRelate, PMF.bind_map]
          refine congrArg (PMF.bind _) (funext fun fn => ?_)
          dsimp only [Function.comp_apply, idealEagerStep, svM]
          simp only [h0, ↓reduceIte, hmsv fn, Bool.false_eq_true]
          refine if_congr ?_ rfl rfl
          dsimp only [acceptS, buildEagerState]
          rw [hiM.simClientCorrupt]
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp [h1]
          · simp only [h1, ↓reduceIte, decide_false, Bool.false_eq_true]
            rw [show sMarked.getClient sid = s₁.getClient sid from rfl]
            cases s₁.getClient sid with
            | none => rfl
            | some cl => cases hb : cl.pakeBundle <;> simp [hb]

/-! ### 4. Sub-functionality step simulations (`fpake` backdoor & local RO) -/

/-- Hop 1 simulation for the read-only `fpake` backdoor queries (`listSessions`, `readSession`). -/
theorem idealLocalStep_sim_pakeRead (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (bq : PAKEBackQ PAKEKeyBundle)
    (hread : bq = .listSessions ∨ ∃ sid p, bq = .readSession sid p)
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) (hinv : IdealLocalInv κ C (s, f)) :
    (∀ a st', (a, st') ∈ (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr bq)))) (s, f)).support → IdealLocalInv κ C st') ∧
    (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr bq)))) (s, f)).bind
        (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind
        (idealEagerStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.sub 0 (.inr bq))))) := by
  rw [idealLocalStep_pakeBackdoor_eq]
  rcases hread with rfl | ⟨sid, p, rfl⟩
  · dsimp only [simHandlePakeBackdoor, simSyncServerOrder]
    simp only [ProbOracleComp.runWith_bind, eval_queryIdealBackdoor_runWith, fapakeOnBackdoor,
      ProbComp.eval_pure, PMF.pure_map, ProbOracleComp.runWith_pure]
    rw [PMF.pure_bind]
    dsimp only
    rw [PMF.pure_bind, PMF.pure_map]
    refine eagerRelate_pure_step (idealLocalInv_flushServerKeys hinv) ?_
    simp only [eagerRelate, PMF.bind_map, PMF.map_comp,
      sampleMissingFiles_of_files_eq saltLen outLen κ _ s f (flushServerKeys_files _ _)]
    change PMF.bind _ _ = PMF.bind _ _
    refine congrArg (PMF.bind _) (funext fun fn => ?_)
    dsimp only [Function.comp_apply, idealEagerStep, buildEagerState]
    refine congrArg PMF.pure (Prod.ext ?_ ?_)
    · exact congrArg (fun l =>
          (Sum.inr (Sum.inr ⟨0, Sum.inr (PAKEBackR.sessionList l)⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        (List.map_congr_left fun k _ => by
          congr 1
          dsimp only [PAKEtoAPAKESimState.pakeViewOf, EagerIdealState.pakeViewOf]
          by_cases hk0 : k.party = 0
          · simp only [hk0, ↓reduceIte, PAKEtoAPAKESimState.getServer,
              flushServerKeys_serverSessions]
            cases s.serverSessions.lookup k.sid with
            | some _ => rfl
            | none => cases f.getRecord 0 k.sid <;> rfl
          · simp only [hk0, ↓reduceIte, PAKEtoAPAKESimState.getClient,
              flushServerKeys_clientSessions]
            rfl)
    · simp only [flushServerKeys_roCache, flushServerKeys_idempotent, PAKEtoAPAKESimState.getServer,
        PAKEtoAPAKESimState.getClient, flushServerKeys_serverSessions,
        flushServerKeys_clientSessions]
  · dsimp only [simHandlePakeBackdoor]
    by_cases hp0 : p = 0
    · subst hp0
      simp only [↓reduceIte]
      refine bind_simEnsureServer_step (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen)
        hinv sid (fun r => (Sum.inr (Sum.inr ⟨0, .inr r⟩) :
          RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        _ _ fun msv s₁ f₁ hm1 => ?_
      obtain ⟨hf1, hi1, _⟩ := simEnsureServer_support hinv sid hm1
      subst f₁
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      refine eagerRelate_pure_noop hi1 fun fn _ => ?_
      have hmsv := buildEagerState_simServers_of_ensureServer hinv hm1 fn
      dsimp only [idealEagerStep]
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp [h0, ← hmsv]
    · simp only [hp0, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
      exact eagerRelate_pure_noop hinv fun fn _ => by simp [idealEagerStep, hp0, buildEagerState]

/-- Hop 1 simulation for the `fpake` backdoor server `.testPwd sid 0 rwGuess` query. -/
theorem idealLocalStep_sim_pakeTestPwdServer (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (rwGuess : List Bool)
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) (hinv : IdealLocalInv κ C (s, f)) :
    (∀ a st', (a, st') ∈ (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.testPwd sid 0 rwGuess))))) (s, f)).support →
      IdealLocalInv κ C st') ∧
    (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.testPwd sid 0 rwGuess))))) (s, f)).bind
        (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind
        (idealEagerStep saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.testPwd sid 0 rwGuess)))))) := by
  rw [idealLocalStep_pakeBackdoor_eq]
  dsimp only [simHandlePakeBackdoor]
  simp only [↓reduceIte]
  refine bind_pake_ensureServer_some_step (saltLen := saltLen) (outLen := outLen)
    (keyLen := keyLen) hinv sid (.testResult false) _ _ (fun _ => rfl)
    (fun s₁ fn h => by
      dsimp only [idealEagerStep]
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp [h0] at h ⊢
      simp [h])
    fun sv s₁ hi1 h0 hget_sv hsv_eq => ?_
  dsimp only
  by_cases hfr : (sv.pakeStatus == .fresh && sv.pakeBundle.isNone) = true
  · simp only [hfr, ↓reduceIte]
    cases hpre : findHashPreimage sv.uid sv.salt rwGuess s₁.roCache with
    | none =>
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
      dsimp only
      rw [ProbOracleComp.runWith_pure, PMF.pure_map]
      refine eagerRelate_pure_step (idealLocalInv_setServer_same hi1 hget_sv rfl rfl) ?_
      rw [eagerRelate_setServer, PMF.map_comp]
      simp only [eagerRelate, PMF.map_comp, PMF.bind_map]
      change PMF.bind _ _ = PMF.bind _ _
      refine congrArg (PMF.bind _) (funext fun fn => ?_)
      dsimp only [Function.comp_apply, idealEagerStep]
      rw [hsv_eq fn]
      simp only [h0, ↓reduceIte, hfr, buildEagerState, hpre]
    | some pwGuess =>
      have htp := simTestPwd_step (saltLen := saltLen) (outLen := outLen)
        (keyLen := keyLen) hi1 sid 0 pwGuess
        (fun ok => s₁.setServer sid
          { sv with pakeStatus := if ok then .compromised else .interrupted })
        (fun ok e => { e with simServers := (Function.update e.simServers sid
          (some { sv with pakeStatus := if ok then .compromised else .interrupted })) })
        (fun _ => by simp [hget_sv])
        (fun ok f' hi' => idealLocalInv_setServer_same hi' hget_sv rfl rfl)
        (fun ok f' => eagerRelate_setServer s₁ f' sid _)
      refine ⟨htp.1, htp.2.trans ?_⟩
      simp only [eagerRelate, PMF.map_comp, PMF.bind_map]
      change PMF.bind _ _ = PMF.bind _ _
      refine congrArg (PMF.bind _) (funext fun fn => ?_)
      dsimp only [Function.comp_apply, idealEagerStep]
      rw [hsv_eq fn]
      simp only [h0, ↓reduceIte, hfr, buildEagerState, hpre]
  · have hfrF : (sv.pakeStatus == .fresh && sv.pakeBundle.isNone) = false :=
      Bool.eq_false_iff.mpr hfr
    simp only [hfrF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
    exact eagerRelate_pure_noop hi1 fun fn _ => by simp [idealEagerStep, h0, hsv_eq fn, hfrF]

/-- Hop 1 simulation for the `fpake` backdoor client `.testPwd sid p rwGuess` (`p ≠ 0`) query. -/
theorem idealLocalStep_sim_pakeTestPwdClient (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (hp0 : p ≠ 0)
    (rwGuess : List Bool) (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool))
    (hinv : IdealLocalInv κ C (s, f)) :
    (∀ a st', (a, st') ∈ (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess))))) (s, f)).support →
      IdealLocalInv κ C st') ∧
    (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess))))) (s, f)).bind
        (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind
        (idealEagerStep saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess)))))) := by
  rw [idealLocalStep_pakeBackdoor_eq]
  dsimp only [simHandlePakeBackdoor]
  simp only [hp0, ↓reduceIte]
  cases hcl : s.getClient sid with
  | none =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact eagerRelate_pure_noop hinv fun fn _ => by simp [idealEagerStep, hp0, buildEagerState, hcl]
  | some cl =>
    by_cases hfr : (cl.pakeStatus == .fresh && cl.pakeBundle.isNone) = true
    · simp only [hfr, ↓reduceIte]
      split_ifs with hsc
      · have h0 : (0 : Fin 2) ∈ C := hinv.serverCorrupt_iff.mp hsc
        refine bind_simEnsureFile_step (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen)
          hinv cl.uid (fun r => (Sum.inr (Sum.inr ⟨0, .inr r⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
          _ _ fun mf s₁ f₁ hm1 => ?_
        obtain ⟨hf1, hi1, _, _, hcl₁, _, hsf1, hsome_f⟩ := simEnsureFile_support hinv cl.uid hm1
        subst f₁
        have hcl1 : s₁.getClient sid = some cl := by simpa [PAKEtoAPAKESimState.getClient, hcl₁]
        cases mf with
        | none =>
          refine simClientExtract_step (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen)
            (kcLen := kcLen) hi1 sid p hp0 rwGuess cl hcl1 hfr fun fn hfn _ pw sf hfn_u => ?_
          have hnone : fn cl.uid = none :=
            Option.map_eq_none_iff.mp (buildEagerState_files_of_ensureFile hinv hm1 hfn)
          simp [hnone] at hfn_u
        | some sf =>
          by_cases himp : (sf.salt == cl.salt && sf.rw == rwGuess) = true
          · simp only [himp, ↓reduceIte, ProbOracleComp.runWith_bind,
              eval_queryIdealBackdoor_runWith, fapakeOnBackdoor, ProbOracleComp.runWith_pure]
            obtain ⟨fr, hfu⟩ := Option.isSome_iff_exists.mp (by simpa using hsome_f.symm)
            have hfn_eq : ∀ fn ∈ (sampleMissingFiles saltLen outLen κ f (baseFileFn s₁ f)
                ((f.files.map Prod.fst).filter fun u => (s₁.getFile u).isNone)).support,
                fn cl.uid = some (fr.password, sf) := fun fn hfn => by
              obtain ⟨sf₀, heq, huniq⟩ := hfu ▸ buildEagerState_files_iff hfn cl.uid
              exact huniq sf (hsf1 sf rfl) ▸ heq
            simp only [hfu]
            cases hrec : f.getRecord 1 sid with
            | none =>
              rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
              refine simTestResult_fail (idealLocalInv_setClient_same hi1 hcl1 rfl)
                (eagerRelate_setClient s₁ f sid _) fun fn hfn => ?_
              simp [idealEagerStep, EagerIdealState.applyImpersonate, buildEagerState, hp0, hcl1,
                hfr, h0, hfn_eq fn hfn, himp, hrec]
            | some rec =>
              have hcomp : fr.compromised = true := by
                simpa [h0] using hi1.filesCompromised cl.uid fr hfu
              simp only [hcomp, Bool.true_and]
              by_cases hcond : (rec.uid == cl.uid && rec.status == .fresh &&
                  rec.outcome.isNone) = true
              · simp only [hcond, ↓reduceIte]
                rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
                let ok := rec.password == some fr.password
                have hf' := idealLocalInv_setRecord_existing hi1 hrec
                  (rec' := { rec with status := if ok then .compromised else .interrupted }) rfl
                refine eagerRelate_pure_step (idealLocalInv_setClient_same hf' hcl1 rfl) ?_
                rw [eagerRelate_setClient, PMF.map_comp]
                simp only [eagerRelate, sampleMissingFiles_setRecord_eq, PMF.bind_map, PMF.map_comp]
                change PMF.bind _ _ = PMF.bind _ _
                refine PMF.bind_congr_on_support _ _ _ fun fn hfn => ?_
                dsimp only [Function.comp_apply, idealEagerStep, EagerIdealState.applyImpersonate]
                rw [buildEagerState_setRecord_eq 1 sid _ (by simp [hrec]) (fun h => by cases h)]
                simp only [buildEagerState, hp0, ↓reduceIte, hcl1, hfr, h0, hfn_eq fn hfn, himp,
                  hrec, decide_true, Bool.true_and, hcond]
              · have hcondF : (rec.uid == cl.uid && rec.status == .fresh &&
                    rec.outcome.isNone) = false := Bool.eq_false_iff.mpr hcond
                simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
                rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
                refine simTestResult_fail (idealLocalInv_setClient_same hi1 hcl1 rfl)
                  (eagerRelate_setClient s₁ f sid _) fun fn hfn => ?_
                simp [idealEagerStep, EagerIdealState.applyImpersonate, buildEagerState, hp0, hcl1,
                  hfr, h0, hfn_eq fn hfn, himp, hrec, hcondF]
          · have himpF : (sf.salt == cl.salt && sf.rw == rwGuess) = false :=
              Bool.eq_false_iff.mpr himp
            simp only [himpF, Bool.false_eq_true, ↓reduceIte]
            refine simClientExtract_step (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen)
              (kcLen := kcLen) hi1 sid p hp0 rwGuess cl hcl1 hfr fun fn hfn _ pw sf' hfn_u => ?_
            have hmf := buildEagerState_files_of_ensureFile hinv hm1 hfn
            rw [hfn_u, Option.map_some, Option.some.injEq] at hmf
            exact (show sf' = sf from hmf) ▸ himpF
      · have h0 : (0 : Fin 2) ∉ C := mt hinv.serverCorrupt_iff.mpr hsc
        exact simClientExtract_step (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen)
          (kcLen := kcLen) hinv sid p hp0 rwGuess cl hcl hfr fun _ _ h0c => absurd h0c h0
    · have hfrF : (cl.pakeStatus == .fresh && cl.pakeBundle.isNone) = false :=
        Bool.eq_false_iff.mpr hfr
      simp only [hfrF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
      exact eagerRelate_pure_noop hinv fun fn _ => by
        simp [idealEagerStep, hp0, buildEagerState, hcl, hfrF]

/-- Hop 1 simulation for the `fpake` backdoor `.newKey sid p chosen?` query. -/
theorem idealLocalStep_sim_pakeNewKey (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2)
    (chosen? : Option PAKEKeyBundle) (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool))
    (hinv : IdealLocalInv κ C (s, f)) :
    (∀ a st', (a, st') ∈ (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) (s, f)).support →
      IdealLocalInv κ C st') ∧
    (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) (s, f)).bind
        (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind
        (idealEagerStep saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?)))))) := by
  rw [idealLocalStep_pakeBackdoor_eq]
  dsimp only [simHandlePakeBackdoor]
  by_cases hp0 : p = 0
  · subst hp0
    simp only [↓reduceIte]
    refine bind_pake_ensureServer_some_step (saltLen := saltLen) (outLen := outLen)
      (keyLen := keyLen) hinv sid (.keyDelivered none) _ _ (fun _ => rfl)
      (fun s₁ fn h => by
        dsimp only [idealEagerStep]
        by_cases h0 : (0 : Fin 2) ∈ C <;> simp [h0] at h ⊢
        simp [h])
      fun sv s₁ hi1 h0 hget_sv hsv_eq => ?_
    dsimp only
    by_cases hsomeB : sv.pakeBundle.isSome
    · simp only [hsomeB, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
      exact eagerRelate_pure_noop hi1 fun fn _ => by simp [idealEagerStep, h0, hsv_eq fn, hsomeB]
    · have hsomeF : sv.pakeBundle.isSome = false := Bool.eq_false_iff.mpr hsomeB
      simp only [hsomeF, Bool.false_eq_true, ↓reduceIte]
      have hd := simPakeNewKeyDraw_step (saltLen := saltLen) (outLen := outLen)
        (keyLen := keyLen) (kcLen := kcLen) hi1 sv.pakeStatus chosen?
        (fun b => s₁.setServer sid { sv with pakeBundle := some b })
        (fun b e => { e with simServers := (Function.update e.simServers sid
          (some { sv with pakeBundle := some b })) })
        (fun b => idealLocalInv_setServer_same hi1 hget_sv rfl rfl)
        (fun b => eagerRelate_setServer s₁ f sid { sv with pakeBundle := some b })
      refine ⟨hd.1, hd.2.trans ?_⟩
      simp only [eagerRelate, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun fn => ?_)
      simp only [Function.comp_apply, idealEagerStep, h0, ↓reduceIte, hsv_eq fn, hsomeF,
        Bool.false_eq_true]
      rfl
  · simp only [hp0, ↓reduceIte]
    cases hcl : s.getClient sid with
    | none =>
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      exact eagerRelate_pure_noop hinv fun fn _ => by
        simp [idealEagerStep, hp0, buildEagerState, hcl]
    | some cl =>
      by_cases hsome : cl.pakeBundle.isSome
      · simp only [hsome, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
        exact eagerRelate_pure_noop hinv fun fn _ => by
          simp [idealEagerStep, hp0, buildEagerState, hcl, hsome]
      · have hsomeF : cl.pakeBundle.isSome = false := Bool.eq_false_iff.mpr hsome
        simp only [hsomeF, Bool.false_eq_true, ↓reduceIte]
        have hd := simPakeNewKeyDraw_step (saltLen := saltLen) (outLen := outLen)
          (keyLen := keyLen) (kcLen := kcLen) hinv cl.pakeStatus chosen?
          (fun b => s.setClient sid { cl with pakeBundle := some b })
          (fun b e => { e with simClients := (Function.update e.simClients sid
            (some { cl with pakeBundle := some b })) })
          (fun b => idealLocalInv_setClient_same hinv hcl rfl)
          (fun b => eagerRelate_setClient s f sid { cl with pakeBundle := some b })
        refine ⟨hd.1, hd.2.trans ?_⟩
        simp only [eagerRelate, PMF.bind_map]
        congr 1
        funext fn
        simp only [Function.comp_apply, idealEagerStep, buildEagerState, hp0, ↓reduceIte, hcl,
          hsomeF, Bool.false_eq_true]
        rfl

/-- Hop 1 simulation for local random-oracle queries (`sub 1`). -/
theorem idealLocalStep_sim_ro (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (sq : (Fin 2 × PAKEtoAPAKEHashQuery) ⊕ PAKEtoAPAKEHashQuery)
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) (hinv : IdealLocalInv κ C (s, f)) :
    (∀ a st', (a, st') ∈ (idealLocalStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 1 sq))) (s, f)).support → IdealLocalInv κ C st') ∧
    (idealLocalStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.sub 1 sq))) (s, f)).bind
        (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind
        (idealEagerStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.sub 1 sq)))) := by
  dsimp only [idealLocalStep, pakeToApakeSim, StateT.run]
  have hro_wrap : ∀ (hq : PAKEtoAPAKEHashQuery)
      (wrap : List Bool → RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
      (∀ a st', (a, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (simEvalLocalRO saltLen outLen hq s) f).map fun ((v, s'), f') =>
            (wrap v, (s', f'))).support → IdealLocalInv κ C st') ∧
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (simEvalLocalRO saltLen outLen hq s) f).map fun ((v, s'), f') =>
            (wrap v, (s', f'))).bind
        (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
        (eagerRelate saltLen outLen κ (s, f)).bind fun e =>
          (evalEagerRO outLen κ C hq e).map fun (v, e') => (wrap v, e') := by
    intro hq wrap
    refine ⟨fun _ _ hm => ?_, ?_⟩
    · supp_cases hm with ⟨⟨⟨v, s'⟩, f'⟩, hm1, _, rfl, rfl⟩
      obtain ⟨hf', hi'⟩ := simEvalLocalRO_support hinv hq hm1
      subst f'
      exact hi'
    · have hmap := congrArg (PMF.map fun (v, e) => (wrap v, e))
        (simEvalLocalRO_bind (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen) hinv hq)
      rw [PMF.map_bind, PMF.map_bind] at hmap
      refine Eq.trans ?_ hmap
      rw [PMF.bind_map]
      congr 1
      funext ⟨⟨v, s'⟩, f'⟩
      rw [PMF.map_comp]
      rfl
  rcases sq with ⟨i, hq⟩ | hq
  · by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
        PMF.map_bind, PMF.pure_map]
      have h := hro_wrap hq fun v => .inr (.inr ⟨1, .inl (some v)⟩)
      refine ⟨h.1, h.2.trans ?_⟩
      congr 1
      funext e
      simp [idealEagerStep, hi]
    · simp only [hi, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
      exact eagerRelate_pure_noop hinv fun fn _ => by simp [idealEagerStep, hi]
  · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
    exact hro_wrap hq fun v => .inr (.inr ⟨1, .inr v⟩)

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
