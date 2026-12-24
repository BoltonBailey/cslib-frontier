/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealEagerBase
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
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

open Probability Function
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.ForMathlib.List (lookup_upsertAssoc upsertAssoc_eq_append_of_notMem
  nodup_map_fst_upsertAssoc)

/-! ### 1. Shared private helpers and `fapake` backdoor subroutines -/

private abbrev LocalRoutedR := RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR

private abbrev EagerStepSim {α : Type} (saltLen outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : PAKEtoAPAKESimState × APAKEState (List Bool))
    (step : PMF (α × (PAKEtoAPAKESimState × APAKEState (List Bool))))
    (rhs : EagerIdealState → PMF (α × EagerIdealState)) : Prop :=
  (∀ a st', (a, st') ∈ step.support → IdealLocalInv κ C st') ∧
  step.bind (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
    (eagerRelate saltLen outLen κ st).bind rhs

private theorem runWith_backdoor_map {β γ : Type} {keyLen : ℕ → ℕ} {C : Finset (Fin 2)}
    (bq : APAKEBackQ (List Bool))
    (k : Option APAKEBackR → ProbOracleComp APAKEIdealNetSpec (β × PAKEtoAPAKESimState))
    (f : APAKEState (List Bool))
    (g : (β × PAKEtoAPAKESimState) × APAKEState (List Bool) → γ) :
    (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (queryIdealBackdoor (fun q => ProbOracleComp.query q) bq >>= k) f).map g =
      (fapakeOnBackdoor (fun κ => BitString.uniformBits (keyLen κ)) bq f
        (fun k key => decide (key.length = keyLen k))).eval.bind fun p =>
        (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C) (k (some p.1)) p.2).map g := by
  simp only [eval_queryIdealBackdoor_runWith, runWith_norm, pmf_norm]

private noncomputable abbrev sampleMissingFilesOf (saltLen outLen : ℕ → ℕ) (κ : ℕ)
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) :=
  sampleMissingFiles saltLen outLen κ f (baseFileFn s f)
    ((f.files.map Prod.fst).filter fun u => (s.getFile u).isNone)

private theorem sampleMissingFiles_setRecord_eq (saltLen outLen : ℕ → ℕ) (κ : ℕ)
    (s₁ : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) (p : Fin 2)
    (sid : PAKESessionId) (rec' : APAKESessionRecord (List Bool)) :
    sampleMissingFilesOf saltLen outLen κ s₁ (f.setRecord p sid rec') =
      sampleMissingFilesOf saltLen outLen κ s₁ f :=
  sampleMissingFiles_congr_f saltLen outLen κ
    (f₁ := f.setRecord p sid rec') (f₂ := f) (fun _ _ => rfl) _

private theorem runWith_pure_noop {β γ : Type} {saltLen outLen keyLen : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)} {r : β}
    {g : (β × PAKEtoAPAKESimState) × APAKEState (List Bool) →
      γ × (PAKEtoAPAKESimState × APAKEState (List Bool))}
    {rhs : EagerIdealState → PMF (γ × EagerIdealState)}
    (hinv : IdealLocalInv κ C (s, f)) (hg : (g ((r, s), f)).2 = (s, f))
    (hrhs : ∀ fn ∈ (sampleMissingFilesOf saltLen outLen κ s f).support,
      rhs (buildEagerState s f fn) = PMF.pure ((g ((r, s), f)).1, buildEagerState s f fn)) :
    EagerStepSim saltLen outLen κ C (s, f)
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C) (pure (r, s)) f).map g)
      rhs := by
  rw [ProbOracleComp.runWith_pure, PMF.pure_map,
    show g ((r, s), f) = ((g ((r, s), f)).1, (s, f)) from Prod.ext rfl hg]
  exact eagerRelate_pure_noop hinv hrhs

private theorem eagerStep_congr_rhs {α : Type} {saltLen outLen : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    {step : PMF (α × (PAKEtoAPAKESimState × APAKEState (List Bool)))}
    {rhs₁ rhs₂ : EagerIdealState → PMF (α × EagerIdealState)}
    (h : EagerStepSim saltLen outLen κ C (s, f) step rhs₁)
    (heq : ∀ fn ∈ (sampleMissingFilesOf saltLen outLen κ s f).support,
      rhs₁ (buildEagerState s f fn) = rhs₂ (buildEagerState s f fn)) :
    EagerStepSim saltLen outLen κ C (s, f) step rhs₂ := by
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [eagerRelate, pmf_norm]
  exact PMF.bind_congr_on_support _ _ _ heq

private theorem eagerStep_of_map {α : Type} {saltLen outLen : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {s s' : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    {step : PMF (α × (PAKEtoAPAKESimState × APAKEState (List Bool)))}
    {updE : EagerIdealState → EagerIdealState}
    {rhs : EagerIdealState → PMF (α × EagerIdealState)}
    (hrel : eagerRelate saltLen outLen κ (s', f) =
      (eagerRelate saltLen outLen κ (s, f)).map updE)
    (h : EagerStepSim saltLen outLen κ C (s', f) step rhs) :
    EagerStepSim saltLen outLen κ C (s, f) step (fun e => rhs (updE e)) := by
  refine ⟨h.1, h.2.trans ?_⟩
  rw [hrel, PMF.bind_map]
  rfl

private theorem eagerRelate_pure_congr {α : Type} {saltLen outLen : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {s s' : PAKEtoAPAKESimState} {f f' : APAKEState (List Bool)}
    {r : α} {rhs : EagerIdealState → PMF (α × EagerIdealState)}
    (hinv' : IdealLocalInv κ C (s', f'))
    (hsfiles : s'.files = s.files) (hffiles : f'.files = f.files)
    (hrhs : ∀ fn ∈ (sampleMissingFilesOf saltLen outLen κ s f).support,
      PMF.pure (r, buildEagerState s' f' fn) = rhs (buildEagerState s f fn)) :
    EagerStepSim saltLen outLen κ C (s, f) (PMF.pure (r, (s', f'))) rhs := by
  refine eagerRelate_pure_step hinv' ?_
  have hget (u) : s'.getFile u = s.getFile u := by simp [PAKEtoAPAKESimState.getFile, hsfiles]
  have hbase : baseFileFn s' f' = baseFileFn s f := funext fun u => by
    simp [baseFileFn, hget u, APAKEState.getFile, hffiles]
  simp only [eagerRelate, hget, hffiles, hbase, sampleMissingFiles_congr_f saltLen outLen κ
    (f₁ := f') (f₂ := f) (fun _ _ => by simp [APAKEState.getFile, hffiles]) (baseFileFn s f),
    pmf_norm]
  exact PMF.bind_congr_on_support _ _ _ hrhs

private theorem eagerRelate_pure_map {α : Type} {saltLen outLen : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {s s' : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    {r : α} {updE : EagerIdealState → EagerIdealState}
    {rhs : EagerIdealState → PMF (α × EagerIdealState)}
    (hinv' : IdealLocalInv κ C (s', f))
    (hrel : eagerRelate saltLen outLen κ (s', f) =
      (eagerRelate saltLen outLen κ (s, f)).map updE)
    (hrhs : ∀ fn ∈ (sampleMissingFilesOf saltLen outLen κ s f).support,
      PMF.pure (r, updE (buildEagerState s f fn)) = rhs (buildEagerState s f fn)) :
    EagerStepSim saltLen outLen κ C (s, f) (PMF.pure (r, (s', f))) rhs :=
  eagerStep_congr_rhs
    (eagerStep_of_map (rhs := fun e => PMF.pure (r, e)) hrel
      (eagerRelate_pure_noop hinv' fun _ _ => rfl))
    hrhs

private theorem flushServerKeys_pakeOrder_setRecord_new (s : PAKEtoAPAKESimState)
    (f : APAKEState (List Bool)) (p : Fin 2) (sid : PAKESessionId)
    (rec : APAKESessionRecord (List Bool)) (hrec : f.getRecord p sid = none) :
    (s.flushServerKeys (f.setRecord p sid rec).sessionViews).pakeOrder =
      if p = 0 then
        if PAKESessionKey.mk 0 sid ∈ (s.flushServerKeys f.sessionViews).pakeOrder then
          (s.flushServerKeys f.sessionViews).pakeOrder
        else (s.flushServerKeys f.sessionViews).pakeOrder ++ [PAKESessionKey.mk 0 sid]
      else (s.flushServerKeys f.sessionViews).pakeOrder := by
  have hnotmem : PAKESessionKey.mk p sid ∉ f.sessions.map Prod.fst :=
    mt List.mem_map.mp fun ⟨q, hq, h⟩ => by
      simpa [h] using List.lookup_eq_none_iff.mp hrec q hq
  have hviews : (f.setRecord p sid rec).sessionViews.map Prod.fst =
      f.sessionViews.map Prod.fst ++ [PAKESessionKey.mk p sid] := by
    simp [APAKEState.sessionViews, APAKEState.setRecord,
      upsertAssoc_eq_append_of_notMem _ _ f.sessions hnotmem]
  rw [foldl_flushServerKeys_pakeOrder_eq, foldl_flushServerKeys_pakeOrder_eq, hviews,
    List.foldl_append]
  by_cases hp : p = 0 <;> simp [hp]

private theorem idealLocalInv_setRecord_new {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hi : IdealLocalInv κ C (s, f)) {p : Fin 2} {sid : PAKESessionId}
    (hrec : f.getRecord p sid = none) (rec : APAKESessionRecord (List Bool))
    (hpC : p ∉ C) (hfile : p = 0 → (f.getFile rec.uid).isSome = true) :
    IdealLocalInv κ C (s, f.setRecord p sid rec) :=
  { hi with
    sessionsNodup := nodup_map_fst_upsertAssoc _ _ _ hi.sessionsNodup
    fServerValid := fun sid' r' hr' => by
      change (0 : Fin 2) ∉ C ∧ (f.getFile r'.uid).isSome = true
      have := hi.fServerValid sid' r'
      grind [APAKEState.getRecord_setRecord]
    fClientValid := fun sid' r' hr' => by
      have := hi.fClientValid sid' r'
      grind [APAKEState.getRecord_setRecord]
    simServerValid := fun sid' sv' hsv' => by
      obtain ⟨h0', r, hr, ruid, sf, hsf, hsalt⟩ := hi.simServerValid sid' sv' hsv'
      exact ⟨h0', r, by grind [APAKEState.getRecord_setRecord], ruid, sf, hsf, hsalt⟩
    simClientValid := fun sid' cl' hcl' => by
      obtain ⟨h1', r, hr, ruid⟩ := hi.simClientValid sid' cl' hcl'
      exact ⟨h1', r, by grind [APAKEState.getRecord_setRecord], ruid⟩ }

private theorem simAbort_step {saltLen outLen keyLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s sMarked : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    {updE : EagerIdealState → EagerIdealState}
    (hiM : IdealLocalInv κ C (sMarked, f)) (sid : PAKESessionId) (p : Fin 2)
    (hrelM : eagerRelate saltLen outLen κ (sMarked, f) =
      (eagerRelate saltLen outLen κ (s, f)).map updE) :
    EagerStepSim saltLen outLen κ C (s, f)
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (do
          let _ ← queryIdealBackdoor (fun q => ProbOracleComp.query q) (.abort sid p)
          return (PAKEtoAPAKENetR.ack true, sMarked)) f).map fun ((r, s'), f') =>
        ((Sum.inr (Sum.inl r) : LocalRoutedR), (s', f')))
      (fun e => PMF.pure (.inr (.inl (.ack true)), (updE e).applyAbort sid p)) := by
  refine eagerStep_of_map
    (rhs := fun e => PMF.pure ((.inr (.inl (.ack true)) : LocalRoutedR), e.applyAbort sid p))
    hrelM ?_
  rw [runWith_backdoor_map]
  dsimp only [fapakeOnBackdoor]
  cases hrec : f.getRecord p sid with
  | none =>
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.pure_map]
    exact eagerRelate_pure_noop hiM fun _ _ => by
      simp [EagerIdealState.applyAbort, buildEagerState, hrec]
  | some rec =>
    by_cases hnone : rec.outcome.isNone <;>
      simp only [hnone, ↓reduceIte, ProbComp.eval_pure, ProbOracleComp.runWith_pure,
        PMF.pure_bind, PMF.pure_map]
    · exact eagerRelate_pure_congr (idealLocalInv_setRecord_existing hiM hrec rfl) rfl rfl
        fun fn _ => by
          simp only [buildEagerState_setRecord_eq hrec, EagerIdealState.applyAbort,
            show (buildEagerState sMarked f fn).fSessions ⟨p, sid⟩ = some rec from hrec,
            hnone, ↓reduceIte]
    · exact eagerRelate_pure_noop hiM fun _ _ => by
        simp [EagerIdealState.applyAbort, buildEagerState, hrec, hnone]

private theorem simConfirmAct_step {saltLen outLen keyLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s sMarked : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    {updE : EagerIdealState → EagerIdealState}
    (sid : PAKESessionId) (p : Fin 2) (accept : Prop) [Decidable accept]
    (chosen? : Option (List Bool))
    (hiM : IdealLocalInv κ C (sMarked, f))
    (hrelM : eagerRelate saltLen outLen κ (sMarked, f) =
      (eagerRelate saltLen outLen κ (s, f)).map updE) :
    EagerStepSim saltLen outLen κ C (s, f)
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (do
          let _ ← queryIdealBackdoor (fun q => ProbOracleComp.query q)
            (if accept then .newKey sid p chosen? else .abort sid p)
          return (PAKEtoAPAKENetR.ack true, sMarked)) f).map fun ((r, s'), f') =>
        ((Sum.inr (Sum.inl r) : LocalRoutedR), (s', f')))
      (fun e =>
        if accept then
          ((updE e).applyNewKey keyLen κ C sid p chosen?).map fun e' =>
            (.inr (.inl (.ack true)), e')
        else PMF.pure (.inr (.inl (.ack true)), (updE e).applyAbort sid p)) := by
  by_cases hacc : accept
  swap
  · simp only [hacc, ↓reduceIte]
    exact simAbort_step hiM sid p hrelM
  simp only [hacc, ↓reduceIte]
  let ack : LocalRoutedR := .inr (.inl (.ack true))
  refine eagerStep_of_map
    (rhs := fun e => (e.applyNewKey keyLen κ C sid p chosen?).map (ack, ·)) hrelM ?_
  rw [runWith_backdoor_map]
  dsimp only [fapakeOnBackdoor]
  cases hrec : f.getRecord p sid with
  | none =>
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    exact runWith_pure_noop hiM rfl fun _ _ => by
      simp [EagerIdealState.applyNewKey, buildEagerState, hrec, ack]
  | some rec =>
    by_cases hsome : rec.outcome.isSome
    · simp only [hsome, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      exact runWith_pure_noop hiM rfl fun _ _ => by
        simp [EagerIdealState.applyNewKey, buildEagerState, hrec, hsome, ack]
    · have hsomeF : rec.outcome.isSome = false := Bool.eq_false_iff.mpr hsome
      have hfs (fn) : (buildEagerState sMarked f fn).fSessions ⟨p, sid⟩ = some rec := hrec
      simp only [hsomeF, Bool.false_eq_true, ↓reduceIte]
      cases hst : rec.status with
      | compromised =>
        rw [hiM.fSecParam]
        simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.pure_map]
        exact eagerRelate_pure_congr (idealLocalInv_setRecord_existing hiM hrec rfl) rfl rfl
          fun fn _ => by cases chosen? <;> simp [buildEagerState_setRecord_eq hrec,
            EagerIdealState.applyNewKey, hfs, hsomeF, hst, ack]
      | interrupted =>
        simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.pure_map]
        exact eagerRelate_pure_congr (idealLocalInv_setRecord_existing hiM hrec rfl) rfl rfl
          fun fn _ => by simp [buildEagerState_setRecord_eq hrec, EagerIdealState.applyNewKey,
            hfs, hsomeF, hst, ack]
      | fresh =>
        cases hfo : f.freshPartnerOutcome p sid rec with
        | some out =>
          simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.pure_map]
          exact eagerRelate_pure_congr (idealLocalInv_setRecord_existing hiM hrec rfl) rfl rfl
            fun fn hfn => by
              simp only [buildEagerState_setRecord_eq hrec, EagerIdealState.applyNewKey, hfs,
                hsomeF, Bool.false_eq_true, ↓reduceIte, hst,
                buildEagerState_freshPartnerOutcome_eq hiM hfn p sid rec, hfo, PMF.pure_map, ack]
        | none =>
          rw [hiM.fSecParam]
          simp only [BitString.eval_uniformBits, runWith_norm, pmf_norm]
          refine ⟨fun _ _ hm => by
            supp_cases hm
            exact idealLocalInv_setRecord_existing hiM hrec rfl, ?_⟩
          simp only [eagerRelate, sampleMissingFiles_setRecord_eq, pmf_norm]
          simp_rw [PMF.map]
          rw [PMF.bind_comm]
          refine PMF.bind_congr_on_support _ _ _ fun fn hfn => ?_
          simp only [EagerIdealState.applyNewKey, hfs, hsomeF, Bool.false_eq_true, ↓reduceIte,
            hst, buildEagerState_freshPartnerOutcome_eq hiM hfn p sid rec, hfo, pmf_norm, ack]
          pmf_swap with k
          exact congrArg (fun e => PMF.pure (ack, e)) (buildEagerState_setRecord_eq hrec rfl)

private theorem simBackdoorTest_eq_step {saltLen outLen keyLen : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {s₁ : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    {bq : APAKEBackQ (List Bool)}
    (hi : IdealLocalInv κ C (s₁, f)) (p : Fin 2) (sid : PAKESessionId)
    (updS : PAKEStatus → PAKEtoAPAKESimState)
    (updE : PAKEStatus → EagerIdealState → EagerIdealState)
    (op : EagerIdealState → Bool × EagerIdealState)
    (hupdInv : ∀ st f', IdealLocalInv κ C (s₁, f') → IdealLocalInv κ C (updS st, f'))
    (hupdRel : ∀ st f',
      eagerRelate saltLen outLen κ (updS st, f') =
        (eagerRelate saltLen outLen κ (s₁, f')).map (updE st))
    (resOf : APAKESessionRecord (List Bool) → Option Bool)
    (hf : fapakeOnBackdoor (fun κ => BitString.uniformBits (keyLen κ)) bq f
        (fun k key => decide (key.length = keyLen k)) =
      pure (match (f.getRecord p sid).bind fun rec => (resOf rec).map (rec, ·) with
        | none => (.testResult false, f)
        | some (rec, ok) =>
          (.testResult ok,
            f.setRecord p sid { rec with status := if ok then .compromised else .interrupted })))
    (hop : ∀ fn ∈ (sampleMissingFilesOf saltLen outLen κ s₁ f).support,
      op (buildEagerState s₁ f fn) =
        match (f.getRecord p sid).bind fun rec => (resOf rec).map (rec, ·) with
        | none => (false, buildEagerState s₁ f fn)
        | some (rec, ok) =>
          (ok, { buildEagerState s₁ f fn with
            fSessions := Function.update (buildEagerState s₁ f fn).fSessions
              (PAKESessionKey.mk p sid)
              (some { rec with status := if ok then .compromised else .interrupted }) })) :
    EagerStepSim saltLen outLen κ C (s₁, f)
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (do
          let br ← queryIdealBackdoor (fun q => ProbOracleComp.query q) bq
          let ok := match br with | some (.testResult b) => b | _ => false
          return (PAKEBackR.testResult ok, updS (if ok then .compromised else .interrupted)))
        f).map fun ((r, s'), f') => ((Sum.inr (Sum.inr ⟨0, .inr r⟩) : LocalRoutedR), (s', f')))
      (fun e =>
        let (ok, e₁) := op e
        PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩),
          updE (if ok then .compromised else .interrupted) e₁)) := by
  rw [runWith_backdoor_map, hf]
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  cases hr : f.getRecord p sid with
  | none =>
    simp only [Option.bind_none, ProbOracleComp.runWith_pure, PMF.pure_map]
    exact eagerRelate_pure_map (hupdInv .interrupted f hi) (hupdRel .interrupted f) fun fn hfn => by
      simp [hop fn hfn, hr]
  | some rec =>
    simp only [Option.bind_some]
    rcases Option.eq_none_or_eq_some (resOf rec) with hok | ⟨ok, hok⟩
    · simp only [hok, Option.map_none, ProbOracleComp.runWith_pure, PMF.pure_map]
      exact eagerRelate_pure_map (hupdInv .interrupted f hi) (hupdRel .interrupted f)
        fun fn hfn => by simp [hop fn hfn, hr, hok]
    · simp only [hok, Option.map_some, ProbOracleComp.runWith_pure, PMF.pure_map]
      refine eagerRelate_pure_step (hupdInv _ _ (idealLocalInv_setRecord_existing hi hr rfl)) ?_
      rw [hupdRel _ _]
      simp only [eagerRelate, sampleMissingFiles_setRecord_eq, pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun fn hfn => by
        simp [buildEagerState_setRecord_eq hr, hop fn hfn, hr, hok]

private theorem simExtractTestPwd_step (saltLen outLen keyLen : ℕ → ℕ) {κ : ℕ}
    {C : Finset (Fin 2)} {s₁ : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hi : IdealLocalInv κ C (s₁, f)) (p : Fin 2) (sid : PAKESessionId)
    (uid : APAKEUserId) (salt rwGuess : List Bool)
    (updS : PAKEStatus → PAKEtoAPAKESimState)
    (updE : PAKEStatus → EagerIdealState → EagerIdealState)
    (hupdInv : ∀ st f', IdealLocalInv κ C (s₁, f') → IdealLocalInv κ C (updS st, f'))
    (hupdRel : ∀ st f',
      eagerRelate saltLen outLen κ (updS st, f') =
        (eagerRelate saltLen outLen κ (s₁, f')).map (updE st)) :
    EagerStepSim saltLen outLen κ C (s₁, f)
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (do
          let mpw ← (pure (findHashPreimage uid salt rwGuess s₁.roCache) :
            ProbOracleComp APAKEIdealNetSpec (Option (List Bool)))
          match mpw with
          | some pwGuess =>
            let br ← queryIdealBackdoor (fun q => ProbOracleComp.query q) (.testPwd sid p pwGuess)
            let ok := match br with | some (.testResult b) => b | _ => false
            return (PAKEBackR.testResult ok, updS (if ok then .compromised else .interrupted))
          | none =>
            return (PAKEBackR.testResult false, updS .interrupted)) f).map fun ((r, s'), f') =>
        ((Sum.inr (Sum.inr ⟨0, .inr r⟩) : LocalRoutedR), (s', f')))
      (fun e =>
        match findHashPreimage uid salt rwGuess e.roCache with
        | some pwGuess =>
          let (ok, e₁) := e.applyTestPwd sid p pwGuess
          PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩),
            updE (if ok then .compromised else .interrupted) e₁)
        | none =>
          PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), updE .interrupted e)) := by
  simp only [pure_bind]
  cases hpre : findHashPreimage uid salt rwGuess s₁.roCache with
  | none =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact eagerRelate_pure_map (hupdInv .interrupted f hi) (hupdRel .interrupted f) fun _ _ => by
      simp [buildEagerState, hpre]
  | some pwGuess =>
    refine eagerStep_congr_rhs (simBackdoorTest_eq_step hi p sid updS updE
        (fun e => e.applyTestPwd sid p pwGuess) hupdInv hupdRel
        (fun rec => if rec.status == .fresh && rec.outcome.isNone then
          (f.sessionPassword p rec).map (pwGuess == ·) else none) ?_ ?_)
      fun _ _ => by simp [buildEagerState, hpre]
    · cases hgr : f.getRecord p sid <;> simp only [fapakeOnBackdoor, hgr, Option.bind_none,
        Option.bind_some]
      split_ifs <;> try rfl
      cases f.sessionPassword p _ <;> rfl
    · intro fn hfn
      cases hgr : f.getRecord p sid with
      | none => simp [EagerIdealState.applyTestPwd, buildEagerState, hgr]
      | some rec =>
        simp only [EagerIdealState.applyTestPwd,
          show (buildEagerState s₁ f fn).fSessions ⟨p, sid⟩ = some rec from hgr, Option.bind_some]
        split_ifs <;> try rfl
        rw [buildEagerState_sessionPassword_eq hfn p rec]
        cases f.sessionPassword p rec <;> rfl

private theorem bind_outer_notServerCorrupt_ensureServer_step {saltLen outLen keyLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) (sid : PAKESessionId) (defR : PAKEtoAPAKENetR)
    (prog : Option SimServerRec × PAKEtoAPAKESimState →
      ProbOracleComp APAKEIdealNetSpec (PAKEtoAPAKENetR × PAKEtoAPAKESimState))
    (rhs : EagerIdealState → PMF (LocalRoutedR × EagerIdealState))
    (hcor : (0 : Fin 2) ∈ C → ∀ e, rhs e = PMF.pure (.inr (.inl defR), e))
    (hstep : (0 : Fin 2) ∉ C → ∀ msv s₁,
      IdealLocalInv κ C (s₁, f) →
      (∀ sv, msv = some sv → s₁.getServer sid = some sv) →
      (∀ fn, (buildEagerState s₁ f fn).simServers sid = msv) →
      EagerStepSim saltLen outLen κ C (s₁, f)
        ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C) (prog (msv, s₁)) f).map
          fun ((r, s'), f') => ((Sum.inr (Sum.inl r) : LocalRoutedR), (s', f'))) rhs) :
    EagerStepSim saltLen outLen κ C (s, f)
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (if s.serverCorrupt then pure (defR, s)
         else simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s >>= prog)
        f).map fun ((r, s'), f') => ((Sum.inr (Sum.inl r) : LocalRoutedR), (s', f'))) rhs := by
  split_ifs with hsc
  · exact runWith_pure_noop hinv rfl fun _ _ => hcor (hinv.serverCorrupt_iff.mp hsc) _
  · have h0 : (0 : Fin 2) ∉ C := mt hinv.serverCorrupt_iff.mpr hsc
    refine bind_simEnsureServer_step (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen)
      hinv sid (fun r => (Sum.inr (Sum.inl r) : LocalRoutedR))
      prog rhs fun msv s₁ f₁ hm1 => ?_
    obtain ⟨hf1, hi1, _, hsv1⟩ := simEnsureServer_support hinv sid hm1
    subst f₁
    exact hstep h0 msv s₁ hi1 hsv1 fun fn => by
      simpa [h0] using buildEagerState_simServers_of_ensureServer hinv hm1 fn

private theorem bind_pake_ensureServer_some_step {saltLen outLen keyLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) (sid : PAKESessionId) (noneR : PAKEBackR)
    (prog : Option SimServerRec × PAKEtoAPAKESimState →
      ProbOracleComp APAKEIdealNetSpec (PAKEBackR × PAKEtoAPAKESimState))
    (rhs : EagerIdealState → PMF (LocalRoutedR × EagerIdealState))
    (hnoneProg : ∀ s₁, prog (none, s₁) = pure (noneR, s₁))
    (hnoneC : (0 : Fin 2) ∈ C → ∀ e, rhs e = PMF.pure (.inr (.inr ⟨0, .inr noneR⟩), e))
    (hnoneS : (0 : Fin 2) ∉ C → ∀ e, e.simServers sid = none →
      rhs e = PMF.pure (.inr (.inr ⟨0, .inr noneR⟩), e))
    (hsome : ∀ (sv : SimServerRec) (s₁ : PAKEtoAPAKESimState),
      IdealLocalInv κ C (s₁, f) → s₁.getServer sid = some sv →
      EagerStepSim saltLen outLen κ C (s₁, f)
        ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C) (prog (some sv, s₁)) f).map
          fun ((r, s'), f') => ((Sum.inr (Sum.inr ⟨0, .inr r⟩) : LocalRoutedR), (s', f'))) rhs) :
    EagerStepSim saltLen outLen κ C (s, f)
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s >>= prog) f).map
          fun ((r, s'), f') => ((Sum.inr (Sum.inr ⟨0, .inr r⟩) : LocalRoutedR), (s', f'))) rhs := by
  refine bind_simEnsureServer_step (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen)
    hinv sid (fun r => (Sum.inr (Sum.inr ⟨0, .inr r⟩) : LocalRoutedR))
    prog rhs fun msv s₁ f₁ hm1 => ?_
  obtain ⟨hf1, hi1, _, hsv1⟩ := simEnsureServer_support hinv sid hm1
  subst f₁
  cases msv with
  | none =>
    rw [hnoneProg s₁]
    exact runWith_pure_noop hi1 rfl fun fn _ => by
      by_cases h0 : (0 : Fin 2) ∈ C
      · exact hnoneC h0 _
      · exact hnoneS h0 _
          (by simpa [h0] using buildEagerState_simServers_of_ensureServer hinv hm1 fn)
  | some sv => exact hsome sv s₁ hi1 (hsv1 sv rfl)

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
  simp only [idealLocalStep, hiC, ↓reduceIte, fapakeStaticOnInput, fapakeOnInput,
    hinv.isCorrupt_eq_false hiC, Bool.false_eq_true]
  cases hfu : f.getFile uid with
  | some fr =>
    refine eagerRelate_pure_noop hinv fun fn hfn => ?_
    obtain ⟨sf, hfn_eq, _⟩ := hfu ▸ buildEagerState_files_iff hfn uid
    simp [idealEagerStep, hiC, buildEagerState, hfn_eq]
  | none =>
    have hs_none : s.getFile uid = none := Option.eq_none_iff_forall_ne_some.mpr fun sf hsu => by
      simpa [hfu] using hinv.simFileRegistered uid sf hsu
    let fr : APAKEFileRecord := { password := pw, compromised := f.serverCorrupt }
    let f' := f.setFile uid fr
    have hnotmem : uid ∉ f.files.map Prod.fst :=
      mt List.mem_map.mp fun ⟨p, hp, h⟩ => by simpa [h] using List.lookup_eq_none_iff.mp hfu p hp
    refine eagerRelate_pure_step
      { hinv with
        filesNodup := nodup_map_fst_upsertAssoc uid fr f.files hinv.filesNodup
        filesCompromised := fun u r hu => by
          grind [APAKEState.getFile_setFile, hinv.filesCompromised u r, hinv.fServerCorrupt]
        simFileRegistered := fun u sf hu => by
          grind [APAKEState.getFile_setFile, hinv.simFileRegistered u sf hu]
        fServerValid := fun sid r hr => by
          grind [APAKEState.getFile_setFile, hinv.fServerValid sid r hr] } ?_
    simp only [eagerRelate, PMF.map_comp, PMF.bind_map]
    rw [show ((f'.files.map Prod.fst).filter fun u => (s.getFile u).isNone) =
          ((f.files.map Prod.fst).filter fun u => (s.getFile u).isNone) ++ [uid] by
        simp [f', APAKEState.setFile, upsertAssoc_eq_append_of_notMem uid fr f.files hnotmem,
          hs_none],
      show baseFileFn s f' = baseFileFn s f from funext fun u => by
        by_cases hu : u = uid <;> simp [baseFileFn, f', hu, hs_none],
      sampleMissingFiles_append_singleton, sampleMissingFiles_congr_f saltLen outLen κ
        (f₁ := f') (f₂ := f) (fun u hu => by
          simp only [f', APAKEState.getFile_setFile,
            show u ≠ uid from fun h => hnotmem (h ▸ (List.mem_filter.mp hu).1), ↓reduceIte])
        (baseFileFn s f), PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun fn hfn => ?_
    simp only [Function.comp_apply, idealEagerStep, hiC, ↓reduceIte, buildEagerState,
      hfu ▸ buildEagerState_files_iff hfn uid, PMF.map_bind, PMF.map_comp]
    refine congrArg (PMF.bind _) <| funext fun _ => congrArg (PMF.map · _) <| funext fun _ => ?_
    simp only [Function.comp_apply, buildEagerState, APAKEState.getFile_setFile, ↓reduceIte,
      Option.elim_some]
    congr 2
    funext sid'
    cases s.getServer sid' with | some _ => rfl | none =>
    rw [show f'.getRecord 0 sid' = f.getRecord 0 sid' from rfl]
    cases hr0 : f.getRecord 0 sid' with | none => rfl | some rec0 =>
    simp [Function.update_of_ne (show rec0.uid ≠ uid from fun heq => by
      simpa [heq, hfu] using (hinv.fServerValid sid' rec0 hr0).2)]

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
  simp only [idealLocalStep, hiC, ↓reduceIte, fapakeStaticOnInput, fapakeOnInput,
    hinv.isCorrupt_eq_false hiC, Bool.false_eq_true]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [↓reduceIte]
    cases hfu : f.getFile uid with
    | none =>
      exact eagerRelate_pure_noop hinv fun fn hfn => by
        simp [idealEagerStep, hiC, buildEagerState, hfu ▸ buildEagerState_files_iff hfn uid]
    | some fr =>
      cases hrec : f.getRecord 0 sid with
      | some _ =>
        exact eagerRelate_pure_noop hinv fun fn hfn => by
          obtain ⟨sf, hfn_eq, _⟩ := hfu ▸ buildEagerState_files_iff hfn uid
          simp [idealEagerStep, hiC, buildEagerState, hfn_eq, hrec]
      | none =>
        let rec0 : APAKESessionRecord (List Bool) := { uid := uid, password := none }
        have hsv_none : s.getServer sid = none := Option.eq_none_iff_forall_ne_some.mpr
          fun sv hsv => by grind [hinv.simServerValid sid sv hsv]
        refine eagerRelate_pure_congr
          (idealLocalInv_setRecord_new hinv hrec rec0 hiC fun _ => by simp [rec0, hfu])
          rfl rfl fun fn hfn => ?_
        obtain ⟨sf, hfn_eq, _⟩ := hfu ▸ buildEagerState_files_iff hfn uid
        simp only [idealEagerStep, hiC, ↓reduceIte, buildEagerState, hfn_eq, hrec]
        congr 3
        · exact getRecord_setRecord_eq_update f 0 sid rec0
        · exact funext fun sid' => by
            by_cases hsid : sid' = sid <;>
              simp [APAKEState.getRecord_setRecord, hsid, hsv_none, hfn_eq]
        · rw [flushServerKeys_pakeOrder_setRecord_new s f 0 sid rec0 hrec]
          by_cases hmem : PAKESessionKey.mk 0 sid ∈ (s.flushServerKeys f.sessionViews).pakeOrder <;>
            simp [hmem]
  · simp only [hi0, ↓reduceIte]
    exact eagerRelate_pure_noop hinv fun _ _ => by simp [idealEagerStep, hiC, hi0]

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
  simp only [idealLocalStep, hiC, ↓reduceIte, fapakeStaticOnInput, fapakeOnInput,
    hinv.isCorrupt_eq_false hiC, Bool.false_eq_true]
  rcases eq_or_ne i 1 with rfl | hi1
  · simp only [↓reduceIte]
    cases hrec : f.getRecord 1 sid with
    | some _ =>
      exact eagerRelate_pure_noop hinv fun _ _ => by
        simp [idealEagerStep, hiC, buildEagerState, hrec]
    | none =>
      let rec1 : APAKESessionRecord (List Bool) := { uid := uid, password := some pw }
      refine eagerRelate_pure_congr
        (idealLocalInv_setRecord_new hinv hrec rec1 hiC nofun) rfl rfl fun fn _ => ?_
      simp only [idealEagerStep, hiC, ↓reduceIte, buildEagerState, hrec]
      congr 3
      · exact getRecord_setRecord_eq_update f 1 sid rec1
      · exact funext fun _ => by simp [APAKEState.getRecord_setRecord]
      · simpa [rec1] using flushServerKeys_pakeOrder_setRecord_new s f 1 sid rec1 hrec
  · simp only [hi1, ↓reduceIte]
    exact eagerRelate_pure_noop hinv fun _ _ => by simp [idealEagerStep, hiC, hi1]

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
  rcases hread with ⟨uid, rfl⟩ | ⟨sid, rfl⟩ | ⟨sid, rfl⟩ | ⟨sid, rfl⟩
  · dsimp only [simHandleOuterNet]
    split_ifs with hsc
    · have h0 : (0 : Fin 2) ∈ C := hinv.serverCorrupt_iff.mp hsc
      refine bind_simEnsureFile_step (keyLen := keyLen) hinv uid
        (fun r => (.inr (.inl r) : LocalRoutedR)) _ _ fun mf s₁ f₁ hm1 => ?_
      obtain ⟨hf1, hi1, _⟩ := simEnsureFile_support hinv uid hm1
      subst f₁
      exact runWith_pure_noop hi1 rfl fun fn hfn => by
        simp [idealEagerStep, h0, buildEagerState,
          ← buildEagerState_files_of_ensureFile hinv hm1 hfn, Option.map_map, Function.comp_def]
    · exact runWith_pure_noop hinv rfl fun _ _ => by
        simp [idealEagerStep, mt hinv.serverCorrupt_iff.mpr hsc]
  · dsimp only [simHandleOuterNet]
    refine bind_outer_notServerCorrupt_ensureServer_step hinv sid (.serverSalt none) _ _
      (fun h0 _ => by simp [idealEagerStep, h0]) fun h0 _ _ hi1 _ hmsv => ?_
    exact runWith_pure_noop hi1 rfl fun fn _ => by simp [idealEagerStep, h0, hmsv fn]
  · dsimp only [simHandleOuterNet]
    refine bind_outer_notServerCorrupt_ensureServer_step hinv sid (.confirmTag none) _ _
      (fun h0 _ => by simp [idealEagerStep, h0]) fun h0 _ _ hi1 _ hmsv => ?_
    exact runWith_pure_noop hi1 rfl fun fn _ => by simp [idealEagerStep, h0, hmsv fn]
  · dsimp only [simHandleOuterNet]
    split_ifs with hcc <;> exact runWith_pure_noop hinv rfl fun _ _ => by
      simp [idealEagerStep, buildEagerState, ← hinv.clientCorrupt_iff, hcc]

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
  · exact runWith_pure_noop hinv rfl fun _ _ => by
      simp [idealEagerStep, hinv.clientCorrupt_iff.mp hcc]
  · have h1 : (1 : Fin 2) ∉ C := mt hinv.clientCorrupt_iff.mpr hcc
    cases hcl : s.getClient sid with
    | some cl =>
      exact runWith_pure_noop hinv rfl fun _ _ => by
        simp [idealEagerStep, h1, buildEagerState, hcl]
    | none =>
      rw [runWith_backdoor_map]
      simp only [fapakeOnBackdoor, ProbComp.eval_pure, PMF.pure_bind,
        ← APAKEState.getView_eq_lookup]
      have hinv0 := idealLocalInv_flushServerKeys hinv
      cases hrec : f.getRecord 1 sid with
      | none =>
        simp only [APAKEState.getView, hrec, Option.map_none, ProbOracleComp.runWith_pure,
          PMF.pure_map]
        refine eagerRelate_pure_congr hinv0 (flushServerKeys_files _ _) rfl fun _ _ => ?_
        simp only [idealEagerStep, buildEagerState, h1, ↓reduceIte, hcl, hrec]
        simp [flushServerKeys_idempotent, PAKEtoAPAKESimState.getServer,
          PAKEtoAPAKESimState.getClient]
      | some rec =>
        simp only [APAKEState.getView, hrec, Option.map_some, APAKESessionRecord.toView,
          ProbOracleComp.runWith_pure, PMF.pure_map]
        let s₁ := (s.flushServerKeys f.sessionViews).setClient sid { uid := rec.uid, salt := salt }
        have hinv1 : IdealLocalInv κ C (s₁, f) :=
          { hinv0 with
            simClientValid := fun sid' cl' hcl' => by
              simp only [s₁, PAKEtoAPAKESimState.getClient, PAKEtoAPAKESimState.setClient,
                flushServerKeys_clientSessions, lookup_upsertAssoc] at hcl'
              grind [PAKEtoAPAKESimState.getClient, hinv.simClientValid sid' cl'] }
        refine eagerRelate_pure_congr (by
            dsimp only [PAKEtoAPAKESimState.addPakeKey]
            split_ifs <;> exact { hinv1 with }) (by grind [PAKEtoAPAKESimState.setClient]) rfl
          fun _ _ => ?_
        simp only [idealEagerStep, buildEagerState, h1, ↓reduceIte, hcl, hrec]
        congr 3
        · grind [PAKEtoAPAKESimState.setClient]
        · exact funext fun _ => by simp [PAKEtoAPAKESimState.getServer,
            PAKEtoAPAKESimState.setClient]
        · exact funext fun _ => by simp [PAKEtoAPAKESimState.getClient,
            PAKEtoAPAKESimState.setClient, lookup_upsertAssoc, update_apply]
        · rw [flushServerKeys_pakeOrder_of_eq (s := (s.flushServerKeys f.sessionViews).addPakeKey
              ⟨1, sid⟩) f.sessionViews (by
                dsimp only [s₁, PAKEtoAPAKESimState.addPakeKey, PAKEtoAPAKESimState.setClient]
                split_ifs <;> rfl), flushServerKeys_addClient]
          dsimp only [PAKEtoAPAKESimState.addPakeKey]
          by_cases hmem : PAKESessionKey.mk 1 sid ∈ (s.flushServerKeys f.sessionViews).pakeOrder <;>
            simp [hmem]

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
  · exact runWith_pure_noop hinv rfl fun _ _ => by
      simp [idealEagerStep, hinv.clientCorrupt_iff.mp hcc]
  · have h1 : (1 : Fin 2) ∉ C := mt hinv.clientCorrupt_iff.mpr hcc
    cases hcl : s.getClient sid with
    | none =>
      exact runWith_pure_noop hinv rfl fun _ _ => by
        simp [idealEagerStep, h1, buildEagerState, hcl]
    | some cl =>
      rcases cl with ⟨uid, salt, st, _ | b₁, _ | _⟩
      case some.false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let clM : SimClientRec := ⟨uid, salt, st, some b₁, true⟩
        have hiM := idealLocalInv_setClient_same hinv hcl (cl' := clM) rfl
        cases st with
        | compromised =>
          exact eagerStep_congr_rhs (simConfirmAct_step (keyLen := keyLen) sid 1 (tagS = b₁.kcS)
            (some b₁.key) hiM (eagerRelate_setClient s f sid clM)) fun _ _ => by
            by_cases htag : tagS = b₁.kcS <;>
              simp [idealEagerStep, buildEagerState, h1, hcl, htag, clM]
        | interrupted =>
          exact eagerStep_congr_rhs
            (simAbort_step hiM sid 1 (eagerRelate_setClient s f sid clM)) fun _ _ => by
              simp [idealEagerStep, h1, buildEagerState, hcl, clM]
        | fresh =>
          let mkAcc : Option SimServerRec → Bool
            | some sv => match sv.pakeBundle with
              | some b₀ =>
                decide (sv.pakeStatus = .fresh ∧ sv.uid = uid ∧ sv.salt = salt ∧ tagS = b₀.kcS)
              | none => false
            | none => false
          refine eagerStep_congr_rhs (eagerStep_of_map (eagerRelate_setClient s f sid clM)
            (bind_simEnsureServer_step (keyLen := keyLen) hiM sid
              (fun r => (.inr (.inl r) : LocalRoutedR)) _
              (fun e => if mkAcc (if (0 : Fin 2) ∈ C then none else e.simServers sid) then
                  (e.applyNewKey keyLen κ C sid 1 none).map (.inr (.inl (.ack true)), ·)
                else PMF.pure (.inr (.inl (.ack true)), e.applyAbort sid 1))
              fun msv s₁ f₁ hm1 => by
                obtain ⟨rfl, hi1, _⟩ := simEnsureServer_support hiM sid hm1
                exact eagerStep_congr_rhs (simConfirmAct_step (keyLen := keyLen) sid 1
                    (mkAcc msv = true) none hi1 (updE := id) (PMF.map_id _).symm) fun fn _ => by
                  simp only [id, buildEagerState_simServers_of_ensureServer hiM hm1 fn]))
            fun fn _ => ?_
          simp only [idealEagerStep, mkAcc, clM, h1, ↓reduceIte,
            show (buildEagerState s f fn).simClients sid = _ from hcl, Bool.false_eq_true]
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp [h0]
          · rcases (buildEagerState s f fn).simServers sid with _ | ⟨_, _, _, _ | _, _⟩ <;>
              simp [h0]
      all_goals
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact runWith_pure_noop hinv rfl fun _ _ => by
          simp [idealEagerStep, h1, buildEagerState, hcl]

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
  refine bind_outer_notServerCorrupt_ensureServer_step hinv sid (.ack false) _ _
    (fun h0 _ => by simp [idealEagerStep, h0]) fun h0 msv s₁ hi1 hsv1 hmsv => ?_
  cases msv with
  | none =>
    exact runWith_pure_noop hi1 rfl fun fn _ => by simp [idealEagerStep, h0, hmsv fn]
  | some sv =>
    have hget_sv : s₁.getServer sid = some sv := hsv1 sv rfl
    rcases sv with ⟨uid, salt, st, _ | b₀, _ | _⟩
    case some.false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let svM : SimServerRec := ⟨uid, salt, st, some b₀, true⟩
      have hiM := idealLocalInv_setServer_same hi1 hget_sv (sv' := svM) rfl rfl
      have hrelM := eagerRelate_setServer (saltLen := saltLen) (outLen := outLen) (κ := κ)
        s₁ f sid svM
      cases st with
      | compromised =>
        exact eagerStep_congr_rhs (simConfirmAct_step (keyLen := keyLen) sid 0
          (tagC = b₀.kcC) (some b₀.key) hiM hrelM) fun fn _ => by
          by_cases htag : tagC = b₀.kcC <;> simp [idealEagerStep, h0, hmsv fn, htag, svM]
      | interrupted =>
        exact eagerStep_congr_rhs (simAbort_step hiM sid 0 hrelM) fun fn _ => by
          simp [idealEagerStep, h0, hmsv fn, svM]
      | fresh =>
        refine eagerStep_congr_rhs (simConfirmAct_step (keyLen := keyLen) sid 0 _ none hiM hrelM)
          fun fn _ => ?_
        simp only [idealEagerStep, svM, h0, ↓reduceIte, hmsv fn, Bool.false_eq_true]
        refine if_congr ?_ rfl rfl
        simp only [buildEagerState, PAKEtoAPAKESimState.setServer, PAKEtoAPAKESimState.getClient,
          hi1.clientCorrupt_iff]
        by_cases h1 : (1 : Fin 2) ∈ C
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          rcases s₁.clientSessions.lookup sid with _ | ⟨_, _, _, _ | _, _⟩ <;> rfl
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact runWith_pure_noop hi1 rfl fun fn _ => by simp [idealEagerStep, h0, hmsv fn]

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
    rw [bind_assoc, runWith_backdoor_map]
    simp only [fapakeOnBackdoor, ProbComp.eval_pure]
    rw [PMF.pure_bind]
    simp only [pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    refine eagerRelate_pure_congr (idealLocalInv_flushServerKeys hinv) (flushServerKeys_files _ _)
      rfl fun fn _ => ?_
    simp only [idealEagerStep, buildEagerState, flushServerKeys_roCache, flushServerKeys_idempotent,
      PAKEtoAPAKESimState.getServer, PAKEtoAPAKESimState.getClient, flushServerKeys_serverSessions,
      flushServerKeys_clientSessions]
    refine congrArg PMF.pure (Prod.ext ?_ rfl)
    refine congrArg (fun l => (Sum.inr (Sum.inr ⟨0, Sum.inr (PAKEBackR.sessionList l)⟩) :
        LocalRoutedR)) (List.map_congr_left fun k _ => congrArg (k, ·) ?_)
    dsimp only [PAKEtoAPAKESimState.pakeViewOf, EagerIdealState.pakeViewOf]
    by_cases hk0 : k.party = 0 <;> simp only [hk0, ↓reduceIte, PAKEtoAPAKESimState.getServer,
      PAKEtoAPAKESimState.getClient, flushServerKeys_serverSessions, flushServerKeys_clientSessions]
    · cases s.serverSessions.lookup k.sid with
      | some _ => rfl
      | none => cases f.getRecord 0 k.sid <;> rfl
    · rfl
  · dsimp only [simHandlePakeBackdoor]
    by_cases hp0 : p = 0 <;> simp only [hp0, ↓reduceIte]
    · subst hp0
      refine bind_simEnsureServer_step (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen)
        hinv sid (fun r => (Sum.inr (Sum.inr ⟨0, .inr r⟩) : LocalRoutedR))
        _ _ fun msv s₁ f₁ hm1 => ?_
      obtain ⟨hf1, hi1, _⟩ := simEnsureServer_support hinv sid hm1
      subst f₁
      exact runWith_pure_noop hi1 rfl fun fn _ => by
        have hmsv := buildEagerState_simServers_of_ensureServer hinv hm1 fn
        by_cases h0 : (0 : Fin 2) ∈ C <;> simp [idealEagerStep, h0, ← hmsv]
    · exact runWith_pure_noop hinv rfl fun _ _ => by simp [idealEagerStep, hp0, buildEagerState]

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
  refine bind_pake_ensureServer_some_step hinv sid (.testResult false) _ _ (fun _ => rfl)
    (fun h0 _ => by simp [idealEagerStep, h0]) (fun h0 _ h => by simp [idealEagerStep, h0, h])
    fun sv s₁ hi1 hget_sv => ?_
  have h0 : (0 : Fin 2) ∉ C := (hi1.simServerValid sid sv hget_sv).1
  dsimp only
  by_cases hfr : (sv.pakeStatus == .fresh && sv.pakeBundle.isNone) = true
  · simp only [hfr, ↓reduceIte]
    refine eagerStep_congr_rhs (simExtractTestPwd_step saltLen outLen keyLen hi1 0 sid sv.uid
      sv.salt rwGuess (fun st => s₁.setServer sid { sv with pakeStatus := st })
      (fun st e => { e with simServers :=
        (Function.update e.simServers sid (some { sv with pakeStatus := st })) })
      (fun _ _ hi' => idealLocalInv_setServer_same hi' hget_sv rfl rfl)
      (fun _ _ => eagerRelate_setServer s₁ _ sid _)) fun fn _ => ?_
    simp only [idealEagerStep, buildEagerState, h0, ↓reduceIte, hget_sv, hfr]
    cases findHashPreimage sv.uid sv.salt rwGuess s₁.roCache <;> rfl
  · simp only [Bool.eq_false_iff.mpr hfr, Bool.false_eq_true, ↓reduceIte]
    exact runWith_pure_noop hi1 rfl fun _ _ => by
      simp [idealEagerStep, buildEagerState, h0, hget_sv, Bool.eq_false_iff.mpr hfr]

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
  simp only [simHandlePakeBackdoor, hp0, ↓reduceIte]
  rcases hcl : s.getClient sid with _ | cl
  · exact runWith_pure_noop hinv rfl fun _ _ => by simp [idealEagerStep, hp0, buildEagerState, hcl]
  by_cases hfr : (cl.pakeStatus == .fresh && cl.pakeBundle.isNone) = true
  swap
  · simp only [Bool.eq_false_iff.mpr hfr, Bool.false_eq_true, ↓reduceIte]
    exact runWith_pure_noop hinv rfl fun _ _ => by
      simp [idealEagerStep, hp0, buildEagerState, hcl, Bool.eq_false_iff.mpr hfr]
  simp only [hfr, ↓reduceIte]
  let updE st (e : EagerIdealState) : EagerIdealState := { e with
    simClients := update e.simClients sid (some { cl with pakeStatus := st }) }
  have hclExtract {s₁} (hi1 : IdealLocalInv κ C (s₁, f)) (hcl1 : s₁.getClient sid = some cl)
      (hnoimp : ∀ fn ∈ (sampleMissingFilesOf saltLen outLen κ s₁ f).support, (0 : Fin 2) ∈ C →
        ∀ sf, (fn cl.uid).map Prod.snd = some sf →
          (sf.salt == cl.salt && sf.rw == rwGuess) = false) :=
    eagerStep_congr_rhs (rhs₂ := idealEagerStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess))))))
      (simExtractTestPwd_step saltLen outLen keyLen hi1 1 sid cl.uid cl.salt rwGuess
        (fun st => s₁.setClient sid { cl with pakeStatus := st }) updE
        (fun _ _ hi' => idealLocalInv_setClient_same hi' hcl1 rfl)
        (fun _ _ => eagerRelate_setClient s₁ _ sid _)) fun fn hfn => by
      dsimp only [idealEagerStep, buildEagerState, updE]
      simp only [hp0, ↓reduceIte, hcl1, hfr]
      rw [ite_eq_right fun huse => by
        split_ifs at huse with h0
        rcases hfcl : fn cl.uid with _ | ⟨_, sf⟩ <;> simp [hfcl, hnoimp fn hfn h0] at huse]
      cases findHashPreimage cl.uid cl.salt rwGuess s₁.roCache <;> rfl
  split_ifs with hsc
  swap
  · exact hclExtract hinv hcl fun _ _ h0c => absurd h0c (mt hinv.serverCorrupt_iff.mpr hsc)
  have h0 : (0 : Fin 2) ∈ C := hinv.serverCorrupt_iff.mp hsc
  refine bind_simEnsureFile_step (keyLen := keyLen) hinv cl.uid
    (fun r => (.inr (.inr ⟨0, .inr r⟩) : LocalRoutedR)) _ _ fun mf s₁ f₁ hm1 => ?_
  obtain ⟨hf1, hi1, _, _, hcl₁, _, hsf1, _⟩ := simEnsureFile_support hinv cl.uid hm1
  subst f₁
  have hcl1 : s₁.getClient sid = some cl := by simpa [PAKEtoAPAKESimState.getClient, hcl₁]
  rcases mf with _ | sf
  · exact hclExtract hi1 hcl1 fun fn hfn _ _ h => by
      simp [buildEagerState_files_of_ensureFile hinv hm1 hfn] at h
  by_cases himp : (sf.salt == cl.salt && sf.rw == rwGuess) = true
  · simp only [himp, ↓reduceIte]
    obtain ⟨fr, hfu⟩ := Option.isSome_iff_exists.mp (hi1.simFileRegistered _ sf (hsf1 sf rfl))
    have hfn_eq {fn} (hfn : fn ∈ (sampleMissingFilesOf saltLen outLen κ s₁ f).support) :=
      Exists.elim (hfu ▸ buildEagerState_files_iff hfn cl.uid) fun _ ⟨heq, hu⟩ =>
        hu sf (hsf1 sf rfl) ▸ heq
    refine eagerStep_congr_rhs (simBackdoorTest_eq_step hi1 1 sid
        (fun st => s₁.setClient sid { cl with pakeStatus := st }) updE
        (fun e => e.applyImpersonate C sid cl.uid)
        (fun _ _ hi' => idealLocalInv_setClient_same hi' hcl1 rfl)
        (fun _ _ => eagerRelate_setClient s₁ _ sid _)
        (fun r => if r.uid == cl.uid && r.status == .fresh && r.outcome.isNone then
          some (r.password == some fr.password) else none) ?_ ?_)
      fun fn hfn => by
        simp [idealEagerStep, buildEagerState, updE, hp0, hcl1, hfr, h0, hfn_eq hfn, himp]
    · cases hgr : f.getRecord 1 sid with
      | none => simp [fapakeOnBackdoor, hfu, hgr]
      | some r =>
        simp only [fapakeOnBackdoor, hfu, hi1.filesCompromised cl.uid fr hfu, h0,
          decide_true, Bool.true_and, hgr, Option.bind_some]
        by_cases hc : (r.uid == cl.uid && r.status == .fresh && r.outcome.isNone) = true <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.map_none]
    · intro fn hfn
      cases hgr : f.getRecord 1 sid with
      | none => simp [EagerIdealState.applyImpersonate, buildEagerState, hfn_eq hfn, hgr]
      | some r =>
        simp only [EagerIdealState.applyImpersonate, buildEagerState, h0, decide_true,
          Bool.true_and, hfn_eq hfn, hgr, Option.bind_some]
        by_cases hc : (r.uid == cl.uid && r.status == .fresh && r.outcome.isNone) = true <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.map_none]
  · simp only [Bool.eq_false_iff.mpr himp, Bool.false_eq_true, ↓reduceIte]
    exact hclExtract hi1 hcl1 fun fn hfn _ _ h =>
      Option.some.inj ((buildEagerState_files_of_ensureFile hinv hm1 hfn).symm.trans h) ▸
        Bool.eq_false_iff.mpr himp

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
  let ret (st : PAKEStatus) : PAKEBackR := .keyDelivered (some { status := st, completed := true })
  let res (st : PAKEStatus) : LocalRoutedR := .inr (.inr ⟨0, .inr (ret st)⟩)
  have hstep {s₁} (hi1 : IdealLocalInv κ C (s₁, f)) (st : PAKEStatus) (b? : Option PAKEKeyBundle)
      (updS : PAKEKeyBundle → PAKEtoAPAKESimState) (updE : PAKEKeyBundle → EagerIdealState → _)
      (hinvU : ∀ b, IdealLocalInv κ C (updS b, f))
      (hrelU : ∀ b, eagerRelate saltLen outLen κ (updS b, f) =
        (eagerRelate saltLen outLen κ (s₁, f)).map (updE b)) :
      EagerStepSim saltLen outLen κ C (s₁, f)
        ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (if b?.isSome then pure (ret st, s₁) else do
            let b ← match st, chosen? with
              | .compromised, some c => pure c
              | _, _ => ProbOracleComp.sample (sampleKeyBundle keyLen kcLen s₁.secParam)
            return (ret st, updS b)) f).map fun ((r, s'), f') =>
            ((Sum.inr (Sum.inr ⟨0, .inr r⟩) : LocalRoutedR), (s', f')))
        (fun e => if b?.isSome then PMF.pure (res st, e) else (match st, chosen? with
            | .compromised, some c => PMF.pure c
            | _, _ => (sampleKeyBundle keyLen kcLen κ).eval).map fun b => (res st, updE b e)) := by
    by_cases hb : b?.isSome
    · simpa only [hb, ↓reduceIte] using runWith_pure_noop hi1 rfl fun _ _ => rfl
    · simp only [EagerStepSim, Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte]
      rw [hi1.simSecParam]
      cases st <;> cases chosen? <;>
        · simp only [runWith_norm, pmf_norm]
          refine ⟨fun _ _ hm => by
            supp_cases hm
            exact hinvU _, by
            simp_rw [hrelU, PMF.map_comp]
            pmf_swap⟩
  rw [idealLocalStep_pakeBackdoor_eq]
  dsimp only [simHandlePakeBackdoor]
  by_cases hp0 : p = 0 <;> simp only [hp0, ↓reduceIte]
  · subst hp0
    refine bind_pake_ensureServer_some_step hinv sid (.keyDelivered none) _ _ (fun _ => rfl)
      (fun h0 _ => by simp [idealEagerStep, h0]) (fun h0 _ h => by simp [idealEagerStep, h0, h])
      fun sv s₁ hi1 hget_sv => eagerStep_congr_rhs (hstep hi1 sv.pakeStatus sv.pakeBundle
        (fun b => s₁.setServer sid { sv with pakeBundle := some b })
        (fun b e => { e with simServers := update e.simServers sid (some { sv with
          pakeBundle := some b }) })
        (fun _ => idealLocalInv_setServer_same hi1 hget_sv rfl rfl)
        (fun _ => eagerRelate_setServer s₁ f sid _)) fun _ _ => by
        simp only [idealEagerStep, buildEagerState, (hi1.simServerValid sid sv hget_sv).1,
          ↓reduceIte, hget_sv]
        rfl
  · cases hcl : s.getClient sid with
    | none =>
      exact runWith_pure_noop hinv rfl fun _ _ => by
        simp [idealEagerStep, hp0, buildEagerState, hcl]
    | some cl =>
      exact eagerStep_congr_rhs (hstep hinv cl.pakeStatus cl.pakeBundle
        (fun b => s.setClient sid { cl with pakeBundle := some b })
        (fun b e => { e with simClients := update e.simClients sid (some { cl with
          pakeBundle := some b }) })
        (fun _ => idealLocalInv_setClient_same hinv hcl rfl)
        (fun _ => eagerRelate_setClient s f sid _)) fun _ _ => by
        simp only [idealEagerStep, buildEagerState, hp0, ↓reduceIte, hcl]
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
  have hro_wrap (hq : PAKEtoAPAKEHashQuery) (wrap : List Bool → LocalRoutedR) :
      EagerStepSim saltLen outLen κ C (s, f)
        ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (simEvalLocalRO saltLen outLen hq s) f).map fun ((v, s'), f') => (wrap v, (s', f')))
        (fun e => (evalEagerRO outLen κ C hq e).map fun (v, e') => (wrap v, e')) :=
    ⟨fun _ _ hm => by
      supp_cases hm with ⟨⟨⟨_, _⟩, f'⟩, hm1, _, rfl, rfl⟩
      obtain ⟨rfl, hi'⟩ := simEvalLocalRO_support hinv hq hm1
      exact hi',
    by
      simpa only [pmf_norm] using congrArg (PMF.map fun (v, e) => (wrap v, e))
        (simEvalLocalRO_bind (saltLen := saltLen) (outLen := outLen) (keyLen := keyLen) hinv hq)⟩
  rcases sq with ⟨i, hq⟩ | hq
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind,
        PMF.pure_map]
      exact eagerStep_congr_rhs (hro_wrap hq fun v => .inr (.inr ⟨1, .inl (some v)⟩)) fun _ _ => by
        simp [idealEagerStep, hi]
    · exact runWith_pure_noop hinv rfl fun _ _ => by simp [idealEagerStep, hi]
  · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
    exact hro_wrap hq fun v => .inr (.inr ⟨1, .inr v⟩)

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
