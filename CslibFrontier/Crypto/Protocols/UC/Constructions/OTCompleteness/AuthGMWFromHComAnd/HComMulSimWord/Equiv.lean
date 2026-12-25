/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Core
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.EquivCore
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Execution Equivalence Completion for `hComMulSimWord`

Completes the exact UC execution equivalence between the word-state straight-line simulator
`hComMulSimWord cap` (`HComMulSimWord.Core`) and the abstract simulator `hComMulSim cap`
(`HComMulSim.lean`) against `(fHComMul cap).toProtocol` (#1212), building on the `IdealWF`
invariant and component equivalences in `HComMulSimWord.EquivCore`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_hComMulSimWord_eq`: exact distributional identity
  `(exec (fHComMul cap).toProtocol (hComMulSimWord cap) C Z κ z).eval =`
  `(exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval` for every capacity `cap`,
  static corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary input `z`.

## Scope and guarantees

Operates inside the two-party static-corruption pull-based word-port UC model; no equivalence with
[Canetti2020] interactive Turing machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

open Cslib.BitString
open Cslib.ForMathlib.List (lookup_cons_eq_functionUpdate contains_cons_eq_functionUpdate
  lookup_pair_cons_eq_functionUpdate contains_pair_cons_eq_functionUpdate
  lookup_pair_cons_map_eq_functionUpdate contains_pair_cons_ite_eq_functionUpdate)

/-! ### Local shift helpers -/

private theorem linYShift_K (c κ mId j : ℕ) :
    linYShift c κ mId j (mulCheckReps κ) = linY2 c κ mId j := rfl

private theorem linAShift_K (c κ mId j : ℕ) :
    linAShift c κ mId j (mulCheckReps κ) = linA2 c κ mId j := rfl

/-! ### `SimEq` and `RunEq` combinators -/

private def SimEq {R : Type} (c κ : ℕ)
    (pW : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimWordState))
    (pA : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimState)) : Prop :=
  (fun p => (p.1, p.2.toSimState c κ)) <$> pW = pA

private theorem simEq_pure {R : Type} {c κ : ℕ} {r : R} {sW : HComMulSimWordState}
    {sA : HComMulSimState} (h : sW.toSimState c κ = sA) :
    SimEq c κ (pure (r, sW)) (pure (r, sA)) := by
  simp only [SimEq, map_pure, h]

private theorem simEq_bind {R α : Type} {c κ : ℕ}
    (m : ProbOracleComp HComMulIdealNetSpec α)
    {kW : α → ProbOracleComp HComMulIdealNetSpec (R × HComMulSimWordState)}
    {kA : α → ProbOracleComp HComMulIdealNetSpec (R × HComMulSimState)}
    (h : ∀ a, SimEq c κ (kW a) (kA a)) :
    SimEq c κ (m >>= kW) (m >>= kA) := by
  dsimp only [SimEq] at h ⊢
  simp only [map_eq_pure_bind, bind_assoc] at h ⊢
  exact congrArg (m >>= ·) (funext h)

private theorem simEq_ite {R : Type} {c κ : ℕ} {P Q : Prop}
    [d1 : Decidable P] [d2 : Decidable Q]
    {tW eW : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimWordState)}
    {tA eA : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimState)}
    (hPQ : P ↔ Q) (ht : P → SimEq c κ tW tA) (he : ¬ P → SimEq c κ eW eA) :
    SimEq c κ (@ite _ P d1 tW eW) (@ite _ Q d2 tA eA) := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left (hPQ.mp h)]
    exact ht h
  · rw [ite_eq_right h, ite_eq_right (fun hq => h (hPQ.mpr hq))]
    exact he h

private noncomputable def mulOracle (cap : ℕ → ℕ) (C : Finset (Fin 2)) :
    (q : RoutedNetQ 2 HComMulInput HComMulBackdoor) → HComMulState →
      PMF (HComMulIdealNetSpec q × HComMulState) :=
  idealNetOracle (fHComMul cap) C

private def RunEq {R : Type} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sF : HComMulState)
    (pW : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimWordState))
    (pA : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimState)) : Prop :=
  (ProbOracleComp.runWith (mulOracle cap C) pW sF).map
      (Prod.map (fun p => (p.1, p.2.toSimState (cap κ) κ)) id) =
    ProbOracleComp.runWith (mulOracle cap C) pA sF

private theorem runEq_ite {R : Type} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sF : HComMulState} {P Q : Prop} [d1 : Decidable P] [d2 : Decidable Q]
    {tW eW : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimWordState)}
    {tA eA : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimState)}
    (hPQ : P ↔ Q) (ht : P → RunEq cap κ C sF tW tA) (he : ¬ P → RunEq cap κ C sF eW eA) :
    RunEq cap κ C sF (@ite _ P d1 tW eW) (@ite _ Q d2 tA eA) := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left (hPQ.mp h)]
    exact ht h
  · rw [ite_eq_right h, ite_eq_right (fun hq => h (hPQ.mpr hq))]
    exact he h

private theorem RunEq.of_simEq {R : Type} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sF : HComMulState} {pW pA} (h : SimEq (cap κ) κ pW pA) :
    RunEq (R := R) cap κ C sF pW pA := by
  dsimp only [RunEq, SimEq] at h ⊢
  rw [← h, ProbOracleComp.runWith_map]

private theorem RunEq.map_fst {R R' : Type} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sF : HComMulState} (f : R → R') {pW pA} (h : RunEq cap κ C sF pW pA) :
    RunEq cap κ C sF ((fun p => (f p.1, p.2)) <$> pW) ((fun p => (f p.1, p.2)) <$> pA) := by
  dsimp only [RunEq] at h ⊢
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, ← h, PMF.map_comp, PMF.map_comp]
  rfl

/-! ### Subroutine equivalence (`Sub0` and `Sub1`) -/

private theorem simEq_sub0Party (c κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComAndInput)
    (s : HComMulSimWordState) :
    SimEq c κ (simSub0PartyWord c C i x s)
      (hComMulSimSub0 c C (.inl (i, x)) (s.toSimState c κ)) := by
  have hst : ∀ y, ({ s with hcom := (s.hcom.stepInput i y).2 } : HComMulSimWordState).toSimState
      c κ = { s.toSimState c κ with hcom := ((s.toSimState c κ).hcom.stepInput i y).2 } :=
    fun y => by simp only [HComMulSimWordState.toSimState, stepInput_snd]
  dsimp only [simSub0PartyWord, hComMulSimSub0]
  by_cases hi : i ∉ C
  · rw [ite_eq_left hi, ite_eq_left hi]
    exact simEq_pure rfl
  rw [ite_eq_right hi, ite_eq_right hi]
  cases x with
  | commit id b | openLin ids =>
    dsimp only
    split_ifs
    · exact simEq_bind _ fun _ => simEq_pure (hst _)
    · exact simEq_pure (hst _)
  | proveAnd idA idB idD =>
    dsimp only
    have hidle : andSlotIsIdle s.hcom i idD =
        ((s.toSimState c κ).hcom.andSlots i idD == .idle) := andSlotIsIdle_eq s.hcom i idD
    rw [hidle]
    split_ifs
    · exact simEq_bind _ fun _ => simEq_pure (hst _)
    · exact simEq_pure (hst _)
  | queryCommit id | queryOpen ids =>
    dsimp only
    split_ifs
    · exact simEq_bind _ fun _ => simEq_pure rfl
    · rw [stepInput_fst]
      exact simEq_pure rfl
  | queryAnd idA idB idD =>
    dsimp only
    split_ifs
    · exact simEq_bind _ fun _ => simEq_pure rfl
    · refine simEq_bind _ fun o => ?_
      have hab : (s.hcom.hcom.bank (1 - i)).aborted =
          ((s.toSimState c κ).hcom.hcom.bank (1 - i)).aborted := by
        simp [HComMulSimWordState.toSimState, HCom2WordState.toHCom2State,
          HComWordState.toHComState]
      rw [hab]
      split_ifs <;> exact simEq_pure rfl
    · rw [stepInput_fst]
      exact simEq_pure rfl

private theorem simEq_sub0Back (c κ : ℕ) (C : Finset (Fin 2)) (bq : HComAndBackdoor)
    (s : HComMulSimWordState) :
    SimEq c κ (simSub0BackWord c C bq s) (hComMulSimSub0 c C (.inr bq) (s.toSimState c κ)) := by
  have hst : ({ s with hcom := (s.hcom.stepBackdoor bq).2 } : HComMulSimWordState).toSimState
      c κ = { s.toSimState c κ with hcom := ((s.toSimState c κ).hcom.stepBackdoor bq).2 } := by
    simp only [HComMulSimWordState.toSimState, stepBackdoor_snd]
  rcases bq with ⟨sender, cmd⟩ | ⟨sender, idD⟩ | ⟨sender, idD⟩ | ⟨sender, idD⟩
  · cases cmd with
    | queryCommit _ | queryOpen _ =>
      dsimp only [simSub0BackWord, hComMulSimSub0]
      split_ifs
      · exact simEq_bind _ fun _ => simEq_pure rfl
      · rw [stepBackdoor_fst]
        exact simEq_pure rfl
    | deliverCommit _ | deliverOpen _ =>
      dsimp only [simSub0BackWord, hComMulSimSub0]
      split_ifs
      · exact simEq_bind _ fun _ => simEq_pure hst
      · exact simEq_pure hst
    | abort =>
      dsimp only [simSub0BackWord, hComMulSimSub0]
      exact simEq_bind _ fun _ => simEq_pure hst
  · dsimp only [simSub0BackWord, hComMulSimSub0]
    split_ifs
    · exact simEq_bind _ fun _ => simEq_pure rfl
    · rw [stepBackdoor_fst]
      exact simEq_pure rfl
  · dsimp only [simSub0BackWord, hComMulSimSub0]
    split_ifs
    · exact simEq_bind _ fun _ => simEq_pure hst
    · exact simEq_pure hst
  · dsimp only [simSub0BackWord, hComMulSimSub0]
    refine simEq_ite ?_ (fun _ => simEq_bind _ fun _ => simEq_pure hst)
      (fun _ => simEq_pure hst)
    rw [andSlotIsVerified_eq]
    dsimp only [HComMulSimWordState.toSimState]
    cases s.hcom.toHComAndState.andSlots sender idD <;> rfl

private theorem runWith_sample_uniformBits_congr {α : Type} (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (K : ℕ) (sF : HComMulState) (kW kA : List Bool → ProbOracleComp HComMulIdealNetSpec α)
    (hk : ∀ v, v.length = K →
      ProbOracleComp.runWith (mulOracle cap C) (kW v) sF =
        ProbOracleComp.runWith (mulOracle cap C) (kA v) sF) :
    ProbOracleComp.runWith (mulOracle cap C) (ProbOracleComp.sample (uniformBits K) >>= kW) sF =
      ProbOracleComp.runWith (mulOracle cap C)
        (ProbOracleComp.sample (uniformBits K) >>= kA) sF := by
  rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun v hv => hk v ?_
  rw [eval_uniformBits] at hv
  exact length_of_mem_support_uniformList hv

private theorem runEq_sub1_back_default (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sF : HComMulState) (bq : SubSessionBackdoor MulOTSID OTBackdoor)
    (s : HComMulSimWordState) :
    RunEq cap κ C sF
      (pure ((.inr (s.ot.stepBack bq).1 : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply),
        { s with ot := (s.ot.stepBack bq).2 }))
      (pure (.inr (multiOTStepBack bq (s.toSimState (cap κ) κ).ot).1,
        { s.toSimState (cap κ) κ with
          ot := (multiOTStepBack bq (s.toSimState (cap κ) κ).ot).2 })) := by
  refine RunEq.of_simEq ?_
  rw [ot_stepBack_fst κ bq s.ot]
  exact simEq_pure (by simp only [HComMulSimWordState.toSimState, ot_stepBack_snd])

private theorem toSimState_sub1_lazy (c κ : ℕ) (sid : MulOTSID) (s : HComMulSimWordState)
    (v0 : Bool) {v1 v2 : List Bool} (hv1 : v1.length = mulCheckReps κ)
    (hv2 : v2.length = mulCheckReps κ) :
    let vs := v0 :: (v1 ++ v2)
    ({ s with ot := { s.ot with
        msgs := (sid, ⟨vs, vs⟩) :: s.ot.msgs, deliv := sid :: s.ot.deliv } } :
      HComMulSimWordState).toSimState c κ =
    { s.toSimState c κ with
      ot := Function.update (s.toSimState c κ).ot sid
        { (s.toSimState c κ).ot sid with
          ot := { ((s.toSimState c κ).ot sid).ot with
            senderMsgs := some ⟨vs, vs⟩, delivered := true } } } := by
  have hvs : (v0 :: (v1 ++ v2)).length = mulOTLen κ := by
    simp only [List.length_cons, List.length_append, hv1, hv2, mulOTLen]
    omega
  dsimp only [HComMulSimWordState.toSimState]
  congr 1
  funext sid'
  dsimp only [MulOTWordState.toSession]
  rw [congrFun (lookup_cons_eq_functionUpdate sid _ s.ot.msgs) sid',
    congrFun (contains_cons_eq_functionUpdate sid s.ot.deliv) sid']
  by_cases hs : sid' = sid
  · subst hs
    have hfit : fitOTMessages (mulOTLen κ) ⟨v0 :: (v1 ++ v2), v0 :: (v1 ++ v2)⟩ =
        ⟨v0 :: (v1 ++ v2), v0 :: (v1 ++ v2)⟩ := fitOTMessages_eq hvs hvs
    simp only [Function.update_self, Option.map_some, hfit]
  · simp [Function.update_of_ne hs, MulOTWordState.toSession]

private theorem runEq_sub1_deliver (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sF : HComMulState)
    (sp : MulSpec) (mId j : ℕ) (s : HComMulSimWordState) :
    RunEq cap κ C sF (simSub1BackWord (cap κ) κ C ⟨⟨sp, mId, j⟩, .deliver⟩ s)
      (hComMulSimSub1 (cap κ) κ C (.inr ⟨⟨sp, mId, j⟩, .deliver⟩) (s.toSimState (cap κ) κ)) := by
  dsimp only [simSub1BackWord, hComMulSimSub1]
  simp only [beq_self_eq_true, Bool.true_and]
  refine runEq_ite ?_ (fun _ => ?_)
    (fun _ => runEq_sub1_back_default cap κ C sF ⟨⟨sp, mId, j⟩, .deliver⟩ s)
  · simp [sub1LazyGuard, HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
      MulOTWordState.toSession]
  · have hch : ((s.toSimState (cap κ) κ).ot ⟨sp, mId, j⟩).ot.receiverChoice =
        s.ot.choice.lookup ⟨sp, mId, j⟩ := rfl
    rw [hch]
    cases hcl : s.ot.choice.lookup ⟨sp, mId, j⟩ with
    | none => exact RunEq.of_simEq (simEq_pure rfl)
    | some c' =>
      have hrc : ((s.toSimState (cap κ) κ).ot ⟨sp, mId, j⟩).ot.receiverChoice = some c' :=
        hch.trans hcl
      dsimp only [RunEq]
      rw [← ProbOracleComp.runWith_map]
      simp only [map_eq_pure_bind, bind_assoc, pure_bind]
      rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
      refine congrArg _ (funext fun v0 => ?_)
      have hc1 : (s.toSimState (cap κ) κ).chal1Data mId j =
          (s.chal1Data.lookup (mId, j)).map (fun t => (t.es, t.ys, t.as)) := rfl
      have hc2 : (s.toSimState (cap κ) κ).chal2Data mId j =
          (s.chal2Data.lookup (mId, j)).map (fun t => (t.es, t.ys, t.as)) := rfl
      rw [hc1, hc2]
      have hlenV (tr : ChalTriple) :
          (deriveV (mulCheckReps κ) v0 c' tr).length = mulCheckReps κ := by simp [deriveV]
      cases s.chal1Data.lookup (mId, j) with
      | some tr1 =>
        cases s.chal2Data.lookup (mId, j) with
        | some tr2 =>
          simp only [Option.map_some, sampleOrPure, pure_bind, ← deriveV_eq,
            toSimState_sub1_lazy (cap κ) κ ⟨sp, mId, j⟩ s v0 (hlenV tr1) (hlenV tr2), hrc]
        | none =>
          simp only [Option.map_some, Option.map_none, sampleOrPure, pure_bind, ← deriveV_eq]
          exact runWith_sample_uniformBits_congr cap C _ sF _ _ fun v2 hv2 => by
            simp only [toSimState_sub1_lazy (cap κ) κ ⟨sp, mId, j⟩ s v0 (hlenV tr1) hv2, hrc]
      | none =>
        simp only [Option.map_none, sampleOrPure]
        refine runWith_sample_uniformBits_congr cap C _ sF _ _ fun v1 hv1 => ?_
        cases s.chal2Data.lookup (mId, j) with
        | some tr2 =>
          simp only [Option.map_some, pure_bind, ← deriveV_eq,
            toSimState_sub1_lazy (cap κ) κ ⟨sp, mId, j⟩ s v0 hv1 (hlenV tr2), hrc]
        | none =>
          simp only [Option.map_none]
          exact runWith_sample_uniformBits_congr cap C _ sF _ _ fun v2 hv2 => by
            simp only [toSimState_sub1_lazy (cap κ) κ ⟨sp, mId, j⟩ s v0 hv1 hv2, hrc]

private theorem runEq_sub1 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sF : HComMulState)
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor)) (s : HComMulSimWordState) :
    RunEq cap κ C sF (simSub1Word (cap κ) κ C subQ s)
      (hComMulSimSub1 (cap κ) κ C subQ (s.toSimState (cap κ) κ)) := by
  rcases subQ with ⟨i, x⟩ | ⟨⟨sp, mId, j⟩, cmd⟩
  · refine RunEq.of_simEq ?_
    dsimp only [simSub1Word, hComMulSimSub1]
    refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
    rw [ot_stepIn_fst κ i x s.ot]
    exact simEq_pure (by simp only [HComMulSimWordState.toSimState, ot_stepIn_snd])
  · cases cmd with
    | query | abort => exact runEq_sub1_back_default cap κ C sF _ s
    | deliver => exact runEq_sub1_deliver cap κ C sF sp mId j s

/-! ### Outer party-`0` equivalence -/

private theorem runWith_qIdealBack_queryMul (cap : ℕ → ℕ) (C : Finset (Fin 2))
    {sF : HComMulState} {mId : ℕ} (hm : mId < sF.cap) :
    ProbOracleComp.runWith (mulOracle cap C) (qIdealBack (.queryMul mId)) sF =
      PMF.pure (.mulStatus (sF.mulSlots mId).req (sF.mulSlots mId).shares.isSome
        (sF.mulSlots mId).delivered (sF.mulSlots mId).aborted, sF) := by
  dsimp only [mulOracle]
  simp only [qIdealBack, queryNet, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    idealNetOracle_inr, fHComMul, StateT.run, HComMulState.stepBackdoor, hm, ↓reduceIte,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure]

private theorem runEq_queryMul_req (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {sF : HComMulState} (hWF : IdealWF (cap κ) sF) {mId : ℕ} (hm : mId < cap κ) (p : Fin 2)
    (onSome : MulSpec → HComMulSimWordState) (onSomeAbs : MulSpec → HComMulSimState)
    (hEq : ∀ sp, sp.inBounds (cap κ) → (onSome sp).toSimState (cap κ) κ = onSomeAbs sp)
    (s : HComMulSimWordState) :
    RunEq cap κ C sF
      (do
        let r ← qIdealBack (.queryMul mId)
        match extractMulReq r p with
        | some sp =>
          if sp.inBounds (cap κ) then pure (MulNetR.ack, onSome sp) else pure (MulNetR.ack, s)
        | none => pure (MulNetR.ack, s))
      (do
        let r ← qIdealBack (.queryMul mId)
        match r with
        | .mulStatus req _ _ _ =>
          match req p with
          | some sp => pure (MulNetR.ack, onSomeAbs sp)
          | none => pure (MulNetR.ack, s.toSimState (cap κ) κ)
        | _ => pure (MulNetR.ack, s.toSimState (cap κ) κ)) := by
  have hm' : mId < sF.cap := hWF.1 ▸ hm
  dsimp only [RunEq]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
    runWith_qIdealBack_queryMul cap C hm', PMF.pure_bind, PMF.pure_bind]
  cases hr : (sF.mulSlots mId).req p with
  | none =>
    simp only [extractMulReq, hr, ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  | some sp =>
    have hsp := hWF.2 mId p sp hr
    simp only [extractMulReq, hr, hsp, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
    dsimp only [Prod.map, id_eq]
    rw [hEq sp hsp]

private theorem runEq_initR (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) {sF : HComMulState}
    (hWF : IdealWF (cap κ) sF) (mId : ℕ) (s : HComMulSimWordState) :
    RunEq cap κ C sF (simInitRWord (cap κ) κ C mId s)
      (hComMulSimNetP0 (cap κ) κ C (.initR mId) (s.toSimState (cap κ) κ)) := by
  dsimp only [simInitRWord, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact RunEq.of_simEq (simEq_pure rfl)
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  refine runEq_ite (by simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State])
    (fun hg => ?_) (fun _ => RunEq.of_simEq (simEq_pure rfl))
  have hm : mId < cap κ := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact hg.1.1
  refine runEq_queryMul_req cap κ C hWF hm 0 _ _ (fun sp hsp => ?_) s
  dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
  rw [reqGet_cons_of_inBounds mId s.p0.req hsp, lookup_cons_eq_functionUpdate, stepInput_snd]

private theorem simEq_startOT0 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (pure (.ack, simStartOT0Pure c κ C mId j s))
      (hComMulSimNetP0 c κ C (.startOT0 mId j) (s.toSimState c κ)) := by
  dsimp only [simStartOT0Pure, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  have hot : ((s.toSimState c κ).hyb.p0.otData mId j).isNone = !s.p0.otStarted.contains (mId, j) :=
    by dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
       cases s.p0.otStarted.contains (mId, j) <;> rfl
  rw [hot]
  cases hrb : s.p0.rBit.lookup mId <;> cases hr : reqGet c s.p0.req mId
  all_goals
    simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State, hrb, hr,
      Option.isSome_none, Option.isSome_some, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte]
    try (split_ifs <;> exact simEq_pure rfl)
  case some.some r sp =>
    split_ifs
    · refine simEq_pure ?_
      dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
      rw [commitZerosRangeWord_eq 0 _ (slotMaskU c κ mId j) _ _ (fun t _ => by simp [slotMaskU]),
        commitZerosRangeWord_eq 0 _ (slotMaskR c κ mId j) _ _ (fun t _ => by simp [slotMaskR]),
        ot_stepIn_snd, contains_pair_cons_ite_eq_functionUpdate]
    · exact simEq_pure rfl

private theorem simEq_respondChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (es : List Bool)
    (s : HComMulSimWordState) :
    SimEq c κ (simRespondChal1Word c κ C mId j es s)
      (hComMulSimNetP0 c κ C (.respondChal1 mId j es) (s.toSimState c κ)) := by
  dsimp only [simRespondChal1Word, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  have hot : ((s.toSimState c κ).hyb.p0.otData mId j).isSome = s.p0.otStarted.contains (mId, j) :=
    by dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
       cases s.p0.otStarted.contains (mId, j) <;> rfl
  rw [hot]
  dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases reqGet c s.p0.req mId with
  | none => exact simEq_pure rfl
  | some sp =>
    refine simEq_bind _ fun ys => ?_
    rw [sampleOrPure_deriveA?_eq]
    refine simEq_bind _ fun as => simEq_pure ?_
    dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
    rw [setOpenedPairWord_eq, linYShift_zero, linAShift_zero,
      contains_pair_cons_eq_functionUpdate, lookup_pair_cons_map_eq_functionUpdate]

private theorem simEq_sendChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (simSendChal2Word c κ C mId j s)
      (hComMulSimNetP0 c κ C (.sendChal2 mId j) (s.toSimState c κ)) := by
  dsimp only [simSendChal2Word, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  have hot : ((s.toSimState c κ).hyb.p0.otData mId j).isSome = s.p0.otStarted.contains (mId, j) :=
    by dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
       cases s.p0.otStarted.contains (mId, j) <;> rfl
  rw [hot]
  dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases s.p0.chal2.lookup (mId, j) with
  | some _ => exact simEq_pure rfl
  | none =>
    dsimp only
    refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
    cases reqGet c s.p0.req mId with
    | none => exact simEq_pure rfl
    | some sp =>
      dsimp only
      refine simEq_ite ?_ (fun _ => ?_) (fun _ => simEq_pure rfl)
      · rw [stepInput_fst,
          pollRangeWord_eq 0 _ (slotRecvV c κ mId j) _ (fun t _ => by simp [slotRecvV])]
      · refine simEq_bind _ fun es => simEq_bind _ fun ys => ?_
        rw [sampleOrPure_deriveA?_eq]
        refine simEq_bind _ fun as => simEq_pure ?_
        dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
        rw [setOpenedPairWord_eq, linYShift_K, linAShift_K, lookup_pair_cons_eq_functionUpdate,
          lookup_pair_cons_map_eq_functionUpdate]

private theorem simEq_verifyChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (simVerifyChal2Word c κ C mId j s)
      (hComMulSimNetP0 c κ C (.verifyChal2 mId j) (s.toSimState c κ)) := by
  dsimp only [simVerifyChal2Word, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases s.chal2Data.lookup (mId, j) with
  | none => exact simEq_pure rfl
  | some tr =>
    dsimp only [Option.map_some]
    rw [verifyB2SimWord_eq]
    cases verifyB2SimPure c κ mId j tr.es tr.ys tr.as (mulCheckReps κ) s.hcom.toHComAndState with
    | waiting => exact simEq_pure rfl
    | passed _ =>
      exact simEq_pure (by simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
        lookup_pair_cons_eq_functionUpdate])
    | failed =>
      exact simEq_bind _ fun _ => simEq_pure (by
        simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
          lookup_pair_cons_eq_functionUpdate, contains_cons_eq_functionUpdate])

private theorem simEq_openD (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    SimEq c κ (simOpenDWord c κ C mId s)
      (hComMulSimNetP0 c κ C (.openD mId) (s.toSimState c κ)) := by
  dsimp only [simOpenDWord, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte, allLookupTrue_eq]
  cases hrb : s.p0.rBit.lookup mId <;> cases hr : reqGet c s.p0.req mId
  all_goals
    simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State, hrb, hr,
      Option.isSome_none, Option.isSome_some, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte]
    try (split_ifs <;> exact simEq_pure rfl)
  case some.some r sp =>
    split_ifs
    · refine simEq_bind _ fun oc => ?_
      split_ifs
      · refine simEq_bind _ fun d => simEq_pure ?_
        simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
          lookup_cons_eq_functionUpdate, HComAndWordState.toHComAndState_setBankOpened]
        rfl
      · exact simEq_pure rfl
    · exact simEq_pure rfl

private theorem simEq_commitU (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    SimEq c κ (simCommitUWord c κ C mId s)
      (hComMulSimNetP0 c κ C (.commitU mId) (s.toSimState c κ)) := by
  dsimp only [simCommitUWord, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  cases hrb : s.p0.rBit.lookup mId <;> cases hr : reqGet c s.p0.req mId <;>
    cases hd : s.p0.beaverD.lookup mId
  all_goals
    simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State, hrb, hr, hd,
      Option.isSome_none, Option.isSome_some, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte]
    try (split_ifs <;> exact simEq_pure rfl)
  case some.some.some r sp d =>
    refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
    refine simEq_bind _ fun ocu => ?_
    refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
    rw [stepInput_fst]
    rcases (s.hcom.toHComAndState.stepInput 0 (.queryOpen (linE c κ mId sp.idB))).1 with
      _ | (_ | ⟨_, e⟩ | _ | _)
    · exact simEq_pure rfl
    · exact simEq_pure rfl
    · dsimp only [classifyOpen]
      have hst : ({ s with
          p0 := { s.p0 with beaverU := (mId, false) :: s.p0.beaverU }
          hcom := s.hcom.setBankOpened 0 (linCheckU c κ mId sp.idU e) (d && e) } :
          HComMulSimWordState).toSimState c κ =
          { s.toSimState c κ with
            hyb := { (s.toSimState c κ).hyb with
              p0 := { (s.toSimState c κ).hyb.p0 with
                beaverU := Function.update (s.toSimState c κ).hyb.p0.beaverU mId
                  (some false) } }
            hcom := s.hcom.toHComAndState.setOpened 0
              (linCheckU c κ mId sp.idU e) (d && e) } := by
        simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
          lookup_cons_eq_functionUpdate, HComAndWordState.toHComAndState_setBankOpened]
        rfl
      refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => ?_)
      · rw [extractShare1_eq]
        exact simEq_bind _ fun _ => simEq_bind _ fun _ =>
          simEq_bind _ fun _ => simEq_pure hst
      · exact simEq_bind _ fun _ => simEq_bind _ fun _ => simEq_pure hst
    · exact simEq_pure rfl
    · exact simEq_bind _ fun _ => simEq_pure (by
        simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
          contains_cons_eq_functionUpdate])

private theorem simEq_finish0 (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    SimEq c κ (simFinish0Word c κ C mId s)
      (hComMulSimNetP0 c κ C (.finish0 mId) (s.toSimState c κ)) := by
  dsimp only [simFinish0Word, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases reqGet c s.p0.req mId <;> cases s.p0.beaverD.lookup mId <;>
    cases s.p0.beaverU.lookup mId <;> dsimp only
  case some.some.some sp d uSim =>
    rw [stepInput_fst]
    rcases (s.hcom.toHComAndState.stepInput 0 (.queryOpen (linCheckV c κ mId sp.idV d))).1 with
      _ | (_ | ⟨_, b⟩ | _ | _)
    · exact simEq_pure rfl
    · exact simEq_pure rfl
    · cases b
      · exact simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
            lookup_cons_eq_functionUpdate])
      · exact simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
            contains_cons_eq_functionUpdate])
    · exact simEq_pure rfl
    · exact simEq_bind _ fun _ => simEq_pure (by
        simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
          contains_cons_eq_functionUpdate])
  all_goals exact simEq_pure rfl

/-! ### Outer party-`1` equivalence -/

private theorem runEq_startOT1 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) {sF : HComMulState}
    (hWF : IdealWF (cap κ) sF) (mId j : ℕ) (s : HComMulSimWordState) :
    RunEq cap κ C sF (simStartOT1Word (cap κ) κ C mId j s)
      (hComMulSimNetP1 (cap κ) κ C (.startOT1 mId j) (s.toSimState (cap κ) κ)) := by
  dsimp only [simStartOT1Word, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact RunEq.of_simEq (simEq_pure rfl)
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  refine runEq_ite (by simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State])
    (fun hg => ?_) (fun _ => RunEq.of_simEq (simEq_pure rfl))
  have hm : mId < cap κ := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact hg.1.1.1
  refine runEq_queryMul_req cap κ C hWF hm 1 _ _ (fun sp hsp => ?_) s
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  rw [reqGet_cons_of_inBounds mId s.p1.req hsp, lookup_pair_cons_eq_functionUpdate, ot_stepIn_snd]

private theorem simEq_commitOT1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (simCommitOT1Word c κ C mId j s)
      (hComMulSimNetP1 c κ C (.commitOT1 mId j) (s.toSimState c κ)) := by
  dsimp only [simCommitOT1Word, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  cases hch : s.p1.choice.lookup (mId, j) <;> cases hr : reqGet c s.p1.req mId
  all_goals
    simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State, hch, hr,
      Option.isSome_none, Option.isSome_some, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte]
    try (split_ifs <;> exact simEq_pure rfl)
  case some.some ch sp =>
    split_ifs
    · have hq : (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .query⟩ (s.ot.toSession (mulOTLen κ))).1 =
          s.ot.recvOut (mulOTLen κ) ⟨sp, mId, j⟩ := by
        rw [ot_recvOut_eq]
        rfl
      rw [hq]
      rcases s.ot.recvOut (mulOTLen κ) ⟨sp, mId, j⟩ with _ | (vs | _)
      · exact simEq_pure rfl
      · dsimp only [classifyOT]
        by_cases hlen : vs.length = mulOTLen κ
        · simp only [hlen, decide_true, ↓reduceIte]
          refine simEq_pure ?_
          dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
          rw [commitZerosRangeWord_eq 1 _ (slotRecvV c κ mId j) _ _
              (fun t _ => by simp [slotRecvV]),
            stepInput_snd, lookup_pair_cons_eq_functionUpdate]
        · simp only [hlen, decide_false, ↓reduceIte]
          exact simEq_pure rfl
      · exact simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
            contains_cons_eq_functionUpdate])
    · exact simEq_pure rfl

private theorem simEq_check0Com (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (simCheck0ComWord c κ C mId j s)
      (hComMulSimNetP1 c κ C (.check0Com mId j) (s.toSimState c κ)) := by
  dsimp only [simCheck0ComWord, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  refine simEq_ite ?_ (fun _ => ?_) (fun _ => simEq_pure rfl)
  · rw [stepInput_fst,
      pollRangeWord_eq 1 _ (slotMaskR c κ mId j) _ (fun t _ => by simp [slotMaskR]),
      pollRangeWord_eq 1 _ (slotMaskU c κ mId j) _ (fun t _ => by simp [slotMaskU])]
  · have hp1a : ({ s.p1 with ready0 := (mId, j) :: s.p1.ready0 } : MulP1SimWord).toP1State c =
        { s.p1.toP1State c with
          ready0 := Function.update (s.p1.toP1State c).ready0 mId
            (Function.update ((s.p1.toP1State c).ready0 mId) j true) } := by
      simp only [MulP1SimWord.toP1State, contains_pair_cons_eq_functionUpdate]
    refine simEq_ite ?_ (fun _ => ?_)
      (fun _ => simEq_pure (by
        simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          contains_pair_cons_eq_functionUpdate]))
    · rw [allContainsPair_eq, ← contains_pair_cons_eq_functionUpdate]
    · cases reqGet c s.p1.req mId with
      | none =>
        exact simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
            contains_pair_cons_eq_functionUpdate])
      | some sp =>
        refine simEq_bind _ fun cs => simEq_pure ?_
        have hpop := populateP1ChoicesWord_eq c κ mId sp cs s.ot (mulCheckReps κ)
          ({ s.p1 with ready0 := (mId, j) :: s.p1.ready0 }, s.hcom)
        dsimp only at hpop
        rw [hp1a] at hpop
        rcases Prod.ext_iff.mp hpop with ⟨hp, hh⟩
        dsimp only at hp hh
        simp only [HComMulSimWordState.toSimState, hp, hh]
        rfl

private theorem simEq_sendChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (simSendChal1Word c κ C mId j s)
      (hComMulSimNetP1 c κ C (.sendChal1 mId j) (s.toSimState c κ)) := by
  dsimp only [simSendChal1Word, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte, allContainsPair_eq]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases s.p1.chal1.lookup (mId, j) with
  | some _ => exact simEq_pure rfl
  | none =>
    dsimp only
    refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
    exact simEq_bind _ fun _ => simEq_pure (by
      simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
        lookup_pair_cons_eq_functionUpdate])

private theorem simEq_verifyChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (simVerifyChal1Word c κ C mId j s)
      (hComMulSimNetP1 c κ C (.verifyChal1 mId j) (s.toSimState c κ)) := by
  dsimp only [simVerifyChal1Word, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;>
    cases s.p1.chal1.lookup (mId, j) <;> dsimp only
  case some.some.some ch vs es =>
    dsimp only [check1Outcome]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte]
      rw [checkRecvWord_eq, linYShift_zero, linAShift_zero]
      cases checkRecvPure (linY1 c κ mId j) (linA1 c κ mId j) 0 es vs ch (mulCheckReps κ)
          s.hcom.toHComAndState with
      | waiting => exact simEq_pure rfl
      | passed _ =>
        exact simEq_pure (by simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          lookup_pair_cons_eq_functionUpdate])
      | failed =>
        exact simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
            lookup_pair_cons_eq_functionUpdate, contains_cons_eq_functionUpdate])
    · simp only [h0, ↓reduceIte]
      rw [checkRecvHonestWord_eq, linYShift_zero, linAShift_zero]
      cases checkRecvHonestPure (linY1 c κ mId j) (linA1 c κ mId j) es (mulCheckReps κ)
          s.hcom.toHComAndState with
      | waiting => exact simEq_pure rfl
      | passed _ _ =>
        exact simEq_pure (by simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          lookup_pair_cons_eq_functionUpdate])
      | failed =>
        exact simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
            lookup_pair_cons_eq_functionUpdate, contains_cons_eq_functionUpdate])
  all_goals exact simEq_pure rfl

private theorem simEq_respondChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (es : List Bool)
    (s : HComMulSimWordState) :
    SimEq c κ (simRespondChal2Word c κ C mId j es s)
      (hComMulSimNetP1 c κ C (.respondChal2 mId j es) (s.toSimState c κ)) := by
  dsimp only [simRespondChal2Word, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;> dsimp only
  case some.some ch vs =>
    dsimp only [check2Outcome]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte]
      rw [checkRecvWord_eq, linYShift_K, linAShift_K]
      cases checkRecvPure (linY2 c κ mId j) (linA2 c κ mId j) (mulCheckReps κ) es vs ch
          (mulCheckReps κ) s.hcom.toHComAndState with
      | waiting => exact simEq_pure rfl
      | passed ys =>
        exact simEq_pure (by simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          lookup_pair_cons_eq_functionUpdate, openB2Word_eq])
      | failed =>
        exact simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
            lookup_pair_cons_eq_functionUpdate, contains_cons_eq_functionUpdate])
    · simp only [h0, ↓reduceIte]
      rw [checkRecvHonestWord_eq, linYShift_K, linAShift_K]
      cases checkRecvHonestPure (linY2 c κ mId j) (linA2 c κ mId j) es (mulCheckReps κ)
          s.hcom.toHComAndState with
      | waiting => exact simEq_pure rfl
      | passed ys as =>
        exact simEq_pure (by simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          lookup_pair_cons_eq_functionUpdate, setOpenedB2Word_eq])
      | failed =>
        exact simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
            lookup_pair_cons_eq_functionUpdate, contains_cons_eq_functionUpdate])
  all_goals exact simEq_pure rfl

private theorem simEq_openE (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    SimEq c κ (simOpenEWord c κ C mId s)
      (hComMulSimNetP1 c κ C (.openE mId) (s.toSimState c κ)) := by
  dsimp only [simOpenEWord, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte, allLookupTrue_eq]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases reqGet c s.p1.req mId with
  | none => exact simEq_pure rfl
  | some sp =>
    refine simEq_bind _ fun oc => ?_
    refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
    exact simEq_bind _ fun e => simEq_pure (by
      simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
        lookup_cons_eq_functionUpdate, HComAndWordState.toHComAndState_setBankOpened]
      rfl)

private theorem simEq_commitV (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    SimEq c κ (simCommitVWord c κ C mId s)
      (hComMulSimNetP1 c κ C (.commitV mId) (s.toSimState c κ)) := by
  dsimp only [simCommitVWord, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases reqGet c s.p1.req mId <;> cases s.p1.beaverE.lookup mId <;> dsimp only
  case some.some sp e =>
    refine simEq_bind _ fun ocv => ?_
    refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
    rw [stepInput_fst]
    rcases (s.hcom.toHComAndState.stepInput 1 (.queryOpen (linD c κ mId sp.idA))).1 with
      _ | (_ | ⟨_, d⟩ | _ | _)
    · exact simEq_pure rfl
    · exact simEq_pure rfl
    · dsimp only [classifyOpen]
      have hst : ({ s with
          p1 := { s.p1 with beaverV := (mId, false) :: s.p1.beaverV }
          hcom := s.hcom.setBankOpened 1 (linCheckV c κ mId sp.idV d) false } :
          HComMulSimWordState).toSimState c κ =
          { s.toSimState c κ with
            hyb := { (s.toSimState c κ).hyb with
              p1 := { (s.toSimState c κ).hyb.p1 with
                beaverV := Function.update (s.toSimState c κ).hyb.p1.beaverV mId
                  (some false) } }
            hcom := s.hcom.toHComAndState.setOpened 1
              (linCheckV c κ mId sp.idV d) false } := by
        simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          lookup_cons_eq_functionUpdate, HComAndWordState.toHComAndState_setBankOpened]
        rfl
      refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => ?_)
      · rw [extractShare0_eq]
        exact simEq_bind _ fun _ => simEq_bind _ fun _ =>
          simEq_bind _ fun _ => simEq_pure hst
      · exact simEq_bind _ fun _ => simEq_bind _ fun _ => simEq_pure hst
    · exact simEq_pure rfl
    · exact simEq_bind _ fun _ => simEq_pure (by
        simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          contains_cons_eq_functionUpdate])
  all_goals exact simEq_pure rfl

private theorem simEq_finish1 (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    SimEq c κ (simFinish1Word c κ C mId s)
      (hComMulSimNetP1 c κ C (.finish1 mId) (s.toSimState c κ)) := by
  dsimp only [simFinish1Word, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases reqGet c s.p1.req mId <;> cases s.p1.beaverE.lookup mId <;>
    cases s.p1.beaverV.lookup mId <;> dsimp only
  case some.some.some sp e vSim =>
    have hab : SimEq c κ
        (do let _ ← qIdealBack (.abortMul mId 1)
            return (MulNetR.ack, { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } }))
        (do let _ ← qIdealBack (.abortMul mId 1)
            return (.ack, { s.toSimState c κ with hyb := { (s.toSimState c κ).hyb with
              p1 := { (s.toSimState c κ).hyb.p1 with
                aborted := Function.update (s.toSimState c κ).hyb.p1.aborted mId true } } })) :=
      simEq_bind _ fun _ => simEq_pure (by
        simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          contains_cons_eq_functionUpdate])
    rw [stepInput_fst, stepInput_fst]
    rcases (s.hcom.toHComAndState.stepInput 1 (.queryOpen (linD c κ mId sp.idA))).1 with
      _ | (_ | ⟨_, d⟩ | _ | _) <;>
    rcases (s.hcom.toHComAndState.stepInput 1 (.queryOpen (linCheckU c κ mId sp.idU e))).1 with
      _ | (_ | ⟨_, w⟩ | _ | _) <;>
    dsimp only [classifyOpen, finish1Poll]
    all_goals first
      | exact simEq_pure rfl
      | exact hab
      | (by_cases hw : (w == (d && e)) = true
         · simp only [hw, ↓reduceIte]
           exact simEq_bind _ fun _ => simEq_pure (by
             simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
               lookup_cons_eq_functionUpdate])
         · simp only [hw]
           exact hab)
  all_goals exact simEq_pure rfl

private theorem simEq_abortParty (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (p : Fin 2)
    (s : HComMulSimWordState) :
    SimEq c κ (simAbortPartyWord c C mId p s)
      (if p = 0 then hComMulSimNetP0 c κ C (.abortParty mId 0) (s.toSimState c κ)
      else hComMulSimNetP1 c κ C (.abortParty mId 1) (s.toSimState c κ)) := by
  by_cases hp : p ∈ C
  · rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    all_goals
      simp only [simAbortPartyWord, hComMulSimNetP0, hComMulSimNetP1,
        show (1 : Fin 2) ≠ 0 by decide, hp, not_true_eq_false, decide_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      exact simEq_pure rfl
  · rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    all_goals
      simp only [simAbortPartyWord, hComMulSimNetP0, hComMulSimNetP1,
        show (1 : Fin 2) ≠ 0 by decide, hp, not_false_eq_true, decide_true, Bool.true_and,
        ↓reduceIte, HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
        MulP1SimWord.toP1State]
      refine simEq_ite Iff.rfl (fun _ => simEq_bind _ fun r => ?_) (fun _ => simEq_pure rfl)
      cases r with
      | mulStatus req _ _ _ =>
        refine simEq_ite Iff.rfl (fun _ => simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
            MulP1SimWord.toP1State, contains_cons_eq_functionUpdate])) (fun _ => simEq_pure rfl)
      | _ => exact simEq_pure rfl

/-! ### Top-level single-step simulation theorem -/

private theorem runEq_simHandleWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {sF : HComMulState} (hWF : IdealWF (cap κ) sF)
    (q : RoutedNetQ 2 HComMulInput HComMulCompNetQ) (s : HComMulSimWordState) :
    RunEq cap κ C sF (simHandleWord cap κ C q s)
      (((hComMulSim cap κ C).handle q).run (s.toSimState (cap κ) κ)) := by
  let fO : MulNetR → RoutedNetR HComMulOutput HComMulCompNetR := fun r => .inr (.inl r)
  have hO {pW pA} (h : SimEq (cap κ) κ pW pA) :
      RunEq cap κ C sF ((fun p => (fO p.1, p.2)) <$> pW) ((fun p => (fO p.1, p.2)) <$> pA) :=
    (RunEq.of_simEq h).map_fst fO
  match q with
  | .inl _ => exact RunEq.of_simEq (simEq_pure rfl)
  | .inr (.outer nq) =>
    match nq with
    | .initR m => exact (runEq_initR cap κ C hWF m s).map_fst fO
    | .startOT0 m j => exact hO (simEq_startOT0 (cap κ) κ C m j s)
    | .startOT1 m j => exact (runEq_startOT1 cap κ C hWF m j s).map_fst fO
    | .commitOT1 m j => exact hO (simEq_commitOT1 (cap κ) κ C m j s)
    | .check0Com m j => exact hO (simEq_check0Com (cap κ) κ C m j s)
    | .sendChal1 m j => exact hO (simEq_sendChal1 (cap κ) κ C m j s)
    | .respondChal1 m j es => exact hO (simEq_respondChal1 (cap κ) κ C m j es s)
    | .verifyChal1 m j => exact hO (simEq_verifyChal1 (cap κ) κ C m j s)
    | .sendChal2 m j => exact hO (simEq_sendChal2 (cap κ) κ C m j s)
    | .respondChal2 m j es => exact hO (simEq_respondChal2 (cap κ) κ C m j es s)
    | .verifyChal2 m j => exact hO (simEq_verifyChal2 (cap κ) κ C m j s)
    | .openD m => exact hO (simEq_openD (cap κ) κ C m s)
    | .openE m => exact hO (simEq_openE (cap κ) κ C m s)
    | .commitU m => exact hO (simEq_commitU (cap κ) κ C m s)
    | .commitV m => exact hO (simEq_commitV (cap κ) κ C m s)
    | .finish0 m => exact hO (simEq_finish0 (cap κ) κ C m s)
    | .finish1 m => exact hO (simEq_finish1 (cap κ) κ C m s)
    | .abortParty m 0 => exact hO (simEq_abortParty (cap κ) κ C m 0 s)
    | .abortParty m 1 => exact hO (simEq_abortParty (cap κ) κ C m 1 s)
  | .inr (.sub 0 (.inl (i, x))) =>
    let fS0 : RoutedNetR HComAndOutput (Option HComAndOutput) →
        RoutedNetR HComMulOutput HComMulCompNetR := fun r => .inr (.inr ⟨0, r⟩)
    exact (RunEq.of_simEq (simEq_sub0Party (cap κ) κ C i x s)).map_fst fS0
  | .inr (.sub 0 (.inr bq)) =>
    let fS0 : RoutedNetR HComAndOutput (Option HComAndOutput) →
        RoutedNetR HComMulOutput HComMulCompNetR := fun r => .inr (.inr ⟨0, r⟩)
    exact (RunEq.of_simEq (simEq_sub0Back (cap κ) κ C bq s)).map_fst fS0
  | .inr (.sub 1 subQ) =>
    let fS1 : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply →
        RoutedNetR HComMulOutput HComMulCompNetR := fun r => .inr (.inr ⟨1, r⟩)
    exact (runEq_sub1 cap κ C sF subQ s).map_fst fS1

private theorem execMachine_hComMulSimWord_step (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : HComMulExecQ)
    (st : (execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).State)
    (hst : IdealWF (cap κ) st.2) :
    let repM : (execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).State →
        (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).State :=
      Prod.map (HComMulSimWordState.toSimState (cap κ) κ) id
    (∀ a st', (a, st') ∈ (Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).handle q).run
        st)).support → IdealWF (cap κ) st'.2) ∧
    (Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).handle q).run
        st)).map (fun (a, st') => (a, repM st')) =
      Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run
          (repM st)) := by
  intro repM
  have hmem {α : Type} {p₁ p₂ : PMF α} (hp : p₁ = p₂) {z : α} (hz : z ∈ p₁.support) :
      z ∈ p₂.support := hp ▸ hz
  rcases st with ⟨sW, sF⟩
  let sA : (hComMulSim cap κ C).State := HComMulSimWordState.toSimState (cap κ) κ sW
  rcases q with ⟨i, x⟩ | q'
  · by_cases hi : i ∈ C
    · have hL := closeEval_execMachine_ideal_inl_of_mem (fHComMul cap) (hComMulSimWord cap)
        κ hi x (sW, sF)
      have hR := closeEval_execMachine_ideal_inl_of_mem (fHComMul cap) (hComMulSim cap)
        κ hi x (sA, sF)
      refine ⟨fun a st' h => ?_, ?_⟩
      · have h' := hmem hL h
        exact (congrArg Prod.snd (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h')).2) ▸ hst
      · exact (congrArg (PMF.map fun (a, st') => (a, repM st')) hL).trans
          ((PMF.pure_map _ _).trans hR.symm)
    · have hL := closeEval_execMachine_ideal_inl_of_notMem (fHComMul cap) (hComMulSimWord cap)
        κ hi x (sW, sF)
      have hR := closeEval_execMachine_ideal_inl_of_notMem (fHComMul cap) (hComMulSim cap)
        κ hi x (sA, sF)
      refine ⟨fun a st' h => ?_, ?_⟩
      · have h' := hmem hL h
        simp only [fHComMul, StateT.run, ProbComp.eval_pure, PMF.pure_map] at h'
        exact (congrArg Prod.snd (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h')).2) ▸
          idealWF_stepInput hst i x
      · exact (congrArg (PMF.map fun (a, st') => (a, repM st')) hL).trans
          ((PMF.map_comp _ _ _).trans hR.symm)
  · have hL := closeEval_execMachine_ideal_inr (fHComMul cap) (hComMulSimWord cap) κ C q' sW sF
    have hR := closeEval_execMachine_ideal_inr (fHComMul cap) (hComMulSim cap) κ C q' sA sF
    refine ⟨fun a st' h => ?_, ?_⟩
    · rcases (PMF.mem_support_map_iff _ _ _).mp (hmem hL h) with ⟨⟨⟨r, sW'⟩, sF'⟩, hr, heq⟩
      have hsF' : sF' = st'.2 := congrArg Prod.snd (Prod.mk.inj heq).2
      exact hsF' ▸ idealWF_runWith cap C _ hst hr
    · let fM : RoutedNetR HComMulOutput HComMulCompNetR ×
          ((hComMulSimWord cap κ C).State × (fHComMul cap).State) →
          RoutedNetR HComMulOutput HComMulCompNetR ×
          ((hComMulSim cap κ C).State × (fHComMul cap).State) :=
        fun x => (x.1, repM x.2)
      have hL' := congrArg (PMF.map fM) hL
      rw [PMF.map_comp] at hL'
      have hrun := runEq_simHandleWord cap κ C hst q' sW
      dsimp only [RunEq] at hrun
      have hmap := congrArg (PMF.map fun x :
          (RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimState) × HComMulState =>
          (x.1.1, (x.1.2, x.2))) hrun
      rw [PMF.map_comp] at hmap
      exact hL'.trans (hmap.trans hR.symm)

end Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

namespace Cslib.Crypto.Protocols.UC

open HComMulSimWord.Internal

/-! ### Top-level UC execution equivalence -/

/-- Exact UC execution equivalence between `hComMulSimWord cap` and `hComMulSim cap` against
`(fHComMul cap).toProtocol`, for every static corruption set `C`, environment `Z`, security
parameter `κ`, and auxiliary input `z`. -/
theorem eval_exec_hComMulSimWord_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (fHComMul cap).toProtocol (hComMulSimWord cap) C Z κ z).eval =
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval := by
  let repM : (execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).State →
      (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).State :=
    Prod.map (HComMulSimWordState.toSimState (cap κ) κ) id
  let init₁ : (execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).State :=
    (HComMulSimWordState.init (cap κ) κ, HComMulState.init (cap κ) C)
  let init₂ : (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).State :=
    (HComMulSimState.init (cap κ) κ, HComMulState.init (cap κ) C)
  have hinit₁ : (execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).init.eval =
      PMF.pure init₁ := by
    simp only [init₁, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      hComMulSimWord, fHComMul, IdealFunctionality.toProtocol, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
  have hinit₂ : (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).init.eval =
      PMF.pure init₂ := by
    simp only [init₂, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      hComMulSim, fHComMul, IdealFunctionality.toProtocol, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
    hinit₁, hinit₂, PMF.pure_bind, PMF.pure_bind, Machine.closeEval_runFrom,
    Machine.closeEval_runFrom]
  refine (ProbOracleComp.runWith_map_fst_of_invariant
    (fun q st => Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).handle q).run st))
    (fun q st => Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run st))
    repM (fun st => IdealWF (cap κ) st.2)
    (fun q st h => (execMachine_hComMulSimWord_step cap κ C q st h).1)
    (fun q st h => (execMachine_hComMulSimWord_step cap κ C q st h).2)
    (Z κ z) init₁ (idealWF_init (cap κ) C)).trans ?_
  rw [show repM init₁ = init₂ from Prod.ext (toSimState_init (cap κ) κ) rfl]

end Cslib.Crypto.Protocols.UC

end
