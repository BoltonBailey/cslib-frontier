/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState.Core
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Oracle-PPT Activations of `authGMW2SimWord`

Proves that one activation of the word-state simulator `authGMW2SimWord cap`
(`AuthGMWFromHComMul.SimWordState.Core`, #1212), lowered over the ideal network port
`authGMWIdealNetPort 2` and decoding its query and state through `agmwRealNetPort` and
`agmwSimWordStateDecoder`, is uniform strict oracle PPT
(`isOraclePPTOn_authGMW2SimWord_wordHandle`).

## Main results

* `Cslib.Crypto.Protocols.UC.isOraclePPTOn_authGMW2SimWord_wordHandle`: per-activation uniform
  strict oracle-PPT certificate for `authGMW2SimWord cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

private abbrev low {α : Type} (b : ℕ) (p : ProbOracleComp AGMWIdealNetSpec α) :
    FunctionOracleComp Unit α :=
  ProbOracleComp.lowerWith (WordInterface.net (authGMWIdealNetPort 2)) b p

/-! ### Polynomial-time shadow helpers -/

@[local fun_prop] private theorem computable_fin2_eq0' :
    ComputableInPolyTime (fun i : Fin 2 => decide (i = 0)) (encFinEnum (Fin 2)) encBool :=
  .of_finite _

@[local fun_prop] private theorem computable_fin2_one_sub' :
    ComputableInPolyTime (fun i : Fin 2 => (1 : Fin 2) - i) (encFinEnum (Fin 2))
      (encFinEnum (Fin 2)) :=
  .of_finite _

@[local fun_prop] private theorem computable_stepInputW :
    ComputableInPolyTime (fun p : HComMulWordState × Fin 2 × HComMulInput =>
        p.1.stepInput p.2.1 p.2.2)
      (encProd encHComMulWordState (encProd (encFinEnum (Fin 2)) encHComMulInput))
      (encProd (encSilentOption encHComMulOutput) encHComMulWordState) := by
  have h := computable_hcomMulWord_stepInput
  change ComputableInPolyTime _
    (encProd (encProd (encFinEnum (Fin 2)) encHComMulInput) encHComMulWordState)
    (encProd (encSilentOption encHComMulOutput) encHComMulWordState) at h
  exact h.comp (by realize_ppt : ComputableInPolyTime
    (fun p : HComMulWordState × Fin 2 × HComMulInput => ((p.2.1, p.2.2), p.1))
    (encProd encHComMulWordState (encProd (encFinEnum (Fin 2)) encHComMulInput))
    (encProd (encProd (encFinEnum (Fin 2)) encHComMulInput) encHComMulWordState))

@[local fun_prop] private theorem computable_agmwSetBankOpenedWord :
    ComputableInPolyTime (fun p : HComMulWordState × Fin 2 × List ℕ × Bool =>
        agmwSetBankOpenedWord p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encHComMulWordState
        (encProd (encFinEnum (Fin 2)) (encProd (encList encNat) encBool)))
      encHComMulWordState := by
  have hset : ComputableInPolyTime
      (fun p : HComMulWordState × Fin 2 × List ℕ × Bool =>
        p.1.hcomAnd.setBankOpened p.2.1 p.2.2.1 p.2.2.2)
      (encProd encHComMulWordState
        (encProd (encFinEnum (Fin 2)) (encProd (encList encNat) encBool)))
      encHComAndWordState :=
    computable_hcomAndWord_setBankOpened
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [agmwSetBankOpenedWord]

@[local fun_prop] private theorem computable_agmwSimCommitWord :
    ComputableInPolyTime (fun p : (Fin 2 × ℕ) × HComMulWordState =>
        agmwSimCommitWord p.1.1 p.1.2 p.2)
      (encProd (encProd (encFinEnum (Fin 2)) encNat) encHComMulWordState) encHComMulWordState := by
  realize_ppt [agmwSimCommitWord]

private abbrev encAndSum : (Unit ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ Unit))) ↪ List Bool :=
  encSum encUnit (encSum (encProd encNat encNat) (encSum (encProd encNat encNat) encUnit))

@[local fun_prop] private theorem computable_agmwAndSlotIdle :
    ComputableInPolyTime agmwAndSlotIdle encAndSlotState encBool := by
  have h1 : ComputableInPolyTime andSlotEquiv encAndSlotState encAndSum :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h2 : ComputableInPolyTime (Sum.elim (fun _ => true) (fun _ => false) :
      Unit ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ Unit)) → Bool) encAndSum encBool :=
    ComputableInPolyTime.sumElim (ComputableInPolyTime.const true)
      (ComputableInPolyTime.const false)
  exact (h2.comp h1).of_enc_eq fun st => by cases st <;> rfl

@[local fun_prop] private theorem computable_andSlotPending' :
    ComputableInPolyTime (fun p : ℕ × ℕ => AndSlotState.pending p.1 p.2) (encProd encNat encNat)
      encAndSlotState :=
  (ComputableInPolyTime.of_eq (encIn := encAndSum) (encOut := encAndSlotState)
    (f := andSlotEquiv.symm) fun _ => by simp [encAndSlotState]).comp
    (by realize_ppt : ComputableInPolyTime
      (fun p : ℕ × ℕ => (Sum.inr (Sum.inr (Sum.inl p)) : Unit ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ Unit))))
      _ encAndSum)

@[local fun_prop] private theorem computable_agmwSimProveAndWord :
    ComputableInPolyTime (fun p : (Fin 2 × ℕ × ℕ × ℕ) × HComMulWordState =>
        agmwSimProveAndWord p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encProd (encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat)))
        encHComMulWordState) encHComMulWordState := by
  realize_ppt [agmwSimProveAndWord]

@[local fun_prop] private theorem computable_agmwSimComputeMulWord :
    ComputableInPolyTime (fun p : HComMulWordState × ℕ × Bool =>
        agmwSimComputeMulWord p.1 p.2.1 p.2.2)
      (encProd encHComMulWordState (encProd encNat encBool)) encHComMulWordState := by
  realize_ppt [agmwSimComputeMulWord, HComMulWordState.canComputeMul]

private def cmArgs (q : HComMulBackdoor) : Option (ℕ × Bool) :=
  match q with
  | .computeMul mId cs => some (mId, cs)
  | _ => none

@[local fun_prop] private theorem computable_cmArgs :
    ComputableInPolyTime cmArgs encHComMulBackdoor (encSilentOption (encProd encNat encBool)) := by
  refine ((encHComMulBackdoor_elim_polyTime (encP := encUnit)
    (encE := encSilentOption (encProd encNat encBool))
    (g0 := fun _ => none) (g1 := fun _ => none) (g2 := fun p => some p.2) (g3 := fun _ => none)
    (g4 := fun _ => none) (g5 := fun _ => none) ?_ ?_ ?_ ?_ ?_ ?_).comp
      ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun q => by cases q <;> rfl
  all_goals realize_ppt

@[local fun_prop] private theorem computable_stepBackdoorWithW :
    ComputableInPolyTime (fun p : HComMulWordState × HComMulBackdoor =>
        p.1.stepBackdoorWith false p.2)
      (encProd encHComMulWordState encHComMulBackdoor)
      (encProd encHComMulBackR encHComMulWordState) := by
  have h := computable_hcomMulWord_stepBackdoorWith
  change ComputableInPolyTime _
    (encProd (encProd encHComMulBackdoor encHComMulWordState) encBool)
    (encProd encHComMulBackR encHComMulWordState) at h
  exact h.comp (by realize_ppt : ComputableInPolyTime
    (fun p : HComMulWordState × HComMulBackdoor => ((p.2, p.1), false))
    (encProd encHComMulWordState encHComMulBackdoor)
    (encProd (encProd encHComMulBackdoor encHComMulWordState) encBool))

private theorem computable_agmwSimStepBackdoorWord :
    ComputableInPolyTime (fun p : HComMulWordState × HComMulBackdoor =>
        agmwSimStepBackdoorWord p.2 p.1)
      (encProd encHComMulWordState encHComMulBackdoor)
      (encProd encHComMulBackR encHComMulWordState) := by
  have h : ComputableInPolyTime (fun p : HComMulWordState × HComMulBackdoor =>
      if (cmArgs p.2).isSome then
        ((.ack : HComMulBackR), agmwSimComputeMulWord p.1 ((cmArgs p.2).getD (0, false)).1
          ((cmArgs p.2).getD (0, false)).2)
      else p.1.stepBackdoorWith false p.2)
      (encProd encHComMulWordState encHComMulBackdoor)
      (encProd encHComMulBackR encHComMulWordState) := by
    realize_ppt
  exact h.of_enc_eq fun ⟨s, q⟩ => by cases q <;> rfl

/-! ### Polynomial-time handler-branch updates -/

@[local fun_prop] private theorem computable_agmwCorruptVoteWord :
    ComputableInPolyTime (fun p : (HComMulWordState × Fin 2 × ℕ) × AuthGMWWireOp 2 =>
        agmwCorruptVoteWord p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encHComMulWordState (encProd (encFinEnum (Fin 2)) encNat))
        (encAuthGMWWireOp 2)) (authGMWInputPort 2).query := by
  have hsymm : ComputableInPolyTime (authGMWInputEquiv 2).symm
      (encSum (encProd encNat (encProd (encFinEnum (Fin 2)) encBool))
        (encSum (encProd encNat encAuthGMWGateOp)
          (encSum (encProd encNat (encFinEnum (Fin 2))) (encSum encNat encNat))))
      (authGMWInputPort 2).query :=
    ComputableInPolyTime.of_eq fun _ => by rw [authGMWInputPort_query_apply, Equiv.apply_symm_apply]
  refine (authGMWWireOp_elim_poly 2
    (fI := fun (q : HComMulWordState × Fin 2 × ℕ) (o : Fin 2) =>
      (authGMWInputEquiv 2).symm (.inl (q.2.2, o, if q.2.1 = o then
        ((q.1.hcomAnd.hcom.bank q.2.1).bits.lookup (agmwSlotShare q.2.2)).getD false else false)))
    (fG := fun (q : HComMulWordState × Fin 2 × ℕ) (g : AuthGMWGateOp) =>
      (authGMWInputEquiv 2).symm (.inr (.inl (q.2.2, g))))
    (hsymm.comp (by realize_ppt [HCom2WordState.bank]))
    (hsymm.comp (by realize_ppt))).of_enc_eq fun ⟨_, op⟩ => by cases op <;> rfl

@[local fun_prop] private theorem computable_agmwCheckPeerWord :
    ComputableInPolyTime (fun p : (Fin 2 × HComMulWordState) × (ℕ × AuthGMWWireOp 2) =>
        agmwCheckPeerWord p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd (encFinEnum (Fin 2)) encHComMulWordState)
        (encProd encNat (encAuthGMWWireOp 2))) encBool := by
  have h : ComputableInPolyTime (fun p : (Fin 2 × HComMulWordState) × (ℕ × AuthGMWWireOp 2) =>
      if (agmwAsAnd p.2.2).isSome then
        decide ((p.1.2.stepInput p.1.1 (.queryAnd
            (agmwSlotShare ((agmwAsAnd p.2.2).getD (0, 0)).1)
            (agmwSlotShare ((agmwAsAnd p.2.2).getD (0, 0)).2) (agmwSlotLocAnd p.2.1))).1 =
          some (.andVerified (1 - p.1.1) (agmwSlotShare ((agmwAsAnd p.2.2).getD (0, 0)).1)
            (agmwSlotShare ((agmwAsAnd p.2.2).getD (0, 0)).2) (agmwSlotLocAnd p.2.1))) &&
        decide ((p.1.2.stepInput p.1.1 (.queryOpen (agmwLinAnd p.2.1))).1 =
          some (.openedLin (agmwLinAnd p.2.1) false))
      else if (agmwGateOpen (1 - p.1.1) p.2.1 p.2.2).isSome then
        decide ((p.1.2.stepInput p.1.1
            (.queryOpen ((agmwGateOpen (1 - p.1.1) p.2.1 p.2.2).getD ([], false)).1)).1 =
          some (.openedLin ((agmwGateOpen (1 - p.1.1) p.2.1 p.2.2).getD ([], false)).1
            ((agmwGateOpen (1 - p.1.1) p.2.1 p.2.2).getD ([], false)).2))
      else
        decide ((p.1.2.stepInput p.1.1 (.queryCommit (agmwSlotShare p.2.1))).1 =
          some (.committed (agmwSlotShare p.2.1))))
      (encProd (encProd (encFinEnum (Fin 2)) encHComMulWordState)
        (encProd encNat (encAuthGMWWireOp 2))) encBool := by
    realize_ppt
  refine h.of_enc_eq fun ⟨⟨i, hm⟩, w, op⟩ => congrArg encBool ?_
  dsimp only [agmwCheckPeerWord]
  rcases ha : agmwAsAnd op with _ | ⟨w₁, w₂⟩
  · rcases agmwGateOpen (1 - i) w op with _ | ⟨ids, exp⟩ <;> rfl
  · rfl

@[local fun_prop] private theorem computable_agmwCanFinalizeWord :
    ComputableInPolyTime (fun p : (ℕ × Fin 2 × AGMWPartyWordState × HComMulWordState) ×
        (ℕ × AuthGMWWireOp 2) => agmwCanFinalizeWord p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
      (encProd (encProd encNat (encProd (encFinEnum (Fin 2))
        (encProd encAGMWPartyWordState encHComMulWordState))) (encProd encNat (encAuthGMWWireOp 2)))
      encBool := by
  realize_ppt [agmwCanFinalizeWord]

/-! ### Ideal-network calls -/

private abbrev encBackQSum := encOption
  (encSum (encSum (encProd encNat (encAuthGMWWireOp 2)) (encProd encNat (encFinEnum (Fin 2))))
    (encSum (encProd encNat (encAuthGMWWireOp 2)) (encProd encNat (encFinEnum (Fin 2)))))

private theorem computable_backQ_symm :
    ComputableInPolyTime (authGMWBackQEquiv 2).symm encBackQSum (authGMWBackPort 2).query :=
  ComputableInPolyTime.of_eq fun _ => by
    rw [authGMWBackPort_query_apply]
    simp

private abbrev encInputSum := encSum (encProd encNat (encProd (encFinEnum (Fin 2)) encBool))
  (encSum (encProd encNat encAuthGMWGateOp)
    (encSum (encProd encNat (encFinEnum (Fin 2))) (encSum encNat encNat)))

private theorem computable_inputQ_symm :
    ComputableInPolyTime (authGMWInputEquiv 2).symm encInputSum (authGMWInputPort 2).query :=
  ComputableInPolyTime.of_eq fun _ => by rw [authGMWInputPort_query_apply, Equiv.apply_symm_apply]

private abbrev BackQSum : Type :=
  Option (((ℕ × AuthGMWWireOp 2) ⊕ (ℕ × Fin 2)) ⊕ ((ℕ × AuthGMWWireOp 2) ⊕ (ℕ × Fin 2)))

private abbrev InputSum : Type :=
  (ℕ × Fin 2 × Bool) ⊕ ((ℕ × AuthGMWGateOp) ⊕ ((ℕ × Fin 2) ⊕ (ℕ ⊕ ℕ)))

@[local fun_prop] private theorem computable_backQ_queryWire :
    ComputableInPolyTime (fun p : ℕ × AuthGMWWireOp 2 => AuthGMWBackQ.queryWire p.1 p.2)
      (encProd encNat (encAuthGMWWireOp 2)) (authGMWBackPort 2).query :=
  (computable_backQ_symm.comp (by realize_ppt : ComputableInPolyTime
    (fun p : ℕ × AuthGMWWireOp 2 => (some (.inl (.inl p)) : BackQSum)) _ encBackQSum)).of_enc_eq
    fun _ => rfl

@[local fun_prop] private theorem computable_backQ_deliverWire :
    ComputableInPolyTime (fun p : ℕ × AuthGMWWireOp 2 => AuthGMWBackQ.deliverWire p.1 p.2)
      (encProd encNat (encAuthGMWWireOp 2)) (authGMWBackPort 2).query :=
  (computable_backQ_symm.comp (by realize_ppt : ComputableInPolyTime
    (fun p : ℕ × AuthGMWWireOp 2 => (some (.inr (.inl p)) : BackQSum)) _ encBackQSum)).of_enc_eq
    fun _ => rfl

@[local fun_prop] private theorem computable_backQ_queryOpen :
    ComputableInPolyTime (fun p : ℕ × Fin 2 => AuthGMWBackQ.queryOpen p.1 p.2)
      (encProd encNat (encFinEnum (Fin 2))) (authGMWBackPort 2).query :=
  (computable_backQ_symm.comp (by realize_ppt : ComputableInPolyTime
    (fun p : ℕ × Fin 2 => (some (.inl (.inr p)) : BackQSum)) _ encBackQSum)).of_enc_eq
    fun _ => rfl

@[local fun_prop] private theorem computable_backQ_deliverOpen :
    ComputableInPolyTime (fun p : ℕ × Fin 2 => AuthGMWBackQ.deliverOpen p.1 p.2)
      (encProd encNat (encFinEnum (Fin 2))) (authGMWBackPort 2).query :=
  (computable_backQ_symm.comp (by realize_ppt : ComputableInPolyTime
    (fun p : ℕ × Fin 2 => (some (.inr (.inr p)) : BackQSum)) _ encBackQSum)).of_enc_eq
    fun _ => rfl

@[local fun_prop] private theorem computable_inputQ_openTo :
    ComputableInPolyTime (fun p : ℕ × Fin 2 => AuthGMWInput.openTo p.1 p.2)
      (encProd encNat (encFinEnum (Fin 2))) (authGMWInputPort 2).query :=
  (computable_inputQ_symm.comp (by realize_ppt : ComputableInPolyTime
    (fun p : ℕ × Fin 2 => (.inr (.inr (.inl p)) : InputSum)) _ encInputSum)).of_enc_eq
    fun _ => rfl

@[local fun_prop] private theorem computable_inputQ_queryOpen :
    ComputableInPolyTime (fun w : ℕ => (AuthGMWInput.queryOpen w : AuthGMWInput 2)) encNat
      (authGMWInputPort 2).query :=
  (computable_inputQ_symm.comp (by realize_ppt : ComputableInPolyTime
    (fun w : ℕ => (.inr (.inr (.inr (.inr w))) : InputSum)) _ encInputSum)).of_enc_eq
    fun _ => rfl

private theorem qAGMWIdealBack_bind {γ : Type} (bq : AuthGMWBackQ 2)
    (k : AuthGMWBackR 2 → ProbOracleComp AGMWIdealNetSpec γ) :
    qAGMWIdealBack bq >>= k =
      queryNet (NetQ := RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
        (NetR := RoutedNetR AuthGMWOutput (AuthGMWBackR 2)) (.inr bq) >>=
        fun r => k (r.elim (fun _ => .ack) id) := by
  simp only [qAGMWIdealBack, bind_assoc]
  congr 1
  funext r
  cases r <;> simp

private theorem qAGMWIdealParty_bind {γ : Type} (i : Fin 2) (x : AuthGMWInput 2)
    (k : Option AuthGMWOutput → ProbOracleComp AGMWIdealNetSpec γ) :
    qAGMWIdealParty i x >>= k =
      queryNet (NetQ := RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
        (NetR := RoutedNetR AuthGMWOutput (AuthGMWBackR 2)) (.inl (i, x)) >>=
        fun r => k (r.elim id fun _ => none) := by
  simp only [qAGMWIdealParty, bind_assoc]
  congr 1
  funext r
  cases r <;> simp

private theorem oppt_qBack {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {bq : α → AuthGMWBackQ 2}
    {k : α → AuthGMWBackR 2 → ProbOracleComp AGMWIdealNetSpec γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hbq : ComputableInPolyTime bq ea (authGMWBackPort 2).query)
    (hk : ∀ br, IsOraclePPTOn ea ec fun a => low (lim a) (k a br)) :
    IsOraclePPTOn ea ec fun a => low (lim a) (qAGMWIdealBack (bq a) >>= k a) := by
  have := finite_authGMWBackR 2
  have := finite_authGMWOutput
  have hq : ComputableInPolyTime
      (fun a => (.inr (bq a) : RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))) ea
      (authGMWIdealNetPort 2).query := by
    unfold authGMWIdealNetPort WordPort.sum
    realize_ppt
  refine ((authGMWIdealNetPort 2).lowerWith_queryBind hlim hq
    fun r => hk (r.elim (fun _ => .ack) id)).congr fun a _ _ _ => ?_
  rw [qAGMWIdealBack_bind]

private theorem oppt_qParty {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {pi : α → Fin 2} {px : α → AuthGMWInput 2}
    {k : α → Option AuthGMWOutput → ProbOracleComp AGMWIdealNetSpec γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hpi : ComputableInPolyTime pi ea (encFinEnum (Fin 2)))
    (hpx : ComputableInPolyTime px ea (authGMWInputPort 2).query)
    (hk : ∀ o, IsOraclePPTOn ea ec fun a => low (lim a) (k a o)) :
    IsOraclePPTOn ea ec fun a => low (lim a) (qAGMWIdealParty (pi a) (px a) >>= k a) := by
  have := finite_authGMWBackR 2
  have := finite_authGMWOutput
  have hq : ComputableInPolyTime
      (fun a => (.inl (pi a, px a) : RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))) ea
      (authGMWIdealNetPort 2).query := by
    unfold authGMWIdealNetPort WordPort.sum authGMWPartyPort WordPort.party
    realize_ppt
  refine ((authGMWIdealNetPort 2).lowerWith_queryBind hlim hq
    fun r => hk (r.elim id fun _ => none)).congr fun a _ _ _ => ?_
  rw [qAGMWIdealParty_bind]

/-! ### Network handler branches -/

private abbrev SimCtx := PPTParam 2 × AGMWSimWordState

private noncomputable abbrev encSimCtx : SimCtx ↪ List Bool :=
  encProd (encPPTParam 2) encAGMWSimWordState

@[local fun_prop] private theorem computable_memC (C : Finset (Fin 2)) :
    ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2)) encBool :=
  .of_finite _

@[local fun_prop] private theorem computable_agmwWireVote :
    ComputableInPolyTime (fun p : Fin 2 × AuthGMWBackR 2 => agmwWireVote p.1 p.2)
      (encProd (encFinEnum (Fin 2)) (authGMWBackPort 2).reply) encBool := by
  have := finite_authGMWBackR 2
  exact .of_finite _

@[local fun_prop] private theorem computable_agmwOpenVote :
    ComputableInPolyTime (fun p : Fin 2 × AuthGMWBackR 2 => agmwOpenVote p.1 p.2)
      (encProd (encFinEnum (Fin 2)) (authGMWBackPort 2).reply) encBool := by
  have := finite_authGMWBackR 2
  exact .of_finite _

@[local fun_prop] private theorem computable_agmwOpenedBitOf :
    ComputableInPolyTime agmwOpenedBitOf (authGMWPartyPort 2).reply encBool := by
  have := finite_authGMWOutput
  exact .of_finite _

@[local fun_prop] private theorem computable_agmwSimStartWireBodyWord :
    ComputableInPolyTime (fun p : (Fin 2 × ℕ × AuthGMWWireOp 2) × AGMWSimWordState =>
        agmwSimStartWireBodyWord p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encFinEnum (Fin 2)) (encProd encNat (encAuthGMWWireOp 2)))
        encAGMWSimWordState) encAGMWSimWordState := by
  realize_ppt [agmwSimStartWireBodyWord]

@[local fun_prop] private theorem computable_agmwSimSendOpenStateWord :
    ComputableInPolyTime (fun p : (ℕ × Fin 2 × Bool) × AGMWSimWordState =>
        agmwSimSendOpenStateWord p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encNat (encProd (encFinEnum (Fin 2)) encBool)) encAGMWSimWordState)
      encAGMWSimWordState := by
  realize_ppt [agmwSimSendOpenStateWord]

@[local fun_prop] private theorem computable_agmwSimMaskedOpenWord :
    ComputableInPolyTime (fun p : (HComMulWordState × ℕ × Fin 2) × Bool =>
        agmwSimMaskedOpenWord p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encHComMulWordState (encProd encNat (encFinEnum (Fin 2)))) encBool)
      encBool := by
  realize_ppt [agmwSimMaskedOpenWord, HCom2WordState.bank]

private theorem oppt_simInitZero (C : Finset (Fin 2)) :
    IsOraclePPTOn (encProd encSimCtx (encFinEnum (Fin 2))) encAGMWSimWordState
      fun x : SimCtx × Fin 2 => low x.1.1.replyBound (pure (agmwSimInitZeroWord C x.2 x.1.2)) :=
  (authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt [agmwSimInitZeroWord])

private theorem oppt_simFinishAndShare {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    IsOraclePPTOn (encProd encSimCtx (encProd (encFinEnum (Fin 2)) encNat)) encAGMWSimWordState
      fun x : SimCtx × (Fin 2 × ℕ) => low x.1.1.replyBound
        (pure (agmwSimFinishAndShareWord (cap x.1.1.secParam) C x.2.1 x.2.2 x.1.2)) := by
  have _ := hcap
  exact (authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt [agmwSimFinishAndShareWord])

private theorem oppt_simStartWire {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    IsOraclePPTOn (encProd encSimCtx (encProd (encFinEnum (Fin 2))
        (encProd encNat (encAuthGMWWireOp 2)))) encAGMWSimWordState
      fun x : SimCtx × (Fin 2 × ℕ × AuthGMWWireOp 2) => low x.1.1.replyBound
        (agmwSimStartWireWord (cap x.1.1.secParam) C x.2.1 x.2.2.1 x.2.2.2 x.1.2) := by
  have _ := hcap
  exact (authGMWIdealNetPort 2).lowerWith_cond (by realize_ppt)
    (oppt_qBack (by realize_ppt) (by realize_ppt) fun _ =>
      (authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt))
    ((authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt))

private theorem oppt_simSubmitVote (C : Finset (Fin 2)) :
    IsOraclePPTOn (encProd encSimCtx (encProd encNat (encAuthGMWWireOp 2))) encUnit
      fun x : SimCtx × (ℕ × AuthGMWWireOp 2) => low x.1.1.replyBound
        (agmwSubmitCorruptVoteWord C x.1.2.hm x.2.1 x.2.2) := by
  unfold agmwSubmitCorruptVoteWord
  split_ifs
  · exact oppt_qParty (by realize_ppt) (by realize_ppt) (by realize_ppt) fun _ =>
      (authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt)
  · exact oppt_qParty (by realize_ppt) (by realize_ppt) (by realize_ppt) fun _ =>
      (authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt)
  · exact (authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt)

private theorem oppt_simFinalizeWire {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    IsOraclePPTOn (encProd encSimCtx (encProd encNat (encAuthGMWWireOp 2))) encAGMWSimWordState
      fun x : SimCtx × (ℕ × AuthGMWWireOp 2) => low x.1.1.replyBound
        (agmwSimFinalizeWireWord (cap x.1.1.secParam) C x.2.1 x.2.2 x.1.2) := by
  have _ := hcap
  exact (authGMWIdealNetPort 2).lowerWith_cond (by realize_ppt [agmwSimFinalizeOkWord])
    ((authGMWIdealNetPort 2).lowerWith_bind (oppt_simSubmitVote C)
      (oppt_qBack (by realize_ppt) (by realize_ppt) fun _ =>
        (authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt)))
    ((authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt))

private theorem oppt_simStartOpen {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    IsOraclePPTOn (encProd encSimCtx (encProd (encFinEnum (Fin 2))
        (encProd encNat (encFinEnum (Fin 2))))) encAGMWSimWordState
      fun x : SimCtx × (Fin 2 × ℕ × Fin 2) => low x.1.1.replyBound
        (agmwSimStartOpenWord (cap x.1.1.secParam) C x.2.1 x.2.2.1 x.2.2.2 x.1.2) := by
  have _ := hcap
  refine (authGMWIdealNetPort 2).lowerWith_cond (by realize_ppt) ?_
    ((authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt))
  exact oppt_qBack (by realize_ppt) (by realize_ppt) fun _ =>
    (authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt)

private theorem oppt_simSendOpen {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    IsOraclePPTOn (encProd encSimCtx (encProd encNat (encFinEnum (Fin 2)))) encAGMWSimWordState
      fun x : SimCtx × (ℕ × Fin 2) => low x.1.1.replyBound
        (agmwSimSendOpenWord (cap x.1.1.secParam) C x.2.1 x.2.2 x.1.2) := by
  have _ := hcap
  have hU : IsPPTOn (encProd encSimCtx (encProd encNat (encFinEnum (Fin 2)))) encBool
      fun _ => unifBool :=
    (isPPTOn_uniform_bool _).congr fun _ => by rw [ProbComp.eval_uniform, eval_unifBool]
  exact (authGMWIdealNetPort 2).lowerWith_cond (by realize_ppt)
    ((authGMWIdealNetPort 2).lowerWith_ite (by realize_ppt)
      (oppt_qParty (by realize_ppt) (by realize_ppt) (by realize_ppt) fun _ =>
        oppt_qBack (by realize_ppt) (by realize_ppt) fun _ =>
          oppt_qParty (by realize_ppt) (by realize_ppt) (by realize_ppt) fun _ =>
            (authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt))
      ((authGMWIdealNetPort 2).lowerWith_sampleBind hU
        ((authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt))))
    ((authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt))

private theorem oppt_simFinalizeOpen {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    IsOraclePPTOn (encProd encSimCtx (encProd encNat (encFinEnum (Fin 2)))) encAGMWSimWordState
      fun x : SimCtx × (ℕ × Fin 2) => low x.1.1.replyBound
        (agmwSimFinalizeOpenWord (cap x.1.1.secParam) C x.2.1 x.2.2 x.1.2) := by
  have _ := hcap
  exact (authGMWIdealNetPort 2).lowerWith_cond (by realize_ppt)
    ((authGMWIdealNetPort 2).lowerWith_bind (eb := encUnit)
      ((authGMWIdealNetPort 2).lowerWith_ite (by realize_ppt)
        (oppt_qParty (by realize_ppt) (by realize_ppt) (by realize_ppt) fun _ =>
          (authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt))
        ((authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt)))
      (oppt_qBack (by realize_ppt) (by realize_ppt) fun _ =>
        (authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt)))
    ((authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt))

private theorem oppt_simAbort (C : Finset (Fin 2)) :
    IsOraclePPTOn encSimCtx encAGMWSimWordState
      fun x : SimCtx => low x.1.replyBound (agmwSimAbortWord C x.2) := by
  unfold agmwSimAbortWord
  split_ifs
  · exact (authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt)
  · exact oppt_qBack (by realize_ppt) (by realize_ppt) fun _ =>
      (authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt)
  · exact (authGMWIdealNetPort 2).lowerWith_pure (by realize_ppt)

/-! ### Dispatch and per-activation certificate -/

private abbrev CtxQ := SimCtx × AGMWNetQ

private theorem isOraclePPTOn_agmwSimNetWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    IsOraclePPTOn (encProd encSimCtx agmwNetPort.query)
      encAGMWSimWordState fun x : CtxQ =>
        low x.1.1.replyBound (agmwSimNetWord (cap x.1.1.secParam) C x.2 x.1.2) := by
  let branch : Fin 8 → CtxQ → FunctionOracleComp Unit AGMWSimWordState
    | 0 => fun x => low x.1.1.replyBound (pure (agmwSimInitZeroWord C (agmwNetQArgs x.2).1 x.1.2))
    | 1 => fun x => low x.1.1.replyBound (agmwSimStartWireWord (cap x.1.1.secParam) C
        (agmwNetQArgs x.2).1 (agmwNetQArgs x.2).2.1 (agmwNetQArgs x.2).2.2.1 x.1.2)
    | 2 => fun x => low x.1.1.replyBound (pure (agmwSimFinishAndShareWord (cap x.1.1.secParam) C
        (agmwNetQArgs x.2).1 (agmwNetQArgs x.2).2.1 x.1.2))
    | 3 => fun x => low x.1.1.replyBound (agmwSimFinalizeWireWord (cap x.1.1.secParam) C
        (agmwNetQArgs x.2).2.1 (agmwNetQArgs x.2).2.2.1 x.1.2)
    | 4 => fun x => low x.1.1.replyBound (agmwSimStartOpenWord (cap x.1.1.secParam) C
        (agmwNetQArgs x.2).1 (agmwNetQArgs x.2).2.1 (agmwNetQArgs x.2).2.2.2 x.1.2)
    | 5 => fun x => low x.1.1.replyBound (agmwSimSendOpenWord (cap x.1.1.secParam) C
        (agmwNetQArgs x.2).2.1 (agmwNetQArgs x.2).2.2.2 x.1.2)
    | 6 => fun x => low x.1.1.replyBound (agmwSimFinalizeOpenWord (cap x.1.1.secParam) C
        (agmwNetQArgs x.2).2.1 (agmwNetQArgs x.2).2.2.2 x.1.2)
    | 7 => fun x => low x.1.1.replyBound (agmwSimAbortWord C x.1.2)
  refine (IsOraclePPTOn.finite_cases (computable_agmwNetQTag.comp (.snd _ _)) (branch := branch)
    fun choice => ?_).congr fun x _ _ _ => ?_
  · fin_cases choice <;> dsimp only [branch]
    · exact (oppt_simInitZero C).preprocess
        (prepare := fun x : CtxQ => (x.1, (agmwNetQArgs x.2).1)) (by realize_ppt)
    · exact (oppt_simStartWire hcap C).preprocess (prepare := fun x : CtxQ =>
        (x.1, (agmwNetQArgs x.2).1, (agmwNetQArgs x.2).2.1, (agmwNetQArgs x.2).2.2.1))
        (by realize_ppt)
    · exact (oppt_simFinishAndShare hcap C).preprocess (prepare := fun x : CtxQ =>
        (x.1, (agmwNetQArgs x.2).1, (agmwNetQArgs x.2).2.1)) (by realize_ppt)
    · exact (oppt_simFinalizeWire hcap C).preprocess (prepare := fun x : CtxQ =>
        (x.1, (agmwNetQArgs x.2).2.1, (agmwNetQArgs x.2).2.2.1)) (by realize_ppt)
    · exact (oppt_simStartOpen hcap C).preprocess (prepare := fun x : CtxQ =>
        (x.1, (agmwNetQArgs x.2).1, (agmwNetQArgs x.2).2.1, (agmwNetQArgs x.2).2.2.2))
        (by realize_ppt)
    · exact (oppt_simSendOpen hcap C).preprocess (prepare := fun x : CtxQ =>
        (x.1, (agmwNetQArgs x.2).2.1, (agmwNetQArgs x.2).2.2.2)) (by realize_ppt)
    · exact (oppt_simFinalizeOpen hcap C).preprocess (prepare := fun x : CtxQ =>
        (x.1, (agmwNetQArgs x.2).2.1, (agmwNetQArgs x.2).2.2.2)) (by realize_ppt)
    · exact (oppt_simAbort C).preprocess (prepare := fun x : CtxQ => x.1) (by realize_ppt)
  · rcases x with ⟨⟨p, st⟩, q⟩
    cases q <;> simp [branch, agmwSimNetWord, agmwNetQTag, agmwNetQArgs, encAGMWNetQ_elim,
      encAGMWNetQ_toSum]

private noncomputable abbrev encSimOut : AGMWRealR × AGMWSimWordState ↪ List Bool :=
  encProd agmwRealNetPort.reply encAGMWSimWordState

private theorem oppt_simStep {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    IsOraclePPTOn (encProd encSimCtx agmwRealNetPort.query) encSimOut
      fun z : SimCtx × AGMWRealQ =>
        low z.1.1.replyBound (((authGMW2SimWord cap z.1.1.secParam C).handle z.2).run z.1.2) := by
  have hBack := computable_agmwSimStepBackdoorWord
  have hIn := computable_hcomMulWord_stepInput
  have hInl : IsOraclePPTOn (encProd encSimCtx (authGMWPartyPort 2).query) encSimOut
      fun z : SimCtx × (Fin 2 × AuthGMWInput 2) =>
        low z.1.1.replyBound (pure ((.inl none : AGMWRealR), z.1.2)) :=
    (authGMWIdealNetPort 2).lowerWith_pure
      (by realize_ppt [encSimOut, agmwRealNetPort, WordPort.sum])
  have hNet : IsOraclePPTOn (encProd encSimCtx agmwNetPort.query) encSimOut
      fun z : SimCtx × AGMWNetQ => low z.1.1.replyBound
        (agmwSimNetWord (cap z.1.1.secParam) C z.2 z.1.2 >>= fun s' =>
          pure ((.inr (.inl .ack) : AGMWRealR), s')) :=
    (authGMWIdealNetPort 2).lowerWith_bind (isOraclePPTOn_agmwSimNetWord hcap C)
      ((authGMWIdealNetPort 2).lowerWith_pure
        (by realize_ppt [encSimOut, agmwRealNetPort, agmwCompNetPort, WordPort.sum]))
  have hSubIn' : IsOraclePPTOn (encProd encSimCtx hcomMulPartyPort.query) encSimOut
      fun z : SimCtx × (Fin 2 × HComMulInput) => low z.1.1.replyBound (pure
        (if z.2.1 ∈ C then
          ((.inr (.inr (.inl (z.1.2.hm.stepInput z.2.1 z.2.2).1)) : AGMWRealR),
            { z.1.2 with hm := (z.1.2.hm.stepInput z.2.1 z.2.2).2 })
        else ((.inr (.inr (.inl none)) : AGMWRealR), z.1.2))) :=
    (authGMWIdealNetPort 2).lowerWith_pure
      (by realize_ppt [encSimOut, agmwRealNetPort, agmwCompNetPort, WordPort.sum])
  have hSubBack' : IsOraclePPTOn (encProd encSimCtx hcomMulBackPort.query) encSimOut
      fun z : SimCtx × HComMulBackdoor => low z.1.1.replyBound (pure
        ((.inr (.inr (.inr (agmwSimStepBackdoorWord z.2 z.1.2.hm).1)) : AGMWRealR),
          { z.1.2 with hm := (agmwSimStepBackdoorWord z.2 z.1.2.hm).2 })) :=
    (authGMWIdealNetPort 2).lowerWith_pure
      (by realize_ppt [encSimOut, agmwRealNetPort, agmwCompNetPort, WordPort.sum])
  refine (IsOraclePPTOn.sumElimSnd hInl (IsOraclePPTOn.sumElimSnd hNet
    (IsOraclePPTOn.sumElimSnd hSubIn' hSubBack'))).of_eq fun ⟨⟨p, st⟩, q⟩ => ?_
  rcases q with ⟨i, x⟩ | nq | ⟨i, x⟩ | bq
  · rfl
  · simp only [authGMW2SimWord, StateT.run, map_eq_bind_pure_comp, Function.comp_def]
    rfl
  · refine congrArg (fun v => low p.replyBound (pure v)) ?_
    simp only [routedPure_inl]
    split_ifs <;> rfl
  · refine congrArg (fun v => low p.replyBound (pure v)) ?_
    simp only [routedPure_inr]

/-- One activation of `authGMW2SimWord cap`, lowered over `authGMWIdealNetPort 2` and decoding its
query and state through `agmwRealNetPort` and `agmwSimWordStateDecoder`, is uniform strict oracle
PPT whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem isOraclePPTOn_authGMW2SimWord_wordHandle {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits) fun x =>
      wordHandle (authGMW2SimWord cap) (WordInterface.net (authGMWIdealNetPort 2))
        (WordInterface.net agmwRealNetPort)
        (fun _ _ => WordCodec.ofDecoder agmwSimWordStateDecoder) x.1 x.2.1 x.2.2 := by
  let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hC : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.corrupted)
      eX (encFinite (Finset (Fin 2))) := by
    unfold eX encHandlerCall
    realize_ppt
  have harg : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      ((x.1, agmwSimWordStateDecoder.decode x.2.2),
        agmwRealNetPort.queryDecoder.decode x.2.1.2))
      eX (encProd encSimCtx agmwRealNetPort.query) := by
    have _ := agmwSimWordStateDecoder.computableInPolyTime
    have _ := agmwRealNetPort.queryDecoder.computableInPolyTime
    unfold eX encHandlerCall
    realize_ppt
  exact ((IsOraclePPTOn.finite_cases hC fun C => (oppt_simStep hcap C).preprocess
    harg).map ((ComputableInPolyTime.fst _ _).encoding_comp.prod
      (ComputableInPolyTime.snd _ _).encoding_comp)).congr
      fun _ _ _ _ => rfl

end Cslib.Crypto.Protocols.UC

end
