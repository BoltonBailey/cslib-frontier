/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.BothHonestState
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Both-Honest `fHComMul` Backdoor Steps for `authGMW2Protocol`

Proves the single-step kernel-intertwining predicate `AuthGMW2BH.StepOK` for every direct
`fHComMul` backdoor query (`HComMulBackdoor`) when neither party is corrupted (`0 ∉ C ∧ 1 ∉ C`),
in this library's call-bounded, static-corruption, pull-based UC port model (adapting
[Canetti2020], Section 4). The full both-honest execution equality, single-corrupt regimes
(`C = {0}`, `{1}`), full `Realizes`, and honest-run completeness are not proved in the library yet
and are tracked by #1212.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMW2BH.step_backdoor`: single-step kernel intertwining and
  invariant preservation for all `HComMulBackdoor` queries when `0 ∉ C ∧ 1 ∉ C`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMW2BH

open Cslib.Probability
open scoped AuthGMW2API

private theorem back_hcomAnd {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF))
    (q : HComAndBackdoor) :
    StepOK cap κ C (.inr (.inr (.inr (.inr (.hcomAnd q))))) (sS, sF) := by
  refine stepOK_back_det (fun ω => ?_) ?_
  · set f := coinAt ω
    let hm' : HComMulState := { sS.hm with hcomAnd := (sS.hm.hcomAnd.stepBackdoor q).2 }
    obtain ⟨hmul, hsb⟩ :=
      bhMul_slot_congr_hm (c := cap κ) (sS := sS) (hm' := hm') (iv := sF.inputVal)
      (f := f) (fun s _ _ => congrFun (HComAndState.stepBackdoor_opened sS.hm.hcomAnd q s) _)
      (fun _ => rfl)
    dsimp only [HComMulState.stepBackdoor, agmwSimStepBackdoor]
    congr 1
    change (_, _) = (_, mkHM (cap κ) { sS with hm := hm' } sF.inputVal f)
    cases q with
    | hcom hq =>
      obtain ⟨hr, hbk'⟩ :=
        ((mkHM_pubEq (cap κ) sS sF.inputVal f).bank_eq hq.sender).stepBackdoor hq.cmd
      refine Prod.ext (congrArg (HComMulBackR.hcomAnd ∘ Option.map HComOutput.toAnd) hr)
        (hm_ext rfl (fun k => ?_) rfl (fun m => by simp only [mkHM, hmul]; rfl))
      by_cases hk : k = hq.sender
      · subst hk
        dsimp only [agmwBank, HComAndState.stepBackdoor, HCom2State.stepBackdoor]
        rw [Function.update_self]
        refine (hbk'.trans (by
          simpa [hm', agmwBank, HComAndState.stepBackdoor, HCom2State.stepBackdoor] using
            ((mkHM_pubEq (cap κ) { sS with hm := hm' } sF.inputVal f).bank_eq
              hq.sender).symm)).eq_of_bits_eq
          (funext fun id => by
            rw [HComState.stepBackdoor_bits
              (agmwBank (mkHM (cap κ) sS sF.inputVal f) hq.sender) hq.cmd]
            simp only [mkHM_bits, mkHM_bits_raw, hsb,
              show (agmwBank hm' hq.sender).bits = (agmwBank sS.hm hq.sender).bits from
                HComAndState.stepBackdoor_bits sS.hm.hcomAnd (.hcom hq) hq.sender])
      · simp only [mkHM, hsb, agmwBank]
        simp only [hm', HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          Function.update_of_ne hk]
        rfl
    | queryAnd s d | abortAnd s d =>
      dsimp only [hm', HComAndState.stepBackdoor, mkHM, agmwBank]
      cases sS.hm.hcomAnd.andSlots s d <;> rfl
    | deliverAnd s d =>
      dsimp only [hm', HComAndState.stepBackdoor]
      simp only [mkHM_andSlots, mkHM_bank_aborted]
      by_cases ha : (!(sS.hm.hcomAnd.hcom.bank s).aborted) = true <;>
        simp only [ha, Bool.false_eq_true, ↓reduceIte]
      · cases sS.hm.hcomAnd.andSlots s d <;> rfl
  · exact { hI with
      hm_cap := fun k => (HComAndState.stepBackdoor_cap sS.hm.hcomAnd q k).trans (hI.hm_cap k)
      hm_bits_false := fun k id b hb =>
        hI.hm_bits_false k id b (HComAndState.stepBackdoor_bits sS.hm.hcomAnd q k ▸ hb)
      p_openLin := fun k w r => by
        simpa only [agmwSimStepBackdoor, agmwBank,
          HComAndState.stepBackdoor_opened sS.hm.hcomAnd q k] using hI.p_openLin k w r
      b_occ := fun k id => by
        simpa only [agmwSimStepBackdoor, agmwBank, slotOcc,
          HComAndState.stepBackdoor_bits sS.hm.hcomAnd q k] using hI.b_occ k id }

private theorem back_commitMulOut {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF))
    (mId : ℕ) (i : Fin 2) :
    StepOK cap κ C (.inr (.inr (.inr (.inr (.commitMulOut mId i))))) (sS, sF) := by
  by_cases hlt : mId < sS.hm.cap
  on_goal 1 =>
    by_cases hnab : (!(sS.hm.mulSlots mId).aborted i) = true
    on_goal 1 =>
      cases hr0 : (sS.hm.mulSlots mId).req 0 <;> cases hsh : (sS.hm.mulSlots mId).shares
      on_goal 4 =>
        rename_i sp uv
        cases hI.hm_shares_false mId uv hsh
        obtain ⟨hU, hV⟩ := mulReq_outSlot ((hI.m_req 0 mId).symm.trans hr0)
        have hid : (if i = 0 then sp.idU else sp.idV) = mulOutSlot mId := by
          split_ifs <;> assumption
        by_cases hnone : (agmwBank sS.hm i).bits (mulOutSlot mId) = none
        on_goal 1 =>
          let sl' := { sS.hm.mulSlots mId with
            outCommitted := Function.update (sS.hm.mulSlots mId).outCommitted i true }
          have hS : agmwSimStepBackdoor (.commitMulOut mId i) sS.hm =
              (.ack, (sS.hm.setMul mId sl').setBankBit i (mulOutSlot mId) false) := by
            simp [agmwSimStepBackdoor, sl', hlt, hnab, hr0, hsh, hid, hnone]
          refine stepOK_back_det (fun ω => ?_) ?_
          · set f := coinAt ω
            have hbit' : bhSlotBit (cap κ) { sS with hm := sS.hm.setMul mId sl' } sF.inputVal f i
                (mulOutSlot mId) = agmwPickShare i (bhMulShares (cap κ) sS sF.inputVal f mId) := by
              rw [(bhMul_slot_congr_hm (c := cap κ) (sS := sS) (hm' := sS.hm.setMul mId sl')
                (iv := sF.inputVal) (f := f) (fun _ _ _ => rfl)
                (fun m => by by_cases hm : m = mId <;> simp [hm, sl'])).2, bhSlotBit_mulOut]
            rw [hS]
            simp only [HComMulState.stepBackdoor, mkHM_cap, mkHM_req, mkHM_shares, mkHM_out,
              mkHM_deliv, mkHM_abort, mkHM_bits_raw, hlt, hnab, hr0, hsh, Option.isSome_some, hid,
              hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            congr 2
            rw [show (mkHM (cap κ) sS sF.inputVal f).setMul mId
                { sS.hm.mulSlots mId with
                  shares := some (bhMulShares (cap κ) sS sF.inputVal f mId)
                  outCommitted := Function.update (sS.hm.mulSlots mId).outCommitted i true } =
                mkHM (cap κ) { sS with hm := sS.hm.setMul mId sl' } sF.inputVal f from by
              simpa [sl', hsh] using mkHM_setMul_same_req (cap κ) sS sF.inputVal f mId sl' rfl]
            exact mkHM_setBankBit hbit'
          · rw [hS]
            have hms m : ((sS.hm.setMul mId sl').mulSlots m).req = (sS.hm.mulSlots m).req ∧
                ((sS.hm.setMul mId sl').mulSlots m).shares = (sS.hm.mulSlots m).shares ∧
                ((sS.hm.setMul mId sl').mulSlots m).delivered = (sS.hm.mulSlots m).delivered := by
              by_cases hm : m = mId <;> simp [hm, sl']
            exact { hI with
              hm_cap := fun k => by simpa using hI.hm_cap k
              hm_bits_false := bank_bits_false_set hI.hm_bits_false i _
              hm_shares_false := fun m uv hs => hI.hm_shares_false m uv ((hms m).2.1 ▸ hs)
              p_shCom_and := fun k w hs ha => by
                simpa only [agmwMulSlots_setBankBit, (hms _).2.2] using hI.p_shCom_and k w hs ha
              p_openSent := fun k w r ho =>
                let ⟨a, b, d⟩ := hI.p_openSent k w r ho
                ⟨a, b, (hms _).2.2.symm ▸ d⟩
              p_openLin := fun k w r => by simpa using hI.p_openLin k w r
              b_occ := fun k id => by
                rw [bank_bits_set_isSome, agmwBank_setMul, hI.b_occ]
                rcases slot_cases id with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨m, rfl⟩
                · simp [(mulOutSlot_ne_zero mId).symm]
                · simp [(mulOutSlot_ne_share mId w).symm]
                · simp [(mulOutSlot_ne_locAnd mId w).symm]
                · by_cases hm : m = mId <;> by_cases hk : k = i <;> simp [sl', hm, hk]
              m_req := fun k m => by
                simpa only [agmwMulSlots_setBankBit, (hms m).1] using hI.m_req k m
              m_shares_req := fun m hs => by
                simpa only [agmwMulSlots_setBankBit, (hms m).1] using
                  hI.m_shares_req m ((hms m).2.1 ▸ hs)
              m_out_shares := fun m k ho => by
                have := hI.m_out_shares m k
                by_cases hm : m = mId <;> simp_all [sl']
              m_deliv_out := fun m k hd => by
                have := hI.m_deliv_out m k ((hms m).2.2 ▸ hd)
                by_cases hm : m = mId <;> simp_all [sl', Function.update_apply] }
  all_goals
    exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, *])
      (fun _ => by simp [HComMulState.stepBackdoor, *])

private theorem back_deliverMul {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF))
    (hcor : sS.hm.corrupt = ∅) (mId : ℕ) (i : Fin 2) :
    StepOK cap κ C (.inr (.inr (.inr (.inr (.deliverMul mId i))))) (sS, sF) := by
  by_cases hlt : mId < sS.hm.cap
  on_goal 1 =>
    by_cases had : (!(sS.hm.mulSlots mId).aborted i && !(sS.hm.mulSlots mId).delivered i) = true
    on_goal 1 =>
      cases hr0 : (sS.hm.mulSlots mId).req 0 <;> cases hsh : (sS.hm.mulSlots mId).shares
      on_goal 4 =>
        rename_i sp uv
        cases hI.hm_shares_false mId uv hsh
        obtain ⟨hU, hV⟩ := mulReq_outSlot ((hI.m_req 0 mId).symm.trans hr0)
        by_cases ho : (sS.hm.mulSlots mId).outCommitted 0 = true ∧
            (sS.hm.mulSlots mId).outCommitted 1 = true
        · have hi k : ((agmwBank sS.hm k).bits (mulOutSlot mId)).isSome = true ∧
              (agmwBank sS.hm k).bits (mulOutSlot mId) = some false := by
            have := hI.b_mulOut k mId
            have := hI.hm_bits_false k (mulOutSlot mId)
            cases hb : (agmwBank sS.hm k).bits (mulOutSlot mId) <;> fin_cases k <;> grind
          let sl' := { sS.hm.mulSlots mId with
            delivered := Function.update (sS.hm.mulSlots mId).delivered i true }
          have hS : agmwSimStepBackdoor (.deliverMul mId i) sS.hm =
              (.ack, sS.hm.setMul mId sl') := by
            simp [agmwSimStepBackdoor, sl', hlt, had, hr0, hsh, hU, hV, ho.1, ho.2,
              (hi 0).2, (hi 1).2]
          refine stepOK_back_det (fun ω => ?_) (hS ▸ hI.of_setMul mId sl' rfl rfl
            (fun k hk => by grind [Function.update_apply])
            (hI.hm_shares_false mId) (hI.m_shares_req mId) (hI.m_out_shares mId) (fun _ _ => ho))
          rw [hS]
          simp only [HComMulState.stepBackdoor, mkHM_cap, mkHM_corrupt, mkHM_abort, mkHM_deliv,
            mkHM_req, mkHM_shares, mkHM_out, mkHM_bits_raw, hlt, had, hr0, hsh, Option.isSome_some,
            hU, hV, ho.1, ho.2, (hi 0).1, (hi 1).1, bhSlotBit_mulOut, agmwPickShare,
            Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, or_true, and_self, ↓reduceIte]
          congr 2
          simpa [sl', hsh] using
            mkHM_setMul_same_req (cap κ) sS sF.inputVal (coinAt ω) mId sl' rfl
        · exact stepOK_back_noop hI (by
              simp only [agmwSimStepBackdoor, hlt, had, hr0, hsh, hcor, Finset.notMem_empty,
                false_or, ↓reduceIte]
              rw [ite_eq_right fun ⟨a, b, _⟩ => ho ⟨a, b⟩])
            (fun _ => by
              simp only [HComMulState.stepBackdoor, mkHM_cap, mkHM_corrupt, mkHM_abort, mkHM_deliv,
                mkHM_req, mkHM_shares, mkHM_out, hlt, had, hr0, hsh, Option.isSome_some, hcor,
                Finset.notMem_empty, false_or, ↓reduceIte]
              rw [ite_eq_right fun ⟨a, b, _⟩ => ho ⟨a, b⟩])
  all_goals
    exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, *])
      (fun _ => by simp [HComMulState.stepBackdoor, *])

private theorem mkHM_canComputeMul (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (mId : ℕ) :
    (mkHM c sS iv f).canComputeMul ((mkHM c sS iv f).mulSlots mId) =
      sS.hm.canComputeMul (sS.hm.mulSlots mId) :=
  HComMulState.canComputeMul_congr (mkHM_corrupt c sS iv f) (mkHM_abort c sS iv f mId)

private theorem back_computeMul_fire {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF))
    (hcor : sS.hm.corrupt = ∅) {mId : ℕ} (cs : Bool) {sp : MulSpec} {aS bS : Bool}
    (hlt : mId < sS.hm.cap) (hsh : (sS.hm.mulSlots mId).shares = none)
    (hcan : sS.hm.canComputeMul (sS.hm.mulSlots mId) = true)
    (hr0 : (sS.hm.mulSlots mId).req 0 = some sp) (hr1 : (sS.hm.mulSlots mId).req 1 = some sp)
    (haS : (agmwBank sS.hm 0).bits sp.idA = some aS)
    (hbS : (agmwBank sS.hm 1).bits sp.idB = some bS) :
    StepOK cap κ C (.inr (.inr (.inr (.inr (.computeMul mId cs))))) (sS, sF) := by
  have hmLt : mId < 6 * cap κ + 1 := (hI.hm_cap 0) ▸ hlt
  let sl' := { sS.hm.mulSlots mId with shares := some (false, false) }
  have hprod f : bhMulShares (cap κ) sS sF.inputVal f mId =
      (f mId, f mId ^^ (bhSlotBit (cap κ) sS sF.inputVal f 0 sp.idA &&
        bhSlotBit (cap κ) sS sF.inputVal f 1 sp.idB)) := by
    by_cases hcr : mId % 4 = 0 ∨ mId % 4 = 1
    · obtain ⟨a, b, ha, hb, hra, hrb⟩ := hI.req0_cross_deps hcr hr0
      simp [bhMulShares_cross (cap κ) sS sF.inputVal f hcr hr0 ha hb, ha, hb,
        hI.share_of_ready f 0 hra, hI.share_of_ready f 1 hrb, agmwPickShare]
    · rcases mul_cases mId with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, r, rfl⟩ <;> try grind
      have h0' := hr0 ▸ hI.m_req_pad 0 w r
      split_ifs at h0'
      cases h0'
      have hnsent : (sS.party (1 - r)).openSent w r = false := Bool.eq_false_iff.mpr fun ho => by
        have := hI.m_out_shares _ 0 (hI.m_deliv_out _ _ (hI.p_openSent (1 - r) w r ho).2.2).1
        grind
      simp [agmwSpecPad, bhPad, hnsent]
  refine stepOK_coin_sample (sI' := ({ sS with hm := sS.hm.setMul mId sl' }, sF))
    (r := .inr (.inr (.inr .ack))) ⟨mId, hmLt⟩
    ((closeEval_authGMW2Ideal_subNet cap κ C (.inr (.computeMul mId cs)) sS sF).trans (by
      simp only [routedPure_inr, agmwSimStepBackdoor, hlt, hsh, hcan, Option.isNone_none,
        Bool.and_self, hr0, hr1, haS, hbS, hcor, ↓reduceIte, sl']
      rfl))
    (fun ω => (closeEval_authGMW2Real_subNet_inr cap κ C (.computeMul mId cs) _ _).trans ?_)
    (hI.of_setMul mId sl' rfl rfl (fun _ h => h) (fun _ h => by simpa [sl'] using h.symm)
      (fun _ => ⟨sp, hr0, hr1⟩) (fun _ _ => rfl) (hI.m_deliv_out mId))
  set f := coinAt ω
  simp only [HComMulState.stepBackdoor, mkHM_cap, mkHM_shares, mkHM_req, mkHM_out, mkHM_deliv,
    mkHM_abort, mkHM_bits_raw, mkHM_corrupt, mkHM_canComputeMul, hlt, hsh, hcan,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isNone_none, Bool.and_self,
    hr0, hr1, haS, hbS, Option.isSome_some, hcor, eval_unifBool, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun u => ?_)
  set f' := coinAt (Function.update ω ⟨mId, hmLt⟩ u)
  obtain ⟨hpt_eq, hhm_eq⟩ := Prod.mk.inj
    (show (mkParty (cap κ) sS.party sF f', mkHM (cap κ) sS sF.inputVal f') =
      (mkParty (cap κ) sS.party sF f, mkHM (cap κ) sS sF.inputVal f) from
        hI.mkReal_update_unused ω hmLt u hsh)
  dsimp only [mkReal]
  rw [← hpt_eq, ← hhm_eq, ← show bhMulShares (cap κ) sS sF.inputVal f' mId =
      (u, u ^^ (bhSlotBit (cap κ) sS sF.inputVal f 0 sp.idA &&
        bhSlotBit (cap κ) sS sF.inputVal f 1 sp.idB)) by
      have ha_eq : bhSlotBit (cap κ) sS sF.inputVal f' 0 sp.idA =
          bhSlotBit (cap κ) sS sF.inputVal f 0 sp.idA := by
        simpa [mkHM_bits, haS] using congrArg (fun x => (agmwBank x 0).bits sp.idA) hhm_eq
      have hb_eq : bhSlotBit (cap κ) sS sF.inputVal f' 1 sp.idB =
          bhSlotBit (cap κ) sS sF.inputVal f 1 sp.idB := by
        simpa [mkHM_bits, hbS] using congrArg (fun x => (agmwBank x 1).bits sp.idB) hhm_eq
      simp [hprod f', ha_eq, hb_eq, f']]
  congr 3
  exact mkHM_setMul_same_req (cap κ) sS sF.inputVal f' mId sl' rfl

/-- Single-step kernel intertwining and invariant preservation for all direct `fHComMul` backdoor
queries when both parties are honest (`0 ∉ C ∧ 1 ∉ C`). -/
theorem step_backdoor {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hI : Inv (cap κ) C (sS, sF)) (bq : HComMulBackdoor) :
    StepOK cap κ C (.inr (.inr (.inr (.inr bq)))) (sS, sF) := by
  have hcor : sS.hm.corrupt = ∅ := hI.hm_corrupt.trans
    (Finset.eq_empty_iff_forall_notMem.mpr fun k => by fin_cases k <;> assumption)
  cases bq with
  | hcomAnd q => exact back_hcomAnd hI q
  | queryMul mId =>
    refine stepOK_back_det (fun ω => ?_) (by dsimp only [agmwSimStepBackdoor]; split <;> exact hI)
    by_cases hlt : mId < sS.hm.cap <;>
      simp only [HComMulState.stepBackdoor, agmwSimStepBackdoor, mkHM_cap, mkHM_req, mkHM_deliv,
        mkHM_abort, hlt, (mkHM_pubEq (cap κ) sS sF.inputVal (coinAt ω)).mul_isSome mId, ↓reduceIte]
  | abortMul mId i =>
    by_cases hlt : mId < sS.hm.cap
    on_goal 1 =>
      by_cases hr : ((sS.hm.mulSlots mId).req i).isSome = true
      on_goal 1 =>
        by_cases hd : (!(sS.hm.mulSlots mId).delivered i) = true
        on_goal 1 =>
          refine stepOK_back_det (fun ω => ?_)
            (by simp only [agmwSimStepBackdoor, HComMulState.abortMulSlot, hlt, hr, hd,
                  Bool.and_self, ↓reduceIte]
                exact hI.of_setMul mId _ rfl rfl (fun _ h => h) (hI.hm_shares_false mId)
                  (hI.m_shares_req mId) (hI.m_out_shares mId) (hI.m_deliv_out mId))
          simp only [HComMulState.stepBackdoor, agmwSimStepBackdoor, HComMulState.abortMulSlot,
            mkHM_cap, mkHM_req, mkHM_deliv, hlt, hr, hd, Bool.and_self, ↓reduceIte]
          congr 2
          exact mkHM_setMul_same_req (cap κ) sS sF.inputVal (coinAt ω) mId
            { sS.hm.mulSlots mId with
              aborted := Function.update (sS.hm.mulSlots mId).aborted i true } rfl
    all_goals
      exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, HComMulState.abortMulSlot, *])
        (fun _ => by simp [HComMulState.stepBackdoor, HComMulState.abortMulSlot, *])
  | commitMulOut mId i => exact back_commitMulOut hI mId i
  | deliverMul mId i => exact back_deliverMul hI hcor mId i
  | computeMul mId cs =>
    have hmkCan (f) := mkHM_canComputeMul (cap κ) sS sF.inputVal f mId
    by_cases hlt : mId < sS.hm.cap
    on_goal 1 =>
      by_cases hcan : sS.hm.canComputeMul (sS.hm.mulSlots mId) = true
      on_goal 1 =>
        cases hsh : (sS.hm.mulSlots mId).shares <;> cases hr0 : (sS.hm.mulSlots mId).req 0 <;>
          cases hr1 : (sS.hm.mulSlots mId).req 1
        on_goal 4 =>
          rename_i sp0 sp1
          by_cases hsp : sp0 = sp1
          on_goal 1 =>
            subst hsp
            cases haS : (agmwBank sS.hm 0).bits sp0.idA <;>
              cases hbS : (agmwBank sS.hm 1).bits sp0.idB
            on_goal 4 => exact back_computeMul_fire hI hcor cs hlt hsh hcan hr0 hr1 haS hbS
    all_goals
      exact stepOK_back_noop hI (by simp [agmwSimStepBackdoor, *])
        (fun _ => by simp [HComMulState.stepBackdoor, *])

end Cslib.Crypto.Protocols.UC.AuthGMW2BH
