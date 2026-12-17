/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSim
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt1Mid
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt1Chal2
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Tactic.UpdateSimp

/-!
# Corrupt-Party-`1` Beaver Steps and Main Security Bound (`hComMulProtocol`)

Completes the `0 ∉ C ∧ 1 ∈ C` simulation proof by establishing `C1Step` for `verifyChal2`,
`openD`, `commitU`, `finish0`, and `abortParty _ 0`, and combines all transitions into
`closeTo_exec_hComMul_corrupt1` with concrete statistical error
`(cap κ : ℝ≥0∞) * (κ + 1 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ (κ + 1)`.

## Main results

* `Cslib.Crypto.Protocols.UC.closeTo_exec_hComMul_corrupt1`: statistical closeness of
  `hComMulProtocol cap` and `fHComMul cap` (with `hComMulSim cap`) for `0 ∉ C ∧ 1 ∈ C`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### Shared `queryOpen`, `setOpened`, and abort helpers -/

private theorem c1_queryOpen_cases (h : HComAndState) (ids : List ℕ) :
    (h.stepInput 0 (.queryOpen ids)).1 = none ∨
    (h.stepInput 0 (.queryOpen ids)).1 = some .aborted ∨
    ∃ v, (h.stepInput 0 (.queryOpen ids)).1 = some (.openedLin ids v) := by
  dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver]
  split_ifs
  · cases (h.hcom.bank (1 - 0)).opened ids with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr ⟨v, rfl⟩)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

private theorem c1_realOuter_queryOpen_aux {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {hS hF : HComAndState} (h0 : (0 : Fin 2) ∉ C)
    (hInvH : SplitHComInv (cap κ) (cap κ + cap κ * mulSlotStride κ) C hS hF)
    {ids : List ℕ} (hnu : ids.all (· < cap κ) = false) (aux : Fin 2 → ℕ → Bool)
    (ot : MulOTSID → FixedLenOTState)
    (k : Option HComAndOutput → ProbOracleComp MulPartySpec (MulNetR × HComMulHybridState)) :
    realOuterEval cap κ C (qHComAnd 0 (.queryOpen ids) >>= k)
        (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C hS hF aux, ot) =
      realOuterEval cap κ C (k (hS.stepInput 0 (.queryOpen ids)).1)
        (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C hS hF aux, ot) := by
  rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _)]
  dsimp only
  rw [(hcomAnd_stepInput_snd_query 0 _).2.1, splitHCom_queryOpen_aux hInvH aux 0 hnu]

private theorem c1_eff_eq_of_R_snd {c κ : ℕ} {sS' sS : HComMulSimState} {sF : HComMulState}
    {ω' ω : C1CoinSpace c κ}
    (hcd1 : sS'.chal1Data = sS.chal1Data) (hcd2 : sS'.chal2Data = sS.chal2Data)
    (hdel : ∀ m k, c1OTDeliv sS' m k = c1OTDeliv sS m k)
    (hR : ∀ m, c1EffR c κ sS' sF ω' m = c1EffR c κ sS sF ω m)
    (hsnd : ∀ m : Fin c, (ω' m).2 = (ω m).2) :
    c1Eff c κ sS' sF ω' = c1Eff c κ sS sF ω := by
  have hMR : ∀ m k t, c1EffMR c κ sS' sF ω' m k t = c1EffMR c κ sS sF ω m k t := fun m k t => by
    dsimp only [c1EffMR, c1LensR1, c1LensR2, c1LensSub, StateLens.comp, StateLens.funUpdate,
      StateLens.fst, StateLens.snd]
    simp only [hcd1, hcd2, hR m, hsnd]
  have hU0 : ∀ m k, c1EffU0 c κ sS' sF ω' m k = c1EffU0 c κ sS sF ω m k := fun m k => by
    dsimp only [c1EffU0, c1LensU0, c1LensSub, StateLens.comp, StateLens.funUpdate, StateLens.snd]
    simp only [hdel m k, hR m, hsnd]
  ext m k t
  · exact hR m
  · exact hMR m k t
  · cases t with
    | zero => exact hU0 m k
    | succ t =>
      dsimp only [c1Eff, c1EffMU, c1LensU1, c1LensU2, c1LensSub, StateLens.comp,
        StateLens.funUpdate, StateLens.fst, StateLens.snd]
      simp only [hcd1, hcd2, hdel m k, hU0 m k, hMR m k t, hsnd]
  · rfl
  · rfl

private theorem c1_inv_setOpened0 {c κ mId : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF sF' : HComMulState} {p0' : MulP0State}
    {ids : List ℕ} {val : Bool}
    (hInv : C1Inv c κ C (sS, sF)) (hcor : sF'.corrupt = C)
    (hH' : SplitHComInv c (c + c * mulSlotStride κ) C (sS.hcom.setOpened 0 ids val) sF'.hcomAnd)
    (hb0F : OptExt (sF.hcomAnd.hcom.bank 0).bits (sF'.hcomAnd.hcom.bank 0).bits)
    (hreqEq : p0'.req = sS.hyb.p0.req)
    (hrbEq : p0'.rBit = sS.hyb.p0.rBit)
    (hodEq : p0'.otData = sS.hyb.p0.otData)
    (hothP0 : ∀ m, m ≠ mId → P0SameAt sS
      { sS with hyb := { sS.hyb with p0 := p0' }, hcom := sS.hcom.setOpened 0 ids val } m)
    (hothSl : ∀ m, m ≠ mId → sF'.mulSlots m = sF.mulSlots m)
    (hself : (sS.hcom.setOpened 0 ids val).hcom.bank 1 = sS.hcom.hcom.bank 1 →
      C1SessInv c κ { sS with hcom := sS.hcom.setOpened 0 ids val }
        { sF with hcomAnd := sF'.hcomAnd } mId →
      C1SessInv c κ { sS with
        hyb := { sS.hyb with p0 := p0' }
        hcom := sS.hcom.setOpened 0 ids val } sF' mId) :
    C1Inv c κ C ({ sS with
      hyb := { sS.hyb with p0 := p0' }
      hcom := sS.hcom.setOpened 0 ids val }, sF') := by
  have hb0 : ((sS.hcom.setOpened 0 ids val).hcom.bank 0).bits = (sS.hcom.hcom.bank 0).bits := by
    simp [setOpened_bank_self]
  have hb1 : (sS.hcom.setOpened 0 ids val).hcom.bank 1 = sS.hcom.hcom.bank 1 :=
    setOpened_bank_other sS.hcom 0 _ _
  refine ⟨hcor, hH', ⟨hInv.ot.msgLen, fun s hs => by
      dsimp only at hs ⊢
      rw [hreqEq, hodEq]
      exact hInv.ot.sendImp s hs, hInv.ot.delivImp⟩,
    fun id hge hid => by
      dsimp only at hid ⊢
      rw [hrbEq, hodEq]
      exact hInv.bank0Supp id hge (hb0 ▸ hid),
    fun m => ?_⟩
  by_cases hmm : m = mId
  · subst hmm
    exact hself hb1 ((hInv.sess m).frame
      (sS' := { sS with hcom := sS.hcom.setOpened 0 ids val })
      (sF' := { sF with hcomAnd := sF'.hcomAnd })
      {} rfl (fun _ => rfl)
      (hb0 ▸ OptExt.refl _) (hb1 ▸ OptExt.refl _) hb0F)
  · exact (hInv.sess m).frame (hothP0 m hmm) (hothSl m hmm)
      (fun k => by simp only [c1OTDeliv, hreqEq])
      (hb0 ▸ OptExt.refl _) (hb1 ▸ OptExt.refl _) hb0F

private theorem c1_simEval_abortMul_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {mId : ℕ} {sS sS' : HComMulSimState} {sF : HComMulState}
    (hInv : C1Inv (cap κ) κ C (sS, sF)) (hm : mId < cap κ)
    (hdF : (sF.mulSlots mId).delivered 0 = false) :
    simEval cap κ C simOutTag
        (qIdealBack (.abortMul mId 0) >>= fun _ => pure (.ack, sS')) sF =
      PMF.pure (.inr (.inl .ack), (sS', sF.markAbort mId 0)) := by
  rw [simEval_qIdealBack_bind simOutTag,
    stepBackdoor_abortMul_eq (by
      have hc : sF.cap = cap κ := hInv.hcom.capF 0
      exact hc.symm ▸ hm) hdF]
  simp only [ProbComp.eval_pure, PMF.pure_bind, simEval_pure]

private theorem c1_simEval_outer_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : MulNetQ} {sS sS' : HComMulSimState} {sF : HComMulState}
    (hsim : hComMulSimNetP0 (cap κ) κ C q sS = pure (.ack, sS'))
    (hprog : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS =
      simOutTag <$> hComMulSimNetP0 (cap κ) κ C q sS := by rfl) :
    Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inr (.outer q)))).run (sS, sF)) =
    PMF.pure (.inr (.inl .ack), (sS', sF)) := by
  erw [closeEval_sim_outer cap κ C _ sS sF hprog, hsim]
  exact simEval_pure simOutTag _ _

private theorem c1_step_noop_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (q : MulNetQ) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hsim : hComMulSimNetP0 (cap κ) κ C q sS = pure (.ack, sS))
    (hreal : ∀ ω,
      let rs := mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)
      hComMulNetHandle (cap κ) κ C q rs.1 = pure (.ack, rs.1))
    (hprog : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS =
      simOutTag <$> hComMulSimNetP0 (cap κ) κ C q sS := by rfl) :
    C1Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  refine c1Step_noop (r := .inr (.inl .ack)) hInv (c1_simEval_outer_pure hsim hprog) fun ω => ?_
  erw [closeEval_real_outer, hreal ω]
  exact realOuterEval_pure _ _ _

private theorem c1_step_p0_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) {mId : ℕ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hm : mId < cap κ) (hdF : (sF.mulSlots mId).delivered 0 = false)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inr (.outer q)))).run (sS, sF)) =
      simEval cap κ C simOutTag
        (qIdealBack (.abortMul mId 0) >>= fun _ => pure (.ack, { sS with hyb := { sS.hyb with
          p0 := { sS.hyb.p0 with
            aborted := Function.update sS.hyb.p0.aborted mId true } } })) sF)
    (hreal : ∀ ω,
      Machine.closeEval (((hComMulRealEager cap κ C).handle (.inr (.inr (.outer q)))).run
        (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω))) =
      PMF.pure (.inr (.inl .ack),
        (⟨{ mkP0 κ sS.hyb.p0 sF (c1Eff (cap κ) κ sS sF ω) with
            aborted := Function.update sS.hyb.p0.aborted mId true }, sS.hyb.p1⟩,
         (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
            ((c1Eff (cap κ) κ sS sF ω).aux (cap κ) κ),
          splitOT κ C sS.ot (c1Eff (cap κ) κ sS sF ω))))) :
    C1Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  refine c1Step_det (r := .inr (.inl .ack))
    (s' := ({ sS with hyb := { sS.hyb with p0 :=
      { sS.hyb.p0 with aborted := Function.update sS.hyb.p0.aborted mId true } } },
      sF.markAbort mId 0)) ?_ (fun ω => ?_) (hInv.abort0 mId) le_rfl
  · erw [hsim]
    exact c1_simEval_abortMul_pure hInv hm hdF
  · dsimp only
    rw [hreal ω]
    have hab' := c1_mkReal_abort0 (c := cap κ) (κ := κ) h0 h1 sS sF mId (c1Eff (cap κ) κ sS sF ω)
    simp only [mkRealState, h0, h1, ↓reduceIte, mkP0] at hab' ⊢
    exact congrArg PMF.pure (Prod.ext rfl hab'.symm)

/-! ### Action 5: `verifyChal2` -/

private theorem c1_verifyChal2_realEval {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) {mId j : ℕ}
    {sS : HComMulSimState} {sF : HComMulState}
    (hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p0.sessOk mId j).isNone && !sS.hyb.p0.aborted mId) = true)
    {rSim : Bool} (hrb : sS.hyb.p0.rBit mId = some rSim)
    {odSim : List Bool × List Bool} (hod : sS.hyb.p0.otData mId j = some odSim)
    {es ys as : List Bool} (hc2S : sS.hyb.p0.chal2 mId j = some es)
    (ω : C1CoinSpace (cap κ) κ)
    (hvb : verifyB2Pure (cap κ) κ mId j
        ((c1Eff (cap κ) κ sS sF ω).r mId) ((c1Eff (cap κ) κ sS sF ω).rList κ mId j)
        ((c1Eff (cap κ) κ sS sF ω).uList κ mId j) es (mulCheckReps κ)
        (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
          ((c1Eff (cap κ) κ sS sF ω).aux (cap κ) κ)) =
      verifyB2SimPure (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom) :
    Machine.closeEval
      (((hComMulRealEager cap κ C).handle
        (.inr (.inr (.outer (.verifyChal2 mId j))))).run
          (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω))) =
    let rs := mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)
    let p0' := match verifyB2SimPure (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom with
      | .waiting => rs.1.p0
      | .passed _ => { rs.1.p0 with
          sessOk := Function.update rs.1.p0.sessOk mId
            (Function.update (rs.1.p0.sessOk mId) j (some true)) }
      | .failed => { rs.1.p0 with
          sessOk := Function.update rs.1.p0.sessOk mId
            (Function.update (rs.1.p0.sessOk mId) j (some false))
          aborted := Function.update rs.1.p0.aborted mId true }
    PMF.pure (.inr (.inl .ack), (⟨p0', rs.1.p1⟩, rs.2)) := by
  erw [closeEval_real_outer]
  simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
    hg, hrb, hod, hc2S, Option.map_some]
  rw [realOuterEval_bind_of_pure (runFrom_eager_verifyB2 h0 _ _ _ _ _ _ _ _ _ _)]
  dsimp only
  rw [hvb]
  cases verifyB2SimPure (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom <;>
    exact realOuterEval_pure _ _ _

private theorem c1_step_verifyChal2 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.verifyChal2 mId j)))) (sS, sF) := by
  let K := mulCheckReps κ
  by_cases hg : (decide (mId < cap κ) && decide (j < K) && (sS.hyb.p0.sessOk mId j).isNone &&
      !sS.hyb.p0.aborted mId) = true
  · have ⟨⟨⟨hm, hj⟩, hokN⟩, _⟩ : ((mId < cap κ ∧ j < K) ∧ sS.hyb.p0.sessOk mId j = none) ∧
        sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
    cases hcd2 : sS.chal2Data mId j with
    | none =>
      have hc2N : sS.hyb.p0.chal2 mId j = none := by
        rw [hs.chal2Eq j, hcd2]
        rfl
      exact c1_step_noop_pure _ hInv
        (by simp only [hComMulSimNetP0, h0, hg, hcd2, ↓reduceIte, K])
        fun ω => by
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0, hg, hc2N, K]
          cases sS.hyb.p0.rBit mId <;> cases sS.hyb.p0.otData mId j <;> rfl
    | some d =>
      rcases d with ⟨es, ys, as⟩
      have hc2S : sS.hyb.p0.chal2 mId j = some es := by
        rw [hs.chal2Eq j, hcd2]
        rfl
      obtain ⟨hodS, _, _, _, hgood⟩ := hs.chal2Imp j es ys as hcd2
      rcases Option.isSome_iff_exists.mp hodS with ⟨odSim, hod⟩
      rcases Option.isSome_iff_exists.mp (hs.otDataImp j hodS).2.1 with ⟨rSim, hrb⟩
      have hvbEq : ∀ ω,
          let ef := c1Eff (cap κ) κ sS sF ω
          verifyB2Pure (cap κ) κ mId j (ef.r mId) (ef.rList κ mId j) (ef.uList κ mId j) es K
            (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
              (ef.aux (cap κ) κ)) =
          verifyB2SimPure (cap κ) κ mId j es ys as K sS.hcom := fun ω => by
        dsimp only
        set ef := c1Eff (cap κ) κ sS sF ω
        rw [verifyB2Pure_eq_verifyB2SimPure (ys := ys) (as := as)
          (fun t ht => by
            rw [ef.rList_getD κ mId j (by
              dsimp [K] at ht
              omega)]
            have hnl : ¬ mulCheckReps κ + t < mulCheckReps κ := by omega
            simp only [ef, c1Eff, c1EffMR, hm, hj, hnl, Nat.add_sub_cancel_left,
              show t < mulCheckReps κ from ht, ↓reduceDIte, hcd2, K]
            cases ys.getD t false <;>
              cases (es.getD t false && c1EffR (cap κ) κ sS sF ω mId) <;> rfl)
          (fun t ht => by
            rw [ef.uList_getD κ mId j (by
              dsimp [mulOTLen, K] at ht ⊢
              omega),
              ef.uList_getD κ mId j (by simp [mulOTLen])]
            have hnl : ¬ mulCheckReps κ + t < mulCheckReps κ := by omega
            simp only [ef, c1Eff, c1EffMU, hm, hj, hnl, Nat.add_sub_cancel_left,
              show t < mulCheckReps κ from ht, ↓reduceDIte, hcd2, K]
            cases as.getD t false <;>
              cases (es.getD t false && c1EffU0 (cap κ) κ sS sF ω mId j) <;> rfl)]
        exact splitHCom_verifyB2Sim_aux hInv.hcom _ κ mId j es ys as K
      cases hres : verifyB2SimPure (cap κ) κ mId j es ys as K sS.hcom with
      | waiting =>
        exact c1Step_noop (r := .inr (.inl .ack)) hInv
          (c1_simEval_outer_pure (by
            simp only [hComMulSimNetP0, h0, hg, hcd2, hres, ↓reduceIte, K]))
          fun ω => by
            rw [c1_verifyChal2_realEval h0 h1 hg hrb hod hc2S ω (hvbEq ω)]
            dsimp only
            rw [hres]
            rfl
      | passed _ =>
        have hmatchOT : ∃ c' vs, c1OTDeliv sS mId j = some (c', vs) ∧
            c' = c1BitC (cap κ) κ sS.hcom mId j ∧
            vs.getD 0 false = c1BitV (cap κ) κ sS.hcom mId j 0 := by
          rcases hgood with ⟨t, ht, hne⟩ | hR
          · exfalso
            apply hne
            have ho := verifyB2SimPure_passed_imp hres t ht
            have hx := (hInv.hcom.corruptOpenSound 1 h1 _ _ ho).2
            rw [xorBits_linB2] at hx
            exact hx.symm
          · exact hR
        let sS' := { sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with
          sessOk := Function.update sS.hyb.p0.sessOk mId
            (Function.update (sS.hyb.p0.sessOk mId) j (some true)) } } }
        refine c1Step_det (s' := (sS', sF)) (r := .inr (.inl .ack))
          (c1_simEval_outer_pure (by
            simp only [hComMulSimNetP0, h0, hg, hcd2, hres, ↓reduceIte, K]
            rfl))
          (fun ω => by
            rw [c1_verifyChal2_realEval h0 h1 hg hrb hod hc2S ω (hvbEq ω)]
            dsimp only
            rw [hres]
            simp only [mkRealState, h0, h1, ↓reduceIte]
            rfl) ?_ le_rfl
        · refine ⟨hInv.corruptEq, hInv.hcom, ⟨hInv.ot.msgLen, hInv.ot.sendImp, hInv.ot.delivImp⟩,
            hInv.bank0Supp, fun m => ?_⟩
          by_cases hmm : m = mId
          · subst hmm
            exact { hs with
              sessOkImp := fun k hk => by
                simp only [sS', Function.update_self] at hk
                by_cases hkj : k = j
                · subst hkj
                  exact ⟨by simp [sS', hcd2], hmatchOT⟩
                · rw [Function.update_of_ne hkj] at hk
                  exact hs.sessOkImp k hk
              beaverDImp := fun d hd => by
                have := (allNat_eq_true_iff _ _).mp (hs.beaverDImp d hd).1 j hj
                simp [hokN] at this }
          · exact (hInv.sess m).frame
              ⟨rfl, rfl, rfl, rfl, rfl, Function.update_of_ne hmm _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩
              rfl (fun _ => rfl) (OptExt.refl _) (OptExt.refl _) (OptExt.refl _)
      | failed =>
        have hdF := hs.deliv_false_of_sessOk_none hj hokN
        let sS' := { sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with
          sessOk := Function.update sS.hyb.p0.sessOk mId
            (Function.update (sS.hyb.p0.sessOk mId) j (some false))
          aborted := Function.update sS.hyb.p0.aborted mId true } } }
        refine c1Step_det (s' := (sS', sF.markAbort mId 0)) (r := .inr (.inl .ack))
          ?_ (fun ω => ?_) ?_ le_rfl
        · erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
          simp only [hComMulSimNetP0, h0, hg, hcd2, hres, ↓reduceIte, K]
          exact c1_simEval_abortMul_pure hInv hm hdF
        · rw [c1_verifyChal2_realEval h0 h1 hg hrb hod hc2S ω (hvbEq ω)]
          dsimp only
          rw [hres]
          have hab' := c1_mkReal_abort0 (c := cap κ) (κ := κ) h0 h1
            { sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with
                sessOk := Function.update sS.hyb.p0.sessOk mId
                  (Function.update (sS.hyb.p0.sessOk mId) j (some false)) } } }
            sF mId (c1Eff (cap κ) κ sS sF ω)
          simp only [mkRealState, h0, h1, ↓reduceIte, mkP0] at hab' ⊢
          exact congrArg PMF.pure (Prod.ext rfl hab'.symm)
        · have hAb := hInv.abort0 mId
          refine ⟨hAb.corruptEq, hAb.hcom, ⟨hInv.ot.msgLen, hInv.ot.sendImp, hInv.ot.delivImp⟩,
            hInv.bank0Supp, fun m => ?_⟩
          by_cases hmm : m = mId
          · subst hmm
            have hsa : C1SessInv (cap κ) κ _ _ m := hAb.sess m
            exact { hsa with
              sessOkImp := fun k hk => by
                simp only [sS', Function.update_self] at hk
                by_cases hkj : k = j
                · subst hkj
                  simp at hk
                · rw [Function.update_of_ne hkj] at hk
                  exact hsa.sessOkImp k hk
              beaverDImp := fun d hd => by
                have := (allNat_eq_true_iff _ _).mp (hsa.beaverDImp d hd).1 j hj
                simp [hokN] at this }
          · exact (hAb.sess m).frame
              ⟨rfl, rfl, rfl, rfl, rfl, Function.update_of_ne hmm _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩
              rfl (fun _ => rfl) (OptExt.refl _) (OptExt.refl _) (OptExt.refl _)
  · exact c1_step_noop_pure _ hInv
      (by simp only [hComMulSimNetP0, h0, hg, Bool.false_eq_true, ↓reduceIte, K])
      fun ω => by
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0, hg,
          Bool.false_eq_true, K]

/-! ### Action 6: `openD` -/

private theorem c1_step_openD {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.openD mId)))) (sS, sF) := by
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p0.beaverD mId).isNone &&
      !sS.hyb.p0.aborted mId &&
      allNat (fun j => sS.hyb.p0.sessOk mId j == some true) (mulCheckReps κ)) = true
  · have ⟨⟨⟨hm, hbdN⟩, _⟩, hallOk⟩ :
        ((mId < cap κ ∧ sS.hyb.p0.beaverD mId = none) ∧ sS.hyb.p0.aborted mId = false) ∧
          allNat (fun j => sS.hyb.p0.sessOk mId j == some true) (mulCheckReps κ) = true := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
    have hok0 := beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp hallOk 0 (by simp [mulCheckReps]))
    rcases Option.isSome_iff_exists.mp (hs.sessOkImp 0 hok0).1 with ⟨⟨e0, y0, a0⟩, hcd0⟩
    have hrbS := (hs.otDataImp 0 (hs.chal2Imp 0 e0 y0 a0 hcd0).1).2.1
    rcases Option.isSome_iff_exists.mp hrbS with ⟨rSim, hrb⟩
    obtain ⟨_, hreqIS, hRS⟩ := hs.rBitImp hrbS
    rcases Option.isSome_iff_exists.mp hreqIS with ⟨sp, hreqS⟩
    have hreqF : (sF.mulSlots mId).req 0 = some sp := hs.reqSim sp hreqS
    have hidA : sp.idA < cap κ := by
      have := (hs.req0Bounds sp hreqF).2
      simp only [MulSpec.inBounds, decide_eq_true_eq] at this
      exact this.1
    cases ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA with
    | none =>
      refine c1Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
        simp only [hComMulSimNetP0, h0, hg, hreqS, hrb, ↓reduceIte]
        rw [simEval_qIdealHComBack_bind simOutTag]
        simp only [backdoor_queryCommit_beq_isSome, ha, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, (hcomAnd_stepBackdoor_snd_query _).1, simEval_pure]
        rfl
      · erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0, hg,
          hreqF, hrb, Option.map_some, ha]
        exact realOuterEval_pure _ _ _
    | some a =>
      let sS' : Bool → HComMulSimState := fun d =>
        { sS with
          hyb := { sS.hyb with p0 := { sS.hyb.p0 with
            beaverD := Function.update sS.hyb.p0.beaverD mId (some d) } }
          hcom := sS.hcom.setOpened 0 (linD (cap κ) κ mId sp.idA) d }
      let L := c1LensR (cap κ) κ ⟨mId, hm⟩
      have hsim : Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.openD mId))))).run (sS, sF)) =
          unifBool.eval.bind fun d => PMF.pure (.inr (.inl .ack), (sS' d, sF)) := by
        erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
        simp only [hComMulSimNetP0, h0, hg, hreqS, hrb, ↓reduceIte]
        rw [simEval_qIdealHComBack_bind simOutTag]
        simp only [backdoor_queryCommit_beq_isSome, ha, Option.isSome_some, ↓reduceIte,
          (hcomAnd_stepBackdoor_snd_query _).1]
        rw [simEval_sample_bind simOutTag]
        congr 1
        funext d
        exact simEval_pure simOutTag _ _
      have heffMatch : ∀ ω, c1Eff (cap κ) κ (sS' (L.get ω ^^ a)) sF ω =
          c1Eff (cap κ) κ sS sF ω := fun ω =>
        c1_eff_eq_of_R_snd rfl rfl (fun _ _ => rfl) (fun m => by
          by_cases hmm : m = mId
          · subst hmm
            simp only [c1EffR, hm, ↓reduceDIte, sS', Function.update_self, hreqS, ha,
              Option.getD_some, hbdN, L, c1LensR, StateLens.comp, StateLens.funUpdate,
              StateLens.fst, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · simp [c1EffR, sS', Function.update_of_ne hmm]) (fun _ => rfl)
      have heffIndep : ∀ d ω x,
          c1Eff (cap κ) κ (sS' d) sF (L.set ω x) = c1Eff (cap κ) κ (sS' d) sF ω := fun d ω x =>
        c1_eff_eq_of_R_snd rfl rfl (fun _ _ => rfl) (fun m => by
          by_cases hm' : m < cap κ
          · by_cases hmm : m = mId
            · subst hmm
              simp [c1EffR, hm', sS', hreqS]
            · have hω : (c1LensR (cap κ) κ ⟨m, hm'⟩).get (L.set ω x) =
                  (c1LensR (cap κ) κ ⟨m, hm'⟩).get ω := by
                dsimp only [L, c1LensR, StateLens.comp, StateLens.funUpdate, StateLens.fst]
                rw [Function.update_of_ne (fun he => hmm (congrArg Fin.val he))]
              simp only [c1EffR, hm', ↓reduceDIte, hω]
          · simp [c1EffR, hm']) (fun m' => by
          dsimp only [L, c1LensR, StateLens.comp, StateLens.funUpdate, StateLens.fst]
          by_cases h : m' = ⟨mId, hm⟩ <;> simp [h])
      have hex : KernelStepEq cap κ C (c1Kernel (cap κ) κ C)
          (.inr (.inr (.outer (.openD mId)))) (sS, sF) := by
        dsimp only [KernelStepEq, c1Kernel, mkKernel]
        erw [hsim, PMF.bind_map, PMF.bind_bind]
        have hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle
            (.inr (.inr (.outer (.openD mId))))).run
            (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω))) =
            PMF.pure (.inr (.inl .ack), mkRealState (cap κ) κ C (sS' (L.get ω ^^ a)) sF
              (c1Eff (cap κ) κ (sS' (L.get ω ^^ a)) sF ω)) := fun ω => by
          set ef := c1Eff (cap κ) κ sS sF ω
          have hRv : ef.r mId = L.get ω := by
            simp [ef, c1Eff, c1EffR, hm, hbdN, L, c1LensR, StateLens.comp,
              StateLens.funUpdate, StateLens.fst]
          erw [closeEval_real_outer]
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0, hg,
            hreqF, hrb, Option.map_some, ha]
          rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _), realOuterEval_pure]
          dsimp only
          have hcomD : ((splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
              (ef.aux (cap κ) κ)).hcom.bank 0).allCommitted (linD (cap κ) κ mId sp.idA) = true := by
            rw [allCommitted_eq_true_iff]
            intro id hid
            simp only [linD, List.mem_cons, List.not_mem_nil, or_false] at hid
            rcases hid with rfl | rfl
            · rw [splitHCom_bits_aux_some h0 (c_le_slotR _ _ _) hRS]
              rfl
            · rw [splitHCom_bits_user_honest h0 hidA, ha]
              rfl
          have hxorD : xorBits ((splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom
              sF.hcomAnd (ef.aux (cap κ) κ)).hcom.bank 0).bits (linD (cap κ) κ mId sp.idA) =
              (L.get ω ^^ a) := by
            rw [xorBits_linD, splitHCom_bits_aux_some h0 (c_le_slotR _ _ _) hRS,
              splitHCom_bits_user_honest h0 hidA, ha]
            simp only [Option.getD_some, MulEff.aux, decodeAuxBit0_slotR, hRv]
          rw [stepInput_openLin_eq_setOpened hcomD hxorD,
            splitHCom_setOpened_aux _ _ _ (linD_not_user _ _ _ _), heffMatch ω,
            hRv, Bool.xor_comm a (L.get ω)]
        simp only [Function.comp_def, hreal]
        erw [uniform_expose_xor_unifBool L (fun _ => a) (fun _ _ => rfl)
          (fun d ω => PMF.pure (Sum.inr (Sum.inl MulNetR.ack),
            mkRealState (cap κ) κ C (sS' d) sF (c1Eff (cap κ) κ (sS' d) sF ω)))
          (fun d ω x => by rw [heffIndep d ω x])]
        congr 1
        funext d
        erw [PMF.pure_bind, PMF.map_comp]
        rfl
      refine c1Step_of_exact hex fun y hy => ?_
      erw [hsim, PMF.mem_support_bind_iff] at hy
      rcases hy with ⟨d, _, hy⟩
      erw [PMF.mem_support_pure_iff] at hy
      subst hy
      refine ⟨c1_inv_setOpened0 hInv hInv.corruptEq (hInv.hcom.setOpenedS_honest h0 _ _)
        (OptExt.refl _) rfl rfl rfl
        (fun _ hmm => ⟨rfl, rfl, rfl, rfl, rfl, rfl, Function.update_of_ne hmm _ _,
          rfl, rfl, rfl, rfl, rfl⟩)
        (fun _ _ => rfl)
        (fun _ hfr => { hfr with
          beaverDImp := fun d' _ => ⟨hallOk, hrbS, fun sp' h' => by
            rw [hreqS] at h'
            cases h'
            simp [ha]⟩
          beaverUSome := fun hu => by
            rcases hs.beaverUSome hu with ⟨_, _, _, _, _, hd, _⟩
            rw [hbdN] at hd
            cases hd }),
        le_rfl⟩
  · exact c1_step_noop_pure _ hInv
      (by simp only [hComMulSimNetP0, h0, hg, Bool.false_eq_true, ↓reduceIte])
      fun ω => by
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0, hg,
          Bool.false_eq_true]

/-! ### Action 7: `commitU` -/

private theorem c1_beaver_share_eq {c κ mId : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} {d a b e : Bool}
    (hInv : C1Inv c κ C (sS, sF)) (hm : mId < c) (hreqS : sS.hyb.p0.req mId = some sp)
    (hbd : sS.hyb.p0.beaverD mId = some d) (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (he : e = (xorRange (fun k => c1BitC c κ sS.hcom mId k) (mulCheckReps κ) ^^ b))
    (ω : C1CoinSpace c κ) :
    let ef := c1Eff c κ sS sF ω
    ((xorRange (fun k => ef.mU mId k 0) (mulCheckReps κ) ^^ (e && ef.r mId)) ^^ (d && e)) =
      (c1ExtractV c κ sS.hcom mId d ^^ (a && b)) := by
  dsimp only
  have hs : C1SessInv c κ sS sF mId := hInv.sess mId
  have hallOk := (hs.beaverDImp d hbd).1
  set R0 := c1EffR c κ sS sF ω mId
  set U0 := xorRange (fun k => c1EffU0 c κ sS sF ω mId k) (mulCheckReps κ)
  set C1 := xorRange (fun k => c1BitC c κ sS.hcom mId k) (mulCheckReps κ)
  set V1 := xorRange (fun k => c1BitV c κ sS.hcom mId k 0) (mulCheckReps κ)
  have hcorr : (U0 ^^ V1) = (R0 && C1) := by
    rw [← xorRange_xor, ← xorRange_and_left]
    refine xorRange_congr fun k hk => ?_
    have hok := beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp hallOk k hk)
    rcases (hs.sessOkImp k hok).2 with ⟨c', vs, hdel, hcEq, hvEq⟩
    have hu : c1EffU0 c κ sS sF ω mId k = (vs.getD 0 false ^^ (c' && R0)) := by
      simp [c1EffU0, hm, hk, hdel, R0]
    rw [hu, hcEq, hvEq]
    cases c1BitV c κ sS.hcom mId k 0 <;> cases c1BitC c κ sS.hcom mId k <;> cases R0 <;> rfl
  have hdEq : d = (a ^^ R0) := by
    have hRv : R0 = (d ^^ a) := by simp [R0, c1EffR, hm, hbd, hreqS, ha]
    rw [hRv]
    cases a <;> cases d <;> rfl
  have heEq : e = (b ^^ C1) := he.trans (Bool.xor_comm C1 b)
  have hbc := beaver_complete (a := a) (b := b) hcorr
  dsimp only at hbc
  rw [← hdEq, ← heEq] at hbc
  change (((U0 ^^ (e && R0)) ^^ (d && e)) = ((V1 ^^ (d && C1)) ^^ (a && b)))
  rw [← hbc]
  cases ((U0 ^^ (e && R0)) ^^ (d && e)) <;> cases (V1 ^^ (d && C1)) <;> rfl

private theorem c1_splitHCom_openLin_checkU {c extCap κ mId idU : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {hS hF : HComAndState} (ef : MulEff) (d e uStar : Bool)
    (hidU : idU < c)
    (hU : ∀ k < mulCheckReps κ, ((hS.hcom.bank 0).bits (slotMaskU c κ mId k 0)).isSome = true)
    (hR : ((hS.hcom.bank 0).bits (slotR c κ mId)).isSome = true)
    (hu : ((xorRange (fun k => ef.mU mId k 0) (mulCheckReps κ) ^^ (e && ef.r mId)) ^^
      (d && e)) = uStar) :
    ((splitHCom c extCap C hS (hF.setBit 0 idU uStar) (ef.aux c κ)).stepInput 0
        (.openLin (linCheckU c κ mId idU e))).2 =
      (splitHCom c extCap C hS (hF.setBit 0 idU uStar) (ef.aux c κ)).setOpened 0
        (linCheckU c κ mId idU e) (d && e) := by
  set hMid := splitHCom c extCap C hS (hF.setBit 0 idU uStar) (ef.aux c κ)
  refine stepInput_openLin_eq_setOpened ?_ ?_
  · rw [allCommitted_eq_true_iff]
    intro id hid
    have hU' : ∀ k < mulCheckReps κ, ((hMid.hcom.bank 0).bits (slotMaskU c κ mId k 0)).isSome =
        true := fun k hk => by
      rw [splitHCom_bits_aux_some h0 (c_le_slotMaskU _ _ _ _ _) (hU k hk)]
      rfl
    have hR' : ((hMid.hcom.bank 0).bits (slotR c κ mId)).isSome = true := by
      rw [splitHCom_bits_aux_some h0 (c_le_slotR _ _ _) hR]
      rfl
    have hO : ((hMid.hcom.bank 0).bits idU).isSome = true := by
      rw [splitHCom_bits_user_honest h0 hidU, setBit_bank_self]
      simp
    cases e <;> simp only [linCheckU, ↓reduceIte, Bool.false_eq_true, List.append_nil,
      List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hid
    · rcases hid with ⟨k, hk, rfl⟩ | rfl
      · exact hU' k hk
      · exact hO
    · rcases hid with (⟨k, hk, rfl⟩ | rfl) | rfl
      · exact hU' k hk
      · exact hR'
      · exact hO
  · have hxU : xorRange (fun k => ((hMid.hcom.bank 0).bits
        (slotMaskU c κ mId k 0)).getD false) (mulCheckReps κ) =
        xorRange (fun k => ef.mU mId k 0) (mulCheckReps κ) :=
      xorRange_congr fun k hk => by
        rw [splitHCom_bits_aux_some h0 (c_le_slotMaskU _ _ _ _ _) (hU k hk), Option.getD_some]
        exact decodeAuxBit0_slotMaskU _ _ _ hk (by simp [mulOTLen]) ef.r ef.mR ef.mU
    rw [xorBits_linCheckU, splitHCom_bits_user_honest h0 hidU, setBit_bank_self,
      splitHCom_bits_aux_some h0 (c_le_slotR _ _ _) hR]
    dsimp only
    rw [Function.update_self, Option.getD_some, Option.getD_some, hxU]
    simp only [MulEff.aux, decodeAuxBit0_slotR]
    rw [← hu, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private theorem c1_p0XorU_eq {κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (ef : MulEff) (hod : ∀ k < mulCheckReps κ, (sS.hyb.p0.otData mId k).isSome = true) :
    p0XorU (mkP0 κ sS.hyb.p0 sF ef) mId (mulCheckReps κ) =
      xorRange (fun k => ef.mU mId k 0) (mulCheckReps κ) :=
  xorRange_congr fun k hk => by
    rcases Option.isSome_iff_exists.mp (hod k hk) with ⟨v, hv⟩
    simp only [mkP0, hv, Option.map_some, Option.getD_some]
    exact ef.uList_getD κ mId k (by simp [mulOTLen])

private theorem c1_commitU_linE_sim {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hg : (decide (mId < cap κ) && (sS.hyb.p0.beaverU mId).isNone &&
      !sS.hyb.p0.aborted mId) = true)
    {sp : MulSpec} (hreqS : sS.hyb.p0.req mId = some sp)
    {rSim : Bool} (hrb : sS.hyb.p0.rBit mId = some rSim)
    {d : Bool} (hbd : sS.hyb.p0.beaverD mId = some d)
    (hbitU : (sF.hcomAnd.hcom.bank 0).bits sp.idU = none) :
    Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inr (.outer (.commitU mId))))).run (sS, sF)) =
    simEval cap κ C simOutTag
      (match (sS.hcom.stepInput 0 (.queryOpen (linE (cap κ) κ mId sp.idB))).1 with
      | some (.openedLin _ e) =>
        let hcom' := sS.hcom.setOpened 0 (linCheckU (cap κ) κ mId sp.idU e) (d && e)
        if (1 : Fin 2) ∈ C then do
          let V1 := xorRange (fun j =>
            ((sS.hcom.hcom.bank 1).bits (slotRecvV (cap κ) κ mId j 0)).getD false)
            (mulCheckReps κ)
          let C1 := xorRange (fun j =>
            ((sS.hcom.hcom.bank 1).bits (slotChoiceC (cap κ) κ mId j)).getD false)
            (mulCheckReps κ)
          let _ ← qIdealParty 1 (.reqMul mId sp)
          let _ ← qIdealBack (.computeMul mId (V1 ^^ (d && C1)))
          let _ ← qIdealBack (.commitMulOut mId 0)
          let bu' := Function.update sS.hyb.p0.beaverU mId (some false)
          let p0' := { sS.hyb.p0 with beaverU := bu' }
          return (.ack, { sS with hyb := { sS.hyb with p0 := p0' }, hcom := hcom' })
        else do
          let _ ← qIdealBack (.computeMul mId false)
          let _ ← qIdealBack (.commitMulOut mId 0)
          let bu' := Function.update sS.hyb.p0.beaverU mId (some false)
          let p0' := { sS.hyb.p0 with beaverU := bu' }
          return (.ack, { sS with hyb := { sS.hyb with p0 := p0' }, hcom := hcom' })
      | some .aborted => do
        let _ ← qIdealBack (.abortMul mId 0)
        let p0' := { sS.hyb.p0 with aborted := Function.update sS.hyb.p0.aborted mId true }
        return (.ack, { sS with hyb := { sS.hyb with p0 := p0' } })
      | _ => return (.ack, sS)) sF := by
  erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
  simp only [hComMulSimNetP0, h0, hg, hreqS, hrb, hbd, ↓reduceIte]
  rw [simEval_qIdealHComBack_bind simOutTag]
  simp only [bne, backdoor_queryCommit_beq_isSome, hbitU, Option.isSome_none,
    Bool.not_false, ↓reduceIte, (hcomAnd_stepBackdoor_snd_query _).1]
  rfl

private theorem c1_commitU_linE_real {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) {mId : ℕ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hg : (decide (mId < cap κ) && (sS.hyb.p0.beaverU mId).isNone &&
      !sS.hyb.p0.aborted mId) = true)
    {sp : MulSpec} (hreqF : (sF.mulSlots mId).req 0 = some sp)
    {rSim : Bool} (hrb : sS.hyb.p0.rBit mId = some rSim)
    {d : Bool} (hbd : sS.hyb.p0.beaverD mId = some d)
    (hbitU : (sF.hcomAnd.hcom.bank 0).bits sp.idU = none) (ω : C1CoinSpace (cap κ) κ) :
    Machine.closeEval
      (((hComMulRealEager cap κ C).handle (.inr (.inr (.outer (.commitU mId))))).run
        (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω))) =
    let ef := c1Eff (cap κ) κ sS sF ω
    let rs := mkRealState (cap κ) κ C sS sF ef
    let p0 := mkP0 κ sS.hyb.p0 sF ef
    realOuterEval cap κ C
      (match (sS.hcom.stepInput 0 (.queryOpen (linE (cap κ) κ mId sp.idB))).1 with
      | some (.openedLin _ e) => do
        let u := (p0XorU p0 mId (mulCheckReps κ) ^^ (e && ef.r mId)) ^^ (d && e)
        let _ ← qHComAnd 0 (.commit sp.idU u)
        let _ ← qHComAnd 0 (.openLin (linCheckU (cap κ) κ mId sp.idU e))
        let p0' := { p0 with
          bits := Function.update p0.bits sp.idU (some u)
          beaverU := Function.update p0.beaverU mId (some u) }
        return (.ack, { rs.1 with p0 := p0' })
      | some .aborted => do
        let p0' := { p0 with aborted := Function.update sS.hyb.p0.aborted mId true }
        return (.ack, { rs.1 with p0 := p0' })
      | _ => return (.ack, rs.1))
      rs.2 := by
  erw [closeEval_real_outer]
  simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
    Option.isNone_map, hg, hreqF, hrb, Option.map_some, hbd, hbitU, Option.isNone_none]
  rw [c1_realOuter_queryOpen_aux h0 hInv.hcom (linE_not_user _ _ _ _)]
  rfl

private theorem c1_step_commitU {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.commitU mId)))) (sS, sF) := by
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p0.beaverU mId).isNone &&
      !sS.hyb.p0.aborted mId) = true
  · have ⟨⟨hm, hbuN⟩, _⟩ : (mId < cap κ ∧ sS.hyb.p0.beaverU mId = none) ∧
        sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    cases hbd : sS.hyb.p0.beaverD mId with
    | none =>
      exact c1_step_noop_pure _ hInv
        (by
          simp only [hComMulSimNetP0, h0, hg, hbd, ↓reduceIte]
          cases sS.hyb.p0.req mId <;> cases sS.hyb.p0.rBit mId <;> rfl)
        fun ω => by
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
            Option.isNone_map, hg, hbd]
          cases (sF.mulSlots mId).req 0 <;> cases sS.hyb.p0.rBit mId <;> rfl
    | some d =>
      have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
      obtain ⟨hallOk, hrbS, haIS⟩ := hs.beaverDImp d hbd
      rcases Option.isSome_iff_exists.mp hrbS with ⟨rSim, hrb⟩
      obtain ⟨_, hreqIS, hRS⟩ := hs.rBitImp hrbS
      rcases Option.isSome_iff_exists.mp hreqIS with ⟨sp, hreqS⟩
      have hreqF : (sF.mulSlots mId).req 0 = some sp := hs.reqSim sp hreqS
      have hspB : sp.inBounds (cap κ) = true := (hs.req0Bounds sp hreqF).2
      have ⟨_, hidB, hidU, _, _, _⟩ : sp.idA < cap κ ∧ sp.idB < cap κ ∧ sp.idU < cap κ ∧
          sp.idV < cap κ ∧ sp.idU ≠ sp.idA ∧ sp.idV ≠ sp.idB := by
        simpa [MulSpec.inBounds] using hspB
      rcases Option.isSome_iff_exists.mp (haIS sp hreqS) with ⟨a, ha⟩
      have hodAll : ∀ k < mulCheckReps κ, (sS.hyb.p0.otData mId k).isSome = true := fun k hk => by
        have hok := beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp hallOk k hk)
        rcases Option.isSome_iff_exists.mp (hs.sessOkImp k hok).1 with ⟨⟨e0, y0, a0⟩, hc⟩
        exact (hs.chal2Imp k e0 y0 a0 hc).1
      cases hbitU : (sF.hcomAnd.hcom.bank 0).bits sp.idU with
      | some _ =>
        refine c1Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
        · erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
          simp only [hComMulSimNetP0, h0, hg, hreqS, hrb, hbd, ↓reduceIte]
          rw [simEval_qIdealHComBack_bind simOutTag]
          simp only [bne, backdoor_queryCommit_beq_isSome, hbitU, Option.isSome_some, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, (hcomAnd_stepBackdoor_snd_query _).1, simEval_pure]
          rfl
        · erw [closeEval_real_outer]
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
            Option.isNone_map, hg, hreqF, hrb, Option.map_some, hbd, hbitU, Option.isNone_some,
            Bool.false_eq_true]
          exact realOuterEval_pure _ _ _
      | none =>
        rcases c1_queryOpen_cases sS.hcom (linE (cap κ) κ mId sp.idB) with hoe | hoe | ⟨e, hoe⟩
        · refine c1Step_noop (r := .inr (.inl .ack)) hInv ?_ fun ω => ?_
          · erw [c1_commitU_linE_sim h0 hg hreqS hrb hbd hbitU, hoe]
            exact simEval_pure simOutTag _ _
          · erw [c1_commitU_linE_real h0 h1 hInv hg hreqF hrb hbd hbitU ω, hoe]
            exact realOuterEval_pure _ _ _
        · refine c1_step_p0_abort h0 h1 hInv hm (hs.deliv_false_of_beaverU_none hbuN) ?_ fun ω => ?_
          · erw [c1_commitU_linE_sim h0 hg hreqS hrb hbd hbitU, hoe]
          · erw [c1_commitU_linE_real h0 h1 hInv hg hreqF hrb hbd hbitU ω, hoe, realOuterEval_pure]
            simp only [mkRealState, h0, h1, ↓reduceIte]
            rfl
        · obtain ⟨hcomE, hxorE⟩ := hInv.hcom.corruptOpenSound 1 h1 _ _
            (queryOpen_eq_openedLin_imp hoe)
          rcases Option.isSome_iff_exists.mp
            ((allCommitted_eq_true_iff _ _).mp hcomE sp.idB (by simp [linE])) with ⟨b, hb⟩
          have hbF : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b := by
            rw [← hInv.hcom.corruptBits 1 h1 sp.idB hidB]
            exact hb
          have heEq : e = (xorRange (fun k => c1BitC (cap κ) κ sS.hcom mId k)
              (mulCheckReps κ) ^^ b) := by
            rw [xorBits_linE, hb, Option.getD_some] at hxorE
            exact hxorE.symm
          obtain ⟨hr1N, hshN⟩ := hs.beaverUNone hbuN
          let vStar := c1ExtractV (cap κ) κ sS.hcom mId d
          let uStar := vStar ^^ (a && b)
          let sl' : MulSlot := { sF.mulSlots mId with
            req := Function.update (sF.mulSlots mId).req 1 (some sp)
            shares := some (uStar, vStar)
            outCommitted := Function.update (sF.mulSlots mId).outCommitted 0 true }
          let sF' := (sF.setMul mId sl').setBankBit 0 sp.idU uStar
          let sS' := { sS with
            hyb := { sS.hyb with p0 := { sS.hyb.p0 with
              beaverU := Function.update sS.hyb.p0.beaverU mId (some false) } }
            hcom := sS.hcom.setOpened 0 (linCheckU (cap κ) κ mId sp.idU e) (d && e) }
          have hb0FExt : OptExt (sF.hcomAnd.hcom.bank 0).bits
              (sF'.hcomAnd.hcom.bank 0).bits := by
            dsimp only [sF', HComMulState.setBankBit, HComMulState.setMul]
            rw [Function.update_self]
            exact OptExt.update_of_none hbitU uStar
          have hosN : sS.hyb.p0.outShare mId = none :=
            Option.not_isSome_iff_eq_none.mp fun h => by simpa [hbuN] using hs.outImp h
          refine c1Step_det (s' := (sS', sF')) (r := .inr (.inl .ack)) ?_ (fun ω => ?_) ?_ le_rfl
          · erw [c1_commitU_linE_sim h0 hg hreqS hrb hbd hbitU, hoe]
            simp only [h1, ↓reduceIte]
            have hcap0 : (sF.hcomAnd.hcom.bank 0).cap = cap κ := hInv.hcom.capF 0
            have hcor : sF.corrupt = C := hInv.corruptEq
            rw [simEval_qIdealParty_bind simOutTag h1]
            simp only [HComMulState.stepInput, HComMulState.cap, hcap0, hm, hspB,
              hr1N, Option.isNone_none, decide_true, Bool.and_self, ↓reduceIte]
            rw [simEval_qIdealBack_bind simOutTag]
            simp only [HComMulState.stepBackdoor, HComMulState.setMul, HComMulState.cap,
              hcap0, hm, HComMulState.corruptMulShares, hcor]
            update_simp
            simp only [hshN, Option.isNone_none, hreqF, ha, hbF,
              Finset.ne_empty_of_mem h1, h0, ↓reduceIte, Function.update_idem,
              ProbComp.eval_pure, PMF.pure_bind]
            rw [simEval_qIdealBack_bind simOutTag]
            simp only [HComMulState.stepBackdoor, HComMulState.cap, hcap0, hm]
            update_simp
            simp only [Function.update_idem, hreqF, ↓reduceIte, hbitU,
              ProbComp.eval_pure, PMF.pure_bind, simEval_pure, sS', sF', sl',
              HComMulState.setBankBit, HComMulState.setMul, hcor]
            rfl
          · set ef := c1Eff (cap κ) κ sS sF ω
            have hbeav := c1_beaver_share_eq hInv hm hreqS hbd ha heEq ω
            have huEq : ((p0XorU (mkP0 κ sS.hyb.p0 sF ef) mId (mulCheckReps κ) ^^
                (e && ef.r mId)) ^^ (d && e)) = uStar := by
              rw [c1_p0XorU_eq ef hodAll]
              exact hbeav
            erw [c1_commitU_linE_real h0 h1 hInv hg hreqF hrb hbd hbitU ω, hoe,
              realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _),
              realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _), realOuterEval_pure]
            simp only [mkRealState, h0, h1, ↓reduceIte]
            dsimp only [mkP0] at huEq ⊢
            rw [huEq,
              splitHCom_commit_user_honest hInv.hcom.leCap (ef.aux (cap κ) κ) h0 hidU hbitU uStar,
              c1_splitHCom_openLin_checkU h0 ef d e uStar hidU
                (fun k hk => (hs.otDataImp k (hodAll k hk)).2.2.2 0 (by simp [mulOTLen]))
                hRS hbeav,
              splitHCom_setOpened_aux _ _ _ (linCheckU_not_user _ _ _ _ _),
              hInv.eff_eq_of_same (sS' := sS') (sF' := sF') rfl rfl rfl rfl (fun _ _ => rfl)
                hb0FExt ω]
            refine congrArg PMF.pure (Prod.ext rfl
              (Prod.ext (congrArg (fun p => HComMulHybridState.mk p sS.hyb.p1) ?_) rfl))
            dsimp only [sS', sF', HComMulState.setBankBit, HComMulState.setMul, sl']
            congr 1
            · funext m
              by_cases hmm : m = mId <;> simp [hmm]
            · funext m
              by_cases hmm : m = mId <;> simp [hmm]
            · funext m
              by_cases hmm : m = mId
              · subst hmm
                simp [hosN]
              · simp [Function.update_of_ne hmm]
          · exact c1_inv_setOpened0 hInv hInv.corruptEq
              ((hInv.hcom.setBitF_honest h0 hidU uStar).setOpenedS_honest h0 _ _)
              hb0FExt rfl rfl rfl
              (fun _ hmm => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Function.update_of_ne hmm _ _,
                rfl, rfl, rfl, rfl⟩)
              (fun _ hmm => by simp [sF', HComMulState.setBankBit, HComMulState.setMul, hmm])
              (fun hb1Eq hfr => { hfr with
                req0Bounds := by
                  simpa [sF', HComMulState.setBankBit, HComMulState.setMul, sl'] using
                    hfr.req0Bounds
                reqSim := by
                  simpa [sF', HComMulState.setBankBit, HComMulState.setMul, sl'] using hfr.reqSim
                beaverUNone := fun h => by simp at h
                beaverUSome := fun _ => ⟨sp, d, uStar, vStar, hreqS, hbd,
                  by simp [sF', HComMulState.setBankBit, HComMulState.setMul, sl'],
                  by simp [sF', HComMulState.setBankBit, HComMulState.setMul, sl'],
                  by simp only [vStar, c1ExtractV, c1BitV, c1BitC, hb1Eq],
                  by simp [sF', HComMulState.setBankBit, HComMulState.setMul],
                  by simp [sF', HComMulState.setBankBit, HComMulState.setMul, sl']⟩
                outImp := fun _ => by simp
                delivEq := by
                  simpa [sF', HComMulState.setBankBit, HComMulState.setMul, sl'] using hfr.delivEq
                abortEq := by
                  simpa [sF', HComMulState.setBankBit, HComMulState.setMul, sl'] using
                    hfr.abortEq })
  · exact c1_step_noop_pure _ hInv
      (by simp only [hComMulSimNetP0, h0, hg, Bool.false_eq_true, ↓reduceIte])
      fun ω => by
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
          Option.isNone_map, hg, Bool.false_eq_true]

/-! ### Actions 8 & 9: `finish0` and `abortParty _ 0` -/

private theorem c1_step_finish0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.finish0 mId)))) (sS, sF) := by
  have hcap : sF.cap = cap κ := hInv.hcom.capF 0
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p0.outShare mId).isNone &&
      !sS.hyb.p0.aborted mId) = true
  · have ⟨⟨hm, hosN⟩, habF⟩ : (mId < cap κ ∧ sS.hyb.p0.outShare mId = none) ∧
        sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
    have hdF : (sF.mulSlots mId).delivered 0 = false := by
      rw [← hs.delivEq, hosN]
      rfl
    have habFF : (sF.mulSlots mId).aborted 0 = false := hs.abortEq.symm.trans habF
    cases hbu : sS.hyb.p0.beaverU mId with
    | none =>
      exact c1_step_noop_pure _ hInv
        (by
          simp only [hComMulSimNetP0, h0, hg, hbu, ↓reduceIte]
          cases sS.hyb.p0.req mId <;> cases sS.hyb.p0.beaverD mId <;> rfl)
        fun ω => by
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
            Option.isNone_map, hg, hbu, Option.map_none]
          cases (sF.mulSlots mId).req 0 <;> cases sS.hyb.p0.beaverD mId <;> rfl
    | some uSim =>
      rcases hs.beaverUSome (by simp [hbu]) with
        ⟨sp, d, u, v, hreqS, hbd, _, hsh, hvEq, huF, hoc0⟩
      have hreqF : (sF.mulSlots mId).req 0 = some sp := hs.reqSim sp hreqS
      have hidV : sp.idV < cap κ := by
        have := (hs.req0Bounds sp hreqF).2
        simp only [MulSpec.inBounds, decide_eq_true_eq] at this
        exact this.2.2.2.1
      have hAbort :
          (sS.hcom.stepInput 0 (.queryOpen (linCheckV (cap κ) κ mId sp.idV d))).1 = some .aborted ∨
          (sS.hcom.stepInput 0 (.queryOpen (linCheckV (cap κ) κ mId sp.idV d))).1 =
            some (.openedLin (linCheckV (cap κ) κ mId sp.idV d) true) →
          C1Step cap κ C (.inr (.inr (.outer (.finish0 mId)))) (sS, sF) := fun hbad =>
        c1_step_p0_abort h0 h1 hInv hm hdF
          (by
            erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
            rcases hbad with hov | hov <;>
              (simp only [hComMulSimNetP0, h0, hg, hreqS, hbd, hbu, hov, ↓reduceIte]
               rfl))
          (fun ω => by
            erw [closeEval_real_outer]
            simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
              Option.isNone_map, hg, hreqF, hbd, hbu, Option.map_some]
            rw [c1_realOuter_queryOpen_aux h0 hInv.hcom (linCheckV_not_user _ _ _ _ _)]
            rcases hbad with hov | hov <;> (rw [hov, realOuterEval_pure]
                                            rfl))
      rcases c1_queryOpen_cases sS.hcom (linCheckV (cap κ) κ mId sp.idV d) with hov | hov | ⟨w, hov⟩
      · refine c1Step_noop (r := .inr (.inl .ack)) hInv
          (c1_simEval_outer_pure (by
            simp only [hComMulSimNetP0, h0, hg, hreqS, hbd, hbu, hov, ↓reduceIte])) ?_
        intro ω
        erw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
          Option.isNone_map, hg, hreqF, hbd, hbu, Option.map_some]
        rw [c1_realOuter_queryOpen_aux h0 hInv.hcom (linCheckV_not_user _ _ _ _ _), hov]
        exact realOuterEval_pure _ _ _
      · exact hAbort (Or.inl hov)
      · cases w
        · obtain ⟨hcomV, hxorV⟩ := hInv.hcom.corruptOpenSound 1 h1 _ _
            (queryOpen_eq_openedLin_imp hov)
          rcases Option.isSome_iff_exists.mp
            ((allCommitted_eq_true_iff _ _).mp hcomV sp.idV (by simp [linCheckV])) with ⟨v0, hv0⟩
          have hv0Eq : v0 = v := by
            rw [xorBits_linCheckV, hv0, Option.getD_some] at hxorV
            rw [hvEq]
            dsimp only [c1ExtractV, c1BitV, c1BitC]
            generalize (xorRange (fun j => ((sS.hcom.hcom.bank 1).bits
                (slotRecvV (cap κ) κ mId j 0)).getD false) (mulCheckReps κ) ^^
              (d && xorRange (fun j => ((sS.hcom.hcom.bank 1).bits
                (slotChoiceC (cap κ) κ mId j)).getD false) (mulCheckReps κ))) = t at hxorV ⊢
            cases t <;> cases v0 <;> simp at hxorV ⊢
          have hvF : (sF.hcomAnd.hcom.bank 1).bits sp.idV = some v := by
            rw [← hInv.hcom.corruptBits 1 h1 sp.idV hidV, hv0, hv0Eq]
          let sS' := { sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with
            outShare := Function.update sS.hyb.p0.outShare mId (some uSim) } } }
          let sF' := sF.setMul mId { sF.mulSlots mId with
            delivered := Function.update (sF.mulSlots mId).delivered 0 true }
          refine c1Step_det (s' := (sS', sF')) (r := .inr (.inl .ack)) ?_ (fun ω => ?_) ?_ le_rfl
          · erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
            simp only [hComMulSimNetP0, h0, hg, hreqS, hbd, hbu, hov, ↓reduceIte]
            rw [simEval_qIdealBack_bind simOutTag]
            have hcor : sF.corrupt = C := hInv.corruptEq
            simp only [HComMulState.stepBackdoor, hcap, hm, habFF, hdF, Bool.not_false,
              Bool.and_self, ↓reduceIte, hreqF, hsh, hcor, h1, hoc0, true_or, or_true,
              huF, hvF, and_self, ProbComp.eval_pure,
              PMF.pure_bind, simEval_pure, sS', sF']
            rfl
          · erw [closeEval_real_outer]
            simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
              Option.isNone_map, hg, hreqF, hbd, hbu, Option.map_some]
            rw [c1_realOuter_queryOpen_aux h0 hInv.hcom (linCheckV_not_user _ _ _ _ _), hov,
              realOuterEval_pure]
            refine congrArg PMF.pure (Prod.ext rfl
              (Prod.ext (congrArg (fun p => HComMulHybridState.mk p sS.hyb.p1) ?_) rfl))
            dsimp only [sS', sF', HComMulState.setMul]
            congr 1
            · funext m
              by_cases hmm : m = mId <;> simp [hmm]
            · funext m
              by_cases hmm : m = mId <;> simp [hmm]
            · funext m
              by_cases hmm : m = mId <;> simp [hmm]
          · refine ⟨hInv.corruptEq, hInv.hcom,
              ⟨hInv.ot.msgLen, hInv.ot.sendImp, hInv.ot.delivImp⟩, hInv.bank0Supp, fun m => ?_⟩
            by_cases hmm : m = mId
            · subst hmm
              exact { hs with
                req0Bounds := by simpa [sF', HComMulState.setMul] using hs.req0Bounds
                reqSim := by simpa [sF', HComMulState.setMul] using hs.reqSim
                beaverUNone := by simpa [sF', HComMulState.setMul] using hs.beaverUNone
                beaverUSome := by simpa [sF', HComMulState.setMul] using hs.beaverUSome
                outImp := fun _ => by simp [sS', hbu]
                delivEq := by simp [sS', sF', HComMulState.setMul]
                abortEq := by simpa [sF', HComMulState.setMul] using hs.abortEq }
            · exact (hInv.sess m).frame
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Function.update_of_ne hmm _ _,
                  rfl, rfl, rfl⟩
                (by simp [sF', HComMulState.setMul, hmm]) (fun _ => rfl)
                (OptExt.refl _) (OptExt.refl _) (OptExt.refl _)
        · exact hAbort (Or.inr hov)
  · exact c1_step_noop_pure _ hInv
      (by simp only [hComMulSimNetP0, h0, hg, Bool.false_eq_true, ↓reduceIte])
      fun ω => by
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
          Option.isNone_map, hg, Bool.false_eq_true]

private theorem c1_step_abortParty0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.abortParty mId 0)))) (sS, sF) := by
  by_cases hg : (decide (mId < cap κ) && (sS.hyb.p0.outShare mId).isNone) = true
  · have ⟨hm, hosN⟩ : mId < cap κ ∧ sS.hyb.p0.outShare mId = none := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    have hdF : (sF.mulSlots mId).delivered 0 = false := by
      rw [← (hInv.sess mId).delivEq, hosN]
      rfl
    refine c1_step_p0_abort h0 h1 hInv hm hdF ?_ fun ω => ?_
    · erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl]
      simp only [hComMulSimNetP0, h0, hg, ↓reduceIte]
      rfl
    · erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
        Option.isNone_map, hg]
      rw [realOuterEval_pure]
      rfl
  · exact c1_step_noop_pure _ hInv
      (by simp only [hComMulSimNetP0, h0, hg, Bool.false_eq_true, ↓reduceIte])
      fun ω => by
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
          Option.isNone_map, hg, Bool.false_eq_true]

/-! ### Main corrupt-party-`1` statistical closeness theorem -/

/-- Statistical security of `hComMulProtocol cap` against a statically corrupt party `1`
(`0 ∉ C ∧ 1 ∈ C`), with error at most `cap κ * (κ + 1) * 2⁻¹ ^ (κ + 1)` against any environment. -/
theorem closeTo_exec_hComMul_corrupt1 (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)) (z : List Bool) :
    CloseTo (exec (hComMulProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval
      ((cap κ : ℝ≥0∞) * (κ + 1 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ (κ + 1)) := by
  rw [eval_exec_hComMul_eq_eager]
  refine Machine.closeTo_eval_run_of_kernel (hComMulRealEager cap κ C)
    (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C)
    (C1Inv (cap κ) κ C) (c1Kernel (cap κ) κ C) (c1Budget (cap κ) κ) _ (Z κ z)
    (mkKernel_init cap κ C (c1Eff (cap κ) κ))
    (fun s hs => by
      erw [hComMul_sim_init_eval, PMF.mem_support_pure_iff] at hs
      subst hs
      exact ⟨C1Inv.init (cap κ) κ C, c1Budget_init_le (cap κ) κ _⟩)
    (fun q ⟨sS, sF⟩ k₁ k₂ hInv hIH => ?_)
  have hstep : C1Step cap κ C q (sS, sF) := by
    rcases q with ⟨i, x⟩ | nq
    · exact c1_step_inl h1 i x hInv
    · rcases nq with ⟨i, x⟩ | cq
      · exact c1_step_inr_inl i x hInv
      · cases cq with
        | sub idx subQ =>
          fin_cases idx
          · exact c1_step_sub0 h0 subQ hInv
          · exact c1_step_sub1 h0 h1 subQ hInv
        | outer oq =>
          cases oq with
          | initR m => exact c1_step_initR h0 h1 m hInv
          | startOT0 m j => exact c1_step_startOT0 h0 h1 m j hInv
          | respondChal1 m j es => exact c1_step_respondChal1 h0 h1 m j es hInv
          | sendChal2 m j => exact c1_step_sendChal2 h0 h1 m j hInv
          | verifyChal2 m j => exact c1_step_verifyChal2 h0 h1 m j hInv
          | openD m => exact c1_step_openD h0 h1 m hInv
          | commitU m => exact c1_step_commitU h0 h1 m hInv
          | finish0 m => exact c1_step_finish0 h0 h1 m hInv
          | startOT1 m j => exact c1_step_p1_corrupt h1 _ hInv trivial
          | commitOT1 m j => exact c1_step_p1_corrupt h1 _ hInv trivial
          | check0Com m j => exact c1_step_p1_corrupt h1 _ hInv trivial
          | sendChal1 m j => exact c1_step_p1_corrupt h1 _ hInv trivial
          | verifyChal1 m j => exact c1_step_p1_corrupt h1 _ hInv trivial
          | respondChal2 m j es => exact c1_step_p1_corrupt h1 _ hInv trivial
          | openE m => exact c1_step_p1_corrupt h1 _ hInv trivial
          | commitV m => exact c1_step_p1_corrupt h1 _ hInv trivial
          | finish1 m => exact c1_step_p1_corrupt h1 _ hInv trivial
          | abortParty m p =>
            have hp : p = 0 ∨ p = 1 := by fin_cases p <;> simp
            rcases hp with rfl | rfl
            · exact c1_step_abortParty0 h0 h1 m hInv
            · exact c1_step_p1_corrupt h1 _ hInv trivial
  exact hstep k₁ k₂ hIH

end Cslib.Crypto.Protocols.UC
