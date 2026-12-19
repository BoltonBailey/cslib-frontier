/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimCore
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.UpdateSimp

/-!
# Exact Simulation of `stringOTProtocol` for Corrupted Sender (`0 ∈ C`)

This module proves exact distributional equality (`advantage = 0`) between the real execution
`stringOTProtocol len` with `dummyAdversary` and the ideal execution `fotFixedLen len` with
`stringOTSim len` whenever sender `0` is corrupted (`(0 : Fin 2) ∈ C`), covering both `C = {0, 1}`
and `C = {0}`.

## Main results

* `Cslib.Crypto.Protocols.UC.StringOT.eval_exec_bothCorrupt`: exact equality for `0 ∈ C ∧ 1 ∈ C`.
* `Cslib.Crypto.Protocols.UC.StringOT.eval_exec_corruptSender`: exact equality for `0 ∈ C ∧ 1 ∉ C`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.StringOT

open scoped Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.StringOT

/-! ### Case 1: Both corrupted (`0 ∈ C ∧ 1 ∈ C`) -/

private theorem step_bothCorrupt_sub (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ)
    (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) :
    realStep len κ C (.inr (.inr (.sub sid sq))) ({}, sS.sub) =
      (idealStep len κ C (.inr (.inr (.sub sid sq))) (sS, sF)).bind
        fun (r, (sS', _)) => PMF.pure (r, ({}, sS'.sub)) := by
  rcases sq with ⟨i, x⟩ | bq
  · rw [realStep_sub, idealStep_inr]
    have hi : i ∈ C := by fin_cases i <;> assumption
    simp [routedPure, hi, stringOTSim]
  · cases bq with
    | query =>
      rw [realStep_sub, idealStep_inr]
      simp [routedPure, fotBoolBackdoor, stringOTSim, h0, h1]
    | abort =>
      rw [realStep_sub, idealStep_inr]
      simp only [routedPure_inr, fotBoolBackdoor, stringOTSim, h1, not_true_eq_false, decide_false,
        Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : (sS.sub sid).delivered = true <;> simp [hd, Function.update_eq_self]
    | deliver =>
      by_cases hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = true
      · rw [realStep_sub_deliver_noop len κ C sid (Or.inl hda), idealStep_inr]
        simp [stringOTSim, simDeliverSub, hda]
      · rw [realStep_sub, idealStep_inr]
        have hna : (sS.sub sid).aborted = false := by
          cases ha : (sS.sub sid).aborted <;> simp_all
        simp only [routedPure_inr, fotBoolBackdoor, stringOTSim, simDeliverSub, h0, h1,
          decide_true, hda, Bool.false_eq_true, ↓reduceIte]
        by_cases hsid : sid < stringOTCount len κ <;>
          by_cases hc : ((sS.sub sid).senderMsgs.isSome &&
            (sS.sub sid).receiverChoice.isSome) = true <;>
          simp [hsid, hna, hc, Function.update_eq_self]

/-- Exact `0`-error simulation when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`). -/
theorem eval_exec_bothCorrupt (len : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval := by
  refine eval_exec_stringOT_of_kernel len κ C (fun _ => True)
    (fun s => PMF.pure ({}, s.1.sub)) (fun q sS sF _ => ?_) (fun _ _ _ _ _ _ => trivial)
    rfl trivial Z z
  simp only [PMF.pure_bind, PMF.pure_map]
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, sq⟩))
  · have hi : i ∈ C := by fin_cases i <;> assumption
    rw [realStep_inl, idealStep_inl_of_mem len κ hi]
    simp [hi]
  · rw [realStep_inr_inl, idealStep_inr_inl]
    simp
  · cases nq with
    | deliverCipher =>
      rw [realStep_outer_deliverCipher_noop len κ C (Or.inl (by simp [h0])),
        idealStep_outer_deliverCipher_noop len κ C (Or.inl (by simp [h0]))]
      simp
    | corruptCipher _ =>
      rw [realStep_outer, idealStep_inr]
      simp only [stringOTHybrid, stringOTSim, h1, not_true_eq_false, decide_false, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run, stringot_simps]
      uc_norm
    | abort =>
      rw [realStep_outer_abort_noop len κ C (by simp [h1]),
        idealStep_outer_abort_noop len κ C sF (by simp [h1])]
      simp
  · exact step_bothCorrupt_sub len κ h0 h1 sid sq sS sF

/-! ### Case 2: Corrupted sender, honest receiver (`0 ∈ C ∧ 1 ∉ C`) -/

private structure InvCorruptSender (l M : ℕ)
    (sS : StringOTSimState (2 * l + M)) (sF : FixedLenOTState) : Prop where
  msgLen_eq : sF.msgLen = l
  idealDel_eq : sF.ot.delivered = sS.idealDelivered
  idealAb_eq : sF.ot.aborted = sS.idealAborted
  not_both : ¬ (sS.idealDelivered = true ∧ sS.idealAborted = true)
  sub_rc_none : ∀ sid : ℕ, (sS.sub sid).receiverChoice = none
  sub_not_both : ∀ i : Fin (2 * l + M),
    ¬ ((sS.sub i.val).delivered = true ∧ (sS.sub i.val).aborted = true)
  sub_del_imp : ∀ i : Fin (2 * l + M), (sS.sub i.val).delivered = true →
    (sS.sub i.val).senderMsgs.isSome = true ∧ sF.ot.receiverChoice.isSome = true
  ab_iff : sS.idealAborted = true ↔
    sS.outerAborted = true ∨ ∃ i : Fin (2 * l + M), (sS.sub i.val).aborted = true
  del_iff : sS.idealDelivered = true ↔
    sS.outerAborted = false ∧ sS.allDelivered = true ∧ sS.recvCipher.isSome = true
  del_msgs : sS.idealDelivered = true →
    ∃ c, sS.recvCipher = some c ∧ sF.ot.senderMsgs = some (sS.extractMsgs l M c)
  not_del_msgs : sS.idealDelivered = false → sF.ot.senderMsgs = none

private def realOfIdealCorruptSender {N : ℕ}
    (sS : StringOTSimState N) (sF : FixedLenOTState) :
    StringOTState × (ℕ → OTState Bool) :=
  ({ sender := {}
     receiver :=
       { choice := sF.ot.receiverChoice
         recvCipher := sS.recvCipher
         aborted := sS.outerAborted } },
   fun sid =>
     if sid < N then { sS.sub sid with receiverChoice := sF.ot.receiverChoice }
     else sS.sub sid)

private def StepCS (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : StringOTExecQ)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) : Prop :=
  realStep len κ C q (realOfIdealCorruptSender sS sF) =
    (idealStep len κ C q (sS, sF)).bind
      (fun (r, (sS', sF')) => PMF.pure (r, realOfIdealCorruptSender sS' sF')) ∧
  ∀ r sS' sF', (r, (sS', sF')) ∈ (idealStep len κ C q (sS, sF)).support →
    InvCorruptSender (len κ) (stringOTHashInput len κ) sS' sF'

private theorem stepCS_pure {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : StringOTExecQ}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (r : StringOTExecSpec q) (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState)
    (hideal : idealStep len κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hreal : realStep len κ C q (realOfIdealCorruptSender sS sF) =
      PMF.pure (r, realOfIdealCorruptSender sS' sF'))
    (hI' : InvCorruptSender (len κ) (stringOTHashInput len κ) sS' sF') :
    StepCS len κ C q sS sF := by
  refine ⟨by rw [hideal, PMF.pure_bind, hreal], fun r' sS'' sF'' hy => ?_⟩
  simp only [hideal, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
  obtain ⟨_, rfl, rfl⟩ := hy
  exact hI'

private theorem step_corruptSender_party_query (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
    realStep len κ C (.inl (1, .query)) (realOfIdealCorruptSender sS sF) =
      PMF.pure (sF.ot.receiverOutput, realOfIdealCorruptSender sS sF) := by
  have hq : (if sS.outerAborted then some .aborted
      else match pollSubState (realOfIdealCorruptSender sS sF).2 (stringOTCount len κ) with
        | .aborted => some .aborted
        | .pending => none
        | .ready bits =>
          match sF.ot.receiverChoice, sS.recvCipher with
          | some b, some c =>
            some (.delivered (maskMsg b (len κ) (stringOTHashInput len κ) (c.ct b) (c.seed b) bits))
          | _, _ => none) = sF.ot.receiverOutput := by
    refine receiver_query_of_sub_eq
      (fun i => by simp [realOfIdealCorruptSender, i.isLt])
      (fun i => by simp [realOfIdealCorruptSender, i.isLt])
      hI.idealDel_eq hI.idealAb_eq hI.ab_iff
      (fun h => by
        obtain ⟨_, hall, _⟩ := hI.del_iff.mp h
        exact hall) ?_
    intro hab hnoOut hdel hnoSub
    have hall := (allDelivered_eq_true_iff sS).mp hdel
    have hsubOut : ∀ i < stringOTCount len κ,
        ((realOfIdealCorruptSender sS sF).2 i).receiverOutput =
          some (.delivered (match sF.ot.receiverChoice with
            | some b => ((sS.sub i).senderMsgs.map (·.select b)).getD false
            | none => false)) := fun i hi => by
      obtain ⟨hsm, hrc⟩ := hI.sub_del_imp ⟨i, hi⟩ (hall ⟨i, hi⟩)
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsm
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hrc
      simp [realOfIdealCorruptSender, hi, OTState.receiverOutput, hnoSub ⟨i, hi⟩, hall ⟨i, hi⟩,
        hm, hb]
    rw [pollSubState_eq_ready hsubOut]
    cases hrc : sS.recvCipher with
    | none =>
      have hnd : sS.idealDelivered = false :=
        Bool.eq_false_iff.mpr fun h => by
          obtain ⟨_, _, hrc'⟩ := hI.del_iff.mp h
          simp [hrc] at hrc'
      cases sF.ot.receiverChoice <;>
        simp [OTState.receiverOutput, hI.idealAb_eq, hab, hI.idealDel_eq, hnd]
    | some c =>
      have hd : sS.idealDelivered = true := hI.del_iff.mpr ⟨hnoOut, hdel, by simp [hrc]⟩
      obtain ⟨c', hc', hsm⟩ := hI.del_msgs hd
      cases Option.some.inj (hc'.symm.trans hrc)
      cases hch : sF.ot.receiverChoice with
      | none => simp [OTState.receiverOutput, hI.idealAb_eq, hab, hI.idealDel_eq, hd, hsm, hch]
      | some b =>
        simp only [OTState.receiverOutput, hI.idealAb_eq, hab, Bool.false_eq_true, ↓reduceIte,
          hI.idealDel_eq, hd, hsm, hch]
        congr 2
        cases b <;> rfl
  exact (realStep_party1_query len κ h1 (realOfIdealCorruptSender sS sF)).trans
    (congrArg (fun r => PMF.pure (r, _)) hq)

private theorem step_corruptSender_party (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (i : Fin 2) (x : OTInput (List Bool))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
    StepCS len κ C (.inl (i, x)) sS sF := by
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · exact stepCS_pure none sS sF (idealStep_inl_of_mem len κ h0 x sS sF)
      (by simp [realStep_inl, h0]) hI
  · cases x with
    | send msgs =>
      exact stepCS_pure none sS sF
        (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput])
        (realStep_party1_send len κ h1 msgs _) hI
    | query =>
      refine stepCS_pure sF.ot.receiverOutput sS sF ?_
        (step_corruptSender_party_query len κ h1 hI) hI
      rw [idealStep_inl_of_notMem len κ h1]
      simp [fotFixedLenInput]
    | choose b =>
      by_cases hrc : sF.ot.receiverChoice.isNone = true
      · refine stepCS_pure none sS { sF with ot := { sF.ot with receiverChoice := some b } }
          (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput, hrc]) ?_
          { hI with sub_del_imp := fun j hj => ⟨(hI.sub_del_imp j hj).1, by simp⟩ }
        rw [realStep_party1_choose_of_none len κ h1 b (by simp [realOfIdealCorruptSender, hrc])]
        congr 1
        refine Prod.ext rfl (Prod.ext rfl (funext fun sid => ?_))
        by_cases hlt : sid < stringOTCount len κ <;>
          simp [realOfIdealCorruptSender, chooseSubState, hlt, hrc]
      · exact stepCS_pure none sS sF
          (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput, hrc])
          (realStep_party1_choose_of_some len κ h1 b
            (by simp [realOfIdealCorruptSender, Bool.eq_false_iff.mpr hrc])) hI

private theorem step_corruptSender_corruptCipher (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (c : StringOTCipher)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
    StepCS len κ C (.inr (.inr (.outer (.corruptCipher c)))) sS sF := by
  by_cases hcond : ((0 : Fin 2) ∈ C && (1 : Fin 2) ∉ C && !sS.outerAborted &&
      sS.recvCipher.isNone) = true
  · have hnoOut : sS.outerAborted = false := by cases ho : sS.outerAborted <;> simp_all
    have hrcNone : sS.recvCipher = none := Option.isNone_iff_eq_none.mp (by simp_all)
    have hnd : sS.idealDelivered = false :=
      Bool.eq_false_iff.mpr fun h => by
        obtain ⟨_, _, hrc⟩ := hI.del_iff.mp h
        simp [hrcNone] at hrc
    have hreal (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState)
        (hrc' : sS'.recvCipher = some c) (hoa' : sS'.outerAborted = sS.outerAborted)
        (hsub' : sS'.sub = sS.sub) (hrcF' : sF'.ot.receiverChoice = sF.ot.receiverChoice) :
        realStep len κ C (.inr (.inr (.outer (.corruptCipher c))))
            (realOfIdealCorruptSender sS sF) =
          PMF.pure (.inr (.inl .ack), realOfIdealCorruptSender sS' sF') := by
      rw [realStep_outer]
      simp only [stringOTHybrid, StateT.run, realOfIdealCorruptSender, hcond, ↓reduceIte,
        liftDynParty_pure]
      uc_norm
      simp [hrc', hoa', hsub', hrcF']
    by_cases hdel : sS.allDelivered = true
    · have hnoAb : sS.idealAborted = false :=
        Bool.eq_false_iff.mpr fun h => by
          rcases hI.ab_iff.mp h with ho | ⟨i, hi⟩
          · simp [hnoOut] at ho
          · exact hI.sub_not_both i ⟨(allDelivered_eq_true_iff sS).mp hdel i, hi⟩
      have hrcF : sF.ot.receiverChoice.isSome = true :=
        (hI.sub_del_imp ⟨0, stringOTCount_pos len κ⟩
          ((allDelivered_eq_true_iff sS).mp hdel ⟨0, stringOTCount_pos len κ⟩)).2
      have hsmNone : sF.ot.senderMsgs = none := hI.not_del_msgs hnd
      have hcond2 : ({ sS with recvCipher := some c }.allDelivered && !sS.idealDelivered &&
          !sS.idealAborted) = true := by
        simp only [StringOTSimState.allDelivered] at hdel ⊢
        simp [hdel, hnd, hnoAb]
      let sS' : StringOTSimState (stringOTCount len κ) :=
        { sS with recvCipher := some c, idealDelivered := true }
      let sF' : FixedLenOTState :=
        { msgLen := len κ
          ot := { senderMsgs := some (sS.extractMsgs (len κ) (stringOTHashInput len κ) c)
                  receiverChoice := sF.ot.receiverChoice
                  delivered := true
                  aborted := false } }
      refine stepCS_pure (.inr (.inl .ack)) sS' sF' ?_ (hreal sS' sF' rfl rfl rfl rfl)
        { hI with
          msgLen_eq := rfl
          idealDel_eq := rfl
          idealAb_eq := hnoAb.symm
          not_both := by simp [sS', hnoAb]
          ab_iff := hI.ab_iff
          del_iff := by
            simp only [sS', true_iff, Option.isSome_some, and_true]
            exact ⟨hnoOut, hdel⟩
          del_msgs := fun _ => ⟨c, rfl, rfl⟩
          not_del_msgs := fun h => by simp [sS'] at h }
      rw [idealStep_inr]
      simp only [stringOTSim, hcond, ↓reduceIte, hcond2, stringot_simps,
        runWith_idealCorruptInput len h0]
      simp [fotFixedLenInput, hsmNone, hI.msgLen_eq, fotFixedLenBackdoor, hrcF, hI.idealAb_eq,
        hnoAb, sS', sF']
      rfl
    · have hcond2 : ({ sS with recvCipher := some c }.allDelivered && !sS.idealDelivered &&
          !sS.idealAborted) = false := by
        have h' : { sS with recvCipher := some c }.allDelivered = false :=
          Bool.eq_false_iff.mpr hdel
        simp [h']
      refine stepCS_pure (.inr (.inl .ack)) { sS with recvCipher := some c } sF ?_
        (hreal { sS with recvCipher := some c } sF rfl rfl rfl rfl)
        { hI with
          del_iff := by
            simp only [hnd, Bool.false_eq_true, false_iff, not_and]
            intro _ hd _
            exact hdel hd
          del_msgs := fun h => by simp [hnd] at h }
      rw [idealStep_inr]
      simp only [stringOTSim, hcond, ↓reduceIte, hcond2, Bool.false_eq_true, stringot_simps]
  · refine stepCS_pure (.inr (.inl .ack)) sS sF ?_ ?_ hI
    · rw [idealStep_inr]
      simp only [stringOTSim, hcond, Bool.false_eq_true, ↓reduceIte, stringot_simps]
    · rw [realStep_outer]
      simp only [stringOTHybrid, StateT.run, realOfIdealCorruptSender, hcond, Bool.false_eq_true,
        ↓reduceIte, liftDynParty_pure]
      uc_norm

private theorem step_corruptSender_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
    StepCS len κ C (.inr (.inr (.outer .abort))) sS sF := by
  have hstep := step_honestRecv_outer_abort len κ h1
    (fun s => PMF.pure (realOfIdealCorruptSender s.1 s.2))
    (InvCorruptSender (len κ) (stringOTHashInput len κ)) hI.idealDel_eq hI.idealAb_eq
    (fun h => let ⟨_, hall, hrc⟩ := hI.del_iff.mp h; ⟨hall, hrc⟩)
    (fun t ht => by rw [PMF.mem_support_pure_iff] at ht; subst ht; rfl)
    (fun t ht => by
      rw [PMF.mem_support_pure_iff] at ht; subst ht
      exact honestRecv_abort_ready_iff (sF := sF)
        (fun i => by simp [realOfIdealCorruptSender, i.isLt])
        (fun i => by simp [realOfIdealCorruptSender, i.isLt]) fun hdel => by
          have hall := (allDelivered_eq_true_iff sS).mp hdel
          have hrcF :=
            (hI.sub_del_imp ⟨0, stringOTCount_pos len κ⟩ (hall ⟨0, stringOTCount_pos len κ⟩)).2
          refine ⟨hrcF, fun i => match sF.ot.receiverChoice with
            | some b => ((sS.sub i).senderMsgs.map (·.select b)).getD false
            | none => false, fun i hi => ?_⟩
          have hna : (sS.sub i).aborted = false :=
            Bool.eq_false_iff.mpr fun ha => hI.sub_not_both ⟨i, hi⟩ ⟨hall ⟨i, hi⟩, ha⟩
          obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hI.sub_del_imp ⟨i, hi⟩ (hall ⟨i, hi⟩)).1
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hrcF
          simp [realOfIdealCorruptSender, hi, OTState.receiverOutput, hna, hall ⟨i, hi⟩, hm, hb])
    (by simp [realOfIdealCorruptSender])
    hI fun hnd =>
      { hI with
        idealDel_eq := hI.idealDel_eq, idealAb_eq := rfl, not_both := by simp [hnd]
        ab_iff := by simp, del_iff := by simp [hnd]
        del_msgs := fun h => by simp [hnd] at h
        not_del_msgs := fun _ => hI.not_del_msgs hnd }
  simpa only [StepCS, PMF.pure_bind, PMF.pure_map] using hstep

private theorem step_corruptSender_sub_in (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (sid : ℕ) (i : Fin 2) (x : OTInput Bool)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
    StepCS len κ C (.inr (.inr (.sub sid (.inl (i, x))))) sS sF := by
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · let sub' := Function.update sS.sub sid (fotBoolInput 0 x (sS.sub sid)).2
    have hdelEq := update_sub_field_eq OTState.delivered sS.sub sid _ (fotBoolInput_delivered 0 x _)
    have habEq := update_sub_field_eq OTState.aborted sS.sub sid _ (fotBoolInput_aborted 0 x _)
    have hrcEq := update_sub_field_eq OTState.receiverChoice sS.sub sid _
      (fotBoolInput_receiverChoice_of_zero x _)
    have hsmMono (j : ℕ) (hj : (sS.sub j).senderMsgs.isSome = true) :
        (sub' j).senderMsgs = (sS.sub j).senderMsgs := by
      by_cases heq : j = sid
      · subst heq
        update_simp using fotBoolInput_senderMsgs_mono x hj
      · update_simp
    have hallEq : ({ sS with sub := sub' }.allDelivered) = sS.allDelivered :=
      allDelivered_update_of_delivered_eq sS sid _ (fotBoolInput_delivered 0 x _)
    refine stepCS_pure (.inr (.inr (.inl (fotBoolInput 0 x (sS.sub sid)).1)))
      { sS with sub := sub' } sF (idealStep_sub_in_of_mem len κ sid h0 x sS sF) ?_
      { hI with
        sub_rc_none := fun j => (hrcEq j).trans (hI.sub_rc_none j)
        sub_not_both := fun j => by
          rw [show (sub' j.val).delivered = (sS.sub j.val).delivered from hdelEq j.val,
            show (sub' j.val).aborted = (sS.sub j.val).aborted from habEq j.val]
          exact hI.sub_not_both j
        sub_del_imp := fun j hj => by
          rw [show (sub' j.val).delivered = (sS.sub j.val).delivered from hdelEq j.val] at hj
          obtain ⟨hsm, hrc⟩ := hI.sub_del_imp j hj
          rw [hsmMono j.val hsm]
          exact ⟨hsm, hrc⟩
        ab_iff := by
          simp only [sub', habEq]
          exact hI.ab_iff
        del_iff := hallEq.symm ▸ hI.del_iff
        del_msgs := fun hd => by
          obtain ⟨c, hc, hsm⟩ := hI.del_msgs hd
          refine ⟨c, hc, hsm.trans (congrArg some ?_)⟩
          obtain ⟨_, hall', _⟩ := hI.del_iff.mp hd
          have hsmAll (j : Fin (stringOTCount len κ)) :=
            hsmMono j.val (hI.sub_del_imp j ((allDelivered_eq_true_iff sS).mp hall' j)).1
          simp [StringOTSimState.extractMsgs, hsmAll] }
    rw [realStep_sub]
    simp only [routedPure_inl, h0, ↓reduceIte]
    have hsame : fotBoolInput 0 x ((realOfIdealCorruptSender sS sF).2 sid) =
        let p := fotBoolInput 0 x (sS.sub sid)
        (p.1, if sid < stringOTCount len κ then { p.2 with receiverChoice := sF.ot.receiverChoice }
              else p.2) := by
      cases x <;> by_cases hlt : sid < stringOTCount len κ <;>
        simp [fotBoolInput, realOfIdealCorruptSender, hlt]
      split_ifs <;> rfl
    rw [hsame]
    congr 1
    refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
    by_cases hj : j = sid
    · simp [realOfIdealCorruptSender, sub', hj]
    · simp [realOfIdealCorruptSender, sub', Function.update_of_ne hj]
  · exact stepCS_pure (.inr (.inr (.inl none))) sS sF
      (idealStep_sub_in_of_notMem len κ sid h1 x sS sF)
      (realStep_sub_in_of_notMem len κ sid h1 x _) hI

private theorem invCorruptSender_sub_update {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF sF' : FixedLenOTState}
    (hI : InvCorruptSender l M sS sF) (sid : ℕ) (v : OTState Bool)
    (hvRc : v.receiverChoice = (sS.sub sid).receiverChoice)
    (idDel idAb : Bool)
    (hml : sF'.msgLen = l) (hdelF : sF'.ot.delivered = idDel) (habF : sF'.ot.aborted = idAb)
    (hnb : ¬ (idDel = true ∧ idAb = true))
    (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice)
    (hsubNb : ¬ (v.delivered = true ∧ v.aborted = true))
    (hsubDel : sid < 2 * l + M → v.delivered = true →
      v.senderMsgs.isSome = true ∧ sF.ot.receiverChoice.isSome = true)
    (habIff : idAb = true ↔ sS.outerAborted = true ∨
      ∃ i : Fin (2 * l + M), (Function.update sS.sub sid v i.val).aborted = true)
    (hdelIff : idDel = true ↔ sS.outerAborted = false ∧
      ({ sS with sub := Function.update sS.sub sid v } :
        StringOTSimState (2 * l + M)).allDelivered = true ∧ sS.recvCipher.isSome = true)
    (hdelMsgs : idDel = true → ∃ c, sS.recvCipher = some c ∧ sF'.ot.senderMsgs =
      some (({ sS with sub := Function.update sS.sub sid v } :
        StringOTSimState (2 * l + M)).extractMsgs l M c))
    (hnotDelMsgs : idDel = false → sF'.ot.senderMsgs = none) :
    InvCorruptSender l M
      { sS with sub := Function.update sS.sub sid v, idealDelivered := idDel, idealAborted := idAb }
      sF' :=
  { hI with
    msgLen_eq := hml, idealDel_eq := hdelF, idealAb_eq := habF, not_both := hnb
    sub_rc_none := fun j =>
      (update_sub_field_eq OTState.receiverChoice sS.sub sid v hvRc j).trans (hI.sub_rc_none j)
    sub_not_both := fun j => by
      by_cases hj : j.val = sid
      · update_simp using hsubNb
      · update_simp using hI.sub_not_both j
    sub_del_imp := fun j hj => by
      rw [hrc']
      by_cases heq : j.val = sid
      · update_simp at hj ⊢; exact hsubDel (heq ▸ j.isLt) hj
      · update_simp at hj ⊢; exact hI.sub_del_imp j hj
    ab_iff := habIff, del_iff := hdelIff, del_msgs := hdelMsgs, not_del_msgs := hnotDelMsgs }

private theorem realStep_cs_sub_eq (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (bq : OTBackdoor) {sS sS' : StringOTSimState (stringOTCount len κ)}
    {sF sF' : FixedLenOTState} {v : OTState Bool}
    (hsub' : sS'.sub = Function.update sS.sub sid v)
    (hrcS' : sS'.recvCipher = sS.recvCipher) (hoa' : sS'.outerAborted = sS.outerAborted)
    (hrcF' : sF'.ot.receiverChoice = sF.ot.receiverChoice)
    (hbq : fotBoolBackdoor bq ((realOfIdealCorruptSender sS sF).2 sid) =
      (.ack, if sid < stringOTCount len κ then
        { v with receiverChoice := sF.ot.receiverChoice } else v)) :
    realStep len κ C (.inr (.inr (.sub sid (.inr bq)))) (realOfIdealCorruptSender sS sF) =
      PMF.pure (.inr (.inr (.inr .ack)), realOfIdealCorruptSender sS' sF') :=
  realStep_sub_backdoor_of_proj len κ C sid bq
    (by simp [realOfIdealCorruptSender, hrcS', hoa', hrcF']) hbq fun j => by
      by_cases hj : j = sid <;> by_cases hlt : j < stringOTCount len κ <;>
        simp only [realOfIdealCorruptSender, hlt, ↓reduceIte, hsub', hrcF'] <;> update_simp

private theorem step_corruptSender_sub_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
    StepCS len κ C (.inr (.inr (.sub sid (.inr .abort)))) sS sF := by
  by_cases hdel : (sS.sub sid).delivered = true
  · exact stepCS_pure (.inr (.inr (.inr .ack))) sS sF
      (idealStep_sub_abort_noop len κ C sid sF hdel)
      (realStep_sub_abort_noop len κ C sid (by
        by_cases hlt : sid < stringOTCount len κ <;>
          simp [realOfIdealCorruptSender, hlt, hdel])) hI
  · have hnd : (sS.sub sid).delivered = false := Bool.eq_false_iff.mpr hdel
    let v : OTState Bool := { sS.sub sid with aborted := true }
    let subAb := Function.update sS.sub sid v
    have hbq : fotBoolBackdoor .abort ((realOfIdealCorruptSender sS sF).2 sid) =
        (.ack, if sid < stringOTCount len κ then
          { v with receiverChoice := sF.ot.receiverChoice } else v) := by
      by_cases hlt : sid < stringOTCount len κ <;>
        simp [fotBoolBackdoor, realOfIdealCorruptSender, hlt, hnd, v]
    have hpresAb (hlt : sid < stringOTCount len κ) (hnotDel : sS.idealDelivered = false) :
        InvCorruptSender (len κ) (stringOTHashInput len κ)
          { sS with sub := subAb, idealAborted := true }
          { sF with ot := { sF.ot with aborted := true } } :=
      invCorruptSender_sub_update hI sid v rfl sS.idealDelivered true hI.msgLen_eq hI.idealDel_eq
        rfl (by simp [hnotDel]) rfl (by simp [v, hnd]) (fun _ h => by simp [v, hnd] at h)
        (iff_of_true rfl (Or.inr ⟨⟨sid, hlt⟩, by simp [v]⟩))
        (by simpa only [allDelivered_update_of_delivered_eq sS sid v rfl] using hI.del_iff)
        (fun h => by simp [hnotDel] at h) hI.not_del_msgs
    by_cases hlt : sid < stringOTCount len κ
    · have hnotDel : sS.idealDelivered = false :=
        Bool.eq_false_iff.mpr fun hd => by
          obtain ⟨_, hall', _⟩ := hI.del_iff.mp hd
          exact hdel ((allDelivered_eq_true_iff sS).mp hall' ⟨sid, hlt⟩)
      by_cases hab : sS.idealAborted = true
      · refine stepCS_pure (.inr (.inr (.inr .ack))) { sS with sub := subAb } sF
          (by simp [idealStep_inr, stringOTSim, hnd, hlt, h1, hnotDel, hab, stringot_simps, subAb,
            v])
          (realStep_cs_sub_eq len κ C sid .abort rfl rfl rfl rfl hbq) ?_
        have hsF : { sF with ot := { sF.ot with aborted := true } } = sF := by
          rcases sF with ⟨_, ⟨_, _, _, a⟩⟩
          obtain rfl : a = true := hI.idealAb_eq.trans hab
          rfl
        have hsS : ({ sS with sub := subAb, idealAborted := true } :
            StringOTSimState (stringOTCount len κ)) = { sS with sub := subAb } := by
          cases sS; simp_all
        simpa only [hsF, hsS] using hpresAb hlt hnotDel
      · exact stepCS_pure (.inr (.inr (.inr .ack)))
          { sS with sub := subAb, idealAborted := true }
          { sF with ot := { sF.ot with aborted := true } }
          (idealStep_sub_abort_trig len κ h1 sid hlt hnd hI.idealDel_eq hnotDel
            (Bool.eq_false_iff.mpr hab))
          (realStep_cs_sub_eq len κ C sid .abort rfl rfl rfl rfl hbq)
          (hpresAb hlt hnotDel)
    · have hne (j : Fin (stringOTCount len κ)) : j.val ≠ sid := fun h => hlt (h ▸ j.isLt)
      refine stepCS_pure (.inr (.inr (.inr .ack))) { sS with sub := subAb } sF
        (by simp [idealStep_inr, stringOTSim, hnd, hlt, stringot_simps, subAb, v])
        (realStep_cs_sub_eq len κ C sid .abort rfl rfl rfl rfl hbq)
        (invCorruptSender_sub_update hI sid v rfl sS.idealDelivered sS.idealAborted hI.msgLen_eq
          hI.idealDel_eq hI.idealAb_eq hI.not_both rfl (by simp [v, hnd])
          (fun h => absurd h hlt)
          (by simpa only [Function.update_of_ne (hne _)] using hI.ab_iff)
          (by simpa only [allDelivered_update_of_delivered_eq sS sid v rfl] using hI.del_iff)
          (fun hd => by
            obtain ⟨c, hc, hsm⟩ := hI.del_msgs hd
            refine ⟨c, hc, hsm.trans (congrArg some ?_)⟩
            simp only [StringOTSimState.extractMsgs, Function.update_of_ne (hne _)])
          hI.not_del_msgs)

private theorem step_corruptSender_sub_deliver_active (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF)
    (hnd : (sS.sub sid).delivered = false) (hna : (sS.sub sid).aborted = false)
    (hsmT : (sS.sub sid).senderMsgs.isSome = true) (hrcF : sF.ot.receiverChoice.isSome = true) :
    StepCS len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  let v : OTState Bool := { sS.sub sid with delivered := true }
  let s1 : StringOTSimState (stringOTCount len κ) := { sS with sub := Function.update sS.sub sid v }
  have hnotDel : sS.idealDelivered = false := Bool.eq_false_iff.mpr fun hd => by
    obtain ⟨_, hall', _⟩ := hI.del_iff.mp hd
    exact absurd ((allDelivered_eq_true_iff sS).mp hall' ⟨sid, hlt⟩) (by simp [hnd])
  have habIff : sS.idealAborted = true ↔ sS.outerAborted = true ∨
      ∃ i : Fin (stringOTCount len κ), (s1.sub i.val).aborted = true := by
    simpa only [s1, update_sub_field_eq OTState.aborted sS.sub sid v rfl] using hI.ab_iff
  have hbq : fotBoolBackdoor .deliver ((realOfIdealCorruptSender sS sF).2 sid) =
      (.ack, if sid < stringOTCount len κ then
        { v with receiverChoice := sF.ot.receiverChoice } else v) := by
    simp [fotBoolBackdoor, realOfIdealCorruptSender, hlt, hsmT, hrcF, hna, v]
  have hnoTrig (hnotReady : ¬ (sS.outerAborted = false ∧ s1.allDelivered = true ∧
      sS.recvCipher.isSome = true)) : InvCorruptSender (len κ) (stringOTHashInput len κ) s1 sF :=
    invCorruptSender_sub_update hI sid v rfl sS.idealDelivered sS.idealAborted hI.msgLen_eq
      hI.idealDel_eq hI.idealAb_eq hI.not_both rfl (by simp [v, hna])
      (fun _ _ => ⟨hsmT, hrcF⟩) habIff (by simpa [hnotDel, s1] using hnotReady)
      (fun h => by simp [hnotDel] at h) hI.not_del_msgs
  have hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = false := by simp [hnd, hna]
  have hsmNoneB : (sS.sub sid).senderMsgs.isNone = false := by
    cases h : (sS.sub sid).senderMsgs <;> simp_all
  have hsim : idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      (ProbOracleComp.runWith (stringOTIdealOracle len C)
        (if s1.allDelivered && !s1.outerAborted && !s1.idealDelivered && !s1.idealAborted then
          match s1.recvCipher with
          | some c => do
            let _ ← ProbOracleComp.query (spec := IdealNetSpec)
              (.inl (0, .send (s1.extractMsgs (len κ) (stringOTHashInput len κ) c)))
            let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
            return (.inr (.inr (.inr .ack)), { s1 with idealDelivered := true })
          | none => return (.inr (.inr (.inr .ack)), s1)
        else return (.inr (.inr (.inr .ack)), s1)) sF).map
        fun ((r, sS'), sF') => (r, (sS', sF')) := by
    rw [idealStep_inr]
    simp only [stringOTSim, simDeliverSub, hda, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte,
      h0, h1, hsmNoneB, stringot_simps, OTState.status, hrcF, Bool.not_true, s1, v]
    rfl
  by_cases htrig : (s1.allDelivered && !s1.outerAborted && !s1.idealDelivered &&
      !s1.idealAborted) = true
  · have hall1 : s1.allDelivered = true := by simp_all
    have hnoOut : sS.outerAborted = false := by cases ho : sS.outerAborted <;> simp_all [s1]
    have hnoAb : sS.idealAborted = false := by cases ha : sS.idealAborted <;> simp_all [s1]
    cases hrcC : sS.recvCipher with
    | none =>
      refine stepCS_pure (.inr (.inr (.inr .ack))) s1 sF
        (by rw [hsim, ite_eq_left htrig]; simp [s1, hrcC, stringot_simps])
        (realStep_cs_sub_eq len κ C sid .deliver rfl rfl rfl rfl hbq)
        (hnoTrig fun h => by simp [hrcC] at h)
    | some c =>
      have hsmNone : sF.ot.senderMsgs = none := hI.not_del_msgs hnotDel
      let sF' : FixedLenOTState :=
        { msgLen := len κ
          ot := { senderMsgs := some (s1.extractMsgs (len κ) (stringOTHashInput len κ) c)
                  receiverChoice := sF.ot.receiverChoice
                  delivered := true
                  aborted := false } }
      refine stepCS_pure (.inr (.inr (.inr .ack))) { s1 with idealDelivered := true } sF' ?_
        (realStep_cs_sub_eq len κ C sid .deliver rfl rfl rfl rfl hbq)
        (invCorruptSender_sub_update hI sid v rfl true sS.idealAborted rfl rfl hnoAb.symm
          (by simp [hnoAb]) rfl (by simp [v, hna]) (fun _ _ => ⟨hsmT, hrcF⟩) habIff
          (iff_of_true rfl ⟨hnoOut, hall1, by simp [hrcC]⟩) (fun _ => ⟨c, hrcC, rfl⟩)
          (fun h => by simp at h))
      rw [hsim, ite_eq_left htrig]
      simp only [s1, hrcC, stringot_simps, runWith_idealCorruptInput len h0]
      simp [fotFixedLenInput, hsmNone, hI.msgLen_eq, fotFixedLenBackdoor, hrcF, hI.idealAb_eq,
        hnoAb, s1, sF', hrcC]
  · refine stepCS_pure (.inr (.inr (.inr .ack))) s1 sF
      (by rw [hsim, ite_eq_right htrig]; simp [stringot_simps])
      (realStep_cs_sub_eq len κ C sid .deliver rfl rfl rfl rfl hbq) (hnoTrig ?_)
    rintro ⟨ho, hall1, _⟩
    have hnoAb := idealAborted_false_of_allDelivered_update sid ho hna hI.ab_iff hI.sub_not_both
      hall1
    simp_all [s1]

private theorem step_corruptSender_sub_deliver (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
    StepCS len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  by_cases hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = true
  · exact stepCS_pure (.inr (.inr (.inr .ack))) sS sF
      (idealStep_sub_deliver_noop_da len κ C sid sF hda)
      (realStep_sub_deliver_noop len κ C sid (Or.inl <| by
        by_cases hlt : sid < stringOTCount len κ <;> simp [realOfIdealCorruptSender, hlt, hda])) hI
  · have hnd : (sS.sub sid).delivered = false := by cases hd : (sS.sub sid).delivered <;> simp_all
    have hna : (sS.sub sid).aborted = false := by cases ha : (sS.sub sid).aborted <;> simp_all
    by_cases hlt : sid < stringOTCount len κ
    · by_cases hsm : (sS.sub sid).senderMsgs.isNone = true
      · refine stepCS_pure (.inr (.inr (.inr .ack))) sS sF
          (by simp [idealStep_inr, stringOTSim, simDeliverSub, hda, hlt, h0, h1, hsm,
            stringot_simps])
          (realStep_sub_deliver_noop len κ C sid (Or.inr (Or.inl <| by
            cases h : (sS.sub sid).senderMsgs <;> simp_all [realOfIdealCorruptSender]))) hI
      · have hsmT : (sS.sub sid).senderMsgs.isSome = true := by
          cases h : (sS.sub sid).senderMsgs <;> simp_all
        by_cases hrcF : sF.ot.receiverChoice.isSome = true
        · exact step_corruptSender_sub_deliver_active len κ h0 h1 sid hlt hI hnd hna hsmT hrcF
        · have hrcFF : sF.ot.receiverChoice.isSome = false := Bool.eq_false_iff.mpr hrcF
          refine stepCS_pure (.inr (.inr (.inr .ack))) sS sF ?_
            (realStep_sub_deliver_noop len κ C sid (Or.inr (Or.inr <| by
              simp [realOfIdealCorruptSender, hlt, hrcFF]))) hI
          rw [idealStep_inr]
          simp [stringOTSim, simDeliverSub, hda, hlt, h0, h1, hsm, stringot_simps,
            OTState.status, hrcFF]
    · refine stepCS_pure (.inr (.inr (.inr .ack))) sS sF
        (by simp [idealStep_inr, stringOTSim, simDeliverSub, hda, hlt, h1, stringot_simps])
        (realStep_sub_deliver_noop len κ C sid (Or.inr (Or.inr <| by
          simp [realOfIdealCorruptSender, hlt, hI.sub_rc_none sid]))) hI

/-- Exact `0`-error extraction when sender `0` is corrupted and receiver `1` is honest
(`0 ∈ C ∧ 1 ∉ C`). -/
theorem eval_exec_corruptSender (len : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval := by
  have hstep (q : StringOTExecQ) (sS : StringOTSimState (stringOTCount len κ))
      (sF : FixedLenOTState)
      (hs : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
      StepCS len κ C q sS sF := by
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, sq⟩))
    · exact step_corruptSender_party len κ h0 h1 i x hs
    · exact stepCS_pure (.inl none) sS sF (idealStep_inr_inl len κ C i x sS sF)
        (realStep_inr_inl len κ C i x _) hs
    · cases nq with
      | deliverCipher =>
        exact stepCS_pure (.inr (.inl (.cipher none))) sS sF
          (idealStep_outer_deliverCipher_noop len κ C (Or.inl (by simp [h0])))
          (realStep_outer_deliverCipher_noop len κ C (Or.inl (by simp [h0]))) hs
      | corruptCipher c => exact step_corruptSender_corruptCipher len κ h0 h1 c hs
      | abort => exact step_corruptSender_abort len κ h1 hs
    · rcases sq with ⟨i, x⟩ | bq
      · exact step_corruptSender_sub_in len κ h0 h1 sid i x hs
      · cases bq with
        | query =>
          by_cases hlt : sid < stringOTCount len κ
          · exact stepCS_pure
              (.inr (.inr (.inr (.status
                { (sS.sub sid).status with receiverReady := sF.ot.receiverChoice.isSome }))))
              sS sF
              (by simpa [h0, h1] using idealStep_sub_query_of_lt len κ sid hlt (Or.inr h1) sS sF)
              (by simpa [realOfIdealCorruptSender, hlt, OTState.status] using
                realStep_sub_query_eq len κ C sid (realOfIdealCorruptSender sS sF)) hs
          · exact stepCS_pure (.inr (.inr (.inr (.status (sS.sub sid).status)))) sS sF
              (idealStep_sub_query_of_ge len κ C sid hlt sS sF)
              (by simpa [realOfIdealCorruptSender, hlt] using
                realStep_sub_query_eq len κ C sid (realOfIdealCorruptSender sS sF)) hs
        | abort => exact step_corruptSender_sub_abort len κ h1 sid hs
        | deliver => exact step_corruptSender_sub_deliver len κ h0 h1 sid hs
  refine eval_exec_stringOT_of_kernel len κ C
    (fun s => InvCorruptSender (len κ) (stringOTHashInput len κ) s.1 s.2)
    (fun s => PMF.pure (realOfIdealCorruptSender s.1 s.2))
    (fun q sS sF hs => by
      simp only [PMF.pure_bind, PMF.pure_map]
      exact (hstep q sS sF hs).1)
    (fun q sS sF hs y hy => by
      rcases y with ⟨r, sS', sF'⟩
      exact (hstep q sS sF hs).2 r sS' sF' hy) ?_ ?_ Z z
  · simp only [realOfIdealCorruptSender]
    congr 1
    refine Prod.ext rfl (funext fun sid => ?_)
    by_cases hlt : sid < stringOTCount len κ <;> simp [hlt]
  · refine
      { msgLen_eq := rfl
        idealDel_eq := rfl
        idealAb_eq := rfl
        not_both := by simp
        sub_rc_none := fun _ => rfl
        sub_not_both := fun _ => by simp
        sub_del_imp := fun _ h => by simp at h
        ab_iff := by simp
        del_iff := by
          simp only [Bool.false_eq_true, false_iff, not_and]
          intro _ h _
          have := (allDelivered_eq_true_iff ({} : StringOTSimState (stringOTCount len κ))).mp h
            ⟨0, stringOTCount_pos len κ⟩
          simp at this
        del_msgs := fun h => by simp at h
        not_del_msgs := fun _ => rfl }

end Cslib.Crypto.Protocols.UC.StringOT
