/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimCore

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
  · simp [realStep_sub, idealStep_inr, routedPure, show i ∈ C by fin_cases i <;> assumption,
      stringOTSim]
  · cases bq with
    | query => simp [realStep_sub, idealStep_inr, routedPure, fotBoolBackdoor, stringOTSim, h0, h1]
    | abort =>
      by_cases hd : (sS.sub sid).delivered = true <;>
        simp [realStep_sub, idealStep_inr, routedPure_inr, fotBoolBackdoor, stringOTSim, h1, hd,
          Function.update_eq_self]
    | deliver =>
      by_cases hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = true
      · simp [realStep_sub_deliver_noop len κ C sid (s := ({}, sS.sub)) (Or.inl hda), idealStep_inr,
          stringOTSim, simDeliverSub, hda]
      · by_cases hsid : sid < stringOTCount len κ <;>
          by_cases hc : ((sS.sub sid).senderMsgs.isSome &&
            (sS.sub sid).receiverChoice.isSome) = true <;>
          simp [realStep_sub, idealStep_inr, routedPure_inr, fotBoolBackdoor, stringOTSim,
            simDeliverSub, h0, h1, hsid, show (sS.sub sid).delivered = false by grind,
            show (sS.sub sid).aborted = false by grind, hc, Function.update_eq_self]

/-- Exact `0`-error simulation when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`). -/
theorem eval_exec_bothCorrupt (len : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval := by
  have hstep q sS sF :
      KernelStepProp len κ C (fun s => PMF.pure ({}, s.1.sub)) (fun _ _ => True) q sS sF := by
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, sq⟩))
    · exact step_inl_of_mem (by fin_cases i <;> assumption) x trivial
    · exact step_inr_inl i x trivial
    · cases nq with
      | readCipher => exact step_outer_readCipher_noop_of_mem h0 trivial
      | deliverCipher => exact step_outer_deliverCipher_noop_of_mem (Or.inl h0) trivial
      | corruptCipher _ =>
        exact ⟨by simp [realStep_outer_corruptCipher_eq, idealStep_inr, stringOTSim, h1,
          stringot_simps], fun _ _ _ _ => trivial⟩
      | abort => exact step_outer_abort_noop h1 trivial
    · exact ⟨by simpa only [PMF.pure_bind, PMF.pure_map] using
        step_bothCorrupt_sub len κ h0 h1 sid sq sS sF, fun _ _ _ _ => trivial⟩
  exact eval_exec_stringOT_of_kernel len κ C (fun _ => True) (fun s => PMF.pure ({}, s.1.sub))
    (fun q sS sF _ => (hstep q sS sF).1) (fun _ _ _ _ _ _ => trivial) rfl trivial Z z

/-! ### Case 2: Corrupted sender, honest receiver (`0 ∈ C ∧ 1 ∉ C`) -/

private structure InvCorruptSender (l M : ℕ)
    (sS : StringOTSimState (2 * l + M)) (sF : FixedLenOTState) : Prop where
  base : HonestRecvInv l M sS sF
  sub_rc_none : ∀ sid : ℕ, (sS.sub sid).receiverChoice = none
  sub_del_sm : ∀ i : Fin (2 * l + M), (sS.sub i.val).delivered = true →
    (sS.sub i.val).senderMsgs.isSome = true
  del_msgs : sS.idealDelivered = true →
    ∃ c, sS.recvCipher = some c ∧ sF.ot.senderMsgs = some (sS.extractMsgs l M c)
  not_del_msgs : sS.idealDelivered = false → sF.ot.senderMsgs = none

private noncomputable abbrev kernelCS {N : ℕ} (C : Finset (Fin 2))
    (s : StringOTSimState N × FixedLenOTState) : PMF (StringOTState × (ℕ → OTState Bool)) :=
  PMF.pure (coupledRealState C s.1 s.2 none)

private theorem stepCS_pure {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : StringOTExecQ}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (r : StringOTExecSpec q) (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState)
    (hideal : idealStep len κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hreal : realStep len κ C q (coupledRealState C sS sF none) =
      PMF.pure (r, coupledRealState C sS' sF' none))
    (hI' : InvCorruptSender (len κ) (stringOTHashInput len κ) sS' sF') :
    KernelStepProp len κ C (kernelCS C) (InvCorruptSender (len κ) (stringOTHashInput len κ))
      q sS sF :=
  kernelStep_det_pure (realOf := fun sS sF => coupledRealState C sS sF none)
    r sS' sF' hideal hreal hI'

private theorem step_corruptSender_party1 (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (x : OTInput (List Bool))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
    KernelStepProp len κ C (kernelCS C) (InvCorruptSender (len κ) (stringOTHashInput len κ))
      (.inl (1, x)) sS sF :=
  step_honestRecv_party1 len κ h1 x hI.base
    (fun _ ht => ⟨none, (PMF.mem_support_pure_iff _ _).mp ht⟩)
    (fun b hrc => by simp [kernelCS, coupledRealState_chooseSubState h1 sS sF none b hrc])
    (fun _ ht _ hnoOut hdel hnoSub => (PMF.mem_support_pure_iff _ _).mp ht ▸
      have hall := (allDelivered_eq_true_iff sS).mp hdel
      ⟨fun i => sF.ot.receiverChoice.elim false fun b =>
          ((sS.sub i).senderMsgs.map (·.select b)).getD false,
        fun i hi => by
          obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp (hI.sub_del_sm ⟨i, hi⟩ (hall ⟨i, hi⟩))
          obtain ⟨_, hb⟩ := Option.isSome_iff_exists.mp (hI.base.sub_del_rc ⟨i, hi⟩ (hall ⟨i, hi⟩))
          simp [coupledRealState, h0, h1, hi, OTState.receiverOutput, hnoSub ⟨i, hi⟩, hall ⟨i, hi⟩,
            hm, hb],
        fun c b hrc hch => let ⟨c', hc', hsm⟩ := hI.del_msgs (hI.base.del_iff.mpr
          ⟨hnoOut, hdel, by simp [hrc]⟩)
          ⟨_, Option.some.inj (hc'.symm.trans hrc) ▸ hsm,
            by cases b <;> simp [hch, StringOTSimState.extractMsgs, OTMessages.select]⟩⟩)
    hI fun _ _ => { hI with base := { hI.base with sub_del_rc := fun _ _ => rfl } }

private theorem step_corruptSender_corruptCipher (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (c : StringOTCipher)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
    KernelStepProp len κ C (kernelCS C) (InvCorruptSender (len κ) (stringOTHashInput len κ))
      (.inr (.inr (.outer (.corruptCipher c)))) sS sF := by
  by_cases hcond : ((0 : Fin 2) ∈ C && (1 : Fin 2) ∉ C && !sS.outerAborted &&
      sS.recvCipher.isNone) = true
  · have hnoOut : sS.outerAborted = false := by grind
    have hnd : sS.idealDelivered = false := by
      have : sS.recvCipher = none := Option.isNone_iff_eq_none.mp (by grind)
      cases h : sS.idealDelivered <;> simp_all [hI.base.del_iff]
    have hreal (idDel : Bool) {sF' : FixedLenOTState}
        (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice) :
        realStep len κ C (.inr (.inr (.outer (.corruptCipher c))))
            (coupledRealState C sS sF none) =
          PMF.pure (.inr (.inl .ack), coupledRealState C
            { sS with recvCipher := some c, idealDelivered := idDel } sF' none) := by
      rw [realStep_outer_corruptCipher_eq,
        ite_eq_left (by simpa [coupledRealState, h1] using hcond)]
      exact congrArg (fun st => PMF.pure (_, st)) <| Prod.ext (by simp [coupledRealState, h0, h1,
        hrc']) <| funext fun sid => by by_cases hlt : sid < stringOTCount len κ <;>
          simp [coupledRealState, h0, h1, hlt, hrc']
    by_cases hdel : sS.allDelivered = true
    · have hnoAb : sS.idealAborted = false := Bool.eq_false_iff.mpr fun ha =>
        (hI.base.ab_iff.mp ha).elim (by grind) fun ⟨i, hi⟩ =>
          hI.base.sub_not_both i ⟨(allDelivered_eq_true_iff sS).mp hdel i, hi⟩
      have hrcF := hI.base.sub_del_rc ⟨0, stringOTCount_pos len κ⟩
        ((allDelivered_eq_true_iff sS).mp hdel ⟨0, stringOTCount_pos len κ⟩)
      exact stepCS_pure (.inr (.inl .ack)) { sS with recvCipher := some c, idealDelivered := true }
        { msgLen := len κ
          ot := { senderMsgs := some (sS.extractMsgs (len κ) (stringOTHashInput len κ) c)
                  receiverChoice := sF.ot.receiverChoice, delivered := true, aborted := false } }
        (by rw [idealStep_inr]
            simp only [stringOTSim, ite_eq_left hcond,
              ite_eq_left (show ({ sS with recvCipher := some c }.allDelivered &&
                !sS.idealDelivered && !sS.idealAborted) = true by
                  simpa [StringOTSimState.allDelivered, hnd, hnoAb] using hdel),
              stringot_simps, runWith_idealCorruptInput len h0]
            simp [fotFixedLenInput, hI.not_del_msgs hnd, hI.base.msgLen_eq, fotFixedLenBackdoor,
              hrcF, hI.base.idealAb_eq, hnoAb,
              show { sS with recvCipher := some c, idealAborted := false }.extractMsgs
                (len κ) (stringOTHashInput len κ) c =
                sS.extractMsgs (len κ) (stringOTHashInput len κ) c from rfl])
        (hreal true rfl)
        { hI with
          base := { hI.base with
            msgLen_eq := rfl, idealDel_eq := rfl, idealAb_eq := hnoAb.symm
            not_both := by simp [hnoAb]
            del_iff := by simpa [hnoOut, StringOTSimState.allDelivered] using hdel }
          del_msgs := fun _ => ⟨c, rfl, rfl⟩, not_del_msgs := fun h => by simp at h }
    · exact stepCS_pure (.inr (.inl .ack)) { sS with recvCipher := some c } sF
        (by rw [idealStep_inr]
            simp only [stringOTSim, ite_eq_left hcond, StringOTSimState.allDelivered,
              show (List.finRange (stringOTCount len κ)).all (fun i => (sS.sub i.val).delivered) =
                false from Bool.eq_false_iff.mpr hdel, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, stringot_simps])
        (hreal sS.idealDelivered rfl)
        { hI with
          base := { hI.base with del_iff := iff_of_false (by simp [hnd]) fun ⟨_, hd, _⟩ => hdel hd }
          del_msgs := fun h => by simp [hnd] at h }
  · exact stepCS_pure (.inr (.inl .ack)) sS sF
      (by rw [idealStep_inr]
          simp only [stringOTSim, ite_eq_right hcond, stringot_simps])
      (by rw [realStep_outer_corruptCipher_eq,
            ite_eq_right (by simpa [coupledRealState, h1] using hcond)]) hI

private theorem step_corruptSender_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
    KernelStepProp len κ C (kernelCS C) (InvCorruptSender (len κ) (stringOTHashInput len κ))
      (.inr (.inr (.outer .abort))) sS sF :=
  step_coupled_honestRecv_outer_abort len κ h1 hI.base
    (fun _ ht => ⟨none, (PMF.mem_support_pure_iff _ _).mp ht⟩)
    (fun _ ht hdel i hi => by
      simp [(PMF.mem_support_pure_iff _ _).mp ht, coupledRealState, h0, hi,
        hI.sub_del_sm ⟨i, hi⟩ ((allDelivered_eq_true_iff sS).mp hdel ⟨i, hi⟩)])
    (by simp [kernelCS, coupledRealState, h1]) hI fun hnd =>
      { hI with
        base := hI.base.outer_abort hnd, del_msgs := fun h => by simp [hnd] at h
        not_del_msgs := fun _ => hI.not_del_msgs hnd }

private theorem invCorruptSender_sub_update {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF sF' : FixedLenOTState}
    (hI : InvCorruptSender l M sS sF) (sid : ℕ) (v : OTState Bool)
    (hvRc : v.receiverChoice = (sS.sub sid).receiverChoice) (idDel idAb : Bool)
    (hbase : HonestRecvInv l M
      { sS with sub := Function.update sS.sub sid v, idealDelivered := idDel, idealAborted := idAb }
      sF')
    (hsubDel : sid < 2 * l + M → v.delivered = true → v.senderMsgs.isSome = true)
    (hdelMsgs : idDel = true → ∃ c, sS.recvCipher = some c ∧ sF'.ot.senderMsgs =
      some (({ sS with sub := Function.update sS.sub sid v } :
        StringOTSimState (2 * l + M)).extractMsgs l M c))
    (hnotDelMsgs : idDel = false → sF'.ot.senderMsgs = none) :
    InvCorruptSender l M
      { sS with sub := Function.update sS.sub sid v, idealDelivered := idDel, idealAborted := idAb }
      sF' :=
  ⟨hbase,
   fun j => (update_sub_field_eq OTState.receiverChoice sS.sub sid v hvRc j).trans
     (hI.sub_rc_none j),
   fun j hj => by grind [hI.sub_del_sm, Function.update_self, Function.update_of_ne],
   hdelMsgs, hnotDelMsgs⟩

private theorem step_corruptSender_sub_in (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (sid : ℕ) (i : Fin 2) (x : OTInput Bool)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
    KernelStepProp len κ C (kernelCS C) (InvCorruptSender (len κ) (stringOTHashInput len κ))
      (.inr (.inr (.sub sid (.inl (i, x))))) sS sF := by
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · let v := (fotBoolInput 0 x (sS.sub sid)).2
    refine stepCS_pure (.inr (.inr (.inl (fotBoolInput 0 x (sS.sub sid)).1)))
      { sS with sub := Function.update sS.sub sid v } sF
      (idealStep_sub_in_of_mem len κ sid h0 x sS sF) (by
        rw [realStep_sub, routedPure_inl, ite_eq_left h0,
          show fotBoolInput 0 x ((coupledRealState C sS sF none).2 sid) =
            let p := fotBoolInput 0 x (sS.sub sid)
            (p.1, if sid < stringOTCount len κ then
              { p.2 with receiverChoice := sF.ot.receiverChoice } else p.2) by
            cases x <;> by_cases hlt : sid < stringOTCount len κ <;>
              simp [fotBoolInput, coupledRealState, h0, h1, hlt]
            split_ifs <;> rfl]
        exact congrArg PMF.pure <| Prod.ext rfl <| Prod.ext rfl <| funext fun j => by
          by_cases hj : j = sid <;> simp [coupledRealState, h0, h1, v, hj, Function.update_of_ne])
      (invCorruptSender_sub_update hI sid v (fotBoolInput_receiverChoice_of_zero x _)
        sS.idealDelivered sS.idealAborted
        (hI.base.sub_update sid v sS.idealDelivered sS.idealAborted hI.base.msgLen_eq
          hI.base.idealDel_eq hI.base.idealAb_eq hI.base.not_both rfl
          (fun hlt => by simpa [v] using hI.base.sub_not_both ⟨sid, hlt⟩)
          (fun hlt hd => hI.base.sub_del_rc ⟨sid, hlt⟩
            ((fotBoolInput_delivered 0 x _).symm.trans hd))
          (by simpa only [update_sub_field_eq OTState.aborted sS.sub sid v
                (fotBoolInput_aborted 0 x _)] using hI.base.ab_iff)
          (by simpa only [allDelivered_update_of_delivered_eq sS sid v
                (fotBoolInput_delivered 0 x _)] using hI.base.del_iff))
        (fun hlt hd => by
          have hs := hI.sub_del_sm ⟨sid, hlt⟩ ((fotBoolInput_delivered 0 x _).symm.trans hd)
          rwa [fotBoolInput_senderMsgs_mono x hs])
        (fun hd => let ⟨c, hc, hsm⟩ := hI.del_msgs hd
          ⟨c, hc, hsm.trans (congrArg some (by simp [StringOTSimState.extractMsgs,
            fun j : Fin (stringOTCount len κ) =>
              show (Function.update sS.sub sid v j.val).senderMsgs = (sS.sub j.val).senderMsgs by
                have := hI.sub_del_sm j
                  ((allDelivered_eq_true_iff sS).mp (hI.base.del_iff.mp hd).2.1 j)
                grind [fotBoolInput_senderMsgs_mono, Function.update_self,
                  Function.update_of_ne]]))⟩)
        hI.not_del_msgs)
  · exact step_sub_in_of_notMem sid h1 x hI

private theorem step_corruptSender_sub_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
    KernelStepProp len κ C (kernelCS C) (InvCorruptSender (len κ) (stringOTHashInput len κ))
      (.inr (.inr (.sub sid (.inr .abort)))) sS sF :=
  step_honestRecv_sub_abort len κ h1 sid hI.base
    (fun _ ht => ⟨none, (PMF.mem_support_pure_iff _ _).mp ht⟩)
    (fun idAb _ hsm' hrc' => by
      simp [kernelCS, coupledRealState_sub_abort C sid idAb none hsm' hrc']) hI
    (fun hnd _ hnotDel hb => invCorruptSender_sub_update hI sid
      { sS.sub sid with aborted := true } rfl sS.idealDelivered true hb
      (fun _ h => by simp [hnd] at h) (fun h => by simp [hnotDel] at h) hI.not_del_msgs)
    (fun _ hlt hb => invCorruptSender_sub_update hI sid { sS.sub sid with aborted := true }
      rfl sS.idealDelivered sS.idealAborted hb (fun h => absurd h hlt)
      (fun hd => let ⟨c, hc, hsm⟩ := hI.del_msgs hd
        have hne (j : Fin (stringOTCount len κ)) : j.val ≠ sid := fun h => hlt (h ▸ j.isLt)
        ⟨c, hc, hsm.trans (congrArg some (by simp only [StringOTSimState.extractMsgs,
          Function.update_of_ne (hne _)]))⟩) hI.not_del_msgs)

private theorem step_corruptSender_sub_deliver (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
    KernelStepProp len κ C (kernelCS C) (InvCorruptSender (len κ) (stringOTHashInput len κ))
      (.inr (.inr (.sub sid (.inr .deliver)))) sS sF :=
  step_honestRecv_sub_deliver len κ h1 sid hI.base
    (fun _ ht => ⟨none, (PMF.mem_support_pure_iff _ _).mp ht, fun hn => absurd h0 hn⟩)
    (fun _ => Or.inr (hI.sub_rc_none sid)) (fun _ => hI.not_del_msgs)
    (fun idDel _ hsm' hrc' => by
      simp [kernelCS, coupledRealState_sub_deliver C sid idDel none hsm' (fun _ => hrc')]) hI
    (fun hlt hnd _ _ _ hsm1 hb => invCorruptSender_sub_update hI sid
      { sS.sub sid with delivered := true } rfl sS.idealDelivered sS.idealAborted hb
      (fun _ _ => hsm1 h0)
      (fun h => by simp [hI.base.idealDelivered_false_of_sub_not_delivered hlt hnd] at h)
      hI.not_del_msgs)
    (fun c _ _ _ _ hrcC _ hsm1 hb => by
      simp only [h0, ↓reduceIte] at hb ⊢
      exact invCorruptSender_sub_update hI sid { sS.sub sid with delivered := true } rfl true
        sS.idealAborted hb (fun _ _ => hsm1 h0) (fun _ => ⟨c, hrcC, rfl⟩) (fun h => by simp at h))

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
  have hstep q sS sF (hs : InvCorruptSender (len κ) (stringOTHashInput len κ) sS sF) :
      KernelStepProp len κ C (kernelCS C) (InvCorruptSender (len κ) (stringOTHashInput len κ))
        q sS sF := by
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, sq⟩))
    · fin_cases i
      · exact step_inl_of_mem h0 x hs
      · exact step_corruptSender_party1 len κ h0 h1 x hs
    · exact step_inr_inl i x hs
    · cases nq with
      | readCipher => exact step_outer_readCipher_noop_of_mem h0 hs
      | deliverCipher => exact step_outer_deliverCipher_noop_of_mem (Or.inl h0) hs
      | corruptCipher c => exact step_corruptSender_corruptCipher len κ h0 h1 c hs
      | abort => exact step_corruptSender_abort len κ h0 h1 hs
    · rcases sq with ⟨i, x⟩ | bq
      · exact step_corruptSender_sub_in len κ h0 h1 sid i x hs
      · cases bq with
        | query =>
          exact step_sub_query_of_coupled (Or.inr h1) sid
            (fun _ ht => ⟨none, (PMF.mem_support_pure_iff _ _).mp ht, fun hn => absurd h0 hn⟩) hs
        | abort => exact step_corruptSender_sub_abort len κ h1 sid hs
        | deliver => exact step_corruptSender_sub_deliver len κ h0 h1 sid hs
  exact eval_exec_stringOT_of_kernel len κ C
    (fun s => InvCorruptSender (len κ) (stringOTHashInput len κ) s.1 s.2) (kernelCS C)
    (fun q sS sF hs => (hstep q sS sF hs).1)
    (fun q sS sF hs y hy => (hstep q sS sF hs).2 y.1 y.2.1 y.2.2 hy)
    (by simp [kernelCS, coupledRealState_init])
    ⟨HonestRecvInv.init (stringOTCount_pos len κ), fun _ => rfl, fun _ h => by simp at h,
      fun h => by simp at h, fun _ => rfl⟩ Z z

end Cslib.Crypto.Protocols.UC.StringOT
