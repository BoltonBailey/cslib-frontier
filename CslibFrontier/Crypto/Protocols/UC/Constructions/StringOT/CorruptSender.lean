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
  rcases sq with ⟨i, x⟩ | (⟨⟩ | ⟨⟩ | ⟨⟩)
  · simp [realStep_sub, idealStep_inr, routedPure, show i ∈ C by fin_cases i <;> assumption,
      stringOTSim]
  · simp [realStep_sub, idealStep_inr, routedPure, fotBoolBackdoor, stringOTSim, h0, h1]
  · by_cases hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = true
    · simp [realStep_sub_deliver_noop len κ C sid (s := ({}, sS.sub)) (Or.inl hda), idealStep_inr,
        stringOTSim, simDeliverSub, hda]
    · by_cases hsid : sid < stringOTCount len κ <;> by_cases hc :
        ((sS.sub sid).senderMsgs.isSome && (sS.sub sid).receiverChoice.isSome) = true <;>
        simp [realStep_sub, idealStep_inr, routedPure_inr, fotBoolBackdoor, stringOTSim,
          simDeliverSub, h0, h1, hsid, show (sS.sub sid).delivered = false by grind,
          show (sS.sub sid).aborted = false by grind, hc, Function.update_eq_self]
  · by_cases hd : (sS.sub sid).delivered = true <;>
      simp [realStep_sub, idealStep_inr, routedPure_inr, fotBoolBackdoor, stringOTSim, h1, hd,
        Function.update_eq_self]

/-- Exact `0`-error simulation when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`). -/
theorem eval_exec_bothCorrupt (len : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval :=
  let hstep q sS sF : KernelStepProp len κ C (fun s => PMF.pure ({}, s.1.sub))
      (fun _ _ => True) q sS sF := match q with
    | .inl (i, x) => step_inl_of_mem (by fin_cases i <;> assumption) x trivial
    | .inr (.inl (i, x)) => step_inr_inl i x trivial
    | .inr (.inr (.outer .readCipher)) => step_outer_readCipher_noop_of_mem h0 trivial
    | .inr (.inr (.outer .deliverCipher)) =>
        step_outer_deliverCipher_noop_of_mem (Or.inl h0) trivial
    | .inr (.inr (.outer (.corruptCipher _))) =>
        ⟨by simp [realStep_outer_corruptCipher_eq, idealStep_inr, stringOTSim, h1, stringot_simps],
          fun _ _ _ _ => trivial⟩
    | .inr (.inr (.outer .abort)) => step_outer_abort_noop h1 trivial
    | .inr (.inr (.sub sid sq)) =>
        ⟨by simpa only [PMF.pure_bind, PMF.pure_map] using
          step_bothCorrupt_sub len κ h0 h1 sid sq sS sF, fun _ _ _ _ => trivial⟩
  eval_exec_stringOT_of_kernel len κ C (fun _ => True) (fun s => PMF.pure ({}, s.1.sub))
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

private abbrev InvCS (len : ℕ → ℕ) (κ : ℕ) :=
  InvCorruptSender (len κ) (stringOTHashInput len κ)

private abbrev StepCS (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : StringOTExecQ) :=
  KernelStepProp len κ C (kernelCS C) (InvCS len κ) q

section CorruptSenderSteps

variable {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
variable {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}

private theorem stepCS_pure {q : StringOTExecQ} (r : StringOTExecSpec q)
    (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState)
    (hideal : idealStep len κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hreal : realStep len κ C q (coupledRealState C sS sF none) =
      PMF.pure (r, coupledRealState C sS' sF' none))
    (hI' : InvCS len κ sS' sF') : StepCS len κ C q sS sF :=
  kernelStep_det_pure (realOf := fun sS sF => coupledRealState C sS sF none)
    r sS' sF' hideal hreal hI'

private theorem step_corruptSender_party1 (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x : OTInput (List Bool)) (hI : InvCS len κ sS sF) : StepCS len κ C (.inl (1, x)) sS sF :=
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

private theorem step_corruptSender_corruptCipher (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (c : StringOTCipher) (hI : InvCS len κ sS sF) :
    StepCS len κ C (.inr (.inr (.outer (.corruptCipher c)))) sS sF :=
  if hcond : sS.outerAborted = false ∧ sS.recvCipher = none then
    let ⟨hnoOut, hnoRc⟩ := hcond
    have hnd : sS.idealDelivered = false := by grind [hI.base.del_iff]
    have hreal : realStep len κ C (.inr (.inr (.outer (.corruptCipher c))))
        (coupledRealState C sS sF none) = PMF.pure (.inr (.inl .ack),
          coupledRealState C { sS with recvCipher := some c } sF none) := by
      simp [realStep_outer_corruptCipher_eq, coupledRealState, h0, h1, hnoOut, hnoRc]
    match hdel : sS.allDelivered with
    | true =>
      have hdelAll := (allDelivered_eq_true_iff sS).mp hdel
      have hnoAb : sS.idealAborted = false := by grind [hI.base.ab_iff, hI.base.sub_not_both]
      have hextr : ({ sS with
          recvCipher := some c, outerAborted := false, idealDelivered := false,
          idealAborted := false }).extractMsgs (len κ) (stringOTHashInput len κ) c =
          sS.extractMsgs (len κ) (stringOTHashInput len κ) c := rfl
      stepCS_pure (.inr (.inl .ack)) { sS with recvCipher := some c, idealDelivered := true }
        ⟨len κ, ⟨some (sS.extractMsgs (len κ) (stringOTHashInput len κ) c),
          sF.ot.receiverChoice, true, false⟩⟩
        (by simp [idealStep_inr, stringOTSim, h0, h1, hnoOut, hnoRc, StringOTSimState.allDelivered,
          hdelAll, hnd, hnoAb, stringot_simps, runWith_idealCorruptInput len h0, fotFixedLenInput,
          hI.not_del_msgs hnd, hI.base.msgLen_eq, fotFixedLenBackdoor,
          hI.base.sub_del_rc ⟨0, stringOTCount_pos len κ⟩ (hdelAll ⟨0, _⟩), hI.base.idealAb_eq,
          fitOTMessages_extractMsgs, hextr])
        (by simpa [coupledRealState, h0, h1] using hreal)
        ⟨⟨rfl, rfl, hnoAb.symm, by simp [hnoAb], hI.base.sub_not_both, hI.base.sub_del_rc,
          hI.base.ab_iff, by simp [hnoOut, StringOTSimState.allDelivered, hdelAll]⟩,
          hI.sub_rc_none, hI.sub_del_sm, fun _ => ⟨c, rfl, rfl⟩, fun h => by simp at h⟩
    | false =>
      have hdel' : (List.finRange _).all (fun i => (sS.sub i.val).delivered) = false := hdel
      stepCS_pure (.inr (.inl .ack)) { sS with recvCipher := some c } sF (by simp [idealStep_inr,
        stringOTSim, h0, h1, hnoOut, hnoRc, StringOTSimState.allDelivered, hdel', stringot_simps])
        hreal ⟨{ hI.base with del_iff := by simp [hnd, StringOTSimState.allDelivered, hdel'] },
        hI.sub_rc_none, hI.sub_del_sm, fun h => by simp [hnd] at h, fun _ => hI.not_del_msgs hnd⟩
  else by
    cases h1' : sS.outerAborted <;> cases h2' : sS.recvCipher <;>
      exact stepCS_pure (.inr (.inl .ack)) sS sF
        (by simp_all [idealStep_inr, stringOTSim, stringot_simps])
        (by simp_all [realStep_outer_corruptCipher_eq, coupledRealState]) hI

private theorem invCorruptSender_sub_update {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF sF' : FixedLenOTState}
    (hI : InvCorruptSender l M sS sF) (sid : ℕ) (v : OTState Bool) (idDel idAb : Bool)
    (hbase : HonestRecvInv l M
      { sS with sub := Function.update sS.sub sid v, idealDelivered := idDel, idealAborted := idAb }
      sF')
    (hsubDel : sid < 2 * l + M → v.delivered = true → v.senderMsgs.isSome = true)
    (hdelMsgs : idDel = true → ∃ c, sS.recvCipher = some c ∧ sF'.ot.senderMsgs =
      some (({ sS with sub := Function.update sS.sub sid v } :
        StringOTSimState (2 * l + M)).extractMsgs l M c))
    (hnotDelMsgs : idDel = false → sF'.ot.senderMsgs = none)
    (hvRc : v.receiverChoice = (sS.sub sid).receiverChoice := by rfl) :
    InvCorruptSender l M
      { sS with sub := Function.update sS.sub sid v, idealDelivered := idDel, idealAborted := idAb }
      sF' :=
  ⟨hbase,
   fun j => (update_sub_field_eq OTState.receiverChoice sS.sub sid v hvRc j).trans
     (hI.sub_rc_none j),
   fun j hj => by grind [hI.sub_del_sm, Function.update_self, Function.update_of_ne],
   hdelMsgs, hnotDelMsgs⟩

private theorem step_corruptSender_sub_in (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (sid : ℕ) (i : Fin 2) (x : OTInput Bool) (hI : InvCS len κ sS sF) :
    StepCS len κ C (.inr (.inr (.sub sid (.inl (i, x))))) sS sF :=
  match i with
  | ⟨0, _⟩ =>
    let v := (fotBoolInput 0 x (sS.sub sid)).2
    stepCS_pure (.inr (.inr (.inl (fotBoolInput 0 x (sS.sub sid)).1)))
      { sS with sub := Function.update sS.sub sid v } sF
      (idealStep_sub_in_of_mem len κ sid h0 x sS sF) (by
        simp only [realStep_sub, routedPure_inl, Fin.mk_zero, h0, ↓reduceIte]
        cases x <;>
          simp only [fotBoolInput, coupledRealState, h0, h1, ↓reduceIte, not_true_eq_false, v] <;>
          split_ifs <;>
          exact congrArg PMF.pure <| Prod.ext rfl <| Prod.ext rfl <| funext fun j => by
            rcases eq_or_ne j sid with rfl | hj <;> by_cases hlt : j < stringOTCount len κ <;>
              simp [Function.update_of_ne, *])
      (invCorruptSender_sub_update hI sid v sS.idealDelivered sS.idealAborted
        (hI.base.sub_update sid v sS.idealDelivered sS.idealAborted hI.base.msgLen_eq
          hI.base.idealDel_eq hI.base.idealAb_eq hI.base.not_both rfl
          (fun hlt => by simpa [v] using hI.base.sub_not_both ⟨sid, hlt⟩)
          (fun hlt hd => hI.base.sub_del_rc ⟨sid, hlt⟩ (by simpa [v] using hd))
          (by simp only [update_sub_field_eq OTState.aborted sS.sub sid v
            (fotBoolInput_aborted 0 x _), hI.base.ab_iff])
          ((allDelivered_update_of_delivered_eq sS sid v (fotBoolInput_delivered 0 x _)).symm ▸
            hI.base.del_iff))
        (fun hlt hd => let hs := hI.sub_del_sm ⟨sid, hlt⟩ (by simpa [v] using hd)
          by simpa [v, fotBoolInput_senderMsgs_mono x hs] using hs)
        (fun hd => let ⟨c, hc, hsm⟩ := hI.del_msgs hd
          ⟨c, hc, hsm.trans <| congrArg some <| by
            simp [StringOTSimState.extractMsgs, fun j : Fin (stringOTCount len κ) =>
              show (Function.update sS.sub sid v j.val).senderMsgs = (sS.sub j.val).senderMsgs by
                grind [hI.sub_del_sm j ((allDelivered_eq_true_iff sS).mp
                  (hI.base.del_iff.mp hd).2.1 j), fotBoolInput_senderMsgs_mono,
                  Function.update_self, Function.update_of_ne]]⟩)
        hI.not_del_msgs (fotBoolInput_receiverChoice_of_zero x _))
  | ⟨1, _⟩ => step_sub_in_of_notMem sid h1 x hI

private theorem step_corruptSender_sub_abort (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    (hI : InvCS len κ sS sF) : StepCS len κ C (.inr (.inr (.sub sid (.inr .abort)))) sS sF :=
  step_honestRecv_sub_abort len κ h1 sid hI.base
    (fun _ ht => ⟨none, (PMF.mem_support_pure_iff _ _).mp ht⟩)
    (fun idAb _ hsm' hrc' => by
      simp [kernelCS, coupledRealState_sub_abort C sid idAb none hsm' hrc']) hI
    (fun hnd _ hnotDel hb => invCorruptSender_sub_update hI sid _ sS.idealDelivered true hb
      (fun _ h => by simp [hnd] at h) (fun h => by simp [hnotDel] at h) hI.not_del_msgs)
    (fun _ hlt hb => invCorruptSender_sub_update hI sid _ sS.idealDelivered sS.idealAborted hb
      (fun h => absurd h hlt) (fun hd => let ⟨c, hc, hsm⟩ := hI.del_msgs hd
        ⟨c, hc, hsm.trans (congrArg some (by simp only [StringOTSimState.extractMsgs,
          Function.update_of_ne (fun h : (_ : Fin (stringOTCount len κ)).val = sid =>
            hlt (h ▸ Fin.isLt _))]))⟩) hI.not_del_msgs)

private theorem step_corruptSender_sub_deliver (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (sid : ℕ) (hI : InvCS len κ sS sF) :
    StepCS len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF :=
  step_honestRecv_sub_deliver len κ h1 sid hI.base
    (fun _ ht => ⟨none, (PMF.mem_support_pure_iff _ _).mp ht, fun hn => absurd h0 hn⟩)
    (fun _ => Or.inr (hI.sub_rc_none sid)) (fun _ => hI.not_del_msgs)
    (fun idDel _ hsm' hrc' => by
      simp [kernelCS, coupledRealState_sub_deliver C sid idDel none hsm' (fun _ => hrc')]) hI
    (fun hlt hnd _ _ _ hsm1 hb => invCorruptSender_sub_update hI sid _ sS.idealDelivered
      sS.idealAborted hb (fun _ _ => hsm1 h0)
      (fun h => by simp [hI.base.idealDelivered_false_of_sub_not_delivered hlt hnd] at h)
      hI.not_del_msgs)
    (fun c _ _ _ _ hrcC _ hsm1 hb => by
      simp only [h0, ↓reduceIte] at hb ⊢
      exact invCorruptSender_sub_update hI sid _ true sS.idealAborted hb (fun _ _ => hsm1 h0)
        (fun _ => ⟨c, hrcC, rfl⟩) (fun h => by simp at h))

end CorruptSenderSteps

/-- Exact `0`-error extraction when sender `0` is corrupted and receiver `1` is honest
(`0 ∈ C ∧ 1 ∉ C`). -/
theorem eval_exec_corruptSender (len : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval :=
  let hstep q sS sF (hs : InvCS len κ sS sF) : StepCS len κ C q sS sF := match q with
    | .inl (⟨0, _⟩, x) => step_inl_of_mem h0 x hs
    | .inl (⟨1, _⟩, x) => step_corruptSender_party1 h0 h1 x hs
    | .inr (.inl (i, x)) => step_inr_inl i x hs
    | .inr (.inr (.outer .readCipher)) => step_outer_readCipher_noop_of_mem h0 hs
    | .inr (.inr (.outer .deliverCipher)) => step_outer_deliverCipher_noop_of_mem (Or.inl h0) hs
    | .inr (.inr (.outer (.corruptCipher c))) => step_corruptSender_corruptCipher h0 h1 c hs
    | .inr (.inr (.outer .abort)) => step_coupled_honestRecv_outer_abort len κ h1 hs.base
        (fun _ ht => ⟨none, (PMF.mem_support_pure_iff _ _).mp ht⟩)
        (fun _ ht hdel i hi => by
          simp [(PMF.mem_support_pure_iff _ _).mp ht, coupledRealState, h0, hi,
            hs.sub_del_sm ⟨i, hi⟩ ((allDelivered_eq_true_iff sS).mp hdel ⟨i, hi⟩)])
        (by simp [kernelCS, coupledRealState, h1]) hs fun hnd =>
          ⟨hs.base.outer_abort hnd, hs.sub_rc_none, hs.sub_del_sm,
            fun h => by simp [hnd] at h, fun _ => hs.not_del_msgs hnd⟩
    | .inr (.inr (.sub sid (.inl (i, x)))) => step_corruptSender_sub_in h0 h1 sid i x hs
    | .inr (.inr (.sub sid (.inr .query))) => step_sub_query_of_coupled (Or.inr h1) sid
        (fun _ ht => ⟨none, (PMF.mem_support_pure_iff _ _).mp ht, fun hn => absurd h0 hn⟩) hs
    | .inr (.inr (.sub sid (.inr .deliver))) => step_corruptSender_sub_deliver h0 h1 sid hs
    | .inr (.inr (.sub sid (.inr .abort))) => step_corruptSender_sub_abort h1 sid hs
  eval_exec_stringOT_of_kernel len κ C (fun s => InvCS len κ s.1 s.2) (kernelCS C)
    (fun q sS sF hs => (hstep q sS sF hs).1)
    (fun q sS sF hs y hy => (hstep q sS sF hs).2 y.1 y.2.1 y.2.2 hy)
    (by simp [kernelCS, coupledRealState_init])
    ⟨HonestRecvInv.init (stringOTCount_pos len κ), fun _ => rfl, fun _ h => by simp at h,
      fun h => by simp at h, fun _ => rfl⟩ Z z

end Cslib.Crypto.Protocols.UC.StringOT
