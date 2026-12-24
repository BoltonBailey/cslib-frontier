/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimCore
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Exact Simulation of `stringOTProtocol` When Both Parties Are Honest (`C = ∅`)

This module proves exact distributional equality (`advantage = 0`) between `stringOTProtocol len`
with `dummyAdversary` and `fotFixedLen len` with `stringOTSim len` when neither party is corrupted
(`0 ∉ C ∧ 1 ∉ C`). Because the systematic branch matrices `[I_l | H₀ | 0]` and `[0 | H₁ | I_l]`
are full row rank on `S = ∅` for every `(H₀, H₁)`, `readCipher` produces exact uniform
ciphertexts and exact uniform preimages on the corresponding fibers, while `deliverCipher`
deterministically forwards `sentCipher` to honest receiver `1`.

## Main results

* `Cslib.Crypto.Protocols.UC.StringOT.eval_exec_bothHonest`: exact equality for `0 ∉ C ∧ 1 ∉ C`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.StringOT

open Cslib.BitString
open Cslib.BitString.LinearHash
open Cslib.Probability
open scoped Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.StringOT

private structure InvBothHonest (l M : ℕ)
    (sS : StringOTSimState (2 * l + M)) (sF : FixedLenOTState) : Prop where
  base : HonestRecvInv l M sS sF
  sub_empty : ∀ sid : ℕ, (sS.sub sid).senderMsgs = none ∧ (sS.sub sid).receiverChoice = none
  sub_ge_nd : ∀ sid : ℕ, 2 * l + M ≤ sid → (sS.sub sid).delivered = false
  sub_del_sm : ∀ i : Fin (2 * l + M), (sS.sub i.val).delivered = true →
    sF.ot.senderMsgs.isSome = true
  cipher_imp : sS.sentCipher.isSome = true → sF.ot.senderMsgs.isSome = true
  recv_imp : ∀ c, sS.recvCipher = some c → sS.sentCipher = some c
  msgs_len : ∀ msgs, sF.ot.senderMsgs = some msgs → msgs.m₀.length = l ∧ msgs.m₁.length = l

private noncomputable def maskLawBH (l M : ℕ) (msgs : OTMessages (List Bool))
    (sS : StringOTSimState (2 * l + M)) : PMF (BitString (2 * l + M) × BitString (2 * l + M)) :=
  match sS.sentCipher with
  | none =>
    (PMF.uniformOfFintype (BitString (2 * l + M))).bind fun r0 =>
      (PMF.uniformOfFintype (BitString (2 * l + M))).map fun r1 => (r0, r1)
  | some c =>
    (PMF.uniformOfFinset
      (fibSet (branchMat false l M (block (ofList (l * M) c.seed0))) ∅ 0
        (ofList l c.ct0 + ofList l msgs.m₀))
      (fibSet_nonempty (isSurjOn_branchMat_empty false l M _) 0 _)).bind fun r0 =>
    (PMF.uniformOfFinset
      (fibSet (branchMat true l M (block (ofList (l * M) c.seed1))) ∅ 0
        (ofList l c.ct1 + ofList l msgs.m₁))
      (fibSet_nonempty (isSurjOn_branchMat_empty true l M _) 0 _)).map fun r1 => (r0, r1)

private theorem bh_supp {l M : ℕ} {C : Finset (Fin 2)}
    {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}
    {t : StringOTState × (ℕ → OTState Bool)}
    (ht : t ∈ (senderMaskKernel C (maskLawBH l M) (sS, sF)).support) :
    ∃ om, t = coupledRealState C sS sF om ∧ om.isSome = sF.ot.senderMsgs.isSome ∧
      ∀ msgs, sF.ot.senderMsgs = some msgs → ∃ p, om = some p ∧ p ∈ (maskLawBH l M msgs sS).support
    := by
  dsimp only [senderMaskKernel] at ht
  cases hsm : sF.ot.senderMsgs with
  | none => supp_cases ht [hsm]; exact ⟨none, rfl, rfl, fun _ h => by cases h⟩
  | some _ =>
    supp_cases ht [hsm] with ⟨p, hp, hEq⟩
    exact ⟨some p, hEq.symm, rfl, fun _ hm => ⟨p, rfl, Option.some.inj hm ▸ hp⟩⟩

private theorem step_bothHonest_party0 (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (x : OTInput (List Bool))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    KernelStepProp len κ C (senderMaskKernel C (maskLawBH (len κ) (stringOTHashInput len κ)))
      (InvBothHonest (len κ) (stringOTHashInput len κ)) (.inl (0, x)) sS sF :=
  step_honestSender_party0 len κ h0 x hI.base.msgLen_eq
    (fun _ hsm => by
      have hsc : sS.sentCipher = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hc =>
        absurd (hI.cipher_imp (by simp [hc])) (by simp [hsm])
      simp [maskLawBH, hsc])
    hI fun _ _ =>
      { hI with
        base := { hI.base with }
        sub_del_sm := fun _ _ => rfl, cipher_imp := fun _ => rfl
        msgs_len := fun _ hm => Option.some.inj hm ▸
          ⟨length_fitOTMessages_m₀ _ _, length_fitOTMessages_m₁ _ _⟩ }

private theorem step_bothHonest_party1 (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (x : OTInput (List Bool))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    KernelStepProp len κ C (senderMaskKernel C (maskLawBH (len κ) (stringOTHashInput len κ)))
      (InvBothHonest (len κ) (stringOTHashInput len κ)) (.inl (1, x)) sS sF := by
  refine step_honestRecv_party1 len κ h1 x hI.base
    (fun _ ht => (bh_supp ht).imp fun _ h => h.1)
    (fun b hrc => by
      dsimp only [senderMaskKernel]
      cases h : sF.ot.senderMsgs <;>
        simp [h, PMF.map_comp, Function.comp_def, coupledRealState_chooseSubState h1 sS sF _ b hrc])
    (fun _ ht _ _ hdel hnoSub => ?_) hI fun _ _ =>
      { hI with base := { hI.base with sub_del_rc := fun _ _ => rfl } }
  obtain ⟨_, rfl, _, hsup⟩ := bh_supp ht
  have hall := (allDelivered_eq_true_iff sS).mp hdel
  obtain ⟨msgs, hsm⟩ := Option.isSome_iff_exists.mp
    (hI.sub_del_sm ⟨0, stringOTCount_pos len κ⟩ (hall ⟨0, stringOTCount_pos len κ⟩))
  obtain ⟨⟨r0, r1⟩, rfl, hp⟩ := hsup msgs hsm
  refine ⟨fun i => if h : i < stringOTCount len κ then
      if sF.ot.receiverChoice = some true then r1 ⟨i, h⟩ else r0 ⟨i, h⟩ else false,
    fun i hi => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hI.base.sub_del_rc ⟨i, hi⟩ (hall ⟨i, hi⟩))
      cases b <;> simp [coupledRealState, h0, h1, hi, OTState.receiverOutput, hnoSub ⟨i, hi⟩,
        hall ⟨i, hi⟩, hb, OTMessages.select],
    fun c b hrc hch => by
      rw [maskLawBH, hI.recv_imp c hrc] at hp
      supp_cases hp [PMF.mem_support_uniformOfFinset_iff, mem_fibSet] with
        ⟨_, ⟨_, hr0⟩, _, ⟨_, hr1⟩, rfl, rfl⟩
      obtain ⟨hl0, hl1⟩ := hI.msgs_len msgs hsm
      exact ⟨msgs, hsm, by cases b <;> simp [OTMessages.select, hch, maskMsg_ofFn, hr0, hr1,
        BitString.add_cancel_left, ofFn_ofList hl0, ofFn_ofList hl1]⟩⟩

private theorem step_bothHonest_readCipher_active (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF)
    (hsc : sS.sentCipher = none) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) :
    KernelStepProp len κ C (senderMaskKernel C (maskLawBH (len κ) (stringOTHashInput len κ)))
      (InvBothHonest (len κ) (stringOTHashInput len κ))
      (.inr (.inr (.outer .readCipher))) sS sF := by
  let l := len κ
  let M := stringOTHashInput len κ
  have hnoRc : sS.recvCipher = none := by cases h : sS.recvCipher <;> simp_all [hI.recv_imp]
  have hideal : idealStep len κ C (.inr (.inr (.outer .readCipher))) (sS, sF) =
      (uniformList (l * M)).bind fun seed0 => (uniformList (l * M)).bind fun seed1 =>
      (uniformList l).bind fun ct0 => (uniformList l).map fun ct1 =>
        let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
        (.inr (.inl (.cipher (some c))), ({ sS with sentCipher := some c }, sF)) := by
    rw [idealStep_inr]
    simp only [stringOTSim, simReadCipher, h0, decide_false, hsc, Option.isSome_none,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, stringot_simps, OTState.status, hsm,
      Option.isSome_some, Bool.not_true, h1, not_false_eq_true, PMF.map]
    repeat (refine Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_)
    simp [stringot_simps]
  refine ⟨?_, fun _ _ _ hy => by
    supp_cases hy [hideal] with ⟨s0, _, s1, _, ct0, _, ct1, _, _, rfl, rfl⟩
    exact { hI with
      base := { hI.base with }
      cipher_imp := fun _ => by simp [hsm]
      recv_imp := fun _ hc => by simp [hnoRc] at hc }⟩
  dsimp only [senderMaskKernel]
  rw [hsm, bind_realStep_outer_readCipher_active len κ h0 hsc hsm, hideal]
  simp only [maskLawBH, hsc, PMF.map, stringot_simps]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun s0 _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun s1 _ => ?_
  rw [show PMF.uniformOfFintype (BitString (2 * len κ + stringOTHashInput len κ)) =
      PMF.uniformOfFinset (affSet ∅ (0 : BitString (2 * l + M))) (affSet_nonempty _ _) from
    (uniformOfFinset_affSet_empty _).symm,
    uniform_mask_disintegrate_pair msgs.m₀ msgs.m₁ s0 s1 (isSurjOn_branchMat_empty false l M _)
      (isSurjOn_branchMat_empty true l M _) (f := fun ct0 ct1 r0 r1 =>
        let c : StringOTCipher := { seed0 := s0, seed1 := s1, ct0, ct1 }
        PMF.pure ((.inr (.inl (.cipher (some c))) : RoutedNetR (OTOutput (List Bool))
          StringOTCompNetR), coupledRealState C { sS with sentCipher := some c } sF
            (some (r0, r1))))]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ct0 _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ct1 _ => ?_
  simp [hsm, coupledRealState, h0, h1, stringot_simps, l, M]

private theorem step_bothHonest_deliverCipher (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    KernelStepProp len κ C (senderMaskKernel C (maskLawBH (len κ) (stringOTHashInput len κ)))
      (InvBothHonest (len κ) (stringOTHashInput len κ))
      (.inr (.inr (.outer .deliverCipher))) sS sF := by
  by_cases hcond : (!sS.outerAborted && sS.recvCipher.isNone) = true
  · rcases hsc : sS.sentCipher with _ | c
    · exact kernelStep_senderMask_pure_all (.inr (.inl .ack)) sS sF
        (by simp [idealStep_inr, stringOTSim, simDeliverCipher, h0, h1, hcond, hsc,
          stringot_simps])
        (fun _ => by simp [realStep_outer_deliverCipher_eq, coupledRealState, h0, h1, hcond, hsc])
        hI
    · have hnoOut : sS.outerAborted = false := by grind
      have hnoRc : sS.recvCipher = none := Option.isNone_iff_eq_none.mp (by grind)
      have hnd : sS.idealDelivered = false := by
        cases h : sS.idealDelivered <;> simp_all [hI.base.del_iff]
      have hsmS : sF.ot.senderMsgs.isSome = true := hI.cipher_imp (by simp [hsc])
      have hreal (idDel : Bool) (sF' : FixedLenOTState)
          (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
          (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice) (om) :
          realStep len κ C (.inr (.inr (.outer .deliverCipher))) (coupledRealState C sS sF om) =
            PMF.pure (.inr (.inl .ack),
              coupledRealState C
                { sS with recvCipher := some c, idealDelivered := idDel } sF' om) := by
        simp [realStep_outer_deliverCipher_eq, coupledRealState, h0, h1, hnoOut, hnoRc, hsc,
          hsm', hrc']
      by_cases hdel : sS.allDelivered = true
      · have hdelAll : ∀ i : Fin (stringOTCount len κ), (sS.sub i).delivered = true :=
          (allDelivered_eq_true_iff sS).mp hdel
        have hnoAb : sS.idealAborted = false := Bool.eq_false_iff.mpr fun ha =>
          (hI.base.ab_iff.mp ha).elim (by simp [hnoOut]) fun ⟨i, hi⟩ =>
            hI.base.sub_not_both i ⟨hdelAll i, hi⟩
        have hrcF := hI.base.sub_del_rc ⟨0, stringOTCount_pos len κ⟩
          (hdelAll ⟨0, stringOTCount_pos len κ⟩)
        let sF' := { sF with ot := { sF.ot with delivered := true } }
        have hfb : (fotFixedLenBackdoor .deliver sF).2 = sF' := by
          simp [fotFixedLenBackdoor, hsmS, hrcF, hI.base.idealAb_eq, hnoAb, sF']
        exact kernelStep_senderMask_pure_all (.inr (.inl .ack))
          { sS with recvCipher := some c, idealDelivered := true } sF'
          (by rw [idealStep_inr]
              simp [stringOTSim, simDeliverCipher, h0, h1, hnoOut, hnoRc, hsc, hnd, hnoAb,
                StringOTSimState.allDelivered, hdelAll, hfb, stringot_simps])
          (fun om => hreal true sF' rfl rfl om)
          { hI with
            base := { hI.base with
              idealDel_eq := rfl, not_both := by simp [hnoAb]
              del_iff := by simpa [hnoOut, StringOTSimState.allDelivered] using hdel }
            recv_imp := fun _ hc => Option.some.inj hc ▸ hsc }
      · have hnotAll : ¬ ∀ i : Fin (stringOTCount len κ), (sS.sub i).delivered = true :=
          fun h => hdel ((allDelivered_eq_true_iff sS).mpr h)
        exact kernelStep_senderMask_pure_all (.inr (.inl .ack)) { sS with recvCipher := some c } sF
          (by rw [idealStep_inr]
              simp [stringOTSim, simDeliverCipher, h0, h1, hnoOut, hnoRc, hsc,
                StringOTSimState.allDelivered, hnotAll, stringot_simps])
          (fun om => hreal sS.idealDelivered sF rfl rfl om)
          { hI with
            base := { hI.base with
              del_iff := iff_of_false (by simp [hnd]) fun ⟨_, hd, _⟩ => hdel hd }
            recv_imp := fun _ hc => Option.some.inj hc ▸ hsc }
  · exact kernelStep_senderMask_pure_all (.inr (.inl .ack)) sS sF
      (by simp [idealStep_inr, stringOTSim, simDeliverCipher, h0, h1, hcond, stringot_simps])
      (fun _ => by simp [realStep_outer_deliverCipher_eq, coupledRealState, h0, h1, hcond]) hI

private theorem step_bothHonest_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    KernelStepProp len κ C (senderMaskKernel C (maskLawBH (len κ) (stringOTHashInput len κ)))
      (InvBothHonest (len κ) (stringOTHashInput len κ)) (.inr (.inr (.outer .abort))) sS sF :=
  step_coupled_honestRecv_outer_abort len κ h1 hI.base
    (fun _ ht => (bh_supp ht).imp fun _ h => h.1)
    (fun _ ht hdel i hi => by
      obtain ⟨_, rfl, hom, _⟩ := bh_supp ht
      simp [coupledRealState, hi, h0,
        hom.trans (hI.sub_del_sm ⟨i, hi⟩ ((allDelivered_eq_true_iff sS).mp hdel ⟨i, hi⟩))])
    (by dsimp only [senderMaskKernel]; cases h : sF.ot.senderMsgs <;>
        simp [h, maskLawBH, coupledRealState, h1, PMF.map_comp, Function.comp_def])
    hI fun hnd => { hI with base := hI.base.outer_abort hnd }

private theorem invBothHonest_sub_update {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF sF' : FixedLenOTState}
    (hI : InvBothHonest l M sS sF) (sid : ℕ) (v : OTState Bool)
    (hvSm : v.senderMsgs = (sS.sub sid).senderMsgs)
    (hvRc : v.receiverChoice = (sS.sub sid).receiverChoice)
    (idDel idAb : Bool)
    (hbase : HonestRecvInv l M
      { sS with sub := Function.update sS.sub sid v, idealDelivered := idDel, idealAborted := idAb }
      sF')
    (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
    (hge : 2 * l + M ≤ sid → v.delivered = false)
    (hsubDel : sid < 2 * l + M → v.delivered = true → sF.ot.senderMsgs.isSome = true) :
    InvBothHonest l M
      { sS with sub := Function.update sS.sub sid v, idealDelivered := idDel, idealAborted := idAb }
      sF' :=
  ⟨hbase,
   fun j => ⟨(update_sub_field_eq OTState.senderMsgs sS.sub sid v hvSm j).trans (hI.sub_empty j).1,
     (update_sub_field_eq OTState.receiverChoice sS.sub sid v hvRc j).trans (hI.sub_empty j).2⟩,
   fun j hj => by grind [hI.sub_ge_nd, Function.update_self, Function.update_of_ne],
   fun i hi => by grind [hI.sub_del_sm, Function.update_self, Function.update_of_ne],
   fun hc => hsm'.symm ▸ hI.cipher_imp hc, hI.recv_imp,
   fun m hm => hI.msgs_len m (hsm'.symm.trans hm)⟩

private theorem step_bothHonest_sub_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    KernelStepProp len κ C (senderMaskKernel C (maskLawBH (len κ) (stringOTHashInput len κ)))
      (InvBothHonest (len κ) (stringOTHashInput len κ))
      (.inr (.inr (.sub sid (.inr .abort)))) sS sF :=
  step_honestRecv_sub_abort len κ h1 sid hI.base
    (fun _ ht => (bh_supp ht).imp fun _ h => h.1)
    (fun idAb sF' hsm' hrc' => by
      dsimp only [senderMaskKernel]
      rw [hsm']
      cases sF.ot.senderMsgs <;> simp [maskLawBH, PMF.map_comp, Function.comp_def,
        coupledRealState_sub_abort C sid idAb _ hsm' hrc']) hI
    (fun hnd _ _ hb => invBothHonest_sub_update hI sid { sS.sub sid with aborted := true }
      rfl rfl sS.idealDelivered true hb rfl (fun _ => hnd) (fun _ h => by simp [hnd] at h))
    (fun hnd _ hb => invBothHonest_sub_update hI sid { sS.sub sid with aborted := true }
      rfl rfl sS.idealDelivered sS.idealAborted hb rfl (fun _ => hnd)
      (fun _ h => by simp [hnd] at h))

private theorem step_bothHonest_sub_deliver (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    KernelStepProp len κ C (senderMaskKernel C (maskLawBH (len κ) (stringOTHashInput len κ)))
      (InvBothHonest (len κ) (stringOTHashInput len κ))
      (.inr (.inr (.sub sid (.inr .deliver)))) sS sF :=
  step_honestRecv_sub_deliver len κ h1 sid hI.base
    (fun _ ht => (bh_supp ht).imp fun _ h => ⟨h.1, fun _ => h.2.1⟩)
    (fun _ => Or.inl (hI.sub_empty sid).1) (fun h => absurd h h0)
    (fun idDel sF' hsm' hrc' => by
      dsimp only [senderMaskKernel]
      rw [hsm' h0]
      cases sF.ot.senderMsgs <;> simp [maskLawBH, PMF.map_comp, Function.comp_def,
        coupledRealState_sub_deliver C sid idDel _ hsm' (fun _ => hrc')]) hI
    (fun hlt _ _ _ hsm0 _ hb => invBothHonest_sub_update hI sid
      { sS.sub sid with delivered := true } rfl rfl sS.idealDelivered sS.idealAborted hb rfl
      (fun h => absurd hlt (Nat.not_lt.mpr h)) (fun _ _ => hsm0 h0))
    (fun _ hlt _ _ _ _ hsm0 _ hb => by
      simp only [h0, ↓reduceIte] at hb ⊢
      exact invBothHonest_sub_update hI sid { sS.sub sid with delivered := true } rfl rfl true
        sS.idealAborted hb rfl (fun h => absurd hlt (Nat.not_lt.mpr h)) (fun _ _ => hsm0 h0))

/-- Exact `0`-error simulation when both parties are honest (`0 ∉ C ∧ 1 ∉ C`). -/
theorem eval_exec_bothHonest (len : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval := by
  have hstep q sS sF (hs : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
      KernelStepProp len κ C (senderMaskKernel C (maskLawBH (len κ) (stringOTHashInput len κ)))
        (InvBothHonest (len κ) (stringOTHashInput len κ)) q sS sF := by
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, sq⟩))
    · fin_cases i
      · exact step_bothHonest_party0 len κ h0 x hs
      · exact step_bothHonest_party1 len κ h0 h1 x hs
    · exact step_inr_inl i x hs
    · cases nq with
      | readCipher =>
        cases hsc : sS.sentCipher with
        | some _ => exact step_outer_readCipher_noop_senderMask h0 (Or.inl (by simp [hsc])) hs
        | none =>
          cases hsm : sF.ot.senderMsgs with
          | none => exact step_outer_readCipher_noop_senderMask h0 (Or.inr hsm) hs
          | some _ => exact step_bothHonest_readCipher_active len κ h0 h1 hs hsc hsm
      | deliverCipher => exact step_bothHonest_deliverCipher len κ h0 h1 hs
      | corruptCipher c => exact step_outer_corruptCipher_noop h0 c hs
      | abort => exact step_bothHonest_abort len κ h0 h1 hs
    · rcases sq with ⟨i, x⟩ | bq
      · exact step_sub_in_of_notMem sid (by fin_cases i <;> assumption) x hs
      · cases bq with
        | query =>
          exact step_sub_query_of_coupled (Or.inl h0) sid
            (fun _ ht => (bh_supp ht).imp fun _ h => ⟨h.1, fun _ => h.2.1⟩) hs
        | abort => exact step_bothHonest_sub_abort len κ h1 sid hs
        | deliver => exact step_bothHonest_sub_deliver len κ h0 h1 sid hs
  exact eval_exec_stringOT_of_kernel len κ C
    (fun s => InvBothHonest (len κ) (stringOTHashInput len κ) s.1 s.2)
    (senderMaskKernel C (maskLawBH (len κ) (stringOTHashInput len κ)))
    (fun q sS sF hs => (hstep q sS sF hs).1)
    (fun q sS sF hs y hy => (hstep q sS sF hs).2 y.1 y.2.1 y.2.2 hy)
    (by simp [senderMaskKernel, coupledRealState_init])
    ⟨HonestRecvInv.init (stringOTCount_pos len κ), fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
      fun _ h => by simp at h, fun h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h⟩ Z z

end Cslib.Crypto.Protocols.UC.StringOT
