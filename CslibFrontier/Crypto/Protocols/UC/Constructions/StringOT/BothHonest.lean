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
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UpdateSimp

/-!
# Exact Simulation of `stringOTProtocol` When Both Parties Are Honest (`C = ∅`)

This module proves exact distributional equality (`advantage = 0`) between `stringOTProtocol len`
with `dummyAdversary` and `fotFixedLen len` with `stringOTSim len` when neither party is corrupted
(`0 ∉ C ∧ 1 ∉ C`). Because the systematic branch matrices `[I_l | H₀ | 0]` and `[0 | H₁ | I_l]`
are full row rank on `S = ∅` for every `(H₀, H₁)`, `deliverCipher` produces exact uniform
ciphertexts and exact uniform preimages on the corresponding fibers.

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
  msgLen_eq : sF.msgLen = l
  idealDel_eq : sF.ot.delivered = sS.idealDelivered
  idealAb_eq : sF.ot.aborted = sS.idealAborted
  not_both : ¬ (sS.idealDelivered = true ∧ sS.idealAborted = true)
  sub_empty : ∀ sid : ℕ, (sS.sub sid).senderMsgs = none ∧ (sS.sub sid).receiverChoice = none
  sub_ge_nd : ∀ sid : ℕ, 2 * l + M ≤ sid → (sS.sub sid).delivered = false
  sub_not_both : ∀ i : Fin (2 * l + M),
    ¬ ((sS.sub i.val).delivered = true ∧ (sS.sub i.val).aborted = true)
  sub_del_imp : ∀ i : Fin (2 * l + M), (sS.sub i.val).delivered = true →
    sF.ot.senderMsgs.isSome = true ∧ sF.ot.receiverChoice.isSome = true
  cipher_imp : sS.sentCipher.isSome = true → sF.ot.senderMsgs.isSome = true
  recv_imp : ∀ c, sS.recvCipher = some c → sS.sentCipher = some c
  ab_iff : sS.idealAborted = true ↔
    sS.outerAborted = true ∨ ∃ i : Fin (2 * l + M), (sS.sub i.val).aborted = true
  del_iff : sS.idealDelivered = true ↔
    sS.outerAborted = false ∧ sS.allDelivered = true ∧ sS.recvCipher.isSome = true
  msgs_len : ∀ msgs, sF.ot.senderMsgs = some msgs → msgs.m₀.length = l ∧ msgs.m₁.length = l

private def realStateBothHonest {N : ℕ} (sS : StringOTSimState N) (sF : FixedLenOTState)
    (masks : Option (BitString N × BitString N)) : StringOTState × (ℕ → OTState Bool) :=
  ({ sender :=
       { msgs := sF.ot.senderMsgs
         masks := masks.map fun p => (List.ofFn p.1, List.ofFn p.2)
         sentCipher := sS.sentCipher }
     receiver :=
       { choice := sF.ot.receiverChoice
         recvCipher := sS.recvCipher
         aborted := sS.outerAborted } },
   fun sid =>
     if h : sid < N then
       { sS.sub sid with
         senderMsgs := masks.map fun p => ⟨p.1 ⟨sid, h⟩, p.2 ⟨sid, h⟩⟩
         receiverChoice := sF.ot.receiverChoice }
     else sS.sub sid)

private noncomputable def maskLawBothHonest (l M : ℕ) (msgs : OTMessages (List Bool))
    (sc : Option StringOTCipher) : PMF (BitString (2 * l + M) × BitString (2 * l + M)) :=
  match sc with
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

private noncomputable def kernelBothHonest (l M : ℕ)
    (s : StringOTSimState (2 * l + M) × FixedLenOTState) :
    PMF (StringOTState × (ℕ → OTState Bool)) :=
  match s.2.ot.senderMsgs with
  | none => PMF.pure (realStateBothHonest s.1 s.2 none)
  | some msgs =>
    (maskLawBothHonest l M msgs s.1.sentCipher).map fun p => realStateBothHonest s.1 s.2 (some p)

private def StepBH (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : StringOTExecQ)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) : Prop :=
  (kernelBothHonest (len κ) (stringOTHashInput len κ) (sS, sF)).bind
      (fun t => realStep len κ C q t) =
    (idealStep len κ C q (sS, sF)).bind
      (fun (r, s') => (kernelBothHonest (len κ) (stringOTHashInput len κ) s').map (r, ·)) ∧
  ∀ r sS' sF', (r, (sS', sF')) ∈ (idealStep len κ C q (sS, sF)).support →
    InvBothHonest (len κ) (stringOTHashInput len κ) sS' sF'

private theorem stepBH_pure {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : StringOTExecQ}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (r : StringOTExecSpec q) (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState)
    (hideal : idealStep len κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hnone : sF.ot.senderMsgs = none →
      realStep len κ C q (realStateBothHonest sS sF none) =
        PMF.pure (r, realStateBothHonest sS' sF' none))
    (hsome : ∀ msgs p, sF.ot.senderMsgs = some msgs →
      p ∈ (maskLawBothHonest (len κ) (stringOTHashInput len κ) msgs sS.sentCipher).support →
      realStep len κ C q (realStateBothHonest sS sF (some p)) =
        PMF.pure (r, realStateBothHonest sS' sF' (some p)))
    (hI' : InvBothHonest (len κ) (stringOTHashInput len κ) sS' sF')
    (hsm : sF'.ot.senderMsgs = sF.ot.senderMsgs := by rfl)
    (hsc : sS'.sentCipher = sS.sentCipher := by rfl) :
    StepBH len κ C q sS sF := by
  refine ⟨?_, fun r' sS'' sF'' hy => ?_⟩
  · rw [hideal, PMF.pure_bind]
    dsimp only [kernelBothHonest]
    rw [hsm, hsc]
    cases h : sF.ot.senderMsgs with
    | none =>
      rw [PMF.pure_bind, PMF.pure_map]
      exact hnone h
    | some msgs =>
      rw [PMF.bind_map, PMF.map_comp]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun p hp => hsome msgs p h hp
  · simp only [hideal, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
    obtain ⟨_, rfl, rfl⟩ := hy
    exact hI'

private theorem stepBH_pure_all {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : StringOTExecQ}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (r : StringOTExecSpec q) (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState)
    (hideal : idealStep len κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hreal : ∀ om, realStep len κ C q (realStateBothHonest sS sF om) =
      PMF.pure (r, realStateBothHonest sS' sF' om))
    (hI' : InvBothHonest (len κ) (stringOTHashInput len κ) sS' sF')
    (hsm : sF'.ot.senderMsgs = sF.ot.senderMsgs := by rfl)
    (hsc : sS'.sentCipher = sS.sentCipher := by rfl) :
    StepBH len κ C q sS sF :=
  stepBH_pure r sS' sF' hideal (fun _ => hreal none) (fun _ p _ _ => hreal (some p)) hI' hsm hsc

private theorem mem_support_maskLawBothHonest_some {l M : ℕ} {msgs : OTMessages (List Bool)}
    {c : StringOTCipher} {p : BitString (2 * l + M) × BitString (2 * l + M)}
    (hp : p ∈ (maskLawBothHonest l M msgs (some c)).support) :
    LinearHash.hash (branchMat false l M (block (ofList (l * M) c.seed0))) p.1 =
      ofList l c.ct0 + ofList l msgs.m₀ ∧
    LinearHash.hash (branchMat true l M (block (ofList (l * M) c.seed1))) p.2 =
      ofList l c.ct1 + ofList l msgs.m₁ := by
  simp only [maskLawBothHonest, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_uniformOfFinset_iff, mem_fibSet] at hp
  obtain ⟨r0, ⟨_, hr0⟩, r1, ⟨_, hr1⟩, rfl, rfl⟩ := hp
  exact ⟨hr0, hr1⟩

private theorem step_bothHonest_party0 (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (x : OTInput (List Bool))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    StepBH len κ C (.inl (0, x)) sS sF :=
  step_party0_of_kernel len κ h0 x hI.msgLen_eq realStateBothHonest
    (fun m s => maskLawBothHonest (len κ) (stringOTHashInput len κ) m s.sentCipher)
    (kernelBothHonest (len κ) (stringOTHashInput len κ))
    (InvBothHonest (len κ) (stringOTHashInput len κ))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ hsm => by
      have hsc : sS.sentCipher = none := Option.eq_none_iff_forall_ne_some.mpr fun c hc =>
        absurd (hI.cipher_imp (by simp [hc])) (by simp [hsm])
      simp [maskLawBothHonest, hsc])
    (fun _ r0 r1 hsm => Prod.ext (by simp [realStateBothHonest, hsm]) (funext fun sid => by
      by_cases hlt : sid < stringOTCount len κ <;>
        simp [realStateBothHonest, sendSubState, hlt, List.getD_eq_getElem?_getD]))
    hI fun _ _ =>
      { hI with
        msgLen_eq := hI.msgLen_eq
        sub_del_imp := fun i hi => ⟨by simp, (hI.sub_del_imp i hi).2⟩
        cipher_imp := fun _ => by simp
        msgs_len := fun m hm => by
          cases Option.some.inj hm
          exact ⟨length_fitOTMessages_m₀ _ _, length_fitOTMessages_m₁ _ _⟩ }

private theorem step_bothHonest_party1_query (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF)
    (om : Option (BitString (stringOTCount len κ) × BitString (stringOTCount len κ)))
    (hom : match sF.ot.senderMsgs with
      | none => om = none
      | some msgs => ∃ p, om = some p ∧
          p ∈ (maskLawBothHonest (len κ) (stringOTHashInput len κ) msgs sS.sentCipher).support) :
    realStep len κ C (.inl (1, .query)) (realStateBothHonest sS sF om) =
      PMF.pure (sF.ot.receiverOutput, realStateBothHonest sS sF om) := by
  have hq : (if sS.outerAborted then some .aborted
      else match pollSubState (realStateBothHonest sS sF om).2 (stringOTCount len κ) with
        | .aborted => some .aborted
        | .pending => none
        | .ready bits =>
          match sF.ot.receiverChoice, sS.recvCipher with
          | some b, some c =>
            some (.delivered (maskMsg b (len κ) (stringOTHashInput len κ) (c.ct b) (c.seed b) bits))
          | _, _ => none) = sF.ot.receiverOutput := by
    refine receiver_query_of_sub_eq
      (fun i => by simp [realStateBothHonest, i.isLt])
      (fun i => by simp [realStateBothHonest, i.isLt])
      hI.idealDel_eq hI.idealAb_eq hI.ab_iff
      (fun h => by
        obtain ⟨_, hall, _⟩ := hI.del_iff.mp h
        exact hall) ?_
    intro hab hnoOut hdel hnoSub
    have hall := (allDelivered_eq_true_iff sS).mp hdel
    obtain ⟨msgs, hsm⟩ := Option.isSome_iff_exists.mp
      (hI.sub_del_imp ⟨0, stringOTCount_pos len κ⟩ (hall ⟨0, stringOTCount_pos len κ⟩)).1
    rw [hsm] at hom
    obtain ⟨p, rfl, hp⟩ := hom
    let bits : ℕ → Bool := fun i =>
      if h : i < stringOTCount len κ then
        match sF.ot.receiverChoice with
        | some false => p.1 ⟨i, h⟩
        | some true => p.2 ⟨i, h⟩
        | none => false
      else false
    have hsubOut : ∀ i < stringOTCount len κ,
        ((realStateBothHonest sS sF (some p)).2 i).receiverOutput =
          some (.delivered (bits i)) := fun i hi => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hI.sub_del_imp ⟨i, hi⟩ (hall ⟨i, hi⟩)).2
      cases b <;> simp [bits, realStateBothHonest, hi, OTState.receiverOutput, hnoSub ⟨i, hi⟩,
        hall ⟨i, hi⟩, hb, OTMessages.select]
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
      rw [hI.recv_imp c hrc] at hp
      obtain ⟨h0', h1'⟩ := mem_support_maskLawBothHonest_some hp
      obtain ⟨hl0, hl1⟩ := hI.msgs_len msgs hsm
      cases hch : sF.ot.receiverChoice with
      | none => simp [OTState.receiverOutput, hI.idealAb_eq, hab, hI.idealDel_eq, hd, hsm, hch]
      | some b =>
        have hbitsEq : (List.ofFn fun i : Fin (stringOTCount len κ) => bits i.val) =
            List.ofFn (if b then p.2 else p.1) := by
          cases b <;> congr 1 <;> funext i <;> simp [bits, i.isLt, hch]
        rw [hbitsEq]
        simp only [OTState.receiverOutput, hI.idealAb_eq, hab, Bool.false_eq_true, ↓reduceIte,
          hI.idealDel_eq, hd, hsm, hch]
        congr 2
        cases b
        · simp [OTMessages.select, maskMsg_ofFn, h0', BitString.add_cancel_left, ofFn_ofList hl0]
        · simp [OTMessages.select, maskMsg_ofFn, h1', BitString.add_cancel_left, ofFn_ofList hl1]
  exact (realStep_party1_query len κ h1 (realStateBothHonest sS sF om)).trans
    (congrArg (fun r => PMF.pure (r, _)) hq)

private theorem step_bothHonest_party1 (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (x : OTInput (List Bool))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    StepBH len κ C (.inl (1, x)) sS sF := by
  cases x with
  | send msgs =>
    exact stepBH_pure_all none sS sF (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput])
      (fun _ => realStep_party1_send len κ h1 msgs _) hI
  | choose b =>
    by_cases hrc : sF.ot.receiverChoice.isNone = true
    · refine stepBH_pure_all none sS { sF with ot := { sF.ot with receiverChoice := some b } }
        (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput, hrc]) (fun om => ?_)
        { hI with sub_del_imp := fun i hi => ⟨(hI.sub_del_imp i hi).1, by simp⟩ }
      rw [realStep_party1_choose_of_none len κ h1 b (by simp [realStateBothHonest, hrc])]
      congr 1
      refine Prod.ext rfl (Prod.ext rfl (funext fun sid => ?_))
      by_cases hlt : sid < stringOTCount len κ <;>
        simp [realStateBothHonest, chooseSubState, hlt, hrc]
    · exact stepBH_pure_all none sS sF
        (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput, hrc])
        (fun _ => realStep_party1_choose_of_some len κ h1 b
          (by simp [realStateBothHonest, Bool.eq_false_iff.mpr hrc])) hI
  | query =>
    exact stepBH_pure sF.ot.receiverOutput sS sF
      (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput])
      (fun h => step_bothHonest_party1_query len κ h1 hI none (by simp only [h]))
      (fun msgs p h hp =>
        step_bothHonest_party1_query len κ h1 hI (some p)
          (by
            simp only [h]
            exact ⟨p, rfl, hp⟩))
      hI

private def nextCipherBH {N : ℕ} (sS : StringOTSimState N) (sF : FixedLenOTState)
    (c : StringOTCipher) : StringOTSimState N × FixedLenOTState :=
  let s1 := { sS with
    sentCipher := some c
    recvCipher := if !sS.outerAborted && sS.recvCipher.isNone then some c else sS.recvCipher }
  if s1.allDelivered && s1.recvCipher.isSome && !s1.outerAborted &&
      !s1.idealDelivered && !s1.idealAborted then
    ({ s1 with idealDelivered := true }, (fotFixedLenBackdoor .deliver sF).2)
  else (s1, sF)

private theorem invBothHonest_nextCipher {l M : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (hpos : 0 < 2 * l + M) {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}
    (hI : InvBothHonest l M sS sF) (hsc : sS.sentCipher = none) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) (c : StringOTCipher) :
    InvBothHonest l M (nextCipherBH sS sF c).1 (nextCipherBH sS sF c).2 ∧
      (nextCipherBH sS sF c).2.ot.senderMsgs = some msgs ∧
      (nextCipherBH sS sF c).1.sentCipher = some c ∧
      ∀ r0 r1, ({
        sender := { (realStateBothHonest sS sF (some (r0, r1))).1.sender with
          sentCipher := some c }
        receiver :=
          if (1 : Fin 2) ∉ C && !(realStateBothHonest sS sF (some (r0, r1))).1.receiver.aborted &&
              (realStateBothHonest sS sF (some (r0, r1))).1.receiver.recvCipher.isNone then
            { (realStateBothHonest sS sF (some (r0, r1))).1.receiver with recvCipher := some c }
          else (realStateBothHonest sS sF (some (r0, r1))).1.receiver },
        (realStateBothHonest sS sF (some (r0, r1))).2) =
        realStateBothHonest (nextCipherBH sS sF c).1 (nextCipherBH sS sF c).2 (some (r0, r1)) := by
  have hnoRc : sS.recvCipher = none := Option.eq_none_iff_forall_ne_some.mpr fun c' hc' =>
    absurd (hI.recv_imp c' hc') (by simp [hsc])
  have hnd : sS.idealDelivered = false := Bool.eq_false_iff.mpr fun hd => by
    obtain ⟨_, _, hrc⟩ := hI.del_iff.mp hd
    simp [hnoRc] at hrc
  let s1 := { sS with
    sentCipher := some c
    recvCipher := if !sS.outerAborted && sS.recvCipher.isNone then some c else sS.recvCipher }
  dsimp only [nextCipherBH]
  by_cases ht : (s1.allDelivered && s1.recvCipher.isSome && !s1.outerAborted &&
      !s1.idealDelivered && !s1.idealAborted) = true
  · rw [ite_eq_left ht]
    have hnoOut : sS.outerAborted = false := by cases ho : sS.outerAborted <;> simp_all [s1]
    have hnoAb : sS.idealAborted = false := by cases ha : sS.idealAborted <;> simp_all [s1]
    have hall : sS.allDelivered = true := by simp_all [s1, StringOTSimState.allDelivered]
    have hrcF := (hI.sub_del_imp ⟨0, hpos⟩ ((allDelivered_eq_true_iff sS).mp hall ⟨0, hpos⟩)).2
    have hbd : (fotFixedLenBackdoor .deliver sF).2 =
        { sF with ot := { sF.ot with delivered := true } } := by
      simp [fotFixedLenBackdoor, hsm, hrcF, hI.idealAb_eq, hnoAb]
    rw [hbd]
    exact ⟨{ hI with
      idealDel_eq := rfl, idealAb_eq := hI.idealAb_eq, not_both := by simp [hnoAb]
      sub_del_imp := fun i hi => ⟨by simp [hsm], (hI.sub_del_imp i hi).2⟩
      cipher_imp := fun _ => by simp [hsm]
      recv_imp := fun _ hc' => by simpa [s1, hnoOut, hnoRc] using hc'
      ab_iff := hI.ab_iff
      del_iff := by simpa [hnoOut, hnoRc, StringOTSimState.allDelivered] using hall
      msgs_len := fun m hm => hI.msgs_len m hm }, hsm, rfl,
      fun _ _ => by simp [realStateBothHonest, h1, hnoOut, hnoRc, hsm]⟩
  · rw [ite_eq_right ht]
    refine ⟨{ hI with
      cipher_imp := fun _ => by simp [hsm]
      recv_imp := fun _ hc' => by
        cases ho : sS.outerAborted <;> simp [ho, hnoRc] at hc'
        simp [hc']
      del_iff := by
        simp only [hnd, Bool.false_eq_true, false_iff, not_and]
        intro ho hall hrc
        have hnoAb : sS.idealAborted = false := Bool.eq_false_iff.mpr fun ha => by
          rcases hI.ab_iff.mp ha with ho' | ⟨i, hi⟩
          · simp [ho'] at ho
          · exact hI.sub_not_both i ⟨(allDelivered_eq_true_iff sS).mp hall i, hi⟩
        simp_all [s1, StringOTSimState.allDelivered] }, hsm, rfl, fun _ _ => ?_⟩
    simp only [realStateBothHonest, h1, not_false_eq_true, decide_true, Bool.true_and]
    split_ifs <;> rfl

private theorem step_bothHonest_deliverCipher_active (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF)
    (hsc : sS.sentCipher = none) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) :
    StepBH len κ C (.inr (.inr (.outer .deliverCipher))) sS sF := by
  let l := len κ
  let M := stringOTHashInput len κ
  have hkeepC (c : StringOTCipher) :=
    invBothHonest_nextCipher h1 (stringOTCount_pos len κ) hI hsc hsm c
  have hideal : idealStep len κ C (.inr (.inr (.outer .deliverCipher))) (sS, sF) =
      (uniformList (l * M)).bind fun seed0 => (uniformList (l * M)).bind fun seed1 =>
      (uniformList l).bind fun ct0 => (uniformList l).map fun ct1 =>
        (.inr (.inl (.cipher (some { seed0, seed1, ct0, ct1 }))),
          nextCipherBH sS sF { seed0, seed1, ct0, ct1 }) := by
    rw [idealStep_inr]
    simp only [stringOTSim, simDeliverCipher, h0, decide_false, hsc, Option.isSome_none,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, stringot_simps, OTState.status, hsm,
      Option.isSome_some, Bool.not_true, h1, not_false_eq_true, PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    dsimp only [nextCipherBH, Function.comp_def]
    split_ifs <;> simp [stringot_simps]
  refine ⟨?_, fun r sS' sF' hy => ?_⟩
  · rw [hideal]
    dsimp only [kernelBothHonest]
    rw [hsm, hsc, PMF.bind_map, maskLawBothHonest, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def,
      fun r0 r1 : BitString (2 * l + M) =>
        realStep_outer_deliverCipher_active len κ h0
          (s := realStateBothHonest sS sF (some (r0, r1))) (msgs := msgs)
          (r0 := List.ofFn r0) (r1 := List.ofFn r1) (by simp [realStateBothHonest, hsc])
          (by simp [realStateBothHonest, hsm]) (by simp [realStateBothHonest]),
      fun c r0 r1 => (hkeepC c).2.2.2 r0 r1]
    trans (uniformList (l * M)).bind fun s0 => (uniformList (l * M)).bind fun s1 =>
      (PMF.uniformOfFintype (BitString (2 * l + M))).bind fun r0 =>
      (PMF.uniformOfFintype (BitString (2 * l + M))).bind fun r1 =>
        let c : StringOTCipher :=
          { seed0 := s0, seed1 := s1
            ct0 := maskMsg false l M msgs.m₀ s0 (List.ofFn r0)
            ct1 := maskMsg true l M msgs.m₁ s1 (List.ofFn r1) }
        PMF.pure ((.inr (.inl (.cipher (some c))) : RoutedNetR (OTOutput (List Bool))
          StringOTCompNetR),
          realStateBothHonest (nextCipherBH sS sF c).1 (nextCipherBH sS sF c).2 (some (r0, r1)))
    · pmf_swap
    simp only [← uniformOfFinset_affSet_empty (0 : BitString (2 * l + M)), PMF.bind_bind,
      PMF.bind_map, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun s0 _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun s1 _ => ?_
    rw [uniform_mask_disintegrate_pair msgs.m₀ msgs.m₁ s0 s1 (isSurjOn_branchMat_empty false l M _)
      (isSurjOn_branchMat_empty true l M _) (f := fun ct0 ct1 r0 r1 => PMF.pure
        ((.inr (.inl (.cipher (some { seed0 := s0, seed1 := s1, ct0, ct1 }))) :
          RoutedNetR (OTOutput (List Bool)) StringOTCompNetR),
          realStateBothHonest (nextCipherBH sS sF { seed0 := s0, seed1 := s1, ct0, ct1 }).1
            (nextCipherBH sS sF { seed0 := s0, seed1 := s1, ct0, ct1 }).2 (some (r0, r1))))]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ct0 _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun ct1 _ => ?_
    obtain ⟨_, hsm', hsc', _⟩ := hkeepC { seed0 := s0, seed1 := s1, ct0, ct1 }
    rw [hsm', hsc']
    simp only [maskLawBothHonest, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl
  · rw [hideal] at hy
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
    obtain ⟨_, _, _, _, _, _, _, _, heq⟩ := hy
    rcases Prod.mk.inj heq with ⟨_, hs⟩
    rcases Prod.mk.inj hs with ⟨rfl, rfl⟩
    exact (hkeepC _).1

private theorem step_bothHonest_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    StepBH len κ C (.inr (.inr (.outer .abort))) sS sF := by
  have hsupp : ∀ t ∈ (kernelBothHonest (len κ) (stringOTHashInput len κ) (sS, sF)).support,
      ∃ om, t = realStateBothHonest sS sF om ∧ om.isSome = sF.ot.senderMsgs.isSome := by
    intro t ht
    dsimp only [kernelBothHonest] at ht
    cases hsm : sF.ot.senderMsgs with
    | none => simp only [hsm, PMF.mem_support_pure_iff] at ht; exact ⟨none, ht, rfl⟩
    | some _ =>
      simp only [hsm, PMF.mem_support_map_iff] at ht
      obtain ⟨p, _, rfl⟩ := ht
      exact ⟨some p, rfl, rfl⟩
  refine step_honestRecv_outer_abort len κ h1
    (kernelBothHonest (len κ) (stringOTHashInput len κ))
    (InvBothHonest (len κ) (stringOTHashInput len κ)) hI.idealDel_eq hI.idealAb_eq
    (fun h => let ⟨_, hall, hrc⟩ := hI.del_iff.mp h; ⟨hall, hrc⟩)
    (fun t ht => by obtain ⟨_, rfl, _⟩ := hsupp t ht; rfl)
    (fun t ht => by
      obtain ⟨om, rfl, hom⟩ := hsupp t ht
      exact honestRecv_abort_ready_iff (sF := sF)
        (fun i => by simp [realStateBothHonest, i.isLt])
        (fun i => by simp [realStateBothHonest, i.isLt]) fun hdel => by
          have hall := (allDelivered_eq_true_iff sS).mp hdel
          obtain ⟨hsmF, hrcF⟩ :=
            hI.sub_del_imp ⟨0, stringOTCount_pos len κ⟩ (hall ⟨0, stringOTCount_pos len κ⟩)
          obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.mp (hom.trans hsmF)
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hrcF
          refine ⟨hrcF, fun i => if h : i < stringOTCount len κ then
            if b then p.2 ⟨i, h⟩ else p.1 ⟨i, h⟩ else false, fun i hi => ?_⟩
          have hna : (sS.sub i).aborted = false :=
            Bool.eq_false_iff.mpr fun ha => hI.sub_not_both ⟨i, hi⟩ ⟨hall ⟨i, hi⟩, ha⟩
          cases b <;> simp [realStateBothHonest, hi, OTState.receiverOutput, hna, hall ⟨i, hi⟩, hb,
            OTMessages.select])
    (by
      dsimp only [kernelBothHonest]
      cases h : sF.ot.senderMsgs <;>
        simp [h, realStateBothHonest, PMF.map_comp, Function.comp_def])
    hI fun hnd =>
      { hI with
        idealDel_eq := hI.idealDel_eq, idealAb_eq := rfl, not_both := by simp [hnd]
        ab_iff := by simp, del_iff := by simp [hnd] }

private theorem realStep_bh_sub_eq (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (bq : OTBackdoor) {sS sS' : StringOTSimState (stringOTCount len κ)}
    {sF sF' : FixedLenOTState}
    {om : Option (BitString (stringOTCount len κ) × BitString (stringOTCount len κ))}
    {v : OTState Bool}
    (hsub' : sS'.sub = Function.update sS.sub sid v)
    (hsc' : sS'.sentCipher = sS.sentCipher) (hrcS' : sS'.recvCipher = sS.recvCipher)
    (hoa' : sS'.outerAborted = sS.outerAborted)
    (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
    (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice)
    (hbq : fotBoolBackdoor bq ((realStateBothHonest sS sF om).2 sid) =
      (.ack, if h : sid < stringOTCount len κ then
        { v with
          senderMsgs := om.map fun p => ⟨p.1 ⟨sid, h⟩, p.2 ⟨sid, h⟩⟩
          receiverChoice := sF.ot.receiverChoice } else v)) :
    realStep len κ C (.inr (.inr (.sub sid (.inr bq)))) (realStateBothHonest sS sF om) =
      PMF.pure (.inr (.inr (.inr .ack)), realStateBothHonest sS' sF' om) :=
  realStep_sub_backdoor_of_proj len κ C sid bq
    (by simp [realStateBothHonest, hsc', hrcS', hoa', hsm', hrc']) hbq fun j => by
      by_cases hj : j = sid
      · subst hj
        by_cases hlt : j < stringOTCount len κ <;> simp [realStateBothHonest, hlt, hsub', hrc']
      · update_simp
        by_cases hlt : j < stringOTCount len κ <;>
          simp [realStateBothHonest, hlt, hsub', hrc', Function.update_of_ne hj]

private theorem invBothHonest_sub_update {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF sF' : FixedLenOTState}
    (hI : InvBothHonest l M sS sF) (sid : ℕ) (v : OTState Bool)
    (hvSm : v.senderMsgs = (sS.sub sid).senderMsgs)
    (hvRc : v.receiverChoice = (sS.sub sid).receiverChoice)
    (idDel idAb : Bool)
    (hml : sF'.msgLen = l) (hdelF : sF'.ot.delivered = idDel) (habF : sF'.ot.aborted = idAb)
    (hnb : ¬ (idDel = true ∧ idAb = true))
    (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
    (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice)
    (hge : 2 * l + M ≤ sid → v.delivered = false)
    (hsubNb : ¬ (v.delivered = true ∧ v.aborted = true))
    (hsubDel : sid < 2 * l + M → v.delivered = true →
      sF.ot.senderMsgs.isSome = true ∧ sF.ot.receiverChoice.isSome = true)
    (habIff : idAb = true ↔ sS.outerAborted = true ∨
      ∃ i : Fin (2 * l + M), (Function.update sS.sub sid v i.val).aborted = true)
    (hdelIff : idDel = true ↔ sS.outerAborted = false ∧
      ({ sS with sub := Function.update sS.sub sid v } :
        StringOTSimState (2 * l + M)).allDelivered = true ∧ sS.recvCipher.isSome = true) :
    InvBothHonest l M
      { sS with sub := Function.update sS.sub sid v, idealDelivered := idDel, idealAborted := idAb }
      sF' :=
  { hI with
    msgLen_eq := hml, idealDel_eq := hdelF, idealAb_eq := habF, not_both := hnb
    sub_empty := fun j =>
      ⟨(update_sub_field_eq OTState.senderMsgs sS.sub sid v hvSm j).trans (hI.sub_empty j).1,
       (update_sub_field_eq OTState.receiverChoice sS.sub sid v hvRc j).trans (hI.sub_empty j).2⟩
    sub_ge_nd := fun j hj => by
      by_cases heq : j = sid
      · subst heq; update_simp using hge hj
      · update_simp using hI.sub_ge_nd j hj
    sub_not_both := fun i => by
      by_cases hi : i.val = sid
      · update_simp using hsubNb
      · update_simp using hI.sub_not_both i
    sub_del_imp := fun i hi => by
      rw [hsm', hrc']
      by_cases heq : i.val = sid
      · update_simp at hi; exact hsubDel (heq ▸ i.isLt) hi
      · update_simp at hi; exact hI.sub_del_imp i hi
    cipher_imp := fun hc => hsm'.symm ▸ hI.cipher_imp hc
    ab_iff := habIff, del_iff := hdelIff
    msgs_len := fun m hm => hI.msgs_len m (hsm'.symm.trans hm) }

private theorem step_bothHonest_sub_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    StepBH len κ C (.inr (.inr (.sub sid (.inr .abort)))) sS sF := by
  cases hdel : (sS.sub sid).delivered with
  | true =>
    exact stepBH_pure_all (.inr (.inr (.inr .ack))) sS sF
      (idealStep_sub_abort_noop len κ C sid sF hdel)
      (fun om => realStep_sub_abort_noop len κ C sid (by
        by_cases hlt : sid < stringOTCount len κ <;> simp [realStateBothHonest, hlt, hdel])) hI
  | false =>
    let v : OTState Bool := { sS.sub sid with aborted := true }
    let s1 : StringOTSimState (stringOTCount len κ) :=
      { sS with sub := Function.update sS.sub sid v }
    have hbq (om) : fotBoolBackdoor .abort ((realStateBothHonest sS sF om).2 sid) =
        (.ack, if h : sid < stringOTCount len κ then
          { v with
            senderMsgs := om.map fun p => ⟨p.1 ⟨sid, h⟩, p.2 ⟨sid, h⟩⟩
            receiverChoice := sF.ot.receiverChoice } else v) := by
      by_cases hlt : sid < stringOTCount len κ <;>
        simp [fotBoolBackdoor, realStateBothHonest, hlt, hdel, v]
    have hpres (hIa : Bool) (sF' : FixedLenOTState) (habF : sF'.ot.aborted = hIa)
        (hdelF : sF'.ot.delivered = sS.idealDelivered) (hml : sF'.msgLen = len κ)
        (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
        (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice)
        (hnb : ¬ (sS.idealDelivered = true ∧ hIa = true))
        (habIff : hIa = true ↔ sS.outerAborted = true ∨
          ∃ i : Fin (stringOTCount len κ), (s1.sub i.val).aborted = true) :
        InvBothHonest (len κ) (stringOTHashInput len κ) { s1 with idealAborted := hIa } sF' :=
      invBothHonest_sub_update hI sid v rfl rfl sS.idealDelivered hIa hml hdelF habF hnb hsm' hrc'
        (fun _ => hdel) (by simp [v, hdel]) (fun _ h => by simp [v, hdel] at h) habIff
        (by simpa only [allDelivered_update_of_delivered_eq sS sid v rfl] using hI.del_iff)
    by_cases htrig : (sid < stringOTCount len κ && (1 : Fin 2) ∉ C && !s1.idealDelivered &&
        !s1.idealAborted) = true
    · simp only [s1, h1, not_false_eq_true, decide_true, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq] at htrig
      obtain ⟨⟨hlt, hnotDel⟩, habF⟩ := htrig
      exact stepBH_pure_all (.inr (.inr (.inr .ack))) { s1 with idealAborted := true }
        { sF with ot := { sF.ot with aborted := true } }
        (idealStep_sub_abort_trig len κ h1 sid hlt hdel hI.idealDel_eq hnotDel habF)
        (fun om => realStep_bh_sub_eq len κ C sid .abort rfl rfl rfl rfl rfl rfl (hbq om))
        (hpres true { sF with ot := { sF.ot with aborted := true } } rfl hI.idealDel_eq hI.msgLen_eq
          rfl rfl (by simp [hnotDel]) (iff_of_true rfl (Or.inr ⟨⟨sid, hlt⟩, by simp [s1, v]⟩)))
    · have htrig' : (decide (sid < stringOTCount len κ) && decide ((1 : Fin 2) ∉ C) &&
          !sS.idealDelivered && !sS.idealAborted) = false := Bool.eq_false_iff.mpr htrig
      refine stepBH_pure_all (.inr (.inr (.inr .ack))) s1 sF
        (by
          rw [idealStep_inr]
          simp only [stringOTSim, hdel, Bool.false_eq_true, ↓reduceIte, htrig', stringot_simps,
            s1, v])
        (fun om => realStep_bh_sub_eq len κ C sid .abort rfl rfl rfl rfl rfl rfl (hbq om))
        (hpres sS.idealAborted sF hI.idealAb_eq hI.idealDel_eq hI.msgLen_eq rfl rfl hI.not_both ?_)
      by_cases hlt : sid < stringOTCount len κ
      · have hnotDel : sS.idealDelivered = false := Bool.eq_false_iff.mpr fun hd => by
          obtain ⟨_, hall', _⟩ := hI.del_iff.mp hd
          exact absurd ((allDelivered_eq_true_iff sS).mp hall' ⟨sid, hlt⟩) (by simp [hdel])
        have habT : sS.idealAborted = true := by cases ha : sS.idealAborted <;> simp_all [s1]
        exact iff_of_true habT (Or.inr ⟨⟨sid, hlt⟩, by simp [s1, v]⟩)
      · have hne (i : Fin (stringOTCount len κ)) : i.val ≠ sid := fun h => hlt (h ▸ i.isLt)
        simpa only [s1, Function.update_of_ne (hne _)] using hI.ab_iff

private theorem step_bothHonest_sub_deliver_active (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF)
    (hnd : (sS.sub sid).delivered = false) (hna : (sS.sub sid).aborted = false)
    (hsr : (sF.ot.senderMsgs.isSome && sF.ot.receiverChoice.isSome) = true) :
    StepBH len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  obtain ⟨hsmT, hrcT⟩ := Bool.and_eq_true _ _ |>.mp hsr
  have hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = false := by simp [hnd, hna]
  let v : OTState Bool := { sS.sub sid with delivered := true }
  let s1 : StringOTSimState (stringOTCount len κ) := { sS with sub := Function.update sS.sub sid v }
  have hnotDel : sS.idealDelivered = false := Bool.eq_false_iff.mpr fun hd => by
    obtain ⟨_, hall', _⟩ := hI.del_iff.mp hd
    exact absurd ((allDelivered_eq_true_iff sS).mp hall' ⟨sid, hlt⟩) (by simp [hnd])
  have habIff : sS.idealAborted = true ↔ sS.outerAborted = true ∨
      ∃ i : Fin (stringOTCount len κ), (s1.sub i.val).aborted = true := by
    simpa only [s1, update_sub_field_eq OTState.aborted sS.sub sid v rfl] using hI.ab_iff
  have hbq (p : BitString (stringOTCount len κ) × BitString (stringOTCount len κ)) :
      fotBoolBackdoor .deliver ((realStateBothHonest sS sF (some p)).2 sid) =
        (.ack, if h : sid < stringOTCount len κ then
          { v with
            senderMsgs := some ⟨p.1 ⟨sid, h⟩, p.2 ⟨sid, h⟩⟩
            receiverChoice := sF.ot.receiverChoice } else v) := by
    simp [fotBoolBackdoor, realStateBothHonest, hlt, hrcT, hna, v]
  have hsim : idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      (ProbOracleComp.runWith (stringOTIdealOracle len C)
        (if s1.allDelivered && s1.recvCipher.isSome && !s1.outerAborted &&
            !s1.idealDelivered && !s1.idealAborted then do
          let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
          return (.inr (.inr (.inr .ack)), { s1 with idealDelivered := true })
        else return (.inr (.inr (.inr .ack)), s1)) sF).map
        fun ((r, sS'), sF') => (r, (sS', sF')) := by
    rw [idealStep_inr]
    simp only [stringOTSim, simDeliverSub, hda, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte,
      h0, h1, stringot_simps, OTState.status, hsr, s1, v]
  by_cases htrig : (s1.allDelivered && s1.recvCipher.isSome && !s1.outerAborted &&
      !s1.idealDelivered && !s1.idealAborted) = true
  · have hall1 : s1.allDelivered = true := by simp_all
    have hrcS : sS.recvCipher.isSome = true := by simp_all [s1]
    have hnoOut : sS.outerAborted = false := by cases ho : sS.outerAborted <;> simp_all [s1]
    have hnoAb : sS.idealAborted = false := by cases ha : sS.idealAborted <;> simp_all [s1]
    let sF' : FixedLenOTState := { sF with ot := { sF.ot with delivered := true } }
    refine stepBH_pure (.inr (.inr (.inr .ack))) { s1 with idealDelivered := true } sF' ?_
      (fun h => by simp [h] at hsmT)
      (fun _ p _ _ => realStep_bh_sub_eq len κ C sid .deliver rfl rfl rfl rfl rfl rfl (hbq p))
      (invBothHonest_sub_update hI sid v rfl rfl true sS.idealAborted hI.msgLen_eq rfl hI.idealAb_eq
        (by simp [hnoAb]) rfl rfl (fun hge => absurd hlt (by dsimp only [stringOTCount]; omega))
        (by simp [v, hna]) (fun _ _ => ⟨hsmT, hrcT⟩) habIff (iff_of_true rfl ⟨hnoOut, hall1, hrcS⟩))
    rw [hsim, ite_eq_left htrig]
    simp [stringot_simps, fotFixedLenBackdoor, hsmT, hrcT, hI.idealAb_eq, hnoAb, sF']
  · have hnotReady : ¬ (sS.outerAborted = false ∧ s1.allDelivered = true ∧
        sS.recvCipher.isSome = true) := by
      rintro ⟨ho, hall1, hrcS⟩
      have hnoAb := idealAborted_false_of_allDelivered_update sid ho hna hI.ab_iff hI.sub_not_both
        hall1
      simp_all [s1]
    refine stepBH_pure (.inr (.inr (.inr .ack))) s1 sF
      (by rw [hsim, ite_eq_right htrig]; simp [stringot_simps])
      (fun h => by simp [h] at hsmT)
      (fun _ p _ _ => realStep_bh_sub_eq len κ C sid .deliver rfl rfl rfl rfl rfl rfl (hbq p))
      (invBothHonest_sub_update hI sid v rfl rfl sS.idealDelivered sS.idealAborted hI.msgLen_eq
        hI.idealDel_eq hI.idealAb_eq hI.not_both rfl rfl
        (fun hge => absurd hlt (by dsimp only [stringOTCount]; omega))
        (by simp [v, hna]) (fun _ _ => ⟨hsmT, hrcT⟩) habIff
        (by simpa [hnotDel, s1] using hnotReady))

private theorem step_bothHonest_sub_deliver (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
    StepBH len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  by_cases hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = true
  · exact stepBH_pure_all (.inr (.inr (.inr .ack))) sS sF
      (idealStep_sub_deliver_noop_da len κ C sid sF hda)
      (fun om => realStep_sub_deliver_noop len κ C sid (Or.inl <| by
        by_cases hlt : sid < stringOTCount len κ <;> simp [realStateBothHonest, hlt, hda])) hI
  · obtain ⟨hnd, hna⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hda)
    by_cases hlt : sid < stringOTCount len κ
    · by_cases hsr : (sF.ot.senderMsgs.isSome && sF.ot.receiverChoice.isSome) = true
      · exact step_bothHonest_sub_deliver_active len κ h0 h1 sid hlt hI hnd hna hsr
      · refine stepBH_pure (.inr (.inr (.inr .ack))) sS sF ?_
          (fun _ => realStep_sub_deliver_noop len κ C sid
            (Or.inr (Or.inl (by simp [realStateBothHonest, hlt]))))
          (fun _ p h _ => realStep_sub_deliver_noop len κ C sid (Or.inr (Or.inr <| by
            have hrcF : sF.ot.receiverChoice.isSome = false := by
              cases hc : sF.ot.receiverChoice.isSome <;> simp_all
            simp [realStateBothHonest, hlt, hrcF]))) hI
        rw [idealStep_inr]
        simp only [stringOTSim, simDeliverSub, hda, Bool.false_eq_true, ↓reduceIte, hlt,
          ↓reduceDIte, h0, h1, stringot_simps, OTState.status, hsr]
    · exact stepBH_pure_all (.inr (.inr (.inr .ack))) sS sF
        (by simp [idealStep_inr, stringOTSim, simDeliverSub, hda, hlt, h0, stringot_simps])
        (fun om => realStep_sub_deliver_noop len κ C sid
          (Or.inr (Or.inl (by simp [realStateBothHonest, hlt, (hI.sub_empty sid).1])))) hI

/-- Exact `0`-error simulation when both parties are honest (`0 ∉ C ∧ 1 ∉ C`). -/
theorem eval_exec_bothHonest (len : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval := by
  have hstep (q : StringOTExecQ) (sS : StringOTSimState (stringOTCount len κ))
      (sF : FixedLenOTState)
      (hs : InvBothHonest (len κ) (stringOTHashInput len κ) sS sF) :
      StepBH len κ C q sS sF := by
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, sq⟩))
    · rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · exact step_bothHonest_party0 len κ h0 x hs
      · exact step_bothHonest_party1 len κ h1 x hs
    · exact stepBH_pure_all (.inl none) sS sF (idealStep_inr_inl len κ C i x sS sF)
        (fun _ => realStep_inr_inl len κ C i x _) hs
    · cases nq with
      | deliverCipher =>
        cases hsc : sS.sentCipher with
        | some c =>
          exact stepBH_pure_all (.inr (.inl (.cipher none))) sS sF
            (idealStep_outer_deliverCipher_noop len κ C (Or.inl (by simp [hsc])))
            (fun _ => realStep_outer_deliverCipher_noop len κ C
              (Or.inl (by simp [realStateBothHonest, hsc]))) hs
        | none =>
          cases hsm : sF.ot.senderMsgs with
          | none =>
            exact stepBH_pure (.inr (.inl (.cipher none))) sS sF
              (idealStep_outer_deliverCipher_noop len κ C (Or.inr hsm))
              (fun _ => realStep_outer_deliverCipher_noop len κ C
                (Or.inr (by simp [realStateBothHonest, hsm])))
              (fun _ _ h _ => by simp [hsm] at h) hs
          | some msgs => exact step_bothHonest_deliverCipher_active len κ h0 h1 hs hsc hsm
      | corruptCipher c =>
        exact stepBH_pure_all (.inr (.inl .ack)) sS sF
          (idealStep_outer_corruptCipher_noop len κ h0 c sS sF)
          (fun _ => realStep_outer_corruptCipher_noop len κ h0 c _) hs
      | abort => exact step_bothHonest_abort len κ h1 hs
    · rcases sq with ⟨i, x⟩ | bq
      · have hi : i ∉ C := by fin_cases i <;> assumption
        exact stepBH_pure_all (.inr (.inr (.inl none))) sS sF
          (idealStep_sub_in_of_notMem len κ sid hi x sS sF)
          (fun _ => realStep_sub_in_of_notMem len κ sid hi x _) hs
      · cases bq with
        | query =>
          by_cases hlt : sid < stringOTCount len κ
          · exact stepBH_pure (.inr (.inr (.inr (.status
                { (sS.sub sid).status with
                  senderReady := sF.ot.senderMsgs.isSome
                  receiverReady := sF.ot.receiverChoice.isSome })))) sS sF
              (by simpa [h0, h1] using idealStep_sub_query_of_lt len κ sid hlt (Or.inl h0) sS sF)
              (fun h => by simpa [realStateBothHonest, hlt, h, OTState.status] using
                realStep_sub_query_eq len κ C sid (realStateBothHonest sS sF none))
              (fun _ p h _ => by simpa [realStateBothHonest, hlt, h, OTState.status] using
                realStep_sub_query_eq len κ C sid (realStateBothHonest sS sF (some p))) hs
          · exact stepBH_pure_all (.inr (.inr (.inr (.status (sS.sub sid).status)))) sS sF
              (idealStep_sub_query_of_ge len κ C sid hlt sS sF)
              (fun om => by simpa [realStateBothHonest, hlt] using
                realStep_sub_query_eq len κ C sid (realStateBothHonest sS sF om)) hs
        | abort => exact step_bothHonest_sub_abort len κ h1 sid hs
        | deliver => exact step_bothHonest_sub_deliver len κ h0 h1 sid hs
  refine eval_exec_stringOT_of_kernel len κ C
    (fun s => InvBothHonest (len κ) (stringOTHashInput len κ) s.1 s.2)
    (kernelBothHonest (len κ) (stringOTHashInput len κ))
    (fun q sS sF hs => (hstep q sS sF hs).1)
    (fun q sS sF hs y hy => by
      rcases y with ⟨r, sS', sF'⟩
      exact (hstep q sS sF hs).2 r sS' sF' hy) ?_ ?_ Z z
  · simp only [kernelBothHonest, realStateBothHonest]
    congr 1
    refine Prod.ext rfl (funext fun sid => ?_)
    by_cases hlt : sid < stringOTCount len κ <;> simp [hlt]
  · refine
      { msgLen_eq := rfl, idealDel_eq := rfl, idealAb_eq := rfl
        not_both := by simp
        sub_empty := fun _ => ⟨rfl, rfl⟩
        sub_ge_nd := fun _ _ => rfl
        sub_not_both := fun _ => by simp
        sub_del_imp := fun _ h => by simp at h
        cipher_imp := fun h => by simp at h
        recv_imp := fun _ h => by simp at h
        ab_iff := by simp
        del_iff := by
          simp only [Bool.false_eq_true, false_iff, not_and]
          intro _ h _
          have := (allDelivered_eq_true_iff ({} : StringOTSimState (stringOTCount len κ))).mp h
            ⟨0, stringOTCount_pos len κ⟩
          simp at this
        msgs_len := fun _ h => by simp at h }

end Cslib.Crypto.Protocols.UC.StringOT
