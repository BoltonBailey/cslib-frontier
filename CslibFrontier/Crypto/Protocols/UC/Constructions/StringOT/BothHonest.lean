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

private noncomputable abbrev kernelBH (C : Finset (Fin 2)) (l M : ℕ) :=
  senderMaskKernel C (maskLawBH l M)

private abbrev InvBH (len : ℕ → ℕ) (κ : ℕ) :=
  InvBothHonest (len κ) (stringOTHashInput len κ)

private abbrev StepBH (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : StringOTExecQ) :=
  KernelStepProp len κ C (kernelBH C (len κ) (stringOTHashInput len κ)) (InvBH len κ) q

private theorem bh_supp {l M : ℕ} {C : Finset (Fin 2)}
    {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}
    {t : StringOTState × (ℕ → OTState Bool)}
    (ht : t ∈ (kernelBH C l M (sS, sF)).support) :
    ∃ om, t = coupledRealState C sS sF om ∧ om.isSome = sF.ot.senderMsgs.isSome ∧
      ∀ msgs, sF.ot.senderMsgs = some msgs → ∃ p, om = some p ∧ p ∈ (maskLawBH l M msgs sS).support
    := by
  rcases hsm : sF.ot.senderMsgs with _ | _
  · exact ⟨none, (PMF.mem_support_pure_iff ..).mp
      (by simpa [kernelBH, senderMaskKernel, hsm] using ht), rfl, by simp⟩
  · supp_cases ht [kernelBH, senderMaskKernel, hsm] with ⟨p, hp, hEq⟩
    exact ⟨some p, hEq.symm, rfl, fun _ hm => ⟨p, rfl, Option.some.inj hm ▸ hp⟩⟩

section BothHonestSteps

variable {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
variable {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}

private theorem step_bothHonest_party1 (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (x : OTInput (List Bool)) (hI : InvBH len κ sS sF) :
    StepBH len κ C (.inl (1, x)) sS sF :=
  step_honestRecv_party1 len κ h1 x hI.base (fun _ ht => (bh_supp ht).imp fun _ h => h.1)
    (fun b hrc => by cases h : sF.ot.senderMsgs <;>
      simp [kernelBH, senderMaskKernel, h, PMF.map_comp, Function.comp_def,
        coupledRealState_chooseSubState h1 sS sF _ b hrc])
    (fun _ ht _ _ hdel hnoSub => by
      obtain ⟨_, rfl, _, hsup⟩ := bh_supp ht
      have hall := (allDelivered_eq_true_iff sS).mp hdel
      obtain ⟨msgs, hsm⟩ := Option.isSome_iff_exists.mp (hI.sub_del_sm ⟨0, stringOTCount_pos len κ⟩
        (hall ⟨0, stringOTCount_pos len κ⟩))
      obtain ⟨⟨r0, r1⟩, rfl, hp⟩ := hsup msgs hsm
      refine ⟨fun i => if h : i < stringOTCount len κ then
          if sF.ot.receiverChoice = some true then r1 ⟨i, h⟩ else r0 ⟨i, h⟩ else false,
        fun i hi => let ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hI.base.sub_del_rc ⟨i, hi⟩
            (hall ⟨i, hi⟩))
          by cases b <;> simp [coupledRealState, h0, h1, hi, OTState.receiverOutput,
            hnoSub ⟨i, hi⟩, hall ⟨i, hi⟩, hb, OTMessages.select],
        fun c b hrc hch => by
          rw [maskLawBH, hI.recv_imp c hrc] at hp
          supp_cases hp [PMF.mem_support_uniformOfFinset_iff, mem_fibSet] with
            ⟨_, ⟨_, hr0⟩, _, ⟨_, hr1⟩, rfl, rfl⟩
          exact ⟨msgs, hsm, by cases b <;> simp [OTMessages.select, hch, maskMsg_ofFn, hr0, hr1,
            BitString.add_cancel_left, ofFn_ofList (hI.msgs_len msgs hsm).1,
            ofFn_ofList (hI.msgs_len msgs hsm).2]⟩⟩)
    hI fun _ _ => { hI with base := { hI.base with sub_del_rc := fun _ _ => rfl } }

private theorem step_bothHonest_readCipher_active (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (hI : InvBH len κ sS sF) (hsc : sS.sentCipher = none)
    {msgs : OTMessages (List Bool)} (hsm : sF.ot.senderMsgs = some msgs) :
    StepBH len κ C (.inr (.inr (.outer .readCipher))) sS sF := by
  have hnoRc : sS.recvCipher = none := by cases h : sS.recvCipher <;> simp_all [hI.recv_imp]
  refine ⟨?_, fun _ _ _ hy => by
    simp only [idealStep_inr, stringOTSim, simReadCipher, h0, h1, hsc, hsm, OTState.status,
      decide_false, Option.isSome_none, Option.isSome_some, Bool.or_false, Bool.false_eq_true,
      Bool.not_true, not_false_eq_true, ↓reduceIte, stringot_simps] at hy
    supp_cases hy
    exact ⟨{ hI.base with }, hI.sub_empty, hI.sub_ge_nd, hI.sub_del_sm, fun _ => by simp [hsm],
      fun _ hc => by simp [hnoRc] at hc, hI.msgs_len⟩⟩
  dsimp only [kernelBH, senderMaskKernel]
  rw [hsm, bind_realStep_outer_readCipher_active len κ h0 hsc hsm, idealStep_inr]
  simp only [maskLawBH, hsc, stringOTSim, simReadCipher, h0, h1, decide_false, Option.isSome_none,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, OTState.status, hsm, Option.isSome_some,
    Bool.not_true, not_false_eq_true, PMF.map, stringot_simps]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun s0 _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun s1 _ => by
      rw [← uniformOfFinset_affSet_empty (0 : BitString (stringOTCount len κ)),
        uniform_mask_disintegrate_pair msgs.m₀ msgs.m₁ s0 s1 (isSurjOn_branchMat_empty false _ _ _)
          (isSurjOn_branchMat_empty true _ _ _) (f := fun ct0 ct1 r0 r1 =>
            PMF.pure ((.inr (.inl (.cipher (some { seed0 := s0, seed1 := s1, ct0, ct1 }))) :
              RoutedNetR (OTOutput (List Bool)) StringOTCompNetR), coupledRealState C
                { sS with sentCipher := some { seed0 := s0, seed1 := s1, ct0, ct1 } } sF
                (some (r0, r1))))]

private theorem step_bothHonest_deliverCipher (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (hI : InvBH len κ sS sF) : StepBH len κ C (.inr (.inr (.outer .deliverCipher))) sS sF :=
  if hact : sS.outerAborted = false ∧ sS.recvCipher = none ∧ sS.sentCipher.isSome = true then
    let ⟨hoa, hrc, hscS⟩ := hact
    let ⟨c, hsc⟩ := Option.isSome_iff_exists.mp hscS
    have hnd : sS.idealDelivered = false := by grind [hI.base.del_iff]
    have hreal om : realStep len κ C (.inr (.inr (.outer .deliverCipher)))
        (coupledRealState C sS sF om) = PMF.pure (.inr (.inl .ack),
          coupledRealState C { sS with recvCipher := some c } sF om) := by
      simp [realStep_outer_deliverCipher_eq, coupledRealState, h0, h1, hoa, hrc, hsc]
    match hdel : sS.allDelivered with
    | true =>
      have hdelAll := (allDelivered_eq_true_iff sS).mp hdel
      have hnoAb : sS.idealAborted = false := by grind [hI.base.ab_iff, hI.base.sub_not_both]
      kernelStep_senderMask_pure_all (.inr (.inl .ack))
        { sS with recvCipher := some c, idealDelivered := true }
        { sF with ot := { sF.ot with delivered := true } }
        (by simp [idealStep_inr, stringOTSim, simDeliverCipher, h0, h1, hoa, hrc, hsc, hnd, hnoAb,
          fotFixedLenBackdoor, hI.cipher_imp hscS, hI.base.sub_del_rc ⟨0, stringOTCount_pos len κ⟩
            (hdelAll ⟨0, _⟩), hI.base.idealAb_eq, stringot_simps, StringOTSimState.allDelivered,
          hdelAll]) hreal
        ⟨⟨hI.base.msgLen_eq, rfl, hI.base.idealAb_eq, by simp [hnoAb], hI.base.sub_not_both,
          hI.base.sub_del_rc, hI.base.ab_iff, by simp [hoa, StringOTSimState.allDelivered,
            hdelAll]⟩, hI.sub_empty, hI.sub_ge_nd, hI.sub_del_sm, hI.cipher_imp,
          fun _ hc => Option.some.inj hc ▸ hsc, hI.msgs_len⟩
    | false =>
      have hallF : (List.finRange _).all (fun i => (sS.sub i.val).delivered) = false := hdel
      kernelStep_senderMask_pure_all (.inr (.inl .ack)) { sS with recvCipher := some c } sF
        (by simp [idealStep_inr, stringOTSim, simDeliverCipher, h0, h1, hoa, hrc, hsc,
          StringOTSimState.allDelivered, hallF, stringot_simps]) hreal
        { hI with
          base := { hI.base with del_iff := by simp [hnd, StringOTSimState.allDelivered, hallF] }
          recv_imp := fun _ hc => Option.some.inj hc ▸ hsc }
  else by
    cases h1' : sS.outerAborted <;> cases h2' : sS.recvCipher <;> cases h3' : sS.sentCipher <;>
      exact kernelStep_senderMask_pure_all (.inr (.inl .ack)) sS sF
        (by simp_all [idealStep_inr, stringOTSim, simDeliverCipher, stringot_simps])
        (fun _ => by simp_all [realStep_outer_deliverCipher_eq, coupledRealState]) hI

private theorem step_bothHonest_abort (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (hI : InvBH len κ sS sF) : StepBH len κ C (.inr (.inr (.outer .abort))) sS sF :=
  step_coupled_honestRecv_outer_abort len κ h1 hI.base
    (fun _ ht => (bh_supp ht).imp fun _ h => h.1)
    (fun _ ht hdel i hi => let ⟨_, hEq, hom, _⟩ := bh_supp ht
      hEq ▸ by simp [coupledRealState, hi, h0,
        hom.trans (hI.sub_del_sm ⟨i, hi⟩ ((allDelivered_eq_true_iff sS).mp hdel ⟨i, hi⟩))])
    (by dsimp only [kernelBH, senderMaskKernel]
        cases h : sF.ot.senderMsgs <;>
          simp [h, maskLawBH, coupledRealState, h1, PMF.map_comp, Function.comp_def])
    hI fun hnd => { hI with base := hI.base.outer_abort hnd }

private theorem invBothHonest_sub_update {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF sF' : FixedLenOTState}
    (hI : InvBothHonest l M sS sF) (sid : ℕ) (v : OTState Bool) (idDel idAb : Bool)
    (hbase : HonestRecvInv l M
      { sS with sub := Function.update sS.sub sid v, idealDelivered := idDel, idealAborted := idAb }
      sF')
    (hge : 2 * l + M ≤ sid → v.delivered = false)
    (hsubDel : sid < 2 * l + M → v.delivered = true → sF.ot.senderMsgs.isSome = true)
    (hvSm : v.senderMsgs = (sS.sub sid).senderMsgs := by rfl)
    (hvRc : v.receiverChoice = (sS.sub sid).receiverChoice := by rfl)
    (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs := by rfl) :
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

private theorem step_bothHonest_sub_abort (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    (hI : InvBH len κ sS sF) : StepBH len κ C (.inr (.inr (.sub sid (.inr .abort)))) sS sF :=
  step_honestRecv_sub_abort len κ h1 sid hI.base (fun _ ht => (bh_supp ht).imp fun _ h => h.1)
    (fun idAb _ hsm' hrc' => by
      cases h : sF.ot.senderMsgs <;> simp [kernelBH, senderMaskKernel, hsm', h, maskLawBH,
        PMF.map_comp, Function.comp_def, coupledRealState_sub_abort C sid idAb _ hsm' hrc']) hI
    (fun hnd _ _ hb => invBothHonest_sub_update hI sid _ sS.idealDelivered true hb
      (fun _ => hnd) (fun _ h => by simp [hnd] at h))
    (fun hnd _ hb => invBothHonest_sub_update hI sid _ sS.idealDelivered sS.idealAborted hb
      (fun _ => hnd) (fun _ h => by simp [hnd] at h))

private theorem step_bothHonest_sub_deliver (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    (hI : InvBH len κ sS sF) : StepBH len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF :=
  step_honestRecv_sub_deliver len κ h1 sid hI.base
    (fun _ ht => (bh_supp ht).imp fun _ h => ⟨h.1, fun _ => h.2.1⟩)
    (fun _ => Or.inl (hI.sub_empty sid).1) (fun h => absurd h h0)
    (fun idDel _ hsm' hrc' => by
      cases h : sF.ot.senderMsgs <;> simp [kernelBH, senderMaskKernel, hsm' h0, h, maskLawBH,
        PMF.map_comp, Function.comp_def,
        coupledRealState_sub_deliver C sid idDel _ hsm' (fun _ => hrc')]) hI
    (fun hlt _ _ _ hsm0 _ hb => invBothHonest_sub_update hI sid _ sS.idealDelivered sS.idealAborted
      hb (fun h => absurd hlt (Nat.not_lt.mpr h)) (fun _ _ => hsm0 h0))
    (fun _ hlt _ _ _ _ hsm0 _ hb => by
      simp only [h0, ↓reduceIte] at hb ⊢
      exact invBothHonest_sub_update hI sid _ true sS.idealAborted hb
        (fun h => absurd hlt (Nat.not_lt.mpr h)) (fun _ _ => hsm0 h0))

end BothHonestSteps

/-- Exact `0`-error simulation when both parties are honest (`0 ∉ C ∧ 1 ∉ C`). -/
theorem eval_exec_bothHonest (len : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval :=
  let hstep q sS sF (hs : InvBH len κ sS sF) : StepBH len κ C q sS sF := match q with
    | .inl (⟨0, _⟩, x) => step_honestSender_party0 len κ h0 x hs.base.msgLen_eq
        (fun _ hsm => by cases hc : sS.sentCipher <;>
          [simp [maskLawBH, hc]; exact absurd (hs.cipher_imp (by simp [hc])) (by simp [hsm])]) hs
        fun _ _ => ⟨{ hs.base with }, hs.sub_empty, hs.sub_ge_nd, fun _ _ => rfl, fun _ => rfl,
          hs.recv_imp, fun _ hm => Option.some.inj hm ▸
            ⟨length_fitOTMessages_m₀ _ _, length_fitOTMessages_m₁ _ _⟩⟩
    | .inl (⟨1, _⟩, x) => step_bothHonest_party1 h0 h1 x hs
    | .inr (.inl (i, x)) => step_inr_inl i x hs
    | .inr (.inr (.outer .readCipher)) => match hsc : sS.sentCipher, hsm : sF.ot.senderMsgs with
        | none, some _ => step_bothHonest_readCipher_active h0 h1 hs hsc hsm
        | none, none => step_outer_readCipher_noop_senderMask h0 (Or.inr hsm) hs
        | some _, _ => step_outer_readCipher_noop_senderMask h0 (Or.inl (by simp [hsc])) hs
    | .inr (.inr (.outer .deliverCipher)) => step_bothHonest_deliverCipher h0 h1 hs
    | .inr (.inr (.outer (.corruptCipher c))) => step_outer_corruptCipher_noop h0 c hs
    | .inr (.inr (.outer .abort)) => step_bothHonest_abort h0 h1 hs
    | .inr (.inr (.sub sid (.inl (i, x)))) =>
        step_sub_in_of_notMem sid (by fin_cases i <;> assumption) x hs
    | .inr (.inr (.sub sid (.inr .query))) => step_sub_query_of_coupled (Or.inl h0) sid
        (fun _ ht => (bh_supp ht).imp fun _ h => ⟨h.1, fun _ => h.2.1⟩) hs
    | .inr (.inr (.sub sid (.inr .deliver))) => step_bothHonest_sub_deliver h0 h1 sid hs
    | .inr (.inr (.sub sid (.inr .abort))) => step_bothHonest_sub_abort h1 sid hs
  eval_exec_stringOT_of_kernel len κ C (fun s => InvBH len κ s.1 s.2)
    (kernelBH C (len κ) (stringOTHashInput len κ)) (fun q sS sF hs => (hstep q sS sF hs).1)
    (fun q sS sF hs y hy => (hstep q sS sF hs).2 y.1 y.2.1 y.2.2 hy)
    (by simp [kernelBH, senderMaskKernel, coupledRealState_init])
    ⟨HonestRecvInv.init (stringOTCount_pos len κ), fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
      fun _ h => by simp at h, fun h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h⟩ Z z

end Cslib.Crypto.Protocols.UC.StringOT
