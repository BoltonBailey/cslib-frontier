/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComKernel
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComDeliverySteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComNetSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSteps
import CslibFrontier.Tactic.PMFSwap

/-!
# Adaptive Markov Challenge Sampling and Step Dispatch for `multiHComProtocol`

This module proves the adaptive Markov halving step for public challenge sampling
(`.sampleChallenge`) in `multiHComProtocol` and combines all party, routed-party, sub-network, and
outer-network step discharges into the top-level `Machine.closeTo_eval_run_of_kernel` step
discharge `closeTo_step_multiHCom`. Top-level UC assembly remains open under `#1212`.

## Main results

* `Cslib.Crypto.Protocols.UC.closeTo_step_multiHCom`: top-level single-step discharge for
  `Machine.closeTo_eval_run_of_kernel` across all `(Fin n × MultiHComInput n) ⊕ MultiHComRealQ n`
  activations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3: simulation-based UC
  security adapted to this library's call-bounded static-corruption port model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### Private `setChallenge` invariance and potential helpers -/

private theorem realMaskBit_setChallenge {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    (ck : CheckKey n) (ch : Bool) (hnone : s.pub.challenge ck = none)
    (ω : MaskCoins n κ c) {ck' : CheckKey n} (hs : ck'.sender ∉ C) :
    realMaskBit κ c { s with pub := s.pub.setChallenge ck ch } sF ω ck' =
      realMaskBit κ c s sF ω ck' := by
  by_cases hck : ck' = ck
  · subst hck
    have hresp : s.pub.response ck' = none := by
      cases hr : s.pub.response ck'
      · rfl
      · exact absurd (hInv.respHon ck' _ hs hr).2.1 (by simp [hnone])
    simp [realMaskBit, MultiHComPubState.setChallenge, hresp, hnone]
  · simp [realMaskBit, MultiHComPubState.setChallenge, hck]

private theorem setChallenge_slotBudget_of_ne {n : ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} (ck : CheckKey n) (ch : Bool) {sender : Fin n} {id : ℕ}
    (hne : ∀ hH : (Finset.univ \ C).Nonempty,
      (sender, id) ≠ (ck.sender, ck.id) ∨ ck.challenger ≠ firstHonest C hH) :
    let s' : MultiHComSimState n := { s with pub := s.pub.setChallenge ck ch }
    (alive κ C s' sender id ↔ alive κ C s sender id) ∧
    kRem κ C s' sender id = kRem κ C s sender id ∧
    slotBudget κ C s' sender id = slotBudget κ C s sender id := by
  intro s'
  have hchal : ∀ hH : (Finset.univ \ C).Nonempty, ∀ t,
      (s.pub.setChallenge ck ch).challenge ⟨sender, id, firstHonest C hH, t⟩ =
      s.pub.challenge ⟨sender, id, firstHonest C hH, t⟩ := fun hH t =>
    Function.update_of_ne (fun h => match h with | rfl => (hne hH).elim (· rfl) (· rfl)) _ _
  have hal : alive κ C s' sender id ↔ alive κ C s sender id := by simp only [alive, s', hchal]
  have hkr : kRem κ C s' sender id = kRem κ C s sender id := by
    dsimp only [kRem, s']
    split_ifs with hH
    · exact congrArg Finset.card (Finset.filter_congr fun t _ => by rw [hchal hH t])
    · rfl
  refine ⟨hal, hkr, ?_⟩
  dsimp only [slotBudget]
  by_cases ha : alive κ C s sender id
  · simp [ha, hal.mpr ha, hkr, s']
  · simp [ha, mt hal.mp ha]

private theorem inv_setChallenge_with_noBad {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    (ck : CheckKey n) (ch : Bool) (hval : ck.valid κ c = true) (hnone : s.pub.challenge ck = none)
    (hack : allAckMask s.pub ck = true)
    (hnoSelf : ck.sender ∈ C → ck.id < c → equivocating κ C s.hm ck.sender ck.id →
      alive κ C { s with pub := s.pub.setChallenge ck ch } ck.sender ck.id →
      0 < kRem κ C { s with pub := s.pub.setChallenge ck ch } ck.sender ck.id) :
    MultiHComInv κ c C { s with pub := s.pub.setChallenge ck ch } sF :=
  let s' : MultiHComSimState n := { s with pub := s.pub.setChallenge ck ch }
  have hchPres : ∀ {ck' c'}, s.pub.challenge ck' = some c' → s'.pub.challenge ck' = some c' :=
    fun {ck' _} hc' => by
      simpa [s', MultiHComPubState.setChallenge,
        show ck' ≠ ck from fun h => by simp [h, hnone] at hc'] using hc'
  { hInv with
    respHon := fun ck' z hck' hz =>
      let ⟨h1, h2, h3, h4⟩ := hInv.respHon ck' z hck' hz
      ⟨h1, Option.isSome_iff_exists.mpr
        ⟨_, hchPres (Option.isSome_iff_exists.mp h2).choose_spec⟩, h3, h4⟩
    honBits := fun e role hrole slot => by
      rw [realBits_congr (s₁ := s') (s₂ := s) (fun _ => rfl) (fun _ _ _ => rfl) rfl
        (fun _ _ _ => realMaskBit_setChallenge hInv ck ch hnone _ hrole) slot]
      exact hInv.honBits e role hrole slot
    honOpened := fun e role hrole slots v hv =>
      (hInv.honOpened e role hrole slots v hv).imp_left
        fun ⟨ck', ch', h1, h2, h3, h4, h5⟩ => ⟨ck', ch', h1, h2, hchPres h3, h4, h5⟩
    verCheckInv := fun vk hvk hne hver =>
      let ⟨hv, ch', z, hch', hz, hne', hop⟩ := hInv.verCheckInv vk hvk hne hver
      ⟨hv, ch', z, hchPres hch', hz, hne', hop⟩
    chalAck := fun ck' hchs =>
      if hck : ck' = ck then ⟨hck ▸ hval, hck ▸ hack⟩
      else hInv.chalAck ck' (by simpa [s', MultiHComPubState.setChallenge, hck] using hchs)
    noBadEquiv := fun sender hs id hid heq ha => by
      by_cases hp : (sender, id) = (ck.sender, ck.id)
      · cases hp
        exact hnoSelf hs hid heq ha
      · have hsb := setChallenge_slotBudget_of_ne (κ := κ) (C := C) (s := s) ck ch
          (sender := sender) (id := id) fun _ => Or.inl hp
        exact hsb.2.1 ▸ hInv.noBadEquiv sender hs id hid heq (hsb.1.mp ha) }

private theorem sampleChallenge_nonhalving_noBad {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    (ck : CheckKey n) (ch : Bool) (hnone : s.pub.challenge ck = none)
    (hnoHalve : ¬ ∃ hH : (Finset.univ \ C).Nonempty, ¬ (Finset.univ \ C).card ≤ 1 ∧
      ck.sender ∈ C ∧ ck.challenger = firstHonest C hH ∧
      equivocating κ C s.hm ck.sender ck.id ∧ alive κ C s ck.sender ck.id) :
    let s' : MultiHComSimState n := { s with pub := s.pub.setChallenge ck ch }
    (ck.sender ∈ C → ck.id < c → equivocating κ C s.hm ck.sender ck.id →
      alive κ C s' ck.sender ck.id → 0 < kRem κ C s' ck.sender ck.id) ∧
    multiHComTotalBudget κ c C (s', sF) ≤ multiHComTotalBudget κ c C (s, sF) := by
  intro s'
  by_cases hcard : (Finset.univ \ C).card ≤ 1
  · refine ⟨fun _ _ ⟨j₁, j₂, hj₁, hj₂, _, _, _, _, hb₁, hb₂, hbne⟩ _ => ?_,
      by simp [multiHComTotalBudget, hcard]⟩
    have hjeq : j₁ = j₂ := Finset.card_le_one.mp hcard j₁ (by simp [hj₁]) j₂ (by simp [hj₂])
    subst hjeq
    exact absurd (Option.some.inj (hb₁.symm.trans hb₂)) hbne
  · have hH : (Finset.univ \ C).Nonempty := Finset.card_pos.mp (by omega)
    have halRev : ∀ sender id, alive κ C s' sender id → alive κ C s sender id :=
      fun sender id ha' hH' t ht ⟨ch₀, hch₀, rest⟩ => ha' hH' t ht ⟨ch₀, by
        simpa [s', MultiHComPubState.setChallenge,
          show (⟨sender, id, firstHonest C hH', t⟩ : CheckKey n) ≠ ck from
            fun h => by simp [h, hnone] at hch₀] using hch₀, rest⟩
    have hslot_le : ∀ sender ∈ C, ∀ id < c,
        (equivocating κ C s'.hm sender id → alive κ C s' sender id →
          0 < kRem κ C s' sender id) ∧
        slotBudget κ C s' sender id ≤ slotBudget κ C s sender id := fun sender hs id hid => by
      by_cases hmatch : (sender, id) = (ck.sender, ck.id) ∧ ck.challenger = firstHonest C hH
      · rcases hmatch with ⟨hp, hch0⟩
        cases hp
        by_cases heq : equivocating κ C s.hm ck.sender ck.id
        · have hna : ¬ alive κ C s ck.sender ck.id :=
            fun ha => hnoHalve ⟨hH, hcard, hs, hch0, heq, ha⟩
          have hna' : ¬ alive κ C s' ck.sender ck.id := fun ha => hna (halRev _ _ ha)
          exact ⟨fun _ ha' => absurd ha' hna', by simp [slotBudget, hna, hna']⟩
        · exact ⟨fun h => absurd h heq, by
            by_cases ha' : alive κ C s' ck.sender ck.id <;> simp [slotBudget, s', heq, ha', halRev]⟩
      · have hsb := setChallenge_slotBudget_of_ne (κ := κ) (s := s) ck ch
          (sender := sender) (id := id) fun _ => not_and_or.mp hmatch
        exact ⟨fun heq' ha' => hsb.2.1 ▸ hInv.noBadEquiv sender hs id hid heq' (hsb.1.mp ha'),
          hsb.2.2.le⟩
    refine ⟨fun hs hid => (hslot_le ck.sender hs ck.id hid).1, ?_⟩
    simp only [multiHComTotalBudget, hcard, ↓reduceIte]
    exact Finset.sum_le_sum fun sender hs => Finset.sum_le_sum fun id hid =>
      (hslot_le sender hs id (Finset.mem_range.mp hid)).2

private theorem kRem_setChallenge_of_eq {n : ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} (ck : CheckKey n) (ch : Bool)
    (hH : (Finset.univ \ C).Nonempty) (hch0 : ck.challenger = firstHonest C hH)
    (ht : ck.round < κ + 1) (hnone : s.pub.challenge ck = none) :
    kRem κ C s ck.sender ck.id =
      kRem κ C { s with pub := s.pub.setChallenge ck ch } ck.sender ck.id + 1 := by
  rcases ck with ⟨cks, cki, ckc, ckr⟩
  subst hch0
  simp only [kRem, dite_eq_left hH]
  rw [← Finset.card_insert_of_notMem (a := ckr) (by simp [MultiHComPubState.setChallenge])]
  exact congrArg Finset.card (Finset.ext fun t => by
    by_cases htr : t = ckr <;> simp [MultiHComPubState.setChallenge, htr, ht, hnone])

/-! ### Top-level step dispatch (with adaptive Markov challenge sampling) -/

/-- Top-level step discharge for `Machine.closeTo_eval_run_of_kernel` on `multiHComProtocol`. -/
theorem closeTo_step_multiHCom {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × MultiHComInput n) ⊕ MultiHComRealQ n) (st : MultiHComIdealState n)
    (hInv : MultiHComInv κ (cap κ) C st.1 st.2)
    (k₁ : execSpec n (MultiHComInput n) (MultiHComOutput n) (MultiHComRealQ n)
        (MultiHComRealR n) q × MultiHComRealState n → PMF β)
    (k₂ : execSpec n (MultiHComInput n) (MultiHComOutput n) (MultiHComRealQ n)
        (MultiHComRealR n) q × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C st).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle q).run t)).bind
          k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle q).run st)).bind k₂)
      (multiHComTotalBudget κ (cap κ) C st) := by
  rcases st with ⟨s, sF⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨e, subQ⟩))
  · exact closeTo_step_multiHCom_party cap κ C i x s sF hInv k₁ k₂ hk
  · exact closeTo_step_multiHCom_routedParty cap κ C i x s sF hInv k₁ k₂ hk
  · cases nq with
    | commitData sender id =>
      exact closeTo_step_multiHCom_outer_commitData cap κ C sender id s sF hInv k₁ k₂ hk
    | commitMask ck =>
      exact closeTo_step_multiHCom_outer_commitMask cap κ C ck s sF hInv k₁ k₂ hk
    | ackMask vk =>
      exact closeTo_step_multiHCom_outer_ackMask cap κ C vk s sF hInv k₁ k₂ hk
    | respondCheck ck zCorrupt =>
      exact closeTo_step_multiHCom_outer_respondCheck cap κ C ck zCorrupt s sF hInv k₁ k₂ hk
    | verifyCheck vk =>
      exact closeTo_step_multiHCom_outer_verifyCheck cap κ C vk s sF hInv k₁ k₂ hk
    | deliverCommit r sender id =>
      exact closeTo_step_multiHCom_outer_deliverCommit cap κ C r sender id s sF hInv k₁ k₂ hk
    | execOpen sender ids =>
      exact closeTo_step_multiHCom_outer_execOpen cap κ C sender ids s sF hInv k₁ k₂ hk
    | deliverOpen r sender ids =>
      exact closeTo_step_multiHCom_outer_deliverOpen cap κ C r sender ids s sF hInv k₁ k₂ hk
    | abort sender =>
      exact closeTo_step_multiHCom_outer_abort cap κ C sender s sF hInv k₁ k₂ hk
    | sampleChallenge ck cCorrupt =>
      by_cases hcond : (ck.valid κ (cap κ) && (s.pub.challenge ck).isNone &&
          allAckMask s.pub ck) = true
      · rcases (by simpa only [Bool.and_eq_true, Option.isNone_iff_eq_none] using hcond :
            (ck.valid κ (cap κ) = true ∧ s.pub.challenge ck = none) ∧
              allAckMask s.pub ck = true) with ⟨⟨hval, hnone⟩, hack⟩
        let sSet : Bool → MultiHComSimState n :=
          fun ch => { s with pub := s.pub.setChallenge ck ch }
        have hmkSet : ∀ ch ω,
            ({ party := mkRealParty κ (cap κ) C s sF ω, pub := (sSet ch).pub },
              mkRealHm κ (cap κ) C s sF ω) = mkRealMultiHCom κ (cap κ) C ω (sSet ch, sF) :=
          fun ch ω => mkRealMultiHCom_congr_maskBit (s₁ := s) (s₂ := sSet ch) rfl
            (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
            fun _ hs' => (realMaskBit_setChallenge hInv ck ch hnone ω hs').symm
        by_cases hc : ck.challenger ∈ C
        · obtain ⟨hno, hbud⟩ := sampleChallenge_nonhalving_noBad hInv ck cCorrupt hnone
            fun ⟨hH, _, _, hch0, _, _⟩ =>
              (show firstHonest C hH ∉ C from
                (Finset.mem_sdiff.mp (Finset.min'_mem _ hH)).2) (hch0 ▸ hc)
          exact closeTo_step_outer_of_det cap κ C (.sampleChallenge ck cCorrupt)
            (r := .pubBit (some cCorrupt)) (s' := sSet cCorrupt) (sF' := sF)
            (fun ω => by
              dsimp only [multiHComRealNetStep, mkRealMultiHCom]
              rw [ite_eq_left hcond, ite_eq_left hc]
              exact congrArg PMF.pure (Prod.ext rfl (hmkSet cCorrupt ω)))
            (by simp [multiHComIdealNetStep, hcond, hc, sSet])
            (inv_setChallenge_with_noBad hInv ck cCorrupt hval hnone hack hno) hbud hk
        · have h1 : ∀ ω, (Machine.closeEval (((corruptRouter C
                (multiHComProtocol n cap κ C)).handle
                (.inr (.inr (.outer (.sampleChallenge ck cCorrupt))))).run
                (mkRealMultiHCom κ (cap κ) C ω (s, sF)))).bind k₁ =
              unifBool.eval.bind fun ch =>
                k₁ (.inr (.inl (.pubBit (some ch))),
                  mkRealMultiHCom κ (cap κ) C ω (sSet ch, sF)) := fun ω => by
            refine (congrArg (·.bind k₁) (closeEval_multiHComReal_net cap κ C
              (.sampleChallenge ck cCorrupt) _ _)).trans ?_
            dsimp only [multiHComRealNetStep, mkRealMultiHCom]
            rw [ite_eq_left hcond, ite_eq_right hc, PMF.map_comp]
            exact (PMF.bind_map _ _ _).trans (congrArg unifBool.eval.bind (funext fun ch =>
              congrArg (fun x => k₁ (.inr (.inl (.pubBit (some ch))), x)) (hmkSet ch ω)))
          have hrhs : (Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
                (multiHComSim n cap) κ C).handle
                (.inr (.inr (.outer (.sampleChallenge ck cCorrupt))))).run (s, sF))).bind k₂ =
              unifBool.eval.bind fun ch =>
                k₂ (.inr (.inl (.pubBit (some ch))), (sSet ch, sF)) := by
            refine (congrArg (·.bind k₂) (closeEval_multiHComIdeal_net cap κ C
              (.sampleChallenge ck cCorrupt) s sF)).trans ?_
            dsimp only [multiHComIdealNetStep]
            rw [ite_eq_left hcond, ite_eq_right hc, PMF.map_comp]
            exact PMF.bind_map _ _ _
          have hlhs : (multiHComKernel κ (cap κ) C (s, sF)).bind (fun t =>
                (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
                  (.inr (.inr (.outer (.sampleChallenge ck cCorrupt))))).run t)).bind k₁) =
              unifBool.eval.bind fun ch =>
                (multiHComKernel κ (cap κ) C (sSet ch, sF)).bind fun t =>
                  k₁ (.inr (.inl (.pubBit (some ch))), t) := by
            simp only [multiHComKernel, PMF.bind_map, Function.comp_def, h1]
            pmf_swap
          refine hlhs.symm ▸ hrhs.symm ▸ ?_
          by_cases hHalve : ∃ hH : (Finset.univ \ C).Nonempty, ¬ (Finset.univ \ C).card ≤ 1 ∧
              ck.sender ∈ C ∧ ck.challenger = firstHonest C hH ∧
              equivocating κ C s.hm ck.sender ck.id ∧ alive κ C s ck.sender ck.id
          · rcases hHalve with ⟨hH, hcard, hs, hch0, heq, ha⟩
            have hid : ck.id < cap κ :=
              decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hval).1).1
            have ht : ck.round < κ + 1 := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hval).2
            obtain ⟨badCh, hnaBad, hzeroBad⟩ : ∃ badCh : Bool,
                ¬ alive κ C (sSet badCh) ck.sender ck.id ∧
                slotBudget κ C (sSet badCh) ck.sender ck.id = 0 := by
              rcases heq with ⟨j₁, j₂, hj₁, hj₂, h₁, h₂, b₁, b₂, hb₁, hb₂, hbne⟩
              have hall := (allAckMask_eq_true_iff s.pub ck).mp hack
              obtain ⟨r₁, hr₁⟩ := Option.isSome_iff_exists.mp
                (hInv.ackMaskInv ⟨j₁, ck⟩ hj₁ h₁.symm (hall j₁ h₁.symm)).2.2.2
              obtain ⟨r₂, hr₂⟩ := Option.isSome_iff_exists.mp
                (hInv.ackMaskInv ⟨j₂, ck⟩ hj₂ h₂.symm (hall j₂ h₂.symm)).2.2.2
              have hkey : (⟨ck.sender, ck.id, firstHonest C hH, ck.round⟩ : CheckKey n) = ck := by
                cases ck
                exact congrArg (CheckKey.mk _ _ · _) hch0.symm
              have hna : ¬ alive κ C (sSet (r₁ == r₂)) ck.sender ck.id := fun ha =>
                ha hH ck.round ht ⟨r₁ == r₂, by simp [sSet, hkey, MultiHComPubState.setChallenge],
                  j₁, j₂, hj₁, hj₂, h₁, h₂, b₁, b₂, r₁, r₂, hb₁, hb₂,
                  by simpa [hch0] using hr₁, by simpa [hch0] using hr₂,
                  by cases r₁ <;> cases r₂ <;> cases b₁ <;> cases b₂ <;> simp_all⟩
              exact ⟨r₁ == r₂, hna, by simp [slotBudget, hna]⟩
            let other :=
              ∑ id' ∈ (Finset.range (cap κ)).erase ck.id, slotBudget κ C s ck.sender id' +
                ∑ s₀ ∈ C.erase ck.sender, ∑ id' ∈ Finset.range (cap κ), slotBudget κ C s s₀ id'
            have hother : ∀ st : MultiHComSimState n, (st = s ∨ ∃ ch, st = sSet ch) →
                multiHComTotalBudget κ (cap κ) C (st, sF) =
                  slotBudget κ C st ck.sender ck.id + other := fun st hst => by
              dsimp only [multiHComTotalBudget]
              rw [ite_eq_right hcard, ← Finset.add_sum_erase C _ hs,
                ← Finset.add_sum_erase (Finset.range (cap κ)) _ (Finset.mem_range.mpr hid),
                add_assoc]
              rcases hst with rfl | ⟨ch, rfl⟩
              · rfl
              · exact congrArg (slotBudget κ C (sSet ch) ck.sender ck.id + ·) (congrArg₂ (· + ·)
                  (Finset.sum_congr rfl fun id' hid' => (setChallenge_slotBudget_of_ne ck ch
                    fun _ => Or.inl fun h => (Finset.mem_erase.mp hid').1 (Prod.mk.inj h).2).2.2)
                  (Finset.sum_congr rfl fun s₀ hs₀ => Finset.sum_congr rfl fun _ _ =>
                    (setChallenge_slotBudget_of_ne ck ch fun _ =>
                      Or.inl fun h => (Finset.mem_erase.mp hs₀).1 (Prod.mk.inj h).1).2.2))
            let m := kRem κ C (sSet (!badCh)) ck.sender ck.id
            let ε : Bool → ℝ≥0∞ := fun ch =>
              if ch = badCh then other else ((2 : ℝ≥0∞)⁻¹) ^ m + other
            rw [hother s (Or.inl rfl),
              show slotBudget κ C s ck.sender ck.id = ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) by
                simp [slotBudget, ha, heq,
                  kRem_setChallenge_of_eq ck (!badCh) hH hch0 ht hnone, m, sSet]]
            refine (CloseTo.bind_right_tsum (err := ε) unifBool.eval fun ch _ => ?_).mono ?_
            · by_cases hch : ch = badCh
              · subst hch
                simpa [ε, hother _ (Or.inr ⟨_, rfl⟩), hzeroBad] using
                  hk (.inr (.inl (.pubBit (some ch)))) (sSet ch, sF)
                    (inv_setChallenge_with_noBad hInv ck ch hval hnone hack
                      fun _ _ _ ha' => absurd ha' hnaBad)
              · by_cases hm0 : m = 0
                · exact (CloseTo.of_one_sub_mul_le (ε := 1) fun _ => by simp).mono
                    (by simp [ε, hch, hm0])
                · have hch' : ch = !badCh := by cases ch <;> cases badCh <;> simp_all
                  subst hch'
                  refine (hk (.inr (.inl (.pubBit (some (!badCh))))) (sSet (!badCh), sF)
                    (inv_setChallenge_with_noBad hInv ck (!badCh) hval hnone hack
                      fun _ _ _ _ => Nat.pos_of_ne_zero hm0)).mono ?_
                  rw [hother _ (Or.inr ⟨!badCh, rfl⟩)]
                  simp only [ε, hch, ↓reduceIte]
                  refine add_le_add ?_ le_rfl
                  by_cases hna : alive κ C (sSet (!badCh)) ck.sender ck.id
                  · simp only [slotBudget, hna, show (sSet (!badCh)).hm = s.hm from rfl, heq,
                      ↓reduceIte]
                    exact le_rfl
                  · simp [slotBudget, hna]
            · rw [tsum_bool, eval_unifBool_apply, eval_unifBool_apply]
              have hcalc (x : ℝ≥0∞) : (2 : ℝ≥0∞)⁻¹ * x + (2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞)⁻¹) ^ m + x) =
                  ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) + x := by
                rw [mul_add, add_left_comm, ← pow_succ', ← add_mul,
                  ENNReal.inv_two_add_inv_two, one_mul]
              cases badCh
              · simpa only [ε, ↓reduceIte, Bool.true_eq_false] using (hcalc other).le
              · rw [add_comm]
                simpa only [ε, ↓reduceIte, Bool.false_eq_true] using (hcalc other).le
          · refine CloseTo.bind_right unifBool.eval fun ch _ => ?_
            obtain ⟨hno, hbud⟩ := sampleChallenge_nonhalving_noBad hInv ck ch hnone hHalve
            exact (hk (.inr (.inl (.pubBit (some ch)))) (sSet ch, sF)
              (inv_setChallenge_with_noBad hInv ck ch hval hnone hack hno)).mono hbud
      · exact closeTo_step_outer_of_det cap κ C (.sampleChallenge ck cCorrupt)
          (r := .pubBit (s.pub.challenge ck)) (s' := s) (sF' := sF)
          (fun _ => by simp [multiHComRealNetStep, mkRealMultiHCom, hcond])
          (by simp [multiHComIdealNetStep, hcond]) hInv le_rfl hk
  · exact closeTo_step_multiHCom_subNet cap κ C e subQ s sF hInv k₁ k₂ hk

end Cslib.Crypto.Protocols.UC

end
