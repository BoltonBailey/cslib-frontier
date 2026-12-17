/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.Byzantine.FeldmanMicaliBA
import CslibFrontier.Computability.Distributed.Byzantine.GradecastPolyTime

/-!
# Tests for Feldman–Micali Gradecast, GradedVSS, OC, and BA

Concrete execution witnesses (`n = 4, t = 1` honest-dealer `none`, mixed `(2, 1, 1)` and `(0, 1, 0)`
schedules), `n = 6, t = 1` tie-handling witness for `decideOutput`, `n = 7, t = 1` threshold
difference witness (`t + 1 = 2 < ⌈7 / 3⌉ = 3`), `n = 3, t = 1` agreement and grade-gap-2
counterexamples, message-bound `k` truncation boundary witnesses (`v.length ≤ k` vs.
`v.length > k`), executable list-step witnesses (`round3VoteStep`, `decideOutputStep`),
`GradedVSS` positive and negative verification witnesses over `ZMod 5`, `ObliviousCommonCoin`
non-constancy of `ocOutput` and `module`-client API witnesses over `ZMod 5`, and `FeldmanMicaliBA`
validity, coin-driven termination, `n = 3, t = 1` disagreement counterexample, concrete
iteration-0/1 and expected-iteration witnesses, and end-to-end concrete instantiation witnesses
(exercising coin fairness via `feldmanMicaliBA_concrete`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.Gradecast

open Cslib.Distributed.Byzantine.Gradecast
open Cslib.Distributed.Byzantine.GradedVSS
open Cslib.Distributed.Byzantine.ObliviousCommonCoin
open Cslib.Distributed.Byzantine.FeldmanMicaliBA

/-! ### 1. Honest-Dealer `none` Witness (`n = 4, t = 1`) -/

example :
    let F : Finset (Fin 4) := {3}
    let sched : GradecastSchedule (Fin 4) Bool := {
      dealerInput := none
      byzR1 := fun _ => none
      byzR2 := fun _ _ => some true
      byzR3 := fun _ _ => some true
    }
    ∀ i : Fin 4, gradecastOutput F 0 1 sched i = ⟨false, 0⟩ := by
  decide

/-! ### 2. Mixed-Grade Schedules (`n = 4, t = 1`) and Deviation Boundaries (`n = 6, 7`) -/

private def mixedTwoOneSchedFourOne : GradecastSchedule (Fin 4) Bool where
  dealerInput := none
  byzR1 := fun i => if i = 0 ∨ i = 1 then some true else none
  byzR2 := fun _ i => if i = 0 ∨ i = 1 then some true else none
  byzR3 := fun _ i => if i = 0 then some true else none

example :
    gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 0 = ⟨true, 2⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 1 = ⟨true, 1⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 2 = ⟨true, 1⟩ ∧
      round3HonestVote ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 0 = some true ∧
      round3HonestVote ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 1 = some true ∧
      round3HonestVote ({3} : Finset (Fin 4)) 3 1 mixedTwoOneSchedFourOne 2 = none := by
  decide

private def mixedOneZeroSchedFourOne : GradecastSchedule (Fin 4) Bool where
  dealerInput := none
  byzR1 := fun i => if i = 0 ∨ i = 1 then some true else none
  byzR2 := fun _ i => if i = 0 then some true else none
  byzR3 := fun _ i => if i = 1 then some true else none

example :
    gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneZeroSchedFourOne 0 = ⟨false, 0⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneZeroSchedFourOne 1 = ⟨true, 1⟩ ∧
      gradecastOutput ({3} : Finset (Fin 4)) 3 1 mixedOneZeroSchedFourOne 2 = ⟨false, 0⟩ := by
  decide

-- Uniqueness tie-breaking boundary: two values both reach `t + 1 = 2`, yielding grade `0`.
example :
    decideOutput 1
        (fun i : Fin 6 => if i.val < 2 then some true else if i.val < 4 then some false else none) =
      ⟨false, 0⟩ := by
  decide

-- Deviation 1 boundary (`n = 7, t = 1`): `t + 1 = 2 < ⌈7 / 3⌉ = 3` yields grade `1` from `2` votes.
example :
    decideOutput 1 (fun i : Fin 7 => if i.val < 2 then some true else none) = ⟨true, 1⟩ := by
  decide

/-! ### 3. Tightness Counterexamples at `n = 3, t = 1` -/

example :
    ∃ sched : GradecastSchedule (Fin 3) Bool,
      round3HonestVote ({2} : Finset (Fin 3)) 2 1 sched 0 = some false ∧
        round3HonestVote ({2} : Finset (Fin 3)) 2 1 sched 1 = some true ∧
        gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 0 = ⟨false, 2⟩ ∧
        gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 1 = ⟨true, 2⟩ := by
  refine ⟨{
    dealerInput := some false
    byzR1 := fun i => if i = 0 then some false else some true
    byzR2 := fun _ i => if i = 0 then some false else some true
    byzR3 := fun _ i => if i = 0 then some false else some true
  }, ?_, ?_, ?_, ?_⟩ <;> decide

example :
    ∃ sched : GradecastSchedule (Fin 3) Bool,
      gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 0 = ⟨false, 2⟩ ∧
        gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 1 = ⟨false, 0⟩ := by
  refine ⟨{
    dealerInput := some false
    byzR1 := fun i => if i = 0 then some false else some true
    byzR2 := fun _ i => if i = 0 then some false else some true
    byzR3 := fun _ i => if i = 0 then some false else none
  }, ?_, ?_⟩ <;> decide

/-! ### 4. Message-Bound `k` Truncation and Executable List-Step Witnesses -/

-- Honest dealer within `k = 2` succeeds despite oversized Byzantine messages (5 bits).
example :
    let F : Finset (Fin 4) := {3}
    let sched : GradecastSchedule (Fin 4) (List Bool) := {
      dealerInput := some [true, false]
      byzR1 := fun _ => some [false, false, false, false, false]
      byzR2 := fun _ _ => some [false, false, false, false, false]
      byzR3 := fun _ _ => some [false, false, false, false, false]
    }
    (∀ i : Fin 4, boundedGradecastOutput 2 F 0 1 sched i = ⟨[true, false], 2⟩) ∧
      boundedGradecastHonestBitsSent 2 F 0 1 sched = 56 := by
  decide

-- Sharpness of `v.length ≤ k` in `boundedGradecast_validity`: a 3-bit dealer message under `k = 2`
-- is truncated to its 2-bit prefix `[true, false] ≠ [true, false, true]`.
example :
    let F : Finset (Fin 4) := {3}
    let sched : GradecastSchedule (Fin 4) (List Bool) := {
      dealerInput := some [true, false, true]
      byzR1 := fun _ => none
      byzR2 := fun _ _ => none
      byzR3 := fun _ _ => none
    }
    boundedGradecastOutput 2 F 0 1 sched 0 = ⟨[true, false], 2⟩ ∧
      boundedGradecastOutput 2 F 0 1 sched 0 ≠ ⟨[true, false, true], 2⟩ := by
  decide

-- Executable multi-tape TM target functions (`round3VoteStep`, `decideOutputStep`) on multi-bit
-- inputs and tie-breaking boundaries.
example :
    round3VoteStep ⟨4, 1, [some [true, false], some [true, false], some [true, false], none]⟩ =
        some [true, false] ∧
      decideOutputStep ⟨4, 1, [some [true, false], some [true, false], none, none]⟩ =
        ⟨[true, false], 1⟩ ∧
      decideOutputStep
          ⟨6, 1, [some [true], some [true], some [false], some [false], none, none]⟩ =
        ⟨[], 0⟩ := by
  decide

/-! ### 5. `GradedVSS` Non-Vacuity Witnesses (`n = 4, t = 1` over `ZMod 5`) -/

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def evalPtsFour : Fin 4 ↪ ZMod 5 :=
  ⟨fun i => (i.val + 1 : ZMod 5), by decide⟩

private def emptyByzGradecast {Val : Type*} : ByzGradecastTable (Fin 4) Val where
  byzR1 _ := none
  byzR2 _ _ := none
  byzR3 _ _ := none

-- Positive witness: an honest dealer sharing secret `3 : ZMod 5` achieves verification grade `2`
-- and every party recovers `3` across arbitrary `GradedR` schedules.
example (byz : GradedSVByz (Fin 4) (ZMod 5) 1) (rsched : GradedRSchedule (Fin 4) (ZMod 5) 1) :
    let F : Finset (Fin 4) := {3}
    let f : BivarPoly (ZMod 5) 1 := ⟨fun i j => if i = 0 ∧ j = 0 then 3 else 1⟩
    let sched : GradedSVSchedule (Fin 4) (ZMod 5) 1 := ⟨f, byz⟩
    (∀ i : Fin 4, gradedSVOutput evalPtsFour F 0 sched i = 2) ∧
      (∀ i : Fin 4, gradedROutput evalPtsFour F 0 sched rsched i = 3) := by
  intro F f sched
  have h3t : 3 * 1 < Fintype.card (Fin 4) := by decide
  have hF : F.card ≤ 1 := by decide
  have hd : (0 : Fin 4) ∉ F := by decide
  have hacc : ∀ i : Fin 4, gradedSVOutput evalPtsFour F 0 sched i = 2 :=
    fun i => gradedSV_acceptance h3t evalPtsFour hF hd sched i
  obtain ⟨a, hrec, hsec⟩ := gradedVSS_verifiability h3t evalPtsFour hF 0 sched
    (show 1 ≤ (gradedSVOutput evalPtsFour F 0 sched 0).val by rw [hacc 0]; decide)
  have ha : a = 3 := (hsec hd).trans (by simp [sched, f, BivarPoly.secret])
  exact ⟨hacc, fun i => (hrec rsched i).trans ha⟩

private def F4 : Finset (Fin 4) := {3}

private def silentGradedSVByz : GradedSVByz (Fin 4) (ZMod 5) 1 where
  byzStep2 _ := none
  byzStep3 _ _ := none
  byzStep4 _ _ := emptyByzGradecast
  byzStep5 _ _ := emptyByzGradecast
  byzStep6 _ := emptyByzGradecast
  byzStep7 _ := emptyByzGradecast
  byzStep8 _ _ := true
  byzStep9 _ _ := false

private theorem silentGradedSV_output_zero (f : BivarPoly (ZMod 5) 1) (i : Fin 4) :
    gradedSVOutput evalPtsFour F4 3 ⟨f, silentGradedSVByz⟩ i = 0 := by
  let sched : GradedSVSchedule (Fin 4) (ZMod 5) 1 := ⟨f, silentGradedSVByz⟩
  have h3t : 3 * 1 < Fintype.card (Fin 4) := by decide
  have hF : F4.card ≤ 1 := by decide
  have h8hon : ∀ g ∉ F4, step8BadshareHonest evalPtsFour F4 3 sched g = true := by
    intro g hg
    have h2 : step2Share evalPtsFour F4 3 sched g = none := by
      simp [step2Share, F4, sched, silentGradedSVByz]
    have h4inp : step4DisagreeInput evalPtsFour F4 3 sched g g = some () := by
      simp [step4DisagreeInput, h2]
    have h4acc : (step4Out evalPtsFour F4 3 sched g g g).grade = 2 :=
      congrArg GradecastOutput.grade (validity h3t hF hg _ h4inp g)
    have h6some : step6BadshareInput evalPtsFour F4 3 sched g = some () := by
      dsimp only [step6BadshareInput]
      split_ifs with h
      · rfl
      · exact absurd ⟨g, g, h4acc, Or.inr (Or.inl ⟨rfl, by simp [h2]⟩)⟩ h
    simp [step8BadshareHonest, h6some]
  have h9hon : ∀ s ∉ F4, step9RecoverableHonest evalPtsFour F4 3 sched s = false := by
    intro s _
    simp only [step9RecoverableHonest, decide_eq_false_iff_not, not_le]
    have hsub : Finset.univ \ F4 ⊆
        Finset.univ.filter fun u : Fin 4 => step8Inbox evalPtsFour F4 3 sched s u = true := by
      intro u hu
      have huF := (Finset.mem_sdiff.mp hu).2
      simp [step8Inbox, huF, h8hon u huF]
    have hcard : (Finset.univ \ F4).card = 3 := by decide
    have := Finset.card_le_card hsub
    omega
  have hcnt0 : (Finset.univ.filter fun s : Fin 4 =>
      step9Inbox evalPtsFour F4 3 sched i s = true).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ => ?_)
    by_cases hs : s ∈ F4
    · simp [step9Inbox, hs, sched, silentGradedSVByz]
    · simp [step9Inbox, hs, h9hon s hs]
  change gradedSVOutput evalPtsFour F4 3 sched i = 0
  simp [gradedSVOutput, hcnt0]

-- Negative boundary witness: a faulty dealer sending no Step-2 shares yields verification grade `0`
-- at every party (`gradedSVOutput` is not vacuously `2`).
example :
    ∀ i : Fin 4, gradedSVOutput evalPtsFour F4 3 ⟨⟨fun _ _ => 0⟩, silentGradedSVByz⟩ i = 0 :=
  silentGradedSV_output_zero ⟨fun _ _ => 0⟩

/-! ### 6. `ObliviousCommonCoin` Non-Constancy and `module`-Client API Witnesses (`n = 4, t = 1`) -/

private def silentOCAdv : OCAdversary (Fin 4) (ZMod 5) 1 F4 where
  step1Byz _ _ _ := silentGradedSVByz
  step2Byz _ _ := emptyByzGradecast
  step4Byz _ _ _ := ⟨fun _ _ => none⟩

private theorem silentOC_step2_faulty (ω : OCRandomness (Fin 4) (ZMod 5) 1) (i : Fin 4) :
    ocStep2Out evalPtsFour F4 silentOCAdv ω 3 i = ⟨fun _ => 0, 0⟩ := by
  let sc :=
    (silentOCAdv.step2Byz (ocStep1AdvViews evalPtsFour F4 silentOCAdv ω) 3).toSchedule
      (some (ocConfList evalPtsFour F4 silentOCAdv ω 3))
  have hr1 : ∀ s, round1Inbox F4 3 sc s = none := fun s => by
    simp [round1Inbox, F4, sc, ByzGradecastTable.toSchedule, silentOCAdv, emptyByzGradecast]
  have hr2 : ∀ s u, round2Inbox F4 3 sc s u = none := fun s u => by
    rw [round2Inbox, hr1 u]
    split_ifs <;> rfl
  have hr3v : ∀ s, round3HonestVote F4 3 1 sc s = none := fun s => by
    simp [round3HonestVote, hr2, Cslib.Distributed.Byzantine.uniqueAboveOn]
    rfl
  have hr3 : round3Inbox F4 3 1 sc i = fun _ => none := funext fun s => by
    rw [round3Inbox, hr3v s]
    split_ifs <;> rfl
  change decideOutput 1 (round3Inbox F4 3 1 sc i) = ⟨fun _ => 0, 0⟩
  rw [hr3]
  decide

private theorem silentOC_sum_honest (c : ZMod 5) {j : Fin 4} (hjF : j ∉ F4) (i : Fin 4) :
    ocSum evalPtsFour F4 silentOCAdv ⟨fun _ _ => c, fun _ _ _ => 0⟩ i j = some (3 * c) := by
  let ω : OCRandomness (Fin 4) (ZMod 5) 1 := ⟨fun _ _ => c, fun _ _ _ => 0⟩
  have h3t : 3 * 1 < Fintype.card (Fin 4) := by decide
  have hF : F4.card ≤ 1 := by decide
  have hok := ocPlayerOK_honest h3t evalPtsFour hF silentOCAdv ω (g := i) hjF
  have h2 : ocStep2Out evalPtsFour F4 silentOCAdv ω j i =
      ⟨ocConfList evalPtsFour F4 silentOCAdv ω j, 2⟩ :=
    validity h3t hF hjF _ rfl i
  have hidx : (Finset.univ.filter fun h : Fin 4 =>
      (ocStep2Out evalPtsFour F4 silentOCAdv ω j i).val h = 2) = Finset.univ \ F4 := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, h2]
    by_cases hhF : h ∈ F4
    · have : h = 3 := Finset.mem_singleton.mp hhF
      subst this
      have h0 : ocVerif evalPtsFour F4 silentOCAdv ω 3 j j = 0 :=
        silentGradedSV_output_zero _ j
      simp [ocConfList, h0, hhF]
    · simp [ocConfList, ocVerif, gradedSV_acceptance h3t evalPtsFour hF hhF, hhF]
  have hterm : ∀ h ∈ Finset.univ \ F4,
      gradedROutput evalPtsFour F4 h (ocStep1Sched evalPtsFour F4 silentOCAdv ω h j)
        (silentOCAdv.step4Byz ω h j) i = c := by
    intro h hh
    have hhF := (Finset.mem_sdiff.mp hh).2
    have hv := gradedSV_acceptance h3t evalPtsFour hF hhF
      (ocStep1Sched evalPtsFour F4 silentOCAdv ω h j) i
    obtain ⟨a, ha, hsec⟩ := gradedVSS_verifiability h3t evalPtsFour hF h _ (by rw [hv]; decide)
    rw [ha _ i, hsec hhF]
    simp [ocStep1Sched, ω]
  rw [ocSum_eq_some evalPtsFour F4 silentOCAdv ω hok, hidx]
  refine congrArg some ?_
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    show (Finset.univ \ F4).card = 3 by decide, nsmul_eq_mul]
  rfl

-- Both `false` (`0`) and `true` (`1`) outputs are achieved by Protocol `OC` on `n = 4, t = 1`
-- over `ZMod 5` (non-vacuity: `ocOutput` is not constant).
example :
    (∀ i : Fin 4, i ∉ F4 →
      ocOutput evalPtsFour F4 silentOCAdv ⟨fun _ _ => 0, fun _ _ _ => 0⟩ i = false) ∧
    (∀ i : Fin 4, i ∉ F4 →
      ocOutput evalPtsFour F4 silentOCAdv ⟨fun _ _ => 1, fun _ _ _ => 0⟩ i = true) := by
  refine ⟨fun i _ => ?_, fun i _ => ?_⟩
  · have h0F : (0 : Fin 4) ∉ F4 := by decide
    have hsum := silentOC_sum_honest 0 h0F i
    rw [mul_zero] at hsum
    exact (ocOutput_eq_false_iff evalPtsFour F4 silentOCAdv _ i).mpr ⟨0, hsum⟩
  · rw [ocOutput_eq_true_iff]
    intro j hsum
    by_cases hjF : j ∈ F4
    · have hj3 : j = 3 := Finset.mem_singleton.mp hjF
      subst hj3
      have hbad : ocPlayerOK evalPtsFour F4 silentOCAdv ⟨fun _ _ => 1, fun _ _ _ => 0⟩ i 3 =
          false := by
        simp [ocPlayerOK, silentOC_step2_faulty]
      rw [ocSum_eq_none evalPtsFour F4 silentOCAdv _ hbad] at hsum
      cases hsum
    · rw [silentOC_sum_honest 1 hjF i] at hsum
      exact absurd (Option.some.inj hsum) (by decide)

-- Ordinary `module`-client API checks for opaque `ocAcceptedProfile` and `ocCoinLaw`.
example :
    let ω₀ : OCRandomness (Fin 4) (ZMod 5) 1 := ⟨fun _ _ => 0, fun _ _ _ => 0⟩
    ocAcceptedProfile evalPtsFour F4 silentOCAdv ω₀ 0 =
        some (ocStep2Out evalPtsFour F4 silentOCAdv ω₀ 0 0).val ∧
      (ocAcceptedProfile evalPtsFour F4 silentOCAdv ω₀ 0).isSome ∧
      ocAcceptedProfile evalPtsFour F4 silentOCAdv ω₀ 3 = none ∧
      ocCoinLaw evalPtsFour F4 silentOCAdv =
        (Cslib.Probability.PMF.uniformOfFintype (OCRandomness (Fin 4) (ZMod 5) 1)).map
          (ocOutput evalPtsFour F4 silentOCAdv) := by
  intro ω₀
  have h3t : 3 * 1 < Fintype.card (Fin 4) := by decide
  have hF : F4.card ≤ 1 := by decide
  have h0F : (0 : Fin 4) ∉ F4 := by decide
  have hok0 := ocPlayerOK_honest h3t evalPtsFour hF silentOCAdv ω₀ (g := 0) h0F
  refine ⟨ocAcceptedProfile_eq_some_of_playerOK h3t evalPtsFour hF silentOCAdv ω₀ h0F hok0,
    (ocAcceptedProfile_isSome_iff evalPtsFour F4 silentOCAdv ω₀ 0).mpr ⟨0, h0F, hok0⟩,
    Option.not_isSome_iff_eq_none.mp (by
      rw [ocAcceptedProfile_isSome_iff]
      rintro ⟨g, _, hok⟩
      simp [ocPlayerOK, silentOC_step2_faulty] at hok),
    ocCoinLaw_eq evalPtsFour F4 silentOCAdv⟩

/-! ### 7. `FeldmanMicaliBA` Witnesses: Validity, Coin-Driven Termination, Tightness, Concrete BA -/

private def constBAStrat (b0 b1 b2 : Bool) : BAStrategy (Fin 4) where
  byzPr _ _ _ _ := b0
  byzP0 _ _ _ _ _ := b1
  byzP1 _ _ _ _ _ := b2

-- Validity witness (`n = 4, t = 1`): unanimous honest inputs decide in iteration 1 even against
-- opposite Byzantine messages and opposite coin vectors.
example :
    let F : Finset (Fin 4) := {3}
    let st0 := iterStep F 1 (constBAStrat true true true) 0 (fun _ => true)
      (initBAState fun i => if i = 3 then true else false)
    let st1 := iterStep F 1 (constBAStrat false false false) 0 (fun _ => false)
      (initBAState fun i => if i = 3 then false else true)
    (∀ i : Fin 4, i ∉ F → (st0 i).decided = some false) ∧
      (∀ i : Fin 4, i ∉ F → (st1 i).decided = some true) := by
  decide

-- Split honest inputs (`false, true, true` at `n = 4, t = 1`): a split coin leaves every honest
-- party undecided after iteration 1, while either unanimous coin (`false` or `true`) resolves
-- agreement in `P_r` and decides all honest parties in iteration 1.
example :
    let F : Finset (Fin 4) := {3}
    let strat : BAStrategy (Fin 4) := {
      byzPr := fun _ _ _ _ => false
      byzP0 := fun _ _ _ _ i => i ≠ 0
      byzP1 := fun _ _ _ _ _ => false
    }
    let inp : Fin 4 → Bool := fun i => i = 1 ∨ i = 2
    let stFalse := iterStep F 1 strat 0 (fun _ => false) (initBAState inp)
    let stTrue := iterStep F 1 strat 0 (fun _ => true) (initBAState inp)
    let stSplit := iterStep F 1 strat 0 (fun i => i ≠ 0) (initBAState inp)
    (∀ i : Fin 4, i ∉ F → (stFalse i).decided = some false) ∧
      (∀ i : Fin 4, i ∉ F → (stTrue i).decided = some true) ∧
      (∀ i : Fin 4, i ∉ F → (stSplit i).decided = none) := by
  decide

-- Tightness boundary at `n = 3, t = 1` (violating `3 * t < n`): two honest parties disagree and
-- decide opposite bits in a single iteration of Protocol `BA`.
example :
    let F : Finset (Fin 3) := {2}
    let strat : BAStrategy (Fin 3) := {
      byzPr := fun _ _ _ i => i = 1
      byzP0 := fun _ _ _ _ i => i = 1
      byzP1 := fun _ _ _ _ i => i = 1
    }
    let inp : Fin 3 → Bool := fun i => i = 1
    let st := iterStep F 1 strat 0 (fun _ => false) (initBAState inp)
    (st 0).decided = some false ∧ (st 1).decided = some true := by
  decide

-- End-to-end concrete `feldmanMicaliBA_concrete` instantiation witness (`n = 4, t = 1`, `ZMod 5`):
-- verifies non-vacuity of the concrete constant `1 / 4` (`0 < 1 / 4`, `3 / 4 < 1`) and expected
-- iterations `≤ 4`.
example (ocAdv : ℕ → (Fin 4 → BAState) → OCAdversary (Fin 4) (ZMod 5) 1 {3})
    (strat : BAStrategy (Fin 4)) (inp : Fin 4 → Bool) :
    let F : Finset (Fin 4) := {3}
    let coinStrat := ocCoinStrat evalPtsFour F ocAdv
    expectedIterations F 1 coinStrat strat inp ≤ 4 ∧
      (baRun F 1 coinStrat strat inp 2).toOuterMeasure {st | ¬ AllHonestDecided F st} ≤
        (3 / 4 : ENNReal) ^ 2 ∧
      ((3 / 4 : ENNReal) ^ 2 < 1) := by
  have h3t : 3 * 1 < Fintype.card (Fin 4) := by decide
  have hF : ({3} : Finset (Fin 4)).card ≤ 1 := by decide
  have hα₀ : ∀ i : Fin 4, evalPtsFour i ≠ 0 := by decide
  have hK2 : Fintype.card (ZMod 5) ≤ 2 * Fintype.card (Fin 4) := by decide
  have hmain := feldmanMicaliBA_concrete h3t evalPtsFour hα₀ hK2 hF ocAdv strat inp
  refine ⟨hmain.2.2.2, hmain.2.2.1 2, ?_⟩
  have h34 : (3 / 4 : ENNReal) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hsq : (3 / 4 : ENNReal) ^ 2 ≤ 3 / 4 := by
    simpa [pow_one] using pow_le_pow_right_of_le_one h34.le (by decide : 1 ≤ 2)
  exact lt_of_le_of_lt hsq h34

-- Concrete `n = 4, t = 1` witness exercising `ocCoinStrat_apply`, `baRun_zero`, `baRun_succ`, and
-- `expectedIterations_eq` on unanimous honest `false` inputs (`inp i := i = 3`) under
-- `silentOCAdv`: iteration `0` is undecided with probability `1`, iteration `1` reduces to mapping
-- `iterStep` over `ocCoinLaw`, and the tail sum evaluates to `1`.
example :
    let coinStrat := ocCoinStrat evalPtsFour F4 (fun _ _ => silentOCAdv)
    let strat := constBAStrat true true true
    let inp : Fin 4 → Bool := fun i => i = 3
    (baRun F4 1 coinStrat strat inp 0).toOuterMeasure {st | ¬ AllHonestDecided F4 st} = 1 ∧
      baRun F4 1 coinStrat strat inp 1 =
        (ocCoinLaw evalPtsFour F4 silentOCAdv).map
          (fun coin => iterStep F4 1 strat 0 coin (initBAState inp)) ∧
      (∑' r : ℕ, (baRun F4 1 coinStrat strat inp r).toOuterMeasure
        {st | ¬ AllHonestDecided F4 st}) = 1 := by
  intro coinStrat strat inp
  have h3t : 3 * 1 < Fintype.card (Fin 4) := by decide
  have hF : F4.card ≤ 1 := by decide
  have hinit : ∀ i ∉ F4, inp i = false := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [baRun_zero, PMF.toOuterMeasure_pure_apply]
    have hnot : ¬ AllHonestDecided F4 (initBAState inp) := fun h => by
      have := h 0 (by decide)
      simp [initBAState] at this
    simp [hnot]
  · simp only [baRun_succ, baRun_zero, PMF.pure_bind, coinStrat, ocCoinStrat_apply]
  · rw [← expectedIterations_eq]
    exact expectedIterations_validity_eq_one h3t hF coinStrat strat hinit

end CslibFrontierTests.Distributed.Gradecast
