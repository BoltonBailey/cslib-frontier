/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredNoisyStates
import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredTranscriptDistance
import CslibFrontier.Probability.PMF.Event

/-!
# Normalization weights of the checked branches

For a selected question pair and a retained transcript, the remaining transcript kernel
has mass equal to the prior retained-question mass times the squared checked-branch norm.
The anchor-weighted squared error in the ratio of branch norms is bounded by the absolute
difference of these kernel masses.

This is the unnormalized comparison used in
[Bavarian, Vidick and Yuen, Lemma 5.17][BavarianVidickYuen2022]
(arXiv:1509.07466v2, §5.3, printed pp. 28–30).

## Main results

* `restKernel_apply_toReal_eq_norm_sq`: exact joint weight of a checked branch.
* `weightedAnchorRestScore_eq_winMass_mul`: convert the weighted score to the conditional mean.
* `anchorBranchNorm_pos_of_mem_support`: validity of the denominator on winning anchor draws.
* `sum_restNormalizationRatioLoss_le`: summed two-anchor-weighted comparison for the
  ordinary branch.
* `sum_leftNoisyNormalizationRatioLoss_le`: the corresponding noisy-branch bound.
-/

public section

namespace Cslib.PCP.AnchoredDependency

open Cslib.Probability.PMF
open ParallelRepetition (Revealed Shared)
open Finset
open scoped unitInterval

variable {X Y A B ι κ : Type*} {n : ℕ}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (G : TwoProverGame X Y A B) (α : I) (C : Finset (Fin n))

local notation "Free" => {i : Fin n // i ∉ C}
local notation "PairQ" => (Option X × Option Y)
local notation "Rest" => Shared (Option X) (Option Y) A B C
local notation "RepeatedStrategy" => QuantumStrategy (Fin n → Option X) (Fin n → Option Y)
  (Fin n → A) (Fin n → B) ι κ

/-- The remaining transcript has its prior question weight times the squared branch norm.
At a null retained-question label both sides vanish. -/
theorem restKernel_apply_toReal_eq_norm_sq (S : RepeatedStrategy) (j : Free) (q : PairQ)
    (r : Rest j) :
    (restKernel G α C S j q r).toReal =
      (restQuestionsLaw G α C j (restQuestions C j r)).toReal *
        ‖checkedVectorGivenRest G α C S j (restQuestions C j r) q
          (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers)‖ ^ 2 := by
  rw [← map_apply_of_injective (restKernel G α C S j q) (restQuestions_answers_injective C j) r,
    map_restKernel_eq_bind, bind_map_prodMk_apply, ENNReal.toReal_mul]
  by_cases ht : restQuestions C j r ∈ (restQuestionsLaw G α C j).support
  · exact congrArg (_ * ·) (norm_checkedVectorGivenRest_sq_answers G α C S j _ q _ _ ht).symm
  · simp [(PMF.apply_eq_zero_iff _ _).mpr ht]

private theorem sq_ratio_le_abs_sq_sub (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ^ 2 * (1 - x / y) ^ 2 ≤ |x ^ 2 - y ^ 2| := by
  by_cases hzero : y = 0
  · simp [hzero, sq_nonneg]
  rw [show y ^ 2 * (1 - x / y) ^ 2 = (y - x) ^ 2 by field_simp]
  rcases le_total x y with hxy | hyx <;>
    nlinarith [le_abs_self (x ^ 2 - y ^ 2), neg_le_abs (x ^ 2 - y ^ 2)]

/-- Score the prior question pair against the unnormalized two-anchor winning transcript. -/
@[expose] noncomputable def weightedAnchorRestScore (S : RepeatedStrategy) (j : Free)
    (score : PairQ → Rest j → ℝ) : ℝ :=
  open Classical in
  ∑ q, (((law G.questions α).map Prod.snd) q).toReal *
    ∑ r ∈ univ.filter (· ∈ winsOnRest G α C j),
      (restKernel G α C S j (none, none) r).toReal * score q r

/-- A nonnegative score has nonnegative two-anchor winning weight. -/
theorem weightedAnchorRestScore_nonneg (S : RepeatedStrategy) (j : Free)
    (score : PairQ → Rest j → ℝ) (h : ∀ q r, 0 ≤ score q r) :
    0 ≤ weightedAnchorRestScore G α C S j score := by
  exact sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
    (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (h _ _))

/-- Recover the conditional expectation by dividing by the two-anchor win probability,
when this conditioning is supported. -/
theorem weightedAnchorRestScore_eq_winMass_mul (S : RepeatedStrategy) (j : Free)
    (hwin : ∃ r ∈ winsOnRest G α C j, r ∈ (restKernel G α C S j (none, none)).support)
    (score : PairQ → Rest j → ℝ) :
    let K := restKernel G α C S j (none, none)
    let W := winsOnRest G α C j
    weightedAnchorRestScore G α C S j score =
      (K.toOuterMeasure W).toReal *
        ∑ q, (((law G.questions α).map Prod.snd) q).toReal *
          ∑ r, ((K.filter W hwin) r).toReal * score q r := by
  classical
  intro K W
  have hp : 0 < (K.toOuterMeasure W).toReal := (toOuterMeasure_toReal_pos_iff K W).mpr hwin
  simp only [weightedAnchorRestScore, mul_sum, mul_left_comm (K.toOuterMeasure W).toReal,
    sum_filter, filter_apply_toReal]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ W
  · simp only [K, W, ite_eq_left hr]
    exact (mul_div_cancel_right₀ _ hp.ne').symm.trans (by ring)
  · simp [K, W, hr]

/-- A sampled two-anchor winning transcript has a nonzero anchor branch norm. -/
theorem anchorBranchNorm_pos_of_mem_support (S : RepeatedStrategy) (j : Free)
    (hwin : ∃ r ∈ winsOnRest G α C j, r ∈ (restKernel G α C S j (none, none)).support)
    (r : Rest j)
    (hr : r ∈ ((restKernel G α C S j (none, none)).filter (winsOnRest G α C j) hwin).support) :
    0 < ‖checkedVectorGivenRest G α C S j (restQuestions C j r) (none, none)
      (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers)‖ := by
  have hm := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp (PMF.support_filter .. ▸ hr).2)
    (PMF.apply_ne_top _ _)
  rw [restKernel_apply_toReal_eq_norm_sq] at hm
  exact lt_of_le_of_ne (norm_nonneg _)
    (Ne.symm (sq_pos_iff.mp (pos_of_mul_pos_right hm ENNReal.toReal_nonneg)))

/-- The two-anchor-weighted squared error in the ratio of ordinary branch norms, summed
over winning remaining transcripts and averaged over the selected prior questions. -/
@[expose] noncomputable def restNormalizationRatioLoss (S : RepeatedStrategy) (j : Free) : ℝ :=
  weightedAnchorRestScore G α C S j fun q r =>
    let normAt (q' : PairQ) := ‖checkedVectorGivenRest G α C S j (restQuestions C j r)
      q' (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers)‖
    (1 - normAt q / normAt (none, none)) ^ 2

/-- Summed squared comparison of the ordinary branch normalization weights. Multiplying by
the two-anchor win probability gives the unnormalized expectation used here. -/
theorem sum_restNormalizationRatioLoss_le (S : RepeatedStrategy)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support) :
    let T := transcriptLaw G α C S
    let W := winsOnChecked G α C
    let p := (T.toOuterMeasure W).toReal
    let w := (α : ℝ) ^ 2 / 2
    let ε₁ := Real.sqrt (Fintype.card Free * Real.log (1 / p) / 2)
    let ε₂ := Real.sqrt (Fintype.card Free * Real.log (Fintype.card (C → A × B) / p) / 2)
    w * (∑ j : Free, restNormalizationRatioLoss G α C S j) ≤
      p * ((2 * w + 1 / 2) * ε₁ + 2 * ((1 + w) * (2 * ε₁ + ε₂))) := by
  classical
  refine le_trans ?_ (sum_restKernelWinL1_le G α C S hs)
  gcongr with j
  unfold restNormalizationRatioLoss weightedAnchorRestScore restKernelWinL1
  gcongr with q _ r
  simp only [restKernel_apply_toReal_eq_norm_sq, mul_assoc, ← mul_sub, abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg]
  gcongr
  exact sq_ratio_le_abs_sq_sub _ _ (norm_nonneg _) (norm_nonneg _)

/-- The two-anchor-weighted squared ratio error for the noisy left-tagged branch. -/
@[expose] noncomputable def leftNoisyNormalizationRatioLoss (S : RepeatedStrategy) (j : Free) : ℝ :=
  weightedAnchorRestScore G α C S j fun q r =>
    let (x, y) := q
    let t := restQuestions C j r
    let a := Prod.fst ∘ r.answers
    let b := Prod.snd ∘ r.answers
    let v := checkedVectorGivenBob G α C S j t (.inl x) y a b
    let v₀ := checkedVectorGivenRest G α C S j t (none, none) a b
    (1 - ‖v‖ / ‖v₀‖) ^ 2

private theorem noisyRatioPoint_le (S : RepeatedStrategy) (j : Free) (x : Option X) (y : Option Y)
    (r : Rest j) :
    let t := restQuestions C j r
    let a := Prod.fst ∘ r.answers
    let b := Prod.snd ∘ r.answers
    let v := checkedVectorGivenBob G α C S j t (.inl x) y a b
    let v₀ := checkedVectorGivenRest G α C S j t (none, none) a b
    let K := restKernel G α C S j
    (K (none, none) r).toReal * (1 - ‖v‖ / ‖v₀‖) ^ 2 ≤
      |(K (x, y) r).toReal - (K (none, none) r).toReal| +
        |(K (none, y) r).toReal - (K (none, none) r).toReal| := by
  intro t a b v v₀ K
  refine (le_trans ?_ (abs_add_le
      ((1 - (noise α : ℝ)) * ((K (x, y) r).toReal - (K (none, none) r).toReal))
      ((noise α : ℝ) * ((K (none, y) r).toReal - (K (none, none) r).toReal)))).trans ?_
  · rw [show (1 - (noise α : ℝ)) * ((K (x, y) r).toReal - (K (none, none) r).toReal) +
        (noise α : ℝ) * ((K (none, y) r).toReal - (K (none, none) r).toReal) =
        (restQuestionsLaw G α C j t).toReal * (‖v‖ ^ 2 - ‖v₀‖ ^ 2) by
        simp only [v, v₀, norm_checkedVectorGivenBob_sq_inl, restKernel_apply_toReal_eq_norm_sq,
          K, t, a, b]
        ring,
      abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, restKernel_apply_toReal_eq_norm_sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sq_ratio_le_abs_sq_sub _ _ (norm_nonneg _) (norm_nonneg _))
      ENNReal.toReal_nonneg
  · rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (noise α).property.2),
      abs_of_nonneg (noise α).property.1]
    nlinarith [(noise α).property.1, (noise α).property.2,
      abs_nonneg ((K (x, y) r).toReal - (K (none, none) r).toReal),
      abs_nonneg ((K (none, y) r).toReal - (K (none, none) r).toReal)]

/-- Summed two-anchor-weighted comparison for the noisy left-tagged branch. An extra
anchor-rate factor pays for erasing Alice's question under the prior draw. -/
theorem sum_leftNoisyNormalizationRatioLoss_le (S : RepeatedStrategy)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support) :
    let T := transcriptLaw G α C S
    let W := winsOnChecked G α C
    let p := (T.toOuterMeasure W).toReal
    let w := (α : ℝ) ^ 2 / 2
    let ε₁ := Real.sqrt (Fintype.card Free * Real.log (1 / p) / 2)
    let ε₂ := Real.sqrt (Fintype.card Free * Real.log (Fintype.card (C → A × B) / p) / 2)
    w * ((α : ℝ) * ∑ j : Free, leftNoisyNormalizationRatioLoss G α C S j) ≤
      ((α : ℝ) + 1) * (p * ((2 * w + 1 / 2) * ε₁ + 2 * ((1 + w) * (2 * ε₁ + ε₂)))) := by
  classical
  have hpoint (j : Free) : (α : ℝ) * leftNoisyNormalizationRatioLoss G α C S j ≤
      ((α : ℝ) + 1) * restKernelWinL1 G α C S j := by
    let d (q : PairQ) := ∑ r ∈ univ.filter (· ∈ winsOnRest G α C j),
      |(restKernel G α C S j q r).toReal - (restKernel G α C S j (none, none) r).toReal|
    have hsum : leftNoisyNormalizationRatioLoss G α C S j ≤
        restKernelWinL1 G α C S j +
          ∑ q, (((law G.questions α).map Prod.snd) q).toReal * d (none, q.2) := by
      unfold leftNoisyNormalizationRatioLoss weightedAnchorRestScore restKernelWinL1
      simp only [d, ← sum_add_distrib, ← mul_add]
      gcongr with q _ r
      exact noisyRatioPoint_le G α C S j q.1 q.2 r
    have he : (α : ℝ) * ∑ q, (((law G.questions α).map Prod.snd) q).toReal * d (none, q.2) ≤
        restKernelWinL1 G α C S j := by
      simpa only [restKernelWinL1, d, ← map_snd_law] using
        rate_mul_sum_anchorPair_erase_left_le G.questions α α d fun _ =>
          sum_nonneg fun _ _ => abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hsum α.property.1]
  have h1 : (α : ℝ) * ∑ j : Free, leftNoisyNormalizationRatioLoss G α C S j ≤
      ((α : ℝ) + 1) * ∑ j : Free, restKernelWinL1 G α C S j := by
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun j _ => hpoint j
  have h2 := sum_restKernelWinL1_le G α C S hs
  have hα : 0 ≤ (α : ℝ) := α.property.1
  dsimp only at h2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (α : ℝ) ^ 2 / 2 by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ (α : ℝ) + 1 by positivity)]

end Cslib.PCP.AnchoredDependency
