/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedTable
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.ScoreRank

/-!
# Digits of a detector line

A detector line is an order statistic of the scores of the sources of its score frame, and zero
when the score row is closed. An open score is the score function of the final clamped row, and
lies in the unit interval. Its rank is therefore the rank stream from saturated counts of the
rounded scores.

## Main results

* `detectorLine_eq_zero_of_closed`: a detector line is zero when its score row is closed.
* `rowEst_score_eq_clamped`: an open score is the score function of the final clamped row.
* `detectorBucketRankDigit_value`: the rank stream from saturated counts of rounded scores is the
  detector line.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams Finset

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]

/-- A score lies in the unit interval. -/
private theorem rowEst_score_mem (p : EstimatorParams) (B : HierarchyBase HP)
    (R : ℕ → Estimates P HP) (M i : ℕ) (v : VecTask P) (σ : Environment P 3) (x y : ZMod P) :
    rowEst p B R M (v.score i) σ x y ∈ Set.Icc 0 1 := by
  let τ := v.score (HP := HP) i
  have hn : τ.detectors.isSome = false := rfl
  by_cases ho : Open p.A M τ.rank τ.frame.a τ.frame.u
  · rw [rowEst, ite_eq_left ho, hn]
    simp only [preTable, VecTask.score, Bool.false_eq_true, ↓reduceIte, mul_one, taskFn]
    exact ⟨mul_nonneg (HP.ϕ_nonneg _) (HP.ρ_nonneg _),
      (mul_le_of_le_one_left (HP.ρ_nonneg _) (HP.ϕ_le_one _)).trans (HP.ρ_le_one _)⟩
  · rw [rowEst, ite_eq_right ho]
    exact ⟨le_rfl, zero_le_one⟩

open Classical in
/-- A detector line is zero when its score row is closed at the budget. -/
theorem detectorLine_eq_zero_of_closed (B : HierarchyBase HP) (p : EstimatorParams)
    (R : ℕ → Estimates P HP) (M i : ℕ) (v : VecTask P) (σ : Environment P 3) (y : ZMod P)
    (q : Bool × Fin (HP.m + 1)) (hkind : v.kind = .detector i)
    (closed : ¬Open p.A M (v.score (HP := HP) i).rank v.scoreFrame.a v.scoreFrame.u) :
    v.line (rowEst p B R M) (R M).vec (v.weights (R M).vec) q σ y = 0 := by
  rw [VecTask.line, hkind]
  refine le_antisymm (kthLargest_le le_rfl fun x _ => ?_) kthLargest_nonneg
  exact le_of_eq (ite_eq_right closed)

/-- Without a preparation, the increments do not depend on its weight. -/
private theorem rowIncrement_zero_prep {J : ℕ} {I : Type} (F : RowFrame P J) (D : ZMod P) (l : ℕ)
    (ζ : ℝ) (S : Finset I) (ℓ : I → RowLine P J) :
    rowIncrement F D l ζ S ℓ 0 = rowIncrement F D l 0 S ℓ 0 := by
  unfold rowIncrement NormalizedMoments.scheduledPrefix
  simp only [Pi.zero_apply, mul_zero]

open Classical in
/-- An open score is the score function of the first coordinate and the padded rank of the final
clamped row. -/
theorem rowEst_score_eq_clamped (p : EstimatorParams) (B : HierarchyBase HP)
    (R : ℕ → Estimates P HP) (M b i : ℕ) (v : VecTask P) (σ : Environment P 3) (x y : ZMod P)
    (hopen : Open p.A M (v.score (HP := HP) i).rank v.scoreFrame.a v.scoreFrame.u)
    (hb : HP.θ + 2 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b) (hR : ∀ j, (R j).Shaped) :
    let τ := v.score (HP := HP) i
    let state := taskClampedState p B R M b τ σ x
    let targets : Finset (ZMod P) := {z | v.scoreFrame.Y (copyBase P HP) v.scoreFrame.a σ z}
    rowEst p B R M τ σ x y =
      HP.ϕ (state.row y 0) * HP.ρ (firstRank targets HP.K state.defaultValue state.row) := by
  intro τ state targets
  have hn : τ.detectors.isSome = false := rfl
  have openRow : Open p.A M τ.rank τ.frame.a τ.frame.u := hopen
  rw [rowEst, ite_eq_left openRow, hn, preTable_eq]
  simp only [τ, VecTask.score, RowTask.masked, Bool.false_eq_true,
    ↓reduceIte, mul_one, taskFn]
  obtain ⟨_, score⟩ := exists_score_rowFunction HP
  have hζ (τ' : RowTask P HP) (hA : prepEst R τ' = 0) (H : ℝ → ℝ → ℝ → ℝ) :
      taskTable p B R M τ' H = taskTable { p with ζ := 0 } B R M τ' H ∧
        taskClamped p B R M b τ' H = taskClamped { p with ζ := 0 } B R M b τ' H := by
    unfold taskTable taskClamped rowTable rowState clampedTable clampedState
    rw [hA, rowIncrement_zero_prep]
    exact ⟨rfl, rfl⟩
  rw [(hζ _ rfl _).1, taskTable_eq_taskClamped (p := { p with ζ := 0 }) score le_rfl
    (fun _ _ _ _ _ => rfl) hb le_rfl zero_le_one hR, ← (hζ _ rfl _).2]
  rfl

open Classical in
/-- **The detector line from saturated counts.** If the counts are those of the rounded scores of
the sources of the score frame, saturated at the detector rank, and the score streams represent
the scores, the rank stream is the detector line. -/
theorem detectorBucketRankDigit_value (B : HierarchyBase HP) (p : EstimatorParams)
    (R : ℕ → Estimates P HP) (M i : ℕ) (v : VecTask P) (σ : Environment P 3) (y : ZMod P)
    (hkind : v.kind = .detector i) (read : ZMod P → ℕ → Dig) (count : ℕ → ℕ → ℕ)
    (q : Bool × Fin (HP.m + 1)) :
    let score x := rowEst p B R M (v.score i) σ x y
    let sources : Finset (ZMod P) := {x | v.scoreFrame.X (copyBase P HP) σ x}
    (∀ t bucket, 0 < bucket → bucket ≤ 2 ^ t →
      count t bucket = min HP.J #{x ∈ sources | scoreWord (read x) t = bucket}) →
    (∀ x ∈ sources, (streamVal fun t => (read x t).val) = score x) →
    (streamVal fun t => (scoreBucketRankDigit count HP.J t).val) =
      v.line (rowEst p B R M) (R M).vec (v.weights (R M).vec) q σ y := by
  intro score sources hcount hread
  have hval := streamVal_scoreBucketRankDigit sources read HP.J_pos count hcount
    (fun x hx => (hread x hx).trans_le (rowEst_score_mem p B R M i v σ x y).2)
  rw [VecTask.line, hkind, hval]
  exact kthLargest_congr hread

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
