/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplaceHistogram
import CslibFrontier.Privacy.DifferentialPrivacy.Histogram

/-!
# Add/remove histogram adjacency and lower bounds: witnesses and boundary checks

* **Negative adjacency boundary:** replacing one record keeps `histogramWeight` fixed at `2`
  while giving `histogramL1Dist = 2`, so `HistogramAdjacent` fails even though `HammingAdjacent`
  holds on the underlying `Fin 2 → Bool` row tuples.
* **De's small-universe lower bound (`[DworkRoth2014]`, Theorem 8.8):** non-vacuity witness at
  `k = 2`, `d = 33`, `ε = 1 / 40` (`n = 40`, noise `5 / 128`), witnessed by a constant
  `(0, 0)`-private mechanism.
* **Discrete-Laplace histogram and counting-query release (`[Vadhan2016]`, Proposition 2.8 and
  Theorem 2.9):** non-vacuity witnesses exercising the MGF bound, add/remove and Hamming
  `(1, 0)`-privacy, point-query accuracy, and both the unconditional Bernstein and square-root
  counting-query accuracy bounds at failure probability `β = 1 / 10 < 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Privacy.HistogramLowerBound

open Cslib Cslib.Privacy

/-! ### Negative boundary: row replacement is distance 2, not adjacent -/

/-- A one-record replacement on weight `2` over `Bool` changes two histogram bins by `1` each,
giving `histogramL1Dist = 2` and therefore failing `HistogramAdjacent`. -/
example :
    let h₁ : Histogram Bool := fun b => if b = false then 2 else 0
    let h₂ : Histogram Bool := fun _ => 1
    histogramWeight h₁ = 2 ∧ histogramWeight h₂ = 2 ∧
      histogramL1Dist h₁ h₂ = 2 ∧ ¬ HistogramAdjacent h₁ h₂ := by
  simp only [histogramWeight, histogramL1Dist, HistogramAdjacent, Fintype.sum_bool, Nat.dist]
  norm_num

/-- Transferring row-replacement `HammingAdjacent` through `rowCount` gives `histogramL1Dist = 2`,
showing why `DifferentiallyPrivate.comp_rowCount` doubles `ε`. -/
example :
    let x : Fin 2 → Bool := ![false, true]
    let y : Fin 2 → Bool := ![true, true]
    HammingAdjacent x y ∧ histogramL1Dist (rowCount x) (rowCount y) = 2 ∧
      ¬ HistogramAdjacent (rowCount x) (rowCount y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hammingAdjacent_iff_hammingDist_le_one]
    decide
  · simp only [histogramL1Dist, rowCount_apply, Fintype.sum_bool, Nat.dist]
    decide
  · simp only [HistogramAdjacent, histogramL1Dist, rowCount_apply, Fintype.sum_bool, Nat.dist]
    decide

/-! ### Theorem 8.8 non-vacuity witness in add/remove histogram adjacency -/

/-- At `k = 2`, `d = 33`, `ε = 1 / 40`, and `n = 40`, `exists_histogram_query_forall_exists_half_lt`
is non-vacuous and produces sensitivity `≤ 1` and a weight-`40` histogram where the constant `0`
mechanism incurs noise at least `5 / 128`. -/
example :
    ∃ F : Histogram (Fin 33) → Fin 2 → ℝ,
      PointwiseSensitivity HistogramAdjacent F 1 ∧
      ∃ h : Histogram (Fin 33), histogramWeight h = 40 ∧ ∃ j, (5 / 128 : ℝ) ≤ |F h j| := by
  obtain ⟨F, hFsens, hF⟩ := exists_histogram_query_forall_exists_half_lt
    (X := Fin 33) (k := 2) (n := 40) le_rfl (by simp only [Fintype.card_fin]; norm_num)
    (by norm_num : (0 : ℝ) < 1 / 40) (by norm_num : (1 / 40 : ℝ) ≤ 1 / 36)
    (by simp only [Nat.cast_ofNat, Fintype.card_fin]; norm_num)
  have h0 : DifferentiallyPrivate HistogramAdjacent
      (fun _ : Histogram (Fin 33) => PMF.pure (0 : Fin 2 → ℝ)) 0 0 := fun _ _ _ S => by simp
  obtain ⟨h, hw, hgt⟩ := hF _ (h0.mono (by norm_num : (0 : ℝ) ≤ 1 / 40) le_rfl)
  refine ⟨F, hFsens, h, hw, ?_⟩
  by_contra! hlt
  have hnot : (0 : Fin 2 → ℝ) ∉
      {a | ∃ j, min (2 : ℝ) (Fintype.card (Fin 33)) / (2048 * (1 / 40)) ≤ |a j - F h j|} := by
    rintro ⟨j, hj⟩
    simp only [Fintype.card_fin, Pi.zero_apply, zero_sub, abs_neg] at hj
    have hconst : min (2 : ℝ) (33 : ℕ) / (2048 * (1 / 40)) = 5 / 128 := by norm_num
    rw [hconst] at hj
    linarith [hlt j]
  have hzero : (PMF.pure (0 : Fin 2 → ℝ)).toOuterMeasure
      {a | ∃ j, min (2 : ℝ) (Fintype.card (Fin 33)) / (2048 * (1 / 40)) ≤ |a j - F h j|} =
        0 := by
    rw [PMF.toOuterMeasure_pure_apply]
    split
    · exact absurd ‹_› hnot
    · rfl
  rw [Nat.cast_ofNat, hzero] at hgt
  norm_num at hgt

/-! ### Discrete-Laplace histogram and counting-query release (`Vadhan2016`, Prop 2.8 & Thm 2.9) -/

/-- Non-vacuity witness for discrete-Laplace histograms and counting-query release:
exercises MGF bounds, add/remove and Hamming `(ε, 0)`-privacy, point-query accuracy with
`β = 1 / 10 < 1`, and Theorem 2.9 counting-query accuracy (unconditional Bernstein and conditional
square-root regime `log (2 * |Q| / β) ≤ |X|` at `|X| = 10`, `|Q| = 4`, `β = 1 / 10`). -/
example :
    (∑' z : ℤ, (discreteLaplace 2 (by norm_num) z).toReal * Real.exp ((1 / 4) * z) ≤
      Real.exp (1 / 2)) ∧
    DifferentiallyPrivate HistogramAdjacent
      (discreteLaplaceHistogram (X := Fin 10) 1 (by norm_num)) 1 0 ∧
    DifferentiallyPrivate HammingAdjacent
      (discreteLaplacePointQueries (ι := Fin 100) (X := Fin 10) 1 (by norm_num)) 1 0 ∧
    (discreteLaplacePointQueries (ι := Fin 100) (X := Fin 10) 1 (by norm_num)
      (fun _ => 0)).toOuterMeasure
      {a | ∃ y : Fin 10, 2 * Real.log (2 * (10 : ℕ) / (1 / 10)) / (1 * (100 : ℕ)) <
        |a y - (rowCount (fun _ : Fin 100 => (0 : Fin 10)) y : ℝ) / (100 : ℕ)|} ≤
      ENNReal.ofReal (1 / 10) ∧
    let q : Fin 4 → Fin 10 → ℝ := fun j y => if y.val ≤ j.val then 1 else 0
    DifferentiallyPrivate HammingAdjacent
      (discreteLaplaceCountingQueries (ι := Fin 100) (X := Fin 10) 1 (by norm_num) q) 1 0 ∧
    (discreteLaplaceCountingQueries (ι := Fin 100) (X := Fin 10) 1 (by norm_num) q
      (fun _ => 0)).toOuterMeasure
      {a | ∃ j : Fin 4,
        (2 / (1 * (100 : ℕ))) *
          (Real.sqrt (8 * (10 : ℕ) * Real.log (2 * (4 : ℕ) / (1 / 10))) +
            4 * Real.log (2 * (4 : ℕ) / (1 / 10))) <
          |a j - (∑ _ : Fin 100, q j 0) / (100 : ℕ)|} ≤
      ENNReal.ofReal (1 / 10) ∧
    (discreteLaplaceCountingQueries (ι := Fin 100) (X := Fin 10) 1 (by norm_num) q
      (fun _ => 0)).toOuterMeasure
      {a | ∃ j : Fin 4,
        14 * Real.sqrt ((10 : ℕ) * Real.log (2 * (4 : ℕ) / (1 / 10))) / (1 * (100 : ℕ)) <
          |a j - (∑ _ : Fin 100, q j 0) / (100 : ℕ)|} ≤
      ENNReal.ofReal (1 / 10) := by
  have hmgf : ∑' z : ℤ, (discreteLaplace 2 (by norm_num) z).toReal * Real.exp ((1 / 4) * z) ≤
      Real.exp (1 / 2) := by
    have h := discreteLaplace_mgf_le_exp 2 (by norm_num) (lam := 1 / 4) (by norm_num)
    simpa only [show 2 * (2 : ℝ) ^ 2 * (1 / 4) ^ 2 = 1 / 2 by norm_num] using h
  have hdp_hist : DifferentiallyPrivate HistogramAdjacent
      (discreteLaplaceHistogram (X := Fin 10) 1 (by norm_num)) 1 0 := by
    convert differentiallyPrivate_discreteLaplaceHistogram (X := Fin 10) (ε := 1) (by norm_num)
      using 2
    norm_num
  have hdp_pt : DifferentiallyPrivate HammingAdjacent
      (discreteLaplacePointQueries (ι := Fin 100) (X := Fin 10) 1 (by norm_num)) 1 0 :=
    differentiallyPrivate_discreteLaplacePointQueries (by norm_num)
  have hacc_pt := discreteLaplacePointQueries_accuracy (ι := Fin 100) (X := Fin 10)
    (ε := 1) (β := 1 / 10) (by norm_num) (by norm_num) (fun _ => 0)
  simp only [Fintype.card_fin] at hacc_pt
  let q : Fin 4 → Fin 10 → ℝ := fun j y => if y.val ≤ j.val then 1 else 0
  have hq : ∀ j y, |q j y| ≤ 1 := fun j y => by
    dsimp [q]
    split_ifs <;> norm_num
  have hdp_q : DifferentiallyPrivate HammingAdjacent
      (discreteLaplaceCountingQueries (ι := Fin 100) (X := Fin 10) 1 (by norm_num) q) 1 0 :=
    differentiallyPrivate_discreteLaplaceCountingQueries (by norm_num) q
  have hreg : Real.log (2 * Fintype.card (Fin 4) / (1 / 10 : ℝ)) ≤ Fintype.card (Fin 10) := by
    simp only [Fintype.card_fin]
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h10 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num) h2 10
    norm_num at h10 ⊢
    linarith
  have hacc_bern := discreteLaplaceCountingQueries_accuracy (ι := Fin 100) (X := Fin 10)
    (Q := Fin 4) (ε := 1) (β := 1 / 10) (by norm_num) (by norm_num) q hq (fun _ => 0)
  simp only [Fintype.card_fin] at hacc_bern
  have hacc_q := discreteLaplaceCountingQueries_accuracy_sqrt (ι := Fin 100) (X := Fin 10)
    (Q := Fin 4) (ε := 1) (β := 1 / 10) (by norm_num) (by norm_num) q hq hreg (fun _ => 0)
  simp only [Fintype.card_fin] at hacc_q
  exact ⟨hmgf, hdp_hist, hdp_pt, hacc_pt, hdp_q, hacc_bern, hacc_q⟩

end CslibFrontierTests.Privacy.HistogramLowerBound
