/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ArithmeticGeometricMean

/-!
# Tests for the AGM modulus and Landen's equation

Numerical sanity checks for
`CslibFrontier/Foundations/Analysis/SpecialFunctions/ArithmeticGeometricMean.lean`. At `κ = 3 / 5`
the complementary modulus is `κ' = 4 / 5`, and one AGM step brackets `agmModulus (3 / 5)` in
`(1.7, 1.8)` (its value is about `1.7549`). The descending Landen modulus of `3 / 5` is
`(1 - 4 / 5) / (1 + 4 / 5) = 1 / 9`, and the descending equation gives
`agmModulus (1 / 9) = agmModulus (3 / 5) / 2`. At the endpoint `κ = 1` the modulus is `0` and the
descending transform fixes `1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ArithmeticGeometricMean

open NNReal Cslib.ForMathlib.NNReal

private lemma sqrt_one_sub_three_fifths_sq : sqrt (1 - (3 / 5) ^ 2) = 4 / 5 := by
  rw [← sqrt_sq (4 / 5 : ℝ≥0)]
  congr 1
  exact tsub_eq_of_eq_add (by norm_num)

/-- One AGM step: `sqrt x ≤ agm 1 x ≤ (1 + x) / 2`. -/
private lemma sqrt_le_agm_one_le (x : ℝ≥0) : sqrt x ≤ agm 1 x ∧ agm 1 x ≤ (1 + x) / 2 := by
  have h1 := agmSequences_fst_le_agm (x := 1) (y := x) 0
  have h2 := agm_le_agmSequences_snd (x := 1) (y := x) 0
  simp only [agmSequences_zero, one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- `agmModulus (3 / 5)` lies in `(1.7, 1.8)`. -/
theorem agmModulus_three_fifths : 17 / 10 < agmModulus (3 / 5) ∧ agmModulus (3 / 5) < 9 / 5 := by
  have hA := sqrt_le_agm_one_le (3 / 5)
  have hB := sqrt_le_agm_one_le (4 / 5)
  have hs3 : (77 / 100 : ℝ≥0) ≤ sqrt (3 / 5) :=
    le_sqrt_iff_sq_le.mpr (by rw [← coe_le_coe]; norm_num)
  have hs4 : (894 / 1000 : ℝ≥0) ≤ sqrt (4 / 5) :=
    le_sqrt_iff_sq_le.mpr (by rw [← coe_le_coe]; norm_num)
  have hBpos : 0 < agm 1 (4 / 5) := agm_pos one_pos (by norm_num)
  rw [agmModulus, sqrt_one_sub_three_fifths_sq]
  constructor
  · calc (17 / 10 : ℝ≥0) < 2 * (77 / 100) / ((1 + 4 / 5) / 2) := by norm_num
      _ ≤ 2 * agm 1 (3 / 5) / agm 1 (4 / 5) := by
        gcongr
        · exact hs3.trans hA.1
        · exact hB.2
  · calc 2 * agm 1 (3 / 5) / agm 1 (4 / 5) ≤ 2 * ((1 + 3 / 5) / 2) / (894 / 1000) := by
          gcongr
          · exact hA.2
          · exact hs4.trans hB.1
      _ < 9 / 5 := by norm_num

/-- Landen's equation at `κ = 3 / 5`: `agmModulus (1 / 9) = agmModulus (3 / 5) / 2`. -/
theorem agmModulus_one_ninth : agmModulus (1 / 9) = agmModulus (3 / 5) / 2 := by
  have h := agmModulus_landen_down (κ := 3 / 5) (by rw [← coe_le_coe]; norm_num)
  rw [sqrt_one_sub_three_fifths_sq] at h
  rw [← h]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub (by rw [← coe_le_coe]; norm_num)]
  norm_num

/-- The endpoint `κ = 1`: `κ' = 0`, so `agmModulus 1 = 2 / agm 1 0 = 0` by `a / 0 = 0`. -/
example : agmModulus 1 = 0 := by
  simp [agmModulus, agm_zero_right]

/-- At `κ = 1` the descending Landen modulus is `1` again, so the descending equation reads
`agmModulus 1 = agmModulus 1 / 2`, which holds because both sides are `0`. -/
example : (1 - sqrt (1 - 1 ^ 2)) / (1 + sqrt (1 - 1 ^ 2)) = (1 : ℝ≥0) ∧
    agmModulus 1 = agmModulus 1 / 2 := by
  have h := agmModulus_landen_down (κ := 1) le_rfl
  have e : (1 - sqrt (1 - 1 ^ 2)) / (1 + sqrt (1 - 1 ^ 2)) = (1 : ℝ≥0) := by simp
  rw [e] at h
  exact ⟨e, h⟩

end CslibFrontierTests.ArithmeticGeometricMean
