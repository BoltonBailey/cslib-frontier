/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Basic
public import CslibFrontier.Computability.Communication.Conical.Sampling
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed bits sampled on the row side

The row feature is active when the row density has large deviation. For small column
deviation the opposite feature offsets its signed bias with the sample maximum.
For large column deviation it uses half of the available mass. In both cases the
normalization absorbs the uniform probability of the sampled tuple.

## Main results

* `row_mul` evaluates the inner product at either sign.
* `rowA_sq` and `rowB_sq` give the costs of the two features.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- First entry of the sampled row density, active only above the deviation threshold. -/
noncomputable def rowA (p : X → ℝ) (P m : ℝ) (l : Fin 100 → X) : ℝ :=
  if m / 2 < P then p (l 0) / √m / √(Fintype.card (Fin 100 → X) : ℝ) else 0

/-- Signed bias on the sampled row with an offset controlled by the column deviation. -/
noncomputable def rowB (b : X → ℝ) (Q m : ℝ) (e : Bool) (l : Fin 100 → X) : ℝ :=
  √m * (if Q ≤ m / 2 then sampleMax b l + sign e * b (l 0)
    else (1 + sign e * b (l 0)) / 2) / √(Fintype.card (Fin 100 → X) : ℝ)

variable {p : X → ℝ} {q : Y → ℝ} {a : Y → ℝ} {b : X → ℝ} {P Q m : ℝ}

theorem rowA_nonneg (hp : Side p a P m) (l : Fin 100 → X) : 0 ≤ rowA p P m l := by
  unfold rowA
  split
  · exact div_nonneg (div_nonneg (hp.nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · exact le_rfl

theorem rowB_nonneg (hq : Side q b Q m) (e : Bool) (l : Fin 100 → X) :
    0 ≤ rowB b Q m e l := by
  have hs : |sign e * b (l 0)| = |b (l 0)| := by cases e <;> simp [sign]
  unfold rowB
  refine div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ?_) (Real.sqrt_nonneg _)
  split
  · exact neg_le_iff_add_nonneg'.mp (neg_le_of_abs_le (hs.le.trans (abs_le_sampleMax b l)))
  · exact div_nonneg (neg_le_iff_add_nonneg'.mp (neg_le_of_abs_le (hs.le.trans (hq.bound _))))
      (by norm_num)

variable [Nonempty X]

/-- The inner product contributes the bias and the offset appropriate to the active branch. -/
theorem row_mul (hp : Side p a P m) (hq : Side q b Q m) (e : Bool) :
    (∑ l, rowA p P m l * rowB b Q m e l) =
      if m / 2 < P then
        if Q ≤ m / 2 then
          (𝔼 l : Fin 100 → X, p (l 0) * sampleMax b l) + sign e * (𝔼 x, p x * b x)
        else (1 + sign e * (𝔼 x, p x * b x)) / 2
      else 0 := by
  by_cases hP : m / 2 < P
  · have hm : √m ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith [hq.size])
    have hc := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin 100 → X)))
    rw [ite_eq_left hP]
    simp only [rowA, rowB, ite_eq_left hP, div_mul_div_comm, ← sq, hc, ← mul_assoc,
      div_mul_cancel₀ _ hm, ← sum_div, ← Fintype.expect_eq_sum_div_card]
    by_cases hQ : Q ≤ m / 2
    · simp only [ite_eq_left hQ, mul_add, mul_left_comm _ (sign e), expect_add_distrib,
        ← mul_expect, sample_first (fun x => p x * b x)]
    · simp only [ite_eq_right hQ, ← mul_div_assoc, mul_add, mul_one, mul_left_comm _ (sign e),
        ← expect_div, expect_add_distrib, ← mul_expect, sample_first (fun x => p x * b x),
        sample_first p, hp.mean]
  · simp [rowA, hP]

/-- Exact energy of the row feature for one fixed sign. -/
theorem rowA_sq (hp : Side p a P m) :
    (∑ l, rowA p P m l ^ 2) = if m / 2 < P then (1 + P ^ 2) / m else 0 := by
  by_cases hP : m / 2 < P
  · have hm : 0 ≤ m := by linarith [hp.size]
    simp only [rowA, ite_eq_left hP, div_pow, Real.sq_sqrt hm, Real.sq_sqrt (Nat.cast_nonneg _),
      ← sum_div _ _ (Fintype.card (Fin 100 → X) : ℝ), ← Fintype.expect_eq_sum_div_card,
      ← expect_div, sample_first (fun x => p x ^ 2), hp.second]
  · simp [rowA, hP]

/-- Both signs together cancel the mixed term in the column feature's energy. -/
theorem rowB_sq (hq : Side q b Q m) :
    (∑ e : Bool, ∑ l, rowB b Q m e l ^ 2) ≤
      if Q ≤ m / 2 then 2 * m * 101 * (Q ^ 2 / m ^ 4) else m / 2 * (1 + Q ^ 2 / m ^ 4) := by
  have hm : 0 ≤ m := by linarith [hq.size]
  simp only [rowB, div_pow, mul_pow, Real.sq_sqrt hm, Real.sq_sqrt (Nat.cast_nonneg _),
    ← sum_div, ← Fintype.expect_eq_sum_div_card, ← expect_sum_comm, Fintype.sum_bool]
  by_cases hQ : Q ≤ m / 2
  · rw [ite_eq_left hQ]
    calc
      _ = 2 * m * ((𝔼 l, sampleMax b l ^ 2) + (𝔼 x, b x ^ 2)) := by
        rw [← sample_first (fun x => b x ^ 2), ← expect_add_distrib, mul_expect]
        refine expect_congr rfl fun l _ => ?_
        simp [sign, hQ]
        ring
      _ ≤ _ := by
        rw [mul_assoc (2 * m)]
        exact mul_le_mul_of_nonneg_left (by linarith [sampleMax_sq_le b, hq.energy])
          (mul_nonneg (by norm_num) hm)
  · rw [ite_eq_right hQ]
    calc
      _ = m / 2 * (1 + (𝔼 x, b x ^ 2)) := by
        rw [← sample_first (fun x => b x ^ 2),
          ← Fintype.expect_const (ι := Fin 100 → X) (1 : ℝ),
          ← expect_add_distrib, mul_expect]
        refine expect_congr rfl fun l _ => ?_
        simp [sign, hQ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hq.energy _)
        (div_nonneg hm (by norm_num))

end Cslib.Communication.Conical
