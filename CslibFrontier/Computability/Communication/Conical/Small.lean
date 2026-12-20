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
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Fixed signs for two small deviations

The scalar coordinate pays for the product of two mean sample maxima.
On the other coordinates an extra uniform sign cancels the linear terms and
retains the correlation of the two supplied signs. All atom probabilities are
absorbed into the vectors.

## Main results

* `small_mul` evaluates the resulting inner product.
* `smallA_sq` and `smallB_sq` bound the squared norms for each fixed sign.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators

/-- The scalar coordinate and the auxiliary fair sign for each rounding atom. -/
abbrev SmallIndex (Ω : Type) := Unit ⊕ (Ω × Bool)

variable {X Y Ω : Type}

private noncomputable def feature (A P m : ℝ) (w σ : Ω → ℝ) : SmallIndex Ω → ℝ
  | .inl _ => √(1 / 2 : ℝ) * A
  | .inr (o, r) => √(w o) * (P / m) * (1 + sign r * σ o)

/-- Small-deviation feature for the first side. -/
noncomputable def smallA [Fintype Y] (a : Y → ℝ) (P m : ℝ) (w σ : Ω → ℝ) : SmallIndex Ω → ℝ :=
  if P ≤ m / 2 then feature (𝔼 l, sampleMax a l) P m w σ else fun _ => 0

/-- The second side incorporates the desired output sign into the rounded sign. -/
noncomputable def smallB [Fintype X] (b : X → ℝ) (Q m : ℝ) (w τ : Ω → ℝ) (e : Bool) :
    SmallIndex Ω → ℝ :=
  smallA b Q m w (fun o => sign e * τ o)

private theorem sign_mul {x : ℝ} (hx : x = 1 ∨ x = -1) (e : Bool) :
    sign e * x = 1 ∨ sign e * x = -1 := by
  rcases hx with rfl | rfl <;> cases e <;> simp [sign]

variable [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {a : Y → ℝ} {b : X → ℝ} {P Q m : ℝ}
variable {w σ τ : Ω → ℝ}

theorem smallA_nonneg (hp : Side p a P m) (hσ : ∀ o, σ o = 1 ∨ σ o = -1)
    (i : SmallIndex Ω) : 0 ≤ smallA a P m w σ i := by
  unfold smallA
  split
  · rcases i with _ | ⟨o, r⟩
    · exact mul_nonneg (Real.sqrt_nonneg _) (expect_nonneg fun l _ => sampleMax_nonneg a l)
    · have h : 0 ≤ 1 + sign r * σ o := by
        rcases sign_mul (hσ o) r with h | h <;> linarith
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hp.dev
        (by linarith [hp.size]))) h
  · exact le_rfl

theorem smallB_nonneg (hq : Side q b Q m) (hτ : ∀ o, τ o = 1 ∨ τ o = -1)
    (e : Bool) (i : SmallIndex Ω) : 0 ≤ smallB b Q m w τ e i :=
  smallA_nonneg hq (fun o => sign_mul (hτ o) e) i

variable [Fintype Ω]

private theorem feature_mul (A B P Q m : ℝ) (σ τ : Ω → ℝ) (hw : ∀ o, 0 ≤ w o)
    (hw1 : (∑ o, w o) = 1) :
    (∑ i, feature A P m w σ i * feature B Q m w τ i) =
      A * B / 2 + 2 * P * Q / m ^ 2 * (1 + ∑ o, w o * (σ o * τ o)) := by
  have pair (o : Ω) :
      (∑ r, feature A P m w σ (.inr (o, r)) * feature B Q m w τ (.inr (o, r))) =
        2 * P * Q / m ^ 2 * (w o + w o * (σ o * τ o)) := by
    simp only [Fintype.sum_bool, feature, sign, ite_true, Bool.false_eq_true, ite_false]
    linear_combination (2 * P * Q / m ^ 2 * (1 + σ o * τ o)) * Real.sq_sqrt (hw o)
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  simp only [pair, ← mul_sum, sum_add_distrib, hw1]
  congr 1
  simp only [feature]
  linear_combination A * B * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)

theorem small_mul (a : Y → ℝ) (b : X → ℝ) (P Q m : ℝ) (σ τ : Ω → ℝ)
    (hw : ∀ o, 0 ≤ w o) (hw1 : (∑ o, w o) = 1) (e : Bool) :
    (∑ i, smallA a P m w σ i * smallB b Q m w τ e i) =
      if P ≤ m / 2 ∧ Q ≤ m / 2 then
        (𝔼 l, sampleMax a l) * (𝔼 l, sampleMax b l) / 2 + 2 * P * Q / m ^ 2 +
          sign e * (2 * P * Q / m ^ 2 * (∑ o, w o * (σ o * τ o)))
      else 0 := by
  by_cases hP : P ≤ m / 2
  · by_cases hQ : Q ≤ m / 2
    · simp only [smallB, smallA, ite_eq_left hP, ite_eq_left hQ, ite_eq_left (And.intro hP hQ)]
      rw [feature_mul _ _ _ _ _ _ _ hw hw1]
      simp only [mul_left_comm _ (sign e), ← mul_sum]
      ring
    · simp [smallA, smallB, hQ]
  · simp [smallA, hP]

variable [Nonempty Y]

theorem smallA_sq (hp : Side p a P m) (hw : ∀ o, 0 ≤ w o) (hw1 : (∑ o, w o) = 1)
    (hσ : ∀ o, σ o = 1 ∨ σ o = -1) :
    (∑ i, smallA a P m w σ i ^ 2) ≤
      if P ≤ m / 2 then 50 * P ^ 2 / m ^ 4 + 4 * P ^ 2 / m ^ 2 else 0 := by
  by_cases hP : P ≤ m / 2
  · have hs (o : Ω) : σ o * σ o = 1 := by
      rcases hσ o with h | h <;> simp [h]
    simp only [smallA, ite_eq_left hP]
    conv_lhs => simp only [sq]
    rw [feature_mul _ _ _ _ _ _ _ hw hw1]
    simp only [hs, mul_one, hw1]
    have h := (Finset.sq_expect_le_expect_sq univ (sampleMax a)).trans ((sampleMax_sq_le a).trans
      (mul_le_mul_of_nonneg_left hp.energy (by norm_num : (0 : ℝ) ≤ 100)))
    linear_combination h / 2
  · simp [smallA, hP]

omit [Nonempty Y] in
theorem smallB_sq [Nonempty X] (hq : Side q b Q m) (hw : ∀ o, 0 ≤ w o)
    (hw1 : (∑ o, w o) = 1) (hτ : ∀ o, τ o = 1 ∨ τ o = -1) (e : Bool) :
    (∑ i, smallB b Q m w τ e i ^ 2) ≤
      if Q ≤ m / 2 then 50 * Q ^ 2 / m ^ 4 + 4 * Q ^ 2 / m ^ 2 else 0 :=
  smallA_sq hq hw hw1 fun o => sign_mul (hτ o) e

end Cslib.Communication.Conical
