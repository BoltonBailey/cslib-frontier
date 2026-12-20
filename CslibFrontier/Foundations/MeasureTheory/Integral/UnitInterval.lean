/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Elementary interval integrals on `[0, 1]` and nonnegative Bochner-to-Lebesgue conversion

This file collects elementary interval-integral identities shared across combinatorics,
complexity, and optimal-stopping proofs:

* `Cslib.ForMathlib.MeasureTheory.integral_sum_mul_pow`: integrating a polynomial over `[0, 1]`
  gives `∫₀¹ ∑ i < m, c i * r ^ i dr = ∑ i < m, c i / (i + 1)`.
* `Cslib.ForMathlib.MeasureTheory.integral_pow_mul_one_sub_pow`: the elementary Beta integral for
  natural exponents, `∫₀¹ r ^ i * (1 - r) ^ j dr = i! * j! / (i + j + 1)!`, proved by induction on
  `j`.
* `Cslib.ForMathlib.MeasureTheory.ofReal_intervalIntegral_eq_lintegral`: converting a nonnegative
  Bochner interval integral on `[a, b]` to a Lebesgue integral over `Set.Ioo a b`.
-/

public section

open MeasureTheory

namespace Cslib.ForMathlib.MeasureTheory

open Finset
open scoped ENNReal

/-- The integral of a polynomial over `[0, 1]`:
`∫₀¹ ∑ i < m, c i * r ^ i dr = ∑ i < m, c i / (i + 1)`. -/
theorem integral_sum_mul_pow (c : ℕ → ℝ) (m : ℕ) :
    ∫ r in (0 : ℝ)..1, ∑ i ∈ range m, c i * r ^ i = ∑ i ∈ range m, c i / (i + 1) := by
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (by fun_prop : Continuous fun r : ℝ => c i * r ^ i).intervalIntegrable 0 1]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [div_eq_mul_inv]

/-- **The Beta integral** `∫₀¹ r ^ i * (1 - r) ^ j dr = i! * j! / (i + j + 1)!`, by induction on
`j`. This is the value `B(i + 1, j + 1)` of the Beta function at natural numbers. Mathlib has the
general form, `ProbabilityTheory.beta α β = Γ(α) Γ(β) / Γ(α + β)` with
`ProbabilityTheory.beta_eq_betaIntegralReal` relating it to `Complex.betaIntegral`, but that
integral uses complex powers, so for natural exponents the elementary induction is shorter. -/
theorem integral_pow_mul_one_sub_pow (i j : ℕ) :
    ∫ r in (0 : ℝ)..1, r ^ i * (1 - r) ^ j =
      (i.factorial * j.factorial : ℝ) / (i + j + 1).factorial := by
  induction j generalizing i with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, ne_eq, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, not_false_eq_true, zero_pow, sub_zero, Nat.factorial_zero,
      Nat.cast_one, add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    have : (i.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  | succ j ih =>
    have hsplit : (fun r : ℝ => r ^ i * (1 - r) ^ (j + 1)) =
        fun r => r ^ i * (1 - r) ^ j - r ^ (i + 1) * (1 - r) ^ j := by
      funext r
      ring
    rw [hsplit, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun r : ℝ => r ^ i * (1 - r) ^ j).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun r : ℝ => r ^ (i + 1) * (1 - r) ^ j).intervalIntegrable 0 1),
      ih i, ih (i + 1),
      show i + 1 + j + 1 = i + j + 1 + 1 by ring, show i + (j + 1) + 1 = i + j + 1 + 1 by ring]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have : ((i + j).factorial : ℝ) ≠ 0 := by positivity
    have : (i.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- Convert a nonnegative Bochner interval integral on `[a, b]` to a Lebesgue integral on
`Set.Ioo a b`. -/
theorem ofReal_intervalIntegral_eq_lintegral {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hint : IntervalIntegrable f volume a b)
    (hnn : ∀ w ∈ Set.Ioc a b, 0 ≤ f w) :
    ENNReal.ofReal (∫ w in a..b, f w) = ∫⁻ w in Set.Ioo a b, ENNReal.ofReal (f w) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hab]
  refine ofReal_integral_eq_lintegral_ofReal hint.1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  exact hnn w hw

end Cslib.ForMathlib.MeasureTheory
