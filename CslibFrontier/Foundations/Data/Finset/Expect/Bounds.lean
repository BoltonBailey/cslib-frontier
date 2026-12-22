/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Finset.Expect
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Pointwise and interval bounds for finite averages

A uniform average belongs to any closed interval containing all the values.
For nonnegative summands each value is bounded in terms of the average.
-/

public section

namespace Cslib.ForMathlib.Fintype

open _root_.Finset
open scoped BigOperators

variable {α : Type*} [Fintype α]

/-- Uniform averaging preserves membership in a closed interval. -/
theorem expect_mem_Icc [Nonempty α] {f : α → ℝ} {a b : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc a b) : (𝔼 x, f x) ∈ Set.Icc a b :=
  ⟨le_expect univ_nonempty fun x _ => (hf x).1, expect_le univ_nonempty fun x _ => (hf x).2⟩

/-- A single summand is at most the population size times the mean. -/
theorem le_card_mul_expect (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (i : α) :
    f i ≤ Fintype.card α * (𝔼 j, f j) := by
  rw [Fintype.card_mul_expect]
  exact single_le_sum (fun j _ => hf j) (mem_univ _)

/-- Fourth-moment bounds control the mixed second moment by Cauchy–Schwarz. -/
theorem expect_sq_mul_sq_le (f g : α → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : (𝔼 x, f x ^ 4) ≤ a ^ 2)
    (hg : (𝔼 x, g x ^ 4) ≤ b ^ 2) : (𝔼 x, f x ^ 2 * g x ^ 2) ≤ a * b := by
  refine (Real.expect_mul_le_sqrt_mul_sqrt univ (fun x => f x ^ 2)
    (fun x => g x ^ 2)).trans ?_
  simp only [← pow_mul, show 2 * 2 = 4 by rfl]
  exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨ha, hf⟩) (Real.sqrt_le_iff.mpr ⟨hb, hg⟩)
    (Real.sqrt_nonneg _) ha

end Cslib.ForMathlib.Fintype
