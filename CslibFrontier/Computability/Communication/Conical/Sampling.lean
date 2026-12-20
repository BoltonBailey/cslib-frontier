/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Probability.CoordinateExpectation
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Uniform samples for conical lifting

A uniform tuple of length one hundred models independent sampling with replacement.
The empirical average has an exact second moment, and in its mixed moment with the
sample maximum one may replace the average by the first entry by exchangeability.

## Main results

* `sampleAvg_sq` computes the second moment for a population with mean one.
* `sampleMax_sq_le` bounds the second moment of the maximum absolute value.
* `sample_cross` computes the mixed moment by exchangeability.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.Communication.Conical

variable {X : Type*}

/-- Average of a function over the hundred sampled entries. -/
noncomputable def sampleAvg (p : X → ℝ) (l : Fin 100 → X) : ℝ := 𝔼 i, p (l i)

/-- Largest absolute function value among the sampled entries. -/
noncomputable def sampleMax (b : X → ℝ) (l : Fin 100 → X) : ℝ :=
  univ.sup' univ_nonempty fun i => |b (l i)|

theorem sampleAvg_nonneg (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (l : Fin 100 → X) :
    0 ≤ sampleAvg p l :=
  expect_nonneg fun i _ => hp (l i)

theorem abs_le_sampleMax (b : X → ℝ) (l : Fin 100 → X) :
    |b (l 0)| ≤ sampleMax b l :=
  le_sup' (fun i => |b (l i)|) (mem_univ 0)

theorem sampleMax_nonneg (b : X → ℝ) (l : Fin 100 → X) : 0 ≤ sampleMax b l :=
  (abs_nonneg _).trans (abs_le_sampleMax b l)

theorem sampleMax_le_one (b : X → ℝ) (hb : ∀ x, |b x| ≤ 1) (l : Fin 100 → X) :
    sampleMax b l ≤ 1 :=
  sup'_le univ_nonempty _ fun i _ => hb (l i)

private theorem sampleMax_perm (b : X → ℝ) (l : Fin 100 → X) (e : Equiv.Perm (Fin 100)) :
    sampleMax b (l ∘ e) = sampleMax b l := by
  apply le_antisymm
  · exact sup'_le univ_nonempty _ fun i _ => le_sup' (fun j => |b (l j)|) (mem_univ (e i))
  · refine sup'_le univ_nonempty _ fun i _ => ?_
    simpa only [sampleMax, Function.comp_apply, Equiv.apply_symm_apply] using
      le_sup' (fun j => |b ((l ∘ e) j)|) (mem_univ (e.symm i))

variable [Fintype X] [Nonempty X]

theorem sample_first (p : X → ℝ) : (𝔼 l : Fin 100 → X, p (l 0)) = 𝔼 x, p x :=
  expect_pi_eval 0 p

theorem sampleAvg_mean (p : X → ℝ) : (𝔼 l, sampleAvg p l) = 𝔼 x, p x := by
  unfold sampleAvg
  rw [expect_comm]
  simp only [expect_pi_eval, Fintype.expect_const]

/-- The square of the sample maximum is bounded by the sum of the squared observations. -/
theorem sampleMax_sq_le (b : X → ℝ) :
    (𝔼 l, sampleMax b l ^ 2) ≤ 100 * (𝔼 x, b x ^ 2) := by
  calc
    _ ≤ 𝔼 l : Fin 100 → X, ∑ i, b (l i) ^ 2 := by
      refine expect_le_expect fun l _ => ?_
      obtain ⟨i, hi, h⟩ := exists_mem_eq_sup' univ_nonempty fun i => |b (l i)|
      rw [sampleMax, h, sq_abs]
      exact single_le_sum (fun j _ => sq_nonneg (b (l j))) hi
    _ = _ := by
      rw [expect_sum_comm]
      simp only [expect_pi_eval _ (fun x => b x ^ 2), sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]

omit [Nonempty X] in
/-- Exchangeability turns the mixed moment into one distinguished draw times the maximum. -/
theorem sample_cross (p b : X → ℝ) :
    (𝔼 l, sampleAvg p l * sampleMax b l) = 𝔼 l, p (l 0) * sampleMax b l := by
  simp only [sampleAvg, expect_mul]
  rw [expect_comm]
  refine (expect_congr (g := fun _ => 𝔼 l, p (l 0) * sampleMax b l) rfl ?_).trans
    (Fintype.expect_const _)
  intro i _
  apply Fintype.expect_equiv ((Equiv.swap 0 i).arrowCongr (Equiv.refl X))
  intro l
  change p (l i) * sampleMax b l =
    p (l ((Equiv.swap 0 i).symm 0)) * sampleMax b (l ∘ (Equiv.swap 0 i).symm)
  rw [sampleMax_perm, Equiv.symm_swap, Equiv.swap_apply_left]

private theorem expect_two_draws (p : X → ℝ) (i j : Fin 100) (h : j ≠ i) :
    (𝔼 l : Fin 100 → X, p (l i) * p (l j)) = (𝔼 x, p x) * 𝔼 x, p x := by
  calc
    _ = 𝔼 u : X × ({r : Fin 100 // r ≠ i} → X), p u.1 * p (u.2 ⟨j, h⟩) :=
      Fintype.expect_equiv (Equiv.piSplitAt i (fun _ => X)) _ _ fun _ => rfl
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      simp only [← mul_expect, expect_pi_eval, ← expect_mul]

/-- The variance of the empirical average is one hundredth of the population variance. -/
theorem sampleAvg_sq (p : X → ℝ) (hp : (𝔼 x, p x) = 1) :
    (𝔼 l, sampleAvg p l ^ 2) = 1 + ((𝔼 x, p x ^ 2) - 1) / 100 := by
  have hpair (i j : Fin 100) :
      (𝔼 l : Fin 100 → X, p (l i) * p (l j)) =
        1 + if j = i then (𝔼 x, p x ^ 2) - 1 else 0 := by
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl, expect_pi_eval i (fun x => p x * p x)]
      simp only [← sq, add_sub_cancel]
    · rw [ite_eq_right h, expect_two_draws p i j h, hp, one_mul, add_zero]
  conv_lhs => simp only [sampleAvg, sq, expect_mul_expect]
  rw [expect_comm]
  refine (expect_congr (g := fun _ => 1 + ((𝔼 x, p x ^ 2) - 1) / 100) rfl ?_).trans
    (Fintype.expect_const _)
  intro i _
  rw [expect_comm]
  simp only [hpair, expect_add_distrib, Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card]
  simp [sum_ite_eq', Fintype.card_fin]

end Cslib.Communication.Conical
