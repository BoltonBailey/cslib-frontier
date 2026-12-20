/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Normalization of one-coordinate factors

A nonnegative slice of mean zero is identically zero. Give such slices the uniform
density, so that the same factorization works for all suffixes simultaneously.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]
  {G : X → Y → Bool} {m : ℝ}


/-- Exchange the two players. -/
theorem Mixing.transpose (h : Mixing G m) : Mixing (flip G) m :=
  ⟨h.col, h.row, h.right, h.left⟩

/-- The two expressions for the signed interaction agree. -/
theorem bias_swap (G : X → Y → Bool) (p : X → ℝ) (q : Y → ℝ) :
    (𝔼 y, q y * bias G p y) = 𝔼 x, p x * bias (flip G) q x := by
  simp only [bias, mul_expect, flip]
  rw [expect_comm]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  ring

variable [Nonempty X] [Nonempty Y]

/-- The uniform fiber density has mass one. -/
theorem Mixing.mass (h : Mixing G m) (e : Bool) :
    (𝔼 x, 𝔼 y, if G x y = e then (2 : ℝ) else 0) = 1 := by
  have he (x : X) (y : Y) :
      (if G x y = e then (2 : ℝ) else 0) = 1 + sign e * sign (G x y) := by
    cases e <;> cases G x y <;> norm_num [sign]
  simp_rw [he, expect_add_distrib, ← mul_expect, h.row]
  simp

/-- Normalized density of a slice, with the constant one chosen on zero slices. -/
@[expose] def density (f : X → ℝ) (x : X) : ℝ :=
  if (𝔼 t, f t) = 0 then 1 else f x / (𝔼 t, f t)

/-- Standard deviation of a density of mean one. -/
@[expose] def dev (p : X → ℝ) : ℝ := Real.sqrt (𝔼 x, (p x - 1) ^ 2)

omit [Nonempty X] in
theorem mean_mul_density {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (x : X) :
    (𝔼 t, f t) * density f x = f x := by
  unfold density
  split
  next h =>
    have hz : f = 0 := (Fintype.expect_eq_zero_iff_of_nonneg hf).mp h
    simp [hz]
  next h => field_simp

private theorem density_mean (f : X → ℝ) : (𝔼 x, density f x) = 1 := by
  by_cases h : (𝔼 t, f t) = 0
  · simp [density, h]
  · simp only [density, ite_eq_right h, ← expect_div, div_self h]

omit [Nonempty Y] in
/-- Normalizing the input gives precisely the two one-sided moment bounds. -/
theorem Mixing.side (h : Mixing G m) (hm : 10 ≤ m) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Side (density f) (bias G (density f)) (dev (density f)) m := by
  have hn (x : X) : 0 ≤ density f x := by
    unfold density
    split
    · exact zero_le_one
    · exact div_nonneg (hf x) (expect_nonneg fun t _ => hf t)
  have hd : dev (density f) ^ 2 = 𝔼 x, (density f x - 1)^2 :=
    Real.sq_sqrt (expect_nonneg fun x _ => sq_nonneg _)
  refine ⟨Real.sqrt_nonneg _, hm, hn, density_mean _, ?_, ?_, ?_⟩
  · have he (x : X) : (density f x - 1)^2 = density f x ^ 2 - 2 * density f x + 1 := by
      ring
    rw [hd]
    simp_rw [he, expect_add_distrib, expect_sub_distrib, ← mul_expect, density_mean]
    simp
    ring
  · intro y
    refine (abs_expect_le _ _).trans ?_
    suffices (𝔼 x, |density f x * sign (G x y)|) = 1 from this.le
    rw [← density_mean f]
    exact expect_congr rfl fun x _ => by
      cases G x y <;> simp [sign, abs_of_nonneg (hn x)]
  · have he : bias G (fun x => density f x - 1) = bias G (density f) := by
      funext y
      simp only [bias, sub_mul, one_mul, expect_sub_distrib, h.col, sub_zero]
    rw [hd, ← he]
    exact h.left _

omit [Nonempty X] in
theorem mean_sq_density {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (𝔼 t, f t) ^ 2 * (𝔼 x, density f x ^ 2) = 𝔼 x, f x ^ 2 := by
  rw [mul_expect]
  exact expect_congr rfl fun x _ => by rw [← mul_pow, mean_mul_density hf]

omit [Nonempty X] [Nonempty Y] in
theorem weighted_interaction (G : X → Y → Bool) {f : X → ℝ} {g : Y → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) (e : Bool) :
    (𝔼 x, 𝔼 y, (if G x y = e then (2 : ℝ) else 0) * f x * g y) =
      (𝔼 x, f x) * (𝔼 y, g y) *
        (1 + sign e * (𝔼 x, density f x * bias (flip G) (density g) x)) := by
  have he (x : X) (y : Y) :
      (if G x y = e then (2 : ℝ) else 0) = 1 + sign e * sign (G x y) := by
    cases e <;> cases G x y <;> norm_num [sign]
  have hp (x : X) (y : Y) :
      (if G x y = e then (2 : ℝ) else 0) * f x * g y =
      f x * g y + ((𝔼 t, f t) * (𝔼 t, g t)) *
        (sign e * (density f x * (density g y * sign (G x y)))) := by
    rw [he]
    rw [← mean_mul_density hf x, ← mean_mul_density hg y]
    ring
  simp_rw [hp, expect_add_distrib, ← mul_expect]
  simp only [bias, flip, mul_add, mul_one, ← expect_mul]

end

end Cslib.Communication.Conical
