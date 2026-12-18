/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Order/Round.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Ring

/-!
# Distance to the nearest integer multiple

`Cslib.distMul x r = |x - r · round (x / r)|` is the distance `dist(x, r ℤ)` from `x` to the
nearest integer multiple of `r`, over any linearly ordered field with a floor (in practice `ℚ`
and `ℝ`). It is the offset of an integer-boundary spur of a fractional-N synthesizer
(`CslibFrontier.Languages.Electrical.FracNSpur`), and the alias of a tone of frequency `x`
sampled at rate `r`.

## Main definitions

* `Cslib.distMul`: the distance from `x` to the nearest integer multiple of `r`.

## Main results

* `Cslib.distMul_le_abs`, `Cslib.distMul_le_half`, `Cslib.distMul_eq_min`: comparison with a
  given multiple, the bound `r / 2`, and the value between consecutive multiples.
* `Cslib.distMul_le_distMul_add`: the distance is `1`-Lipschitz.
* `Cslib.div_le_distMul_of_grid`: a nonzero distance of a point of the grid `r (N + ℤ / M)` is
  at least `r / M`.
* `Cslib.distMul_mul_left`: scaling both arguments scales the distance by `|c|`.
* `Cslib.distMul_neg`: the distance of `-x` is the distance of `x`.
-/

public section

namespace Cslib

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]

/-- The distance `dist(x, r ℤ)` from `x` to the nearest integer multiple of `r`. -/
@[expose] def distMul (x r : α) : α := |x - r * round (x / r)|

variable {x y r : α}

omit [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α] in
private lemma sub_mul_eq (hr : r ≠ 0) (n : ℤ) : x - r * n = r * (x / r - n) := by
  field_simp

theorem distMul_nonneg : 0 ≤ distMul x r := abs_nonneg _

/-- The nearest multiple is at least as close as any multiple `k r`. -/
theorem distMul_le_abs (k : ℤ) : distMul x r ≤ |x - k * r| := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [distMul]
  · rw [distMul, sub_mul_eq hr, mul_comm (k : α) r, sub_mul_eq hr, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (round_le _ _) (abs_nonneg _)

theorem distMul_le_half (hr : 0 < r) : distMul x r ≤ r / 2 := by
  rw [distMul, sub_mul_eq hr.ne', abs_mul, abs_of_pos hr]
  have := abs_sub_round (x / r)
  nlinarith

/-- Between consecutive multiples `k r ≤ x ≤ (k + 1) r`, the distance is the distance to the
nearer one. -/
theorem distMul_eq_min (k : ℤ) (h₁ : k * r ≤ x) (h₂ : x ≤ (k + 1) * r) :
    distMul x r = min (x - k * r) ((k + 1) * r - x) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact (distMul_le_abs k).trans_eq (abs_of_nonneg (sub_nonneg.mpr h₁))
    · have h := distMul_le_abs (x := x) (r := r) (k + 1)
      push_cast at h
      rwa [abs_of_nonpos (sub_nonpos.mpr h₂), neg_sub] at h
  · have hr : 0 ≤ r := by linarith
    rw [distMul]
    set n := round (x / r)
    rcases le_or_gt n k with hn | hn
    · have : (n : α) * r ≤ k * r := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hr
      rw [abs_of_nonneg (by nlinarith)]
      exact (min_le_left _ _).trans (by nlinarith)
    · have hn' : (k : α) + 1 ≤ n := by exact_mod_cast hn
      have : ((k : α) + 1) * r ≤ n * r := mul_le_mul_of_nonneg_right hn' hr
      rw [abs_of_nonpos (by nlinarith)]
      exact (min_le_right _ _).trans (by nlinarith)

/-- The distance is `1`-Lipschitz in `x`. -/
theorem distMul_le_distMul_add : distMul x r ≤ distMul y r + |x - y| := by
  calc distMul x r ≤ |x - round (y / r) * r| := distMul_le_abs _
    _ ≤ |y - r * round (y / r)| + |x - y| := by
        rw [mul_comm]
        calc |x - r * round (y / r)| = |(x - y) + (y - r * round (y / r))| := by ring_nf
          _ ≤ |x - y| + |y - r * round (y / r)| := abs_add_le _ _
          _ = _ := add_comm _ _

/-- **Granularity.** A nonzero distance of a point `(N + F / M) r` of the fractional grid with
modulus `M` is at least `r / M`. -/
theorem div_le_distMul_of_grid (hr : 0 < r) {N F : ℤ} {M : ℕ} (hM : 0 < M)
    (hx : x = r * (N + F / M)) (h0 : distMul x r ≠ 0) : r / M ≤ distMul x r := by
  have hM' : (0 : α) < M := by exact_mod_cast hM
  set n := round (x / r)
  have hxr : x / r - n = ((F + (N - n) * M : ℤ) : α) / M := by
    rw [hx]; push_cast; field_simp; ring
  have hd : distMul x r = r * (|((F + (N - n) * M : ℤ) : α)| / M) := by
    rw [distMul, sub_mul_eq hr.ne', abs_mul, abs_of_pos hr, hxr, abs_div, abs_of_pos hM']
  rw [hd] at h0 ⊢
  have hz : (F + (N - n) * M : ℤ) ≠ 0 := by
    intro hz; apply h0; rw [hz]; simp
  have h1 : (1 : α) ≤ |((F + (N - n) * M : ℤ) : α)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
  rw [div_eq_mul_one_div r]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hM'.le) hr.le

/-- Scaling both arguments scales the distance by `|c|`. -/
theorem distMul_mul_left (c : α) : distMul (c * x) (c * r) = |c| * distMul x r := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [distMul]
  · rw [distMul, distMul, mul_div_mul_left _ _ hc, mul_assoc, ← mul_sub, abs_mul]

/-- The distance of `-x` to the multiples of `r` is the distance of `x`. -/
theorem distMul_neg : distMul (-x) r = distMul x r := by
  have key : ∀ y : α, distMul (-y) r ≤ distMul y r := fun y => by
    refine (distMul_le_abs (-round (y / r))).trans_eq ?_
    rw [distMul, ← abs_neg]
    congr 1
    push_cast
    ring
  exact le_antisymm (key x) (by simpa using key (-x))

end Cslib
