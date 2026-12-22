/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Estimating an angle from noisy cosine and sine values

Kitaev's phase estimation ([Kitaev, Shen, Vyalyi][KitaevShenVyalyi2002], §13.5) learns, for each
level, the cosine and the sine of an angle `2π θ` up to a small error from the statistics of
Hadamard tests, and needs `θ` up to `1 / 8` on the circle `ℝ / ℤ`. Here the estimate is the
direction `k / 8` whose unit vector has the largest inner product with the estimated vector
`(c, s)` (`Cslib.Quantum.angleEstimate`). If `c` and `s` are within `1 / 20` of `cos (2π θ)` and
`sin (2π θ)`, it is within `1 / 8` of `θ` (`Cslib.Quantum.norm_angleEstimate_sub_lt`): some
direction is within `1 / 16` of `θ`, with true score at least `cos (π / 8)`, the errors move the
scores by at most `1 / 10`, and a true score above `cos (π / 4)` means distance below `1 / 8`.

**Scope.** This is a classical part of step 4c of the Shor plan (issue 20506). The estimates `c`
and `s` from Hadamard-test outcomes are not constructed here.

## Main definitions

* `Cslib.Quantum.octantScore`, `Cslib.Quantum.angleEstimate`: the estimate of an angle from
  estimates of its cosine and sine.

## Main results

* `Cslib.Quantum.norm_angleEstimate_sub_lt`: the estimate is within `1 / 8` on the circle.

## References

* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
-/

public section

namespace Cslib.Quantum

open Real

/-- The distance of `x` to the nearest integer: the norm of `x` on the unit circle. -/
local notation "‖" x "‖ₒ" => ‖((x : ℝ) : UnitAddCircle)‖

/-- If `cos (2π t) > √2 / 2`, then `t` is within `1 / 8` of an integer. -/
private theorem norm_lt_of_cos_gt {t : ℝ} (h : √2 / 2 < cos (2 * π * t)) : ‖t‖ₒ < 1 / 8 := by
  rw [UnitAddCircle.norm_eq]
  set d := t - round t
  have hd : |d| ≤ 1 / 2 := abs_sub_round t
  have hcos : cos (2 * π * t) = cos (2 * π * |d|) := by
    rw [show 2 * π * t = 2 * π * d + (round t : ℤ) * (2 * π) by simp only [d]; ring,
      cos_add_int_mul_two_pi]
    rcases abs_cases d with ⟨hd', -⟩ | ⟨hd', -⟩ <;> simp [hd', mul_neg]
  by_contra hge
  push Not at hge
  have := cos_le_cos_of_nonneg_of_le_pi (x := π / 4) (y := 2 * π * |d|) (by positivity)
    (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  rw [cos_pi_div_four, ← hcos] at this
  linarith

/-- The score of the direction `k / 8` of the circle for estimates `c ≈ cos (2π θ)` and
`s ≈ sin (2π θ)`: their inner product with `(cos (2π k / 8), sin (2π k / 8))`. -/
@[expose] noncomputable def octantScore (c s : ℝ) (k : Fin 8) : ℝ :=
  c * cos (2 * π * (k / 8)) + s * sin (2 * π * (k / 8))

/-- **The angle estimate** from estimates `c ≈ cos (2π θ)` and `s ≈ sin (2π θ)`: the direction
`k / 8` of highest score. -/
@[expose] noncomputable def angleEstimate (c s : ℝ) : ℝ :=
  ((Finset.univ.exists_max_image (octantScore c s) Finset.univ_nonempty).choose : ℝ) / 8

/-- An estimated score is within `|Δc| + |Δs|` of the true score `cos (2π (θ - k / 8))`. -/
private theorem abs_octantScore_sub_le (θ c s : ℝ) (k : Fin 8) :
    |octantScore c s k - cos (2 * π * (θ - k / 8))| ≤
      |c - cos (2 * π * θ)| + |s - sin (2 * π * θ)| := by
  rw [octantScore, show 2 * π * (θ - k / 8) = 2 * π * θ - 2 * π * (k / 8) by ring, cos_sub,
    show c * cos (2 * π * (k / 8)) + s * sin (2 * π * (k / 8)) -
      (cos (2 * π * θ) * cos (2 * π * (k / 8)) + sin (2 * π * θ) * sin (2 * π * (k / 8))) =
      (c - cos (2 * π * θ)) * cos (2 * π * (k / 8)) +
        (s - sin (2 * π * θ)) * sin (2 * π * (k / 8)) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
    exact mul_le_of_le_one_right (abs_nonneg _) (by first | exact abs_cos_le_one _ |
      exact abs_sin_le_one _)

/-- Some direction `k / 8` is within `1 / 16` of `θ`: its true score is at least
`cos (π / 8)`. -/
private theorem exists_octant_cos_ge (θ : ℝ) :
    ∃ k : Fin 8, 1 - (π / 8) ^ 2 / 2 ≤ cos (2 * π * (θ - k / 8)) := by
  set m := round (8 * θ)
  have hm : |8 * θ - m| ≤ 1 / 2 := abs_sub_round _
  have h0 : 0 ≤ m % 8 := Int.emod_nonneg _ (by norm_num)
  have h8 : m % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  refine ⟨⟨(m % 8).toNat, by omega⟩, ?_⟩
  have hk : (((m % 8).toNat : ℕ) : ℝ) = (m : ℝ) - 8 * ((m / 8 : ℤ) : ℝ) := by
    rw [show (((m % 8).toNat : ℕ) : ℝ) = ((m % 8 : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg h0, Int.emod_def]
    push_cast
    ring
  rw [Fin.val_mk, hk, show 2 * π * (θ - ((m : ℝ) - 8 * ((m / 8 : ℤ) : ℝ)) / 8) =
    2 * π * (θ - m / 8) + ((m / 8 : ℤ) : ℝ) * (2 * π) by ring, cos_add_int_mul_two_pi]
  refine le_trans ?_ (one_sub_sq_div_two_le_cos (x := 2 * π * (θ - m / 8)))
  have hd : |2 * π * (θ - m / 8)| ≤ π / 8 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have : |θ - m / 8| ≤ 1 / 16 := by
      rw [show θ - m / 8 = (8 * θ - m) / 8 by ring, abs_div]
      norm_num
      linarith
    nlinarith [pi_pos]
  have := sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
  linarith

/-- **Accuracy of the angle estimate.** If `c` and `s` are within `1 / 20` of `cos (2π θ)` and
`sin (2π θ)`, then `angleEstimate c s` is within `1 / 8` of `θ` on the circle. -/
theorem norm_angleEstimate_sub_lt {θ c s : ℝ} (hc : |c - cos (2 * π * θ)| ≤ 1 / 20)
    (hs : |s - sin (2 * π * θ)| ≤ 1 / 20) : ‖angleEstimate c s - θ‖ₒ < 1 / 8 := by
  obtain ⟨k₀, hk₀⟩ := exists_octant_cos_ge θ
  set k := (Finset.univ.exists_max_image (octantScore c s) Finset.univ_nonempty).choose
  have hmax := (Finset.univ.exists_max_image (octantScore c s) Finset.univ_nonempty).choose_spec.2
    k₀ (Finset.mem_univ _)
  have e₀ := abs_le.mp ((abs_octantScore_sub_le θ c s k₀).trans
    (show _ ≤ (1 / 10 : ℝ) by linarith))
  have e := abs_le.mp ((abs_octantScore_sub_le θ c s k).trans (show _ ≤ (1 / 10 : ℝ) by linarith))
  have hpi := pi_lt_d4
  have hpos := pi_pos
  have hsqrt : √2 / 2 < 0.7072 := by
    rw [div_lt_iff₀ (by norm_num), sqrt_lt' (by norm_num)]
    norm_num
  rw [← norm_neg, ← AddCircle.coe_neg, neg_sub]
  refine norm_lt_of_cos_gt ?_
  rw [angleEstimate]
  nlinarith

end Cslib.Quantum
