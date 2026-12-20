/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import Cslib.Init
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Szegedy Quantum Walk: Trigonometric Phase-Gap and Chordal-Gap Bounds

Establishes sharp two-sided trigonometric phase-gap inequalities
(`√(2δ) ≤ arccos (1 - δ) ≤ (π / 2) √(2δ)`), unit-circle principal-argument and chordal-distance
identities, and abstract eigenphase quadratic gap amplification (Szegedy, FOCS 2004).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Quantum

private theorem two_mul_I_mul_eq (θ : ℝ) :
    2 * Complex.I * (θ : ℂ) = Complex.I * ((2 * θ : ℝ) : ℂ) := by
  push_cast
  ring

private theorem star_exp_I_ofReal (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private theorem norm_exp_I_mul_add_sign_sq (θ s : ℝ) (hs : s ^ 2 = 1) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) + (s : ℂ)‖ ^ 2 = 2 * (1 + s * Real.cos θ) := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _),
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination Real.sin_sq_add_cos_sq θ + hs

/-- Sharp lower bound `√(2δ) ≤ arccos (1 - δ)` for `δ ∈ [0, 2]`, from `1 - x^2 / 2 ≤ cos x`. -/
theorem sqrt_two_mul_le_arccos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    Real.sqrt (2 * δ) ≤ Real.arccos (1 - δ) := by
  have hxpi : Real.sqrt (2 * δ) ≤ Real.pi :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩).trans Real.two_le_pi
  have hcos : 1 - δ ≤ Real.cos (Real.sqrt (2 * δ)) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := Real.sqrt (2 * δ))
    rw [Real.sq_sqrt (by linarith)] at h
    linarith
  exact (Real.arccos_cos (Real.sqrt_nonneg _) hxpi).symm.trans_le (Real.arccos_le_arccos hcos)

/-- Sharp upper bound `arccos (-1 + δ) ≤ π - √(2δ)` for `δ ∈ [0, 2]`. -/
theorem arccos_neg_one_add_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    Real.arccos (-1 + δ) ≤ Real.pi - Real.sqrt (2 * δ) := by
  rw [show (-1 : ℝ) + δ = -(1 - δ) by ring, Real.arccos_neg]
  linarith [sqrt_two_mul_le_arccos hδ0 hδ2]

/-- One-sided lower bound `√(2δ) ≤ arccos μ` for `-1 ≤ μ ≤ 1 - δ` (`0 ≤ δ`). -/
theorem sqrt_two_mul_le_arccos_of_le {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ_lo : -1 ≤ μ)
    (hμ_hi : μ ≤ 1 - δ) : Real.sqrt (2 * δ) ≤ Real.arccos μ :=
  (sqrt_two_mul_le_arccos hδ (by linarith)).trans (Real.arccos_le_arccos hμ_hi)

scoped grind_pattern sqrt_two_mul_le_arccos_of_le => Real.arccos μ, Real.sqrt (2 * δ)

/-- One-sided upper bound `arccos μ ≤ π - √(2δ)` for `-1 + δ ≤ μ ≤ 1` (`0 ≤ δ`). -/
theorem arccos_le_pi_sub_sqrt_two_mul {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ_lo : -1 + δ ≤ μ)
    (hμ_hi : μ ≤ 1) : Real.arccos μ ≤ Real.pi - Real.sqrt (2 * δ) :=
  (Real.arccos_le_arccos hμ_lo).trans (arccos_neg_one_add_le hδ (by linarith))

/-- Two-sided lower bound `√(2δ) ≤ arccos μ` whenever `|μ| ≤ 1 - δ` and `0 ≤ δ`. -/
theorem sqrt_two_mul_le_arccos_of_abs_le {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ : |μ| ≤ 1 - δ) :
    Real.sqrt (2 * δ) ≤ Real.arccos μ :=
  sqrt_two_mul_le_arccos_of_le hδ (by linarith [(abs_le.mp hμ).1]) (abs_le.mp hμ).2

scoped grind_pattern sqrt_two_mul_le_arccos_of_abs_le => Real.arccos μ, |μ|, Real.sqrt (2 * δ)

/-- Two-sided upper bound `arccos μ ≤ π - √(2δ)` whenever `|μ| ≤ 1 - δ` and `0 ≤ δ`. -/
theorem arccos_le_pi_sub_sqrt_two_mul_of_abs_le {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ : |μ| ≤ 1 - δ) :
    Real.arccos μ ≤ Real.pi - Real.sqrt (2 * δ) :=
  arccos_le_pi_sub_sqrt_two_mul hδ (by linarith [(abs_le.mp hμ).1]) (by linarith [(abs_le.mp hμ).2])

scoped grind_pattern arccos_le_pi_sub_sqrt_two_mul_of_abs_le =>
  Real.arccos μ, |μ|, Real.sqrt (2 * δ)

/-- Doubled-angle lower bound `2√(2δ) ≤ 2 arccos μ` whenever `|μ| ≤ 1 - δ` and `0 ≤ δ`. -/
theorem two_mul_sqrt_two_mul_le_two_mul_arccos {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ : |μ| ≤ 1 - δ) :
    2 * Real.sqrt (2 * δ) ≤ 2 * Real.arccos μ := by grind

/-- Doubled-angle upper bound `2 arccos μ ≤ 2π - 2√(2δ)` whenever `|μ| ≤ 1 - δ` and `0 ≤ δ`. -/
theorem two_mul_arccos_le_two_pi_sub_two_mul_sqrt {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ : |μ| ≤ 1 - δ) :
    2 * Real.arccos μ ≤ 2 * Real.pi - 2 * Real.sqrt (2 * δ) := by grind

/-- Negating a real phase preserves `|(Complex.exp (I * φ)).arg|`. -/
theorem abs_arg_exp_neg_I_mul (φ : ℝ) :
    |(Complex.exp (-(Complex.I * (φ : ℂ)))).arg| = |(Complex.exp (Complex.I * (φ : ℂ))).arg| := by
  rw [← star_exp_I_ofReal, Complex.star_def, Complex.arg_conj]
  split_ifs with h
  · rw [h]
  · exact abs_neg _

/-- On `[0, 2π]`, the principal phase distance `|(exp (I * φ)).arg|` equals `min φ (2π - φ)`. -/
theorem abs_arg_exp_I_mul_eq_min {φ : ℝ} (h0 : 0 ≤ φ) (h2pi : φ ≤ 2 * Real.pi) :
    |(Complex.exp (Complex.I * (φ : ℂ))).arg| = min φ (2 * Real.pi - φ) := by
  rw [mul_comm Complex.I (φ : ℂ)]
  by_cases hpi : φ ≤ Real.pi
  · rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hpi⟩,
      abs_of_nonneg h0, min_eq_left (by linarith)]
  · rcases eq_or_lt_of_le h2pi with rfl | hlt
    · rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by
            push_cast
            ring,
        Complex.exp_two_pi_mul_I, Complex.arg_one, abs_zero, sub_self,
        min_eq_right (by linarith [Real.pi_pos])]
    · rw [show (φ : ℂ) * Complex.I = (((φ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) +
            2 * Real.pi * Complex.I by
            push_cast
            ring,
        Complex.exp_periodic, Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [Real.pi_pos]⟩,
        abs_of_nonpos (by linarith), neg_sub, min_eq_right (by linarith)]

/-- Principal argument magnitude of `exp (I * arccos μ)` is `arccos μ`. -/
theorem abs_arg_exp_I_mul_arccos (μ : ℝ) :
    |(Complex.exp (Complex.I * (Real.arccos μ : ℂ))).arg| = Real.arccos μ := by
  rw [abs_arg_exp_I_mul_eq_min (Real.arccos_nonneg μ)
    (by linarith [Real.arccos_le_pi μ, Real.pi_pos])]
  exact min_eq_left (by linarith [Real.arccos_le_pi μ])

/-- Principal argument magnitude of `exp (-(I * arccos μ))` is `arccos μ`. -/
theorem abs_arg_exp_neg_I_mul_arccos (μ : ℝ) :
    |(Complex.exp (-(Complex.I * (Real.arccos μ : ℂ)))).arg| = Real.arccos μ :=
  (abs_arg_exp_neg_I_mul _).trans (abs_arg_exp_I_mul_arccos μ)

/-- Principal argument magnitude of `exp (2 * I * arccos μ)` is
`min (2 * arccos μ) (2π - 2 * arccos μ)`. -/
theorem abs_arg_exp_two_I_mul_arccos (μ : ℝ) :
    |(Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ))).arg| =
      min (2 * Real.arccos μ) (2 * Real.pi - 2 * Real.arccos μ) := by
  rw [two_mul_I_mul_eq]
  exact abs_arg_exp_I_mul_eq_min (by linarith [Real.arccos_nonneg μ])
    (by linarith [Real.arccos_le_pi μ])

/-- Principal argument magnitude of `exp (-(2 * I * arccos μ))` is
`min (2 * arccos μ) (2π - 2 * arccos μ)`. -/
theorem abs_arg_exp_neg_two_I_mul_arccos (μ : ℝ) :
    |(Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ)))).arg| =
      min (2 * Real.arccos μ) (2 * Real.pi - 2 * Real.arccos μ) := by
  rw [two_mul_I_mul_eq, abs_arg_exp_neg_I_mul, ← two_mul_I_mul_eq, abs_arg_exp_two_I_mul_arccos]

/-- Exact squared chordal distance `‖exp (I * θ) - 1‖^2 = 2 * (1 - cos θ)`. -/
theorem norm_exp_I_mul_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
  simpa only [sub_eq_add_neg, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] using
    norm_exp_I_mul_add_sign_sq θ (-1) (by norm_num)

/-- Exact chordal distance `‖exp (I * θ) - 1‖ = √(2 * (1 - cos θ))`. -/
theorem norm_exp_I_mul_sub_one_eq_sqrt (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = Real.sqrt (2 * (1 - Real.cos θ)) := by
  rw [← norm_exp_I_mul_sub_one_sq θ, Real.sqrt_sq (norm_nonneg _)]

/-- Exact chordal distance `‖exp (I * θ) - 1‖ = 2 * |sin (θ / 2)|`. -/
theorem norm_exp_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  rw [norm_exp_I_mul_sub_one_eq_sqrt]
  have h2 := Real.cos_two_mul' (θ / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h2
  rw [show 2 * (1 - Real.cos θ) = (2 * |Real.sin (θ / 2)|) ^ 2 by
      rw [mul_pow, sq_abs]
      linear_combination -2 * (h2 + Real.sin_sq_add_cos_sq (θ / 2)),
    Real.sqrt_sq (mul_nonneg zero_le_two (abs_nonneg _))]

/-- Negating a real phase preserves `‖exp (I * θ) - 1‖`. -/
theorem norm_exp_neg_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (-(Complex.I * (θ : ℂ))) - 1‖ = ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by
  rw [← star_exp_I_ofReal, Complex.star_def, ← Complex.norm_conj, map_sub, map_one,
    Complex.conj_conj]

/-- Exact squared chordal distance `‖exp (I * θ) + 1‖^2 = 2 * (1 + cos θ)`. -/
theorem norm_exp_I_mul_add_one_sq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ ^ 2 = 2 * (1 + Real.cos θ) := by
  simpa only [Complex.ofReal_one, one_mul] using norm_exp_I_mul_add_sign_sq θ 1 (by norm_num)

/-- Exact chordal distance `‖exp (I * θ) + 1‖ = √(2 * (1 + cos θ))`. -/
theorem norm_exp_I_mul_add_one_eq_sqrt (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ = Real.sqrt (2 * (1 + Real.cos θ)) := by
  rw [← norm_exp_I_mul_add_one_sq θ, Real.sqrt_sq (norm_nonneg _)]

/-- Exact chordal distance `‖exp (I * θ) + 1‖ = 2 * |cos (θ / 2)|`. -/
theorem norm_exp_I_mul_add_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ = 2 * |Real.cos (θ / 2)| := by
  rw [norm_exp_I_mul_add_one_eq_sqrt]
  have h2 := Real.cos_two_mul (θ / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h2
  rw [show 2 * (1 + Real.cos θ) = (2 * |Real.cos (θ / 2)|) ^ 2 by
      rw [mul_pow, sq_abs]
      linear_combination 2 * h2,
    Real.sqrt_sq (mul_nonneg zero_le_two (abs_nonneg _))]

/-- Negating a real phase preserves `‖exp (I * θ) + 1‖`. -/
theorem norm_exp_neg_I_mul_add_one (θ : ℝ) :
    ‖Complex.exp (-(Complex.I * (θ : ℂ))) + 1‖ = ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ := by
  rw [← star_exp_I_ofReal, Complex.star_def, ← Complex.norm_conj, map_add, map_one,
    Complex.conj_conj]

/-- Exact doubled-angle chordal distance `‖exp (2 * I * θ) - 1‖ = 2 * |sin θ|`. -/
theorem norm_exp_two_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (2 * Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin θ| := by
  rw [two_mul_I_mul_eq, norm_exp_I_mul_sub_one, mul_div_cancel_left₀ _ two_ne_zero]

/-- Exact doubled-angle chordal distance `‖exp (2 * I * arccos μ) - 1‖ = 2 * √(1 - μ^2)`. -/
theorem norm_exp_two_I_mul_arccos_sub_one (μ : ℝ) :
    ‖Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) - 1‖ = 2 * Real.sqrt (1 - μ ^ 2) := by
  rw [norm_exp_two_I_mul_sub_one, Real.sin_arccos, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Single-step chordal distance from `1` for `μ ∈ [-1, 1]`. -/
theorem norm_exp_I_mul_arccos_sub_one {μ : ℝ} (hlo : -1 ≤ μ) (hhi : μ ≤ 1) :
    ‖Complex.exp (Complex.I * (Real.arccos μ : ℂ)) - 1‖ = Real.sqrt (2 * (1 - μ)) := by
  rw [norm_exp_I_mul_sub_one_eq_sqrt, Real.cos_arccos hlo hhi]

/-- Single-step chordal distance from `-1` for `μ ∈ [-1, 1]`. -/
theorem norm_exp_I_mul_arccos_add_one {μ : ℝ} (hlo : -1 ≤ μ) (hhi : μ ≤ 1) :
    ‖Complex.exp (Complex.I * (Real.arccos μ : ℂ)) + 1‖ = Real.sqrt (2 * (1 + μ)) := by
  rw [norm_exp_I_mul_add_one_eq_sqrt, Real.cos_arccos hlo hhi]

attribute [scoped grind =]
  abs_arg_exp_I_mul_arccos abs_arg_exp_neg_I_mul_arccos
  abs_arg_exp_two_I_mul_arccos abs_arg_exp_neg_two_I_mul_arccos
  norm_exp_neg_I_mul_sub_one norm_exp_neg_I_mul_add_one

/-- One-sided single-step chordal gap `√(2δ) ≤ ‖exp (I * arccos μ) - 1‖`. -/
theorem sqrt_two_mul_le_norm_exp_I_mul_arccos_sub_one {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ_lo : -1 ≤ μ)
    (hμ_hi : μ ≤ 1 - δ) :
    Real.sqrt (2 * δ) ≤ ‖Complex.exp (Complex.I * (Real.arccos μ : ℂ)) - 1‖ := by
  rw [norm_exp_I_mul_arccos_sub_one hμ_lo (by linarith)]
  exact Real.sqrt_le_sqrt (by linarith)

scoped grind_pattern sqrt_two_mul_le_norm_exp_I_mul_arccos_sub_one =>
  ‖Complex.exp (Complex.I * (Real.arccos μ : ℂ)) - 1‖, Real.sqrt (2 * δ)

/-- One-sided single-step chordal gap for the conjugate eigenphase. -/
theorem sqrt_two_mul_le_norm_exp_neg_I_mul_arccos_sub_one {μ δ : ℝ} (hδ : 0 ≤ δ) (hμ_lo : -1 ≤ μ)
    (hμ_hi : μ ≤ 1 - δ) :
    Real.sqrt (2 * δ) ≤ ‖Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) - 1‖ := by grind

/-- Sharp two-step chordal gap `2√(δ(2 - δ)) ≤ ‖exp (2 * I * arccos μ) - 1‖` for `|μ| ≤ 1 - δ`. -/
theorem two_mul_sqrt_mul_le_norm_exp_two_I_mul_arccos_sub_one {μ δ : ℝ} (hμ : |μ| ≤ 1 - δ) :
    2 * Real.sqrt (δ * (2 - δ)) ≤ ‖Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) - 1‖ := by
  rw [norm_exp_two_I_mul_arccos_sub_one]
  have hsq : μ ^ 2 ≤ (1 - δ) ^ 2 := sq_abs μ ▸ pow_le_pow_left₀ (abs_nonneg μ) hμ 2
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) zero_le_two

scoped grind_pattern two_mul_sqrt_mul_le_norm_exp_two_I_mul_arccos_sub_one =>
  ‖Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) - 1‖, |μ|, δ * (2 - δ)

/-- Simplified two-step chordal gap `2√δ ≤ ‖exp (2 * I * arccos μ) - 1‖` for `|μ| ≤ 1 - δ`. -/
theorem two_mul_sqrt_le_norm_exp_two_I_mul_arccos_sub_one {μ δ : ℝ} (hδ : 0 ≤ δ)
    (hμ : |μ| ≤ 1 - δ) :
    2 * Real.sqrt δ ≤ ‖Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) - 1‖ :=
  (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (le_mul_of_one_le_right hδ (by linarith only [abs_nonneg μ, hμ]))) zero_le_two).trans
    (two_mul_sqrt_mul_le_norm_exp_two_I_mul_arccos_sub_one hμ)

scoped grind_pattern two_mul_sqrt_le_norm_exp_two_I_mul_arccos_sub_one =>
  ‖Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) - 1‖, |μ|, Real.sqrt δ

@[local grind =]
private theorem norm_exp_neg_two_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (-(2 * Complex.I * (θ : ℂ))) - 1‖ =
      ‖Complex.exp (2 * Complex.I * (θ : ℂ)) - 1‖ := by
  rw [two_mul_I_mul_eq, norm_exp_neg_I_mul_sub_one]

/-- Sharp two-step chordal gap for the conjugate eigenphase. -/
theorem two_mul_sqrt_mul_le_norm_exp_neg_two_I_mul_arccos_sub_one {μ δ : ℝ} (hμ : |μ| ≤ 1 - δ) :
    2 * Real.sqrt (δ * (2 - δ)) ≤
      ‖Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ))) - 1‖ := by grind

/-- Simplified two-step chordal gap for the conjugate eigenphase. -/
theorem two_mul_sqrt_le_norm_exp_neg_two_I_mul_arccos_sub_one {μ δ : ℝ} (hδ : 0 ≤ δ)
    (hμ : |μ| ≤ 1 - δ) :
    2 * Real.sqrt δ ≤ ‖Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ))) - 1‖ := by grind

/-- Abstract single-step eigenphase amplification (two-sided gap `|μ| ≤ 1 - δ`). -/
theorem szegedyStep_eigenphase_gap_of_abs_le {μ δ : ℝ} {lam : ℂ} (hδ : 0 ≤ δ) (hμ : |μ| ≤ 1 - δ)
    (hlam : lam = Complex.exp (Complex.I * (Real.arccos μ : ℂ)) ∨
      lam = Complex.exp (-(Complex.I * (Real.arccos μ : ℂ)))) :
    Real.sqrt (2 * δ) ≤ |lam.arg| ∧ |lam.arg| ≤ Real.pi - Real.sqrt (2 * δ) ∧
      Real.sqrt (2 * δ) ≤ ‖lam - 1‖ ∧ Real.sqrt (2 * δ) ≤ ‖lam + 1‖ := by
  have : Real.sqrt (2 * δ) ≤ ‖Complex.exp (Complex.I * (Real.arccos μ : ℂ)) + 1‖ := by
    have habs := abs_le.mp hμ
    rw [norm_exp_I_mul_arccos_add_one (by linarith) (by linarith)]
    exact Real.sqrt_le_sqrt (by linarith)
  grind

/-- Abstract single-step eigenphase amplification (one-sided gap `-1 ≤ μ ≤ 1 - δ`). -/
theorem szegedyStep_eigenphase_gap_of_le {μ δ : ℝ} {lam : ℂ} (hδ : 0 ≤ δ) (hμ_lo : -1 ≤ μ)
    (hμ_hi : μ ≤ 1 - δ)
    (hlam : lam = Complex.exp (Complex.I * (Real.arccos μ : ℂ)) ∨
      lam = Complex.exp (-(Complex.I * (Real.arccos μ : ℂ)))) :
    Real.sqrt (2 * δ) ≤ |lam.arg| ∧ Real.sqrt (2 * δ) ≤ ‖lam - 1‖ := by grind

/-- Abstract two-step walk eigenphase amplification (`|μ| ≤ 1 - δ`). -/
theorem szegedyWalk_eigenphase_gap_of_abs_le {μ δ : ℝ} {lam : ℂ} (hδ : 0 ≤ δ) (hμ : |μ| ≤ 1 - δ)
    (hlam : lam = Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) ∨
      lam = Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ)))) :
    2 * Real.sqrt (2 * δ) ≤ |lam.arg| ∧
      2 * Real.sqrt (δ * (2 - δ)) ≤ ‖lam - 1‖ ∧ 2 * Real.sqrt δ ≤ ‖lam - 1‖ := by grind

/-- Abstract two-step walk eigenphase amplification for `0 ≤ μ ≤ 1 - δ`. -/
theorem szegedyWalk_eigenphase_gap_of_nonneg {μ δ : ℝ} {lam : ℂ} (hδ : 0 ≤ δ) (hμ0 : 0 ≤ μ)
    (hμ_hi : μ ≤ 1 - δ)
    (hlam : lam = Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) ∨
      lam = Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ)))) :
    |lam.arg| = 2 * Real.arccos μ ∧
      2 * Real.sqrt (2 * δ) ≤ |lam.arg| ∧
      2 * Real.sqrt (δ * (2 - δ)) ≤ ‖lam - 1‖ ∧ 2 * Real.sqrt δ ≤ ‖lam - 1‖ := by
  have : Real.arccos μ ≤ Real.pi / 2 := Real.arccos_zero ▸ Real.arccos_le_arccos hμ0
  obtain ⟨harg, hc1, hc2⟩ :=
    szegedyWalk_eigenphase_gap_of_abs_le hδ (by rwa [abs_of_nonneg hμ0]) hlam
  exact ⟨by grind, harg, hc1, hc2⟩

/-- Matching upper bound `arccos (1 - δ) ≤ (π / 2) * √(2δ)` for `δ ∈ [0, 1]`. -/
theorem arccos_one_sub_le_pi_div_two_mul_sqrt {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.arccos (1 - δ) ≤ (Real.pi / 2) * Real.sqrt (2 * δ) := by
  set θ := Real.arccos (1 - δ)
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_half : θ ≤ Real.pi / 2 := Real.arccos_zero ▸ Real.arccos_le_arccos (by linarith)
  have hsin := Real.mul_le_sin (div_nonneg hθ0 zero_le_two) (by linarith [Real.pi_pos])
  have h2 := Real.cos_two_mul' (θ / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos (by linarith) (by linarith)] at h2
  have h2sin : 2 * Real.sin (θ / 2) = Real.sqrt (2 * δ) := by
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hθ0 zero_le_two)
      (by linarith [Real.pi_pos])
    rw [← Real.sqrt_sq (mul_nonneg zero_le_two hnn)]
    congr 1
    linear_combination 2 * (h2 + Real.sin_sq_add_cos_sq (θ / 2))
  have hmul_pi : θ ≤ Real.sin (θ / 2) * Real.pi :=
    (div_le_iff₀ Real.pi_pos).mp
      (by rwa [show (2 / Real.pi) * (θ / 2) = θ / Real.pi by ring] at hsin)
  rw [← h2sin]
  linarith

end Cslib.Quantum
