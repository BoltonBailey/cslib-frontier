/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import CslibFrontier.Foundations.Analysis.Complex.PhragmenLindelofConvexity
import CslibFrontier.Foundations.Analysis.Complex.PhragmenLindelofStrip
import CslibFrontier.Foundations.Analysis.Complex.ReflectRatio
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.RademacherBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.EulerMaclaurin
import CslibFrontier.Foundations.NumberTheory.ZetaFiniteOrder
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rademacher convexity bounds for the Riemann zeta function

Phragmen-Lindelof convexity estimates for `DirichletCharacter.LFunctionTrivChar₁ 1` and
`riemannZeta` on the critical strip `0 ≤ Re s ≤ 1` and surrounding strips
`-η ≤ Re s ≤ 1 + η` (`0 < η ≤ 1 / 2`), derived from
`Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_of_quadratic_exp_growth`,
Rademacher's Gamma-ratio bound
`Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_two_le`, and the
global order-one bound `Cslib.ForMathlib.NumberTheory.zeta_minus_pole_entire_growth`.

## Main results

* `Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_LFunctionTrivChar₁_le_rademacher`
  and `Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_rademacher`
  (`s ≠ 1`): [Rademacher1959], §7, Theorem 4 (case `K = ℚ`) on `-η ≤ s.re ≤ 1 + η`
  (`0 < η ≤ 1 / 2`). Here `DirichletCharacter.LFunctionTrivChar₁ 1` is the entire pole-removed
  function with value `1` at `s = 1`, whereas Lean's raw product `(s - 1) * riemannZeta s`
  evaluates to `0` at `s = 1`.
* `Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_sub_one_mul_riemannZeta_le_rademacher`:
  corollary for Lean's raw product `(s - 1) * riemannZeta s` (`0` at `s = 1`).
* `Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_convex_log`:
  `‖ζ s‖ ≤ 72 * Real.log |s.im| * |s.im| ^ ((1 - s.re) / 2)` on `0 ≤ s.re ≤ 1`, `3 ≤ |s.im|`.
* `Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_of_strip_eps`:
  `‖ζ s‖ ≤ (27 / ε) * |s.im| ^ ((1 - s.re) / 2 + ε / 2)` on `0 ≤ s.re ≤ 1`, `1 ≤ |s.im|` for
  `0 < ε ≤ 1 / 2`.

## References

* [Rademacher1959], §7, Theorem 4 (`K = ℚ`).
-/

public section

open Complex Real

namespace Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity

private lemma norm_riemannZeta_le_real_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs, zeta_eq_tsum_one_div_nat_cpow (by simpa using hs),
    show (∑' n : ℕ, 1 / (n : ℂ) ^ (s.re : ℂ)) = ↑(∑' n : ℕ, 1 / (n : ℝ) ^ s.re) from by
      rw [Complex.ofReal_tsum]
      exact tsum_congr fun n => by
        simp only [one_div, Complex.ofReal_inv, Complex.ofReal_cpow n.cast_nonneg,
          Complex.ofReal_natCast],
    Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => by positivity)]
  exact (norm_tsum_le_tsum_norm ((Complex.summable_one_div_nat_cpow).mpr hs).norm).trans_eq
    (tsum_congr fun n => by simp [Complex.norm_natCast_cpow_of_re_ne_zero n (by linarith)])

private lemma norm_riemannZeta_eq_mul_gamma_ratio {s : ℂ} (hs0 : s ≠ 0) (hs1 : s.re < 1) :
    ‖riemannZeta s‖ =
      ‖riemannZeta (1 - s)‖ * Real.pi ^ (s.re - 1 / 2) *
        ‖Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)‖ := by
  have h1s_re : 0 < (1 - s).re := by simpa using sub_pos.mpr hs1
  have h1s0 : 1 - s ≠ 0 :=
    sub_ne_zero.mpr (ne_of_apply_ne Complex.re (by linarith [Complex.one_re])).symm
  have hcompleted :=
    (eq_div_iff (Complex.Gammaℝ_ne_zero_of_re_pos h1s_re)).mp (riemannZeta_def_of_ne_zero h1s0)
  rw [riemannZeta_def_of_ne_zero hs0, ← completedRiemannZeta_one_sub, ← hcompleted, mul_div_assoc,
    Complex.Gammaℝ_def, Complex.Gammaℝ_def, ← div_mul_div_comm,
    ← Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    show -(1 - s) / 2 - -s / 2 = s - 1 / 2 by ring]
  simp [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, mul_assoc]

private lemma rademacher_left_factor_eq {η Z : ℝ} (hη1 : η < 1) {z : ℂ} (hz : z.re = -η) :
    ((1 + η) / (1 - η)) * ‖(1 : ℂ) + z‖ *
        (Z * Real.pi ^ (z.re - 1 / 2) * ((1 / 2 : ℝ) * ‖(1 : ℂ) + z‖) ^ (1 / 2 - z.re)) =
      (((1 + η) / (1 - η)) * Z * (2 * Real.pi) ^ (-(1 / 2 + η))) * ‖(1 : ℂ) + z‖ ^ (3 / 2 + η) := by
  have hpos : 0 < ‖(1 : ℂ) + z‖ := (by linarith : (0 : ℝ) < -η + 1).trans_le
    (by simpa only [add_comm (1 : ℂ) z, Complex.ofReal_one] using
      Cslib.ForMathlib.Complex.add_re_le_norm_add_ofReal (Q := 1) hz.ge)
  rw [hz, show (-η - 1 / 2 : ℝ) = -(1 / 2 + η) by ring, show 1 / 2 - -η = 1 / 2 + η by ring,
    Real.mul_rpow (by norm_num) hpos.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.inv_rpow (by norm_num), ← one_div,
    show (3 / 2 + η : ℝ) = (1 / 2 + η) + 1 by ring, Real.rpow_add hpos (1 / 2 + η) 1,
    Real.rpow_one]
  ring

private lemma rademacher_convex_rhs_eq {η C Z X : ℝ} (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hX : 0 < X)
    (u : ℝ) :
    (C * Z * (2 * Real.pi) ^ (-(1 / 2 + η))) ^ u * Z ^ (1 - u) *
        X ^ ((3 / 2 + η) * u + 1 * (1 - u)) =
      C ^ u * Z * X * (X / (2 * Real.pi)) ^ ((1 / 2 + η) * u) := by
  have hZ_pow : Z ^ u * Z ^ (1 - u) = Z := by
    rcases hZ.eq_or_lt with rfl | hZpos
    · by_cases hu : u = 0 <;> simp [hu]
    · rw [← Real.rpow_add hZpos, add_sub_cancel, Real.rpow_one]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC hZ,
    ← Real.rpow_mul (by positivity), neg_mul, Real.rpow_neg (by positivity),
    Real.div_rpow hX.le (by positivity),
    show (3 / 2 + η) * u + 1 * (1 - u) = 1 + (1 / 2 + η) * u by ring,
    Real.rpow_add hX, Real.rpow_one]
  have hpi : (2 * Real.pi) ^ ((1 / 2 + η) * u) ≠ 0 := by positivity
  field_simp [hpi]
  rw [mul_assoc (C ^ u), hZ_pow]

private lemma LFunctionTrivChar₁_quadratic_exp_growth {η : ℝ} (hη1 : η ≤ 1 / 2) :
    ∃ M B₀ : ℝ, ∀ z : ℂ, -η < z.re ∧ z.re < 1 + η →
      ‖DirichletCharacter.LFunctionTrivChar₁ 1 z‖ ≤ M * Real.exp (B₀ * (1 + |z.im|) ^ 2) := by
  obtain ⟨C, hC, hC_bd⟩ :=
    Cslib.ForMathlib.NumberTheory.zeta_minus_pole_entire_growth 1 zero_lt_one
  refine ⟨1, 9 * C, fun z hz => ?_⟩
  have hpow : (1 + ‖z‖) ^ (1 + (1 : ℝ)) ≤ 9 * (1 + |z.im|) ^ 2 := by
    rw [show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hre : |z.re| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    nlinarith [Complex.norm_le_abs_re_add_abs_im z, abs_nonneg z.im, norm_nonneg z]
  simpa [one_mul] using (hC_bd z).trans
    (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by ring)))

/-- **Rademacher's convexity bound for `DirichletCharacter.LFunctionTrivChar₁ 1`**
([Rademacher1959], §7, Theorem 4, case `K = ℚ`): for `0 < η ≤ 1 / 2` and `-η ≤ s.re ≤ 1 + η`,
`‖LFunctionTrivChar₁ 1 s‖ ≤ ((1 + η) / (1 - η)) ^ u * ‖ζ (1 + η)‖ * ‖1 + s‖ *`
`(‖1 + s‖ / (2 * π)) ^ ((1 + η - s.re) / 2)`, where `u = (1 + η - s.re) / (1 + 2 * η)`.
Here `LFunctionTrivChar₁ 1` is the entire pole-removed product coinciding with `(s - 1) * ζ s`
for `s ≠ 1` and taking the analytic limit `1` at `s = 1`. -/
theorem norm_LFunctionTrivChar₁_le_rademacher {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {s : ℂ} (hlo : -η ≤ s.re) (hhi : s.re ≤ 1 + η) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 s‖ ≤
      ((1 + η) / (1 - η)) ^ ((1 + η - s.re) / (1 + 2 * η)) *
        ‖riemannZeta (1 + ↑η)‖ * ‖(1 : ℂ) + s‖ *
        (‖(1 : ℂ) + s‖ / (2 * Real.pi)) ^ ((1 + η - s.re) / 2) := by
  let A : ℝ := ((1 + η) / (1 - η)) * ‖riemannZeta (1 + ↑η)‖ * (2 * Real.pi) ^ (-(1 / 2 + η))
  have hleft : ∀ z : ℂ, z.re = -η →
      ‖DirichletCharacter.LFunctionTrivChar₁ 1 z‖ ≤
        A * ‖(1 : ℂ) + z‖ ^ (3 / 2 + η) := fun z hz => by
    have hz1 : z ≠ 1 := ne_of_apply_ne Complex.re fun h => by linarith [Complex.one_re]
    have hz0 : z ≠ 0 := ne_of_apply_ne Complex.re fun h => by linarith [Complex.zero_re]
    have hsub : ‖z - 1‖ ≤ ((1 + η) / (1 - η)) * ‖(1 : ℂ) + z‖ := by
      simpa only [Complex.ofReal_one, neg_add_cancel, Complex.ofReal_zero, zero_sub,
        ← sub_eq_add_neg, norm_sub_rev] using
        Cslib.ForMathlib.Complex.norm_add_reflect_le_ratio
          (a := -η) (b := η) (Q := 1) (by linarith) (by linarith) hz.ge
    have hz_zeta : ‖riemannZeta (1 - z)‖ ≤ ‖riemannZeta (1 + ↑η)‖ := by
      simpa [show (1 - z).re = 1 + η by simp [hz]] using
        norm_riemannZeta_le_real_of_one_lt_re (s := 1 - z) (by simp [hz]; linarith)
    have hgam := Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_two_le
      (Q := 0) (s := z) le_rfl (by linarith) (by linarith)
    simp only [zero_add, Complex.ofReal_zero] at hgam
    rw [Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one hz1, norm_mul,
      norm_riemannZeta_eq_mul_gamma_ratio hz0 (by linarith)]
    exact (mul_le_mul hsub (mul_le_mul (mul_le_mul_of_nonneg_right hz_zeta (by positivity))
      hgam (norm_nonneg _) (by positivity)) (by positivity)
      (mul_nonneg (div_nonneg (by linarith) (by linarith)) (norm_nonneg _))).trans_eq
      (rademacher_left_factor_eq (by linarith) hz)
  have hright : ∀ z : ℂ, z.re = 1 + η →
      ‖DirichletCharacter.LFunctionTrivChar₁ 1 z‖ ≤
        ‖riemannZeta (1 + ↑η)‖ * ‖(1 : ℂ) + z‖ ^ (1 : ℝ) := fun z hz => by
    have hz1 : z ≠ 1 := ne_of_apply_ne Complex.re fun h => by linarith [Complex.one_re]
    have hsub : ‖z - 1‖ ≤ ‖(1 : ℂ) + z‖ := by
      simpa only [add_zero, Complex.ofReal_zero, zero_sub, Complex.ofReal_one, div_self one_ne_zero,
        one_mul, ← sub_eq_add_neg, norm_sub_rev] using
        Cslib.ForMathlib.Complex.norm_add_reflect_le_ratio
          (a := 0) (b := 0) (Q := 1) le_rfl (by norm_num) (by linarith)
    rw [Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one hz1, norm_mul,
      Real.rpow_one]
    exact (mul_le_mul hsub (by simpa only [hz, Complex.ofReal_add, Complex.ofReal_one] using
      norm_riemannZeta_le_real_of_one_lt_re (by linarith : 1 < z.re))
      (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hmain :=
    Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_of_quadratic_exp_growth
    (a := -η) (b := 1 + η) (Q := 1) (α := 3 / 2 + η) (β := 1) (A := A)
    (B := ‖riemannZeta (1 + ↑η)‖) (by linarith) (by linarith) (by linarith)
    ⟨(DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableOn,
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous.continuousOn⟩
    (LFunctionTrivChar₁_quadratic_exp_growth hη1) hleft hright s hlo hhi
  have hpos : 0 < ‖(1 : ℂ) + s‖ := (by linarith : (0 : ℝ) < -η + 1).trans_le
    (by simpa only [add_comm (1 : ℂ) s, Complex.ofReal_one] using
      Cslib.ForMathlib.Complex.add_re_le_norm_add_ofReal (Q := 1) hlo)
  have hden : (1 + 2 * η : ℝ) ≠ 0 := by linarith
  rw [show 1 + η - -η = 1 + 2 * η by ring, show (s.re - -η) / (1 + 2 * η) =
      1 - (1 + η - s.re) / (1 + 2 * η) by field_simp; ring] at hmain
  exact hmain.trans_eq ((rademacher_convex_rhs_eq (div_nonneg (by linarith) (by linarith))
    (norm_nonneg _) hpos ((1 + η - s.re) / (1 + 2 * η))).trans (by congr 2; field_simp [hden]))

/-- **Corollary: Rademacher's convexity bound for Lean's raw product `(s - 1) * ζ s`**
([Rademacher1959], §7, Theorem 4, case `K = ℚ`): for `0 < η ≤ 1 / 2` and `-η ≤ s.re ≤ 1 + η`,
`‖(s - 1) * ζ s‖ ≤ ((1 + η) / (1 - η)) ^ u * ‖ζ (1 + η)‖ * ‖1 + s‖ *`
`(‖1 + s‖ / (2 * π)) ^ ((1 + η - s.re) / 2)`, where `u = (1 + η - s.re) / (1 + 2 * η)`.
Note that `(s - 1) * ζ s` agrees with the entire function `LFunctionTrivChar₁ 1` for `s ≠ 1`,
while evaluating to `0` at `s = 1` in Lean rather than the analytic value `1`. -/
theorem norm_sub_one_mul_riemannZeta_le_rademacher {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {s : ℂ} (hlo : -η ≤ s.re) (hhi : s.re ≤ 1 + η) :
    ‖(s - 1) * riemannZeta s‖ ≤
      ((1 + η) / (1 - η)) ^ ((1 + η - s.re) / (1 + 2 * η)) *
        ‖riemannZeta (1 + ↑η)‖ * ‖(1 : ℂ) + s‖ *
        (‖(1 : ℂ) + s‖ / (2 * Real.pi)) ^ ((1 + η - s.re) / 2) := by
  rcases eq_or_ne s 1 with rfl | hs1
  · have h1η : 0 < 1 - η := by linarith
    simp only [sub_self, zero_mul, norm_zero]
    positivity
  · rw [← Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one hs1]
    exact norm_LFunctionTrivChar₁_le_rademacher hη0 hη1 hlo hhi

/-- **Rademacher's convexity bound for `ζ s`** ([Rademacher1959], §7, Theorem 4, case `K = ℚ`):
for `0 < η ≤ 1 / 2`, `-η ≤ s.re ≤ 1 + η`, and `s ≠ 1` (excluding the pole at `s = 1`),
`‖ζ s‖ ≤ ((1 + η) / (1 - η)) ^ u * ‖ζ (1 + η)‖ * (‖1 + s‖ / ‖s - 1‖) *
(‖1 + s‖ / (2 * π)) ^ ((1 + η - s.re) / 2)`, where `u = (1 + η - s.re) / (1 + 2 * η)`. -/
theorem norm_riemannZeta_le_rademacher {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {s : ℂ} (hlo : -η ≤ s.re) (hhi : s.re ≤ 1 + η) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤
      ((1 + η) / (1 - η)) ^ ((1 + η - s.re) / (1 + 2 * η)) *
        ‖riemannZeta (1 + ↑η)‖ * (‖(1 : ℂ) + s‖ / ‖s - 1‖) *
        (‖(1 : ℂ) + s‖ / (2 * Real.pi)) ^ ((1 + η - s.re) / 2) := by
  have hpos : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
  have hmul := norm_sub_one_mul_riemannZeta_le_rademacher hη0 hη1 hlo hhi
  rw [norm_mul, ← le_div_iff₀' hpos] at hmul
  exact hmul.trans_eq (by ring)

private lemma rademacher_strip_le_of_im_mul {η : ℝ} (c : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hc0 : 0 ≤ c) (hcpi : c ≤ 2 * Real.pi) {s : ℂ} (hlo : 0 ≤ s.re) (hhi : s.re ≤ 1)
    (ht : 1 ≤ |s.im|) (hc2 : 2 + |s.im| ≤ c * |s.im|) :
    ‖riemannZeta s‖ ≤ 3 * c * ‖riemannZeta (1 + ↑η)‖ * |s.im| ^ ((1 + η - s.re) / 2) := by
  have hs1 : s ≠ 1 := fun h => by simp [h] at ht; linarith
  have h1s : ‖(1 : ℂ) + s‖ ≤ c * |s.im| := by
    have hre : |1 + s.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc ‖(1 : ℂ) + s‖ ≤ |((1 : ℂ) + s).re| + |((1 : ℂ) + s).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |1 + s.re| + |s.im| := by simp
      _ ≤ c * |s.im| := by linarith
  have hrad := norm_riemannZeta_le_rademacher hη0 hη1 (by linarith) (by linarith) hs1
  let u : ℝ := (1 + η - s.re) / (1 + 2 * η)
  have h1 : ((1 + η) / (1 - η)) ^ u ≤ 3 :=
    (Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith))
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
      (div_nonneg (by linarith) (by linarith))).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((div_le_one (by linarith)).mpr (by linarith))).trans_eq (Real.rpow_one 3))
  have h3 : ‖(1 : ℂ) + s‖ / ‖s - 1‖ ≤ c := by
    have hden : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
    rw [div_le_iff₀ (lt_of_lt_of_le (by linarith) hden)]
    exact h1s.trans (by gcongr)
  have h4 : (‖(1 : ℂ) + s‖ / (2 * Real.pi)) ^ ((1 + η - s.re) / 2) ≤
      |s.im| ^ ((1 + η - s.re) / 2) :=
    Real.rpow_le_rpow (by positivity) ((div_le_div_of_nonneg_right h1s (by positivity)).trans
      (by rw [div_le_iff₀ (by positivity)]; nlinarith)) (by linarith)
  calc ‖riemannZeta s‖
      ≤ ((1 + η) / (1 - η)) ^ u * ‖riemannZeta (1 + ↑η)‖ * (‖(1 : ℂ) + s‖ / ‖s - 1‖) *
          (‖(1 : ℂ) + s‖ / (2 * Real.pi)) ^ ((1 + η - s.re) / 2) := hrad
    _ ≤ 3 * ‖riemannZeta (1 + ↑η)‖ * c * |s.im| ^ ((1 + η - s.re) / 2) := by gcongr
    _ = _ := by ring

/-- Critical-strip logarithmic convexity bound for `riemannZeta` (choice `η = 1 / (2 * log |s.im|)`
in `norm_riemannZeta_le_rademacher`): for `0 ≤ s.re ≤ 1` and `3 ≤ |s.im|`,
`‖ζ s‖ ≤ 72 * Real.log |s.im| * |s.im| ^ ((1 - s.re) / 2)`. -/
theorem norm_riemannZeta_le_convex_log {s : ℂ} (hlo : 0 ≤ s.re) (hhi : s.re ≤ 1)
    (ht : 3 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 72 * Real.log |s.im| * |s.im| ^ ((1 - s.re) / 2) := by
  let η : ℝ := 1 / (2 * Real.log |s.im|)
  have hlog1 : 1 < Real.log |s.im| := Cslib.ForMathlib.Real.one_lt_log_of_three_le ht
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by
    dsimp [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hstrip := rademacher_strip_le_of_im_mul 2 hη0 hη1 (by norm_num)
    (by linarith [Real.pi_gt_three]) hlo hhi (by linarith) (by linarith)
  have h2 : ‖riemannZeta (1 + ↑η)‖ ≤ 6 * Real.log |s.im| :=
    (Cslib.NumberTheory.DeLaValleePoussinPNT.norm_riemannZeta_one_add_le
      hη0 (by linarith : η ≤ 1)).trans_eq (by
        dsimp [η]
        field_simp
        ring)
  have hexp_exp : |s.im| ^ η ≤ 2 := by
    rw [Real.rpow_def_of_pos (by linarith),
      show Real.log |s.im| * η = 1 / 2 by
        dsimp [η]
        field_simp]
    have hmul : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_d9]
  have hrpow : |s.im| ^ ((1 + η - s.re) / 2) ≤ 2 * |s.im| ^ ((1 - s.re) / 2) := by
    calc |s.im| ^ ((1 + η - s.re) / 2) ≤ |s.im| ^ ((1 - s.re) / 2 + η) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = |s.im| ^ ((1 - s.re) / 2) * |s.im| ^ η := Real.rpow_add (by linarith) _ _
      _ ≤ 2 * |s.im| ^ ((1 - s.re) / 2) := by
          nlinarith [Real.rpow_nonneg (abs_nonneg s.im) ((1 - s.re) / 2)]
  calc ‖riemannZeta s‖ ≤ 3 * 2 * ‖riemannZeta (1 + ↑η)‖ * |s.im| ^ ((1 + η - s.re) / 2) := hstrip
    _ ≤ 3 * 2 * (6 * Real.log |s.im|) * (2 * |s.im| ^ ((1 - s.re) / 2)) := by gcongr
    _ = 72 * Real.log |s.im| * |s.im| ^ ((1 - s.re) / 2) := by ring

/-- Fixed-`ε` critical-strip convexity bound for `riemannZeta`: for `0 < ε ≤ 1 / 2`,
`0 ≤ s.re ≤ 1`, and `1 ≤ |s.im|`,
`‖ζ s‖ ≤ (27 / ε) * |s.im| ^ ((1 - s.re) / 2 + ε / 2)`. -/
theorem norm_riemannZeta_le_of_strip_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {s : ℂ} (hlo : 0 ≤ s.re) (hhi : s.re ≤ 1) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ (27 / ε) * |s.im| ^ ((1 - s.re) / 2 + ε / 2) := by
  have hstrip := rademacher_strip_le_of_im_mul 3 hε0 hε1 (by norm_num)
    (by linarith [Real.pi_gt_three]) hlo hhi ht (by linarith)
  have h2 : ‖riemannZeta (1 + ↑ε)‖ ≤ 3 / ε :=
    Cslib.NumberTheory.DeLaValleePoussinPNT.norm_riemannZeta_one_add_le hε0 (by linarith)
  rw [show (1 + ε - s.re) / 2 = (1 - s.re) / 2 + ε / 2 by ring] at hstrip
  calc ‖riemannZeta s‖
      ≤ 3 * 3 * ‖riemannZeta (1 + ↑ε)‖ * |s.im| ^ ((1 - s.re) / 2 + ε / 2) := hstrip
    _ ≤ 3 * 3 * (3 / ε) * |s.im| ^ ((1 - s.re) / 2 + ε / 2) := by gcongr
    _ = (27 / ε) * |s.im| ^ ((1 - s.re) / 2 + ε / 2) := by ring

end Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity
