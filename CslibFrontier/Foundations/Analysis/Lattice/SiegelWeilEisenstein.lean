/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
public import Mathlib.NumberTheory.ModularForms.QExpansion

import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Eisenstein Fourier Coefficients, Shell Volume Bounds, and the E8 Root System

This module formalizes the classical Eisenstein-series root-shell coefficient formulas associated
with even unimodular lattices of rank `n = 8 * k` (`k ≥ 1`, [Siegel1935]; [Serre1973], Ch. VII),
their exact zeta-ratio and spherical surface-area bounds, disjoint outward spherical shell
thickening, and the concrete `E₈ = D₈⁺` even unimodular root lattice in `ℝ⁸`.

## Main definitions

* `Cslib.ForMathlib.ZLattice.eisensteinCoeff`: the rational Fourier coefficient
  `e_{4k}(m) = -(8 * k / B_{4k}) * σ_{4k - 1}(m)` of the normalized weight-`4k` Eisenstein series.
* `Cslib.ForMathlib.ZLattice.sphereSurfaceArea`: the surface area
  `2 * π^(n/2) / Γ(n/2) * r^(n - 1)` of the `(n - 1)`-sphere of radius `r` in `ℝⁿ`.
* `Cslib.ForMathlib.ZLattice.shellRadius`: the root-shell radius `r_m = √(2 * m)`.
* `Cslib.ForMathlib.ZLattice.e8Lattice`: the `E₈ = D₈⁺` even unimodular lattice in
  `EuclideanSpace ℝ (Fin 8)`.
* `Cslib.ForMathlib.ZLattice.e8IntRoots`, `Cslib.ForMathlib.ZLattice.e8HalfRoots`,
  `Cslib.ForMathlib.ZLattice.e8Roots`: explicit `Finset`s of the `112` integer roots, `128`
  half-integer roots, and `240` total norm-`√2` roots of `e8Lattice`.

## Main results

* `Cslib.ForMathlib.ZLattice.eisensteinCoeff_eq_div_abs`,
  `Cslib.ForMathlib.ZLattice.eisensteinCoeff_eq_qExpansion_coeff`:
  positivity and exact match with Mathlib's `ModularForm.E` q-expansion coefficients.
* `Cslib.ForMathlib.ZLattice.eisensteinCoeff_one_eq`,
  `Cslib.ForMathlib.ZLattice.eisensteinCoeff_two_eq`,
  `Cslib.ForMathlib.ZLattice.eisensteinCoeff_three_eq`,
  `Cslib.ForMathlib.ZLattice.qExpansion_eisenstein_twelve_sub_discriminant_coeff_one`:
  exact rational values `240 * σ₃(m)`, `480 * σ₇(m)`, `(65520 / 691) * σ₁₁(m)`, and vanishing of
  the `q¹`-coefficient of `E₁₂ - (65520 / 691) • Δ`.
* `Cslib.ForMathlib.ZLattice.hasDerivAt_volume_ball`,
  `Cslib.ForMathlib.ZLattice.sphereSurfaceArea_eight_mul`: identifies
  `2 * π^(4k) / (4k - 1)! * r^(8k - 1)` with the radial derivative of ball volume in `ℝ^(8k)`.
* `Cslib.ForMathlib.ZLattice.eisensteinCoeff_le_zeta_ratio_mul`,
  `Cslib.ForMathlib.ZLattice.zeta_ratio_le_three_four`,
  `Cslib.ForMathlib.ZLattice.zeta_three_div_four_lt`,
  `Cslib.ForMathlib.ZLattice.two_mul_zeta_ratio_lt_three`: explicit zeta-ratio upper bound and
  universal monotonicity `ζ(4k - 1) / ζ(4k) ≤ ζ(3) / ζ(4) < 3 / 2`.
* `Cslib.ForMathlib.ZLattice.shellRadius_add_half_inv_lt`,
  `Cslib.ForMathlib.ZLattice.pairwise_disjoint_euclideanShell`,
  `Cslib.ForMathlib.ZLattice.shellWidth_le`,
  `Cslib.ForMathlib.ZLattice.integral_shellRatio_ge`,
  `Cslib.ForMathlib.ZLattice.eisensteinCoeff_lt_three_mul_volume_shell`:
  disjoint outward shell thickening, uniform shell-width bound `1 / (2 * r_m) ≤ 1 / (2 * √2)`,
  and volume comparison `e_{4k}(m) < 3 * vol(shell_m)`.
* `Cslib.ForMathlib.ZLattice.covolume_e8Lattice`, `Cslib.ForMathlib.ZLattice.e8Lattice_inner_int`,
  `Cslib.ForMathlib.ZLattice.e8Lattice_norm_sq_even`, `Cslib.ForMathlib.ZLattice.mem_e8Roots_iff`,
  `Cslib.ForMathlib.ZLattice.card_e8Roots`,
  `Cslib.ForMathlib.ZLattice.card_e8Roots_eq_eisensteinCoeff`: unimodularity, even integrality,
  and exact kissing number `240 = e₄(1)` for `E₈`.

## References

* [Serre1973], Chapter VII (normalized Eisenstein series `E_{2k}` and even unimodular theta
  series; bibliographic metadata verified, internal page/theorem locators not inspected locally).
* [Siegel1935], genus-average representation numbers for positive-definite quadratic forms
  (bibliographic metadata verified, internal theorem/page locators not inspected locally).
-/

public section

open MeasureTheory Module ArithmeticFunction ZLattice
open scoped BigOperators MatrixGroups Nat Real RealInnerProductSpace
open scoped ArithmeticFunction.sigma

namespace Cslib.ForMathlib.ZLattice

/-! ### 1. Normalized Eisenstein Fourier coefficients and exact rational values -/

/-- The `qᵐ`-coefficient `e_{4k}(m) = -(8 * k / B_{4k}) * σ_{4k - 1}(m)` of the normalized
weight-`4k` Eisenstein series `E_{4k}` (`k ≥ 1`, `m ≥ 1`), returning `0` when `k = 0` or `m = 0`. -/
@[expose] def eisensteinCoeff (k m : ℕ) : ℚ :=
  -(8 * (k : ℚ) / bernoulli (4 * k)) * (σ (4 * k - 1) m : ℚ)

private theorem bernoulli_four_mul_real_eq {k : ℕ} (hk : 1 ≤ k) :
    ((bernoulli (4 * k) : ℚ) : ℝ) =
      -((4 * k)! : ℝ) / ((2 : ℝ) ^ (4 * k - 1) * π ^ (4 * k)) *
        ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (4 * k) := by
  have hsum := (hasSum_zeta_nat (by omega : 2 * k ≠ 0)).tsum_eq
  rw [show 2 * (2 * k) = 4 * k by omega, pow_add, pow_one,
    Even.neg_one_pow ⟨k, by omega⟩, one_mul] at hsum
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hfac : ((4 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hsum]
  field_simp

/-- For every `k ≥ 1`, the Bernoulli number `B_{4k}` is strictly negative. -/
theorem bernoulli_four_mul_neg {k : ℕ} (hk : 1 ≤ k) : bernoulli (4 * k) < 0 := by
  have hsum_pos : 0 < ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (4 * k) := by
    have hs : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (4 * k) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    exact hs.tsum_pos (fun n => by positivity) 1 (by norm_num)
  have hneg : ((bernoulli (4 * k) : ℚ) : ℝ) < 0 := by
    rw [bernoulli_four_mul_real_eq hk, neg_div, neg_mul, neg_lt_zero]
    positivity
  exact_mod_cast hneg

/-- Equivalent form `e_{4k}(m) = (8 * k / |B_{4k}|) * σ_{4k - 1}(m)` for `k ≥ 1`. -/
theorem eisensteinCoeff_eq_div_abs {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    eisensteinCoeff k m = (8 * (k : ℚ) / |bernoulli (4 * k)|) * (σ (4 * k - 1) m : ℚ) := by
  have hneg : bernoulli (4 * k) < 0 := bernoulli_four_mul_neg hk
  rw [eisensteinCoeff, abs_of_neg hneg, div_neg]

/-- Positivity of `e_{4k}(m)` for all `k ≥ 1` and `m ≥ 1`. -/
theorem eisensteinCoeff_pos {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    0 < eisensteinCoeff k m := by
  rw [eisensteinCoeff_eq_div_abs hk m]
  have hB : 0 < |bernoulli (4 * k)| := abs_pos.mpr (bernoulli_four_mul_neg hk).ne
  have hs : (0 : ℚ) < σ (4 * k - 1) m := Nat.cast_pos.mpr (sigma_pos _ _ (by omega))
  positivity

private theorem bernoulli_eight : bernoulli 8 = -30⁻¹ := by
  have h := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_three, bernoulli_four, bernoulli_five, bernoulli_six,
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide),
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_succ_self_right,
    show Nat.choose 9 2 = 36 by decide, show Nat.choose 9 4 = 126 by decide,
    show Nat.choose 9 6 = 84 by decide] at h
  norm_num at h
  linarith

private theorem bernoulli_ten : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_three, bernoulli_four, bernoulli_five, bernoulli_six,
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide), bernoulli_eight,
    bernoulli_eq_zero_of_odd (by decide : Odd 9) (by decide),
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_succ_self_right,
    show Nat.choose 11 2 = 55 by decide, show Nat.choose 11 4 = 330 by decide,
    show Nat.choose 11 6 = 462 by decide, show Nat.choose 11 8 = 165 by decide] at h
  norm_num at h
  linarith

private theorem bernoulli_twelve : bernoulli 12 = -691 / 2730 := by
  have h := sum_bernoulli 13
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_three, bernoulli_four, bernoulli_five, bernoulli_six,
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide), bernoulli_eight,
    bernoulli_eq_zero_of_odd (by decide : Odd 9) (by decide), bernoulli_ten,
    bernoulli_eq_zero_of_odd (by decide : Odd 11) (by decide),
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_succ_self_right,
    show Nat.choose 13 2 = 78 by decide, show Nat.choose 13 4 = 715 by decide,
    show Nat.choose 13 6 = 1716 by decide, show Nat.choose 13 8 = 1287 by decide,
    show Nat.choose 13 10 = 286 by decide] at h
  norm_num at h
  linarith

/-- Closed form `e₄(m) = 240 * σ₃(m)` (weight `4`, matching `Θ_{E₈} = E₄`). -/
theorem eisensteinCoeff_one_eq (m : ℕ) : eisensteinCoeff 1 m = 240 * (σ 3 m : ℚ) := by
  simp [eisensteinCoeff, bernoulli_four]
  ring

/-- Closed form `e₈(m) = 480 * σ₇(m)` (weight `8`, matching `Θ_{E₈²} = Θ_{D₁₆⁺} = E₈`). -/
theorem eisensteinCoeff_two_eq (m : ℕ) : eisensteinCoeff 2 m = 480 * (σ 7 m : ℚ) := by
  simp [eisensteinCoeff, bernoulli_eight]
  ring

/-- Closed form `e₁₂(m) = (65520 / 691) * σ₁₁(m)` (weight `12`, matching the Siegel mass average
over the 24 Niemeier lattices). -/
theorem eisensteinCoeff_three_eq (m : ℕ) :
    eisensteinCoeff 3 m = (65520 / 691 : ℚ) * (σ 11 m : ℚ) := by
  simp [eisensteinCoeff, bernoulli_twelve]
  ring

/-- Exact initial shell values for `E₄` (`m = 1, 2, 3`), `E₈` (`m = 1, 2`), and `E₁₂` (`m = 1`). -/
theorem eisensteinCoeff_small_values :
    eisensteinCoeff 1 1 = 240 ∧
      eisensteinCoeff 1 2 = 2160 ∧
      eisensteinCoeff 1 3 = 6720 ∧
      eisensteinCoeff 2 1 = 480 ∧
      eisensteinCoeff 2 2 = 61920 ∧
      eisensteinCoeff 3 1 = 65520 / 691 := by
  have hs12 : σ 3 2 = 9 := by decide
  have hs13 : σ 3 3 = 28 := by decide
  have hs22 : σ 7 2 = 129 := by decide
  simp only [eisensteinCoeff_one_eq, eisensteinCoeff_two_eq, eisensteinCoeff_three_eq, sigma_one,
    hs12, hs13, hs22]
  norm_num

/-- `e_{4k}(m)` agrees with the `m`-th `q`-expansion coefficient of Mathlib's normalized level-`1`
Eisenstein series `ModularForm.E` of weight `4k` for all `k ≥ 1` and `m ≥ 1`. -/
theorem eisensteinCoeff_eq_qExpansion_coeff {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) :
    (eisensteinCoeff k m : ℂ) =
      (UpperHalfPlane.qExpansion 1 (ModularForm.E (by omega : 3 ≤ 4 * k))).coeff m := by
  rw [EisensteinSeries.E_qExpansion_coeff (by omega : 3 ≤ 4 * k) ⟨2 * k, by omega⟩ m,
    ite_eq_right (by omega : m ≠ 0)]
  simp only [eisensteinCoeff]
  push_cast
  ring

/-- The Leech-lattice weight-`12` cusp-adjusted combination `E₁₂ - (65520 / 691) • Δ` has
vanishing `q¹`-coefficient, corresponding to the absence of norm-`√2` roots (vectors of squared
norm `2`) in `Λ₂₄`. -/
theorem qExpansion_eisenstein_twelve_sub_discriminant_coeff_one :
    (UpperHalfPlane.qExpansion 1
      ((ModularForm.E (by omega : 3 ≤ 12) : ModularForm 𝒮ℒ 12) -
        (eisensteinCoeff 3 1 : ℂ) • (CuspForm.discriminant : ModularForm 𝒮ℒ 12))).coeff 1 = 0 := by
  let E12 : ModularForm 𝒮ℒ 12 := ModularForm.E (by omega : 3 ≤ 12)
  let D12 : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
  change (UpperHalfPlane.qExpansion 1 (⇑E12 - ⇑((eisensteinCoeff 3 1 : ℂ) • D12))).coeff 1 = 0
  rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL E12 _,
    show (⇑((eisensteinCoeff 3 1 : ℂ) • D12) : UpperHalfPlane → ℂ) =
      (eisensteinCoeff 3 1 : ℂ) • ⇑D12 from rfl,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL _ D12,
    map_sub, PowerSeries.coeff_smul, smul_eq_mul,
    ← eisensteinCoeff_eq_qExpansion_coeff (k := 3) (by omega) (m := 1) (by omega),
    show (UpperHalfPlane.qExpansion 1 D12).coeff 1 = 1 from
      ModularForm.discriminant_qExpansion_coeff_one, mul_one, sub_self]

/-! ### 2. Euler formula, spherical surface area, and universal zeta-ratio bounds -/

/-- Surface area `(2 * π^(n / 2) / Γ(n / 2)) * r^(n - 1)` of the `(n - 1)`-sphere of radius `r`
in `ℝⁿ` (`0` when `n = 0`). -/
@[expose] noncomputable def sphereSurfaceArea (n : ℕ) (r : ℝ) : ℝ :=
  2 * π ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) * r ^ (n - 1)

/-- Closed-form expression `2 * π^(4k) / (4k - 1)! * r^(8k - 1)` for `sphereSurfaceArea (8 * k) r`
when `k ≥ 1`. -/
theorem sphereSurfaceArea_eight_mul {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    sphereSurfaceArea (8 * k) r =
      2 * π ^ (4 * k) / ((4 * k - 1)! : ℝ) * r ^ (8 * k - 1) := by
  have hhalf : ((8 * k : ℕ) : ℝ) / 2 = (4 * k : ℕ) := by push_cast; ring
  have hgamma : Real.Gamma (((8 * k : ℕ) : ℝ) / 2) = ((4 * k - 1)! : ℝ) := by
    conv_lhs =>
      rw [hhalf, show (4 * k : ℕ) = (4 * k - 1) + 1 by omega, Nat.cast_add, Nat.cast_one,
        Real.Gamma_nat_eq_factorial]
  rw [sphereSurfaceArea, hgamma, hhalf, Real.rpow_natCast]

private theorem volume_real_ball_euclidean {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      (Real.sqrt π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) * r ^ n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [Measure.real_def, EuclideanSpace.volume_ball, Fintype.card_fin]
  ennreal_to_real
  ring

/-- For every `n ≥ 1` and `r > 0`, `sphereSurfaceArea n r` is the radial derivative of the Euclidean
ball volume `volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)`. -/
theorem hasDerivAt_volume_ball {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t))
      (sphereSurfaceArea n r) r := by
  let c : ℝ := Real.sqrt π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)
  have heq : (fun t : ℝ => volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t)) =ᶠ[nhds r]
      fun t : ℝ => c * t ^ n := by
    filter_upwards [eventually_gt_nhds hr] with t ht
    exact volume_real_ball_euclidean hn ht.le
  have hderiv : HasDerivAt (fun t : ℝ => c * t ^ n) (c * (n * r ^ (n - 1))) r :=
    (hasDerivAt_pow n r).const_mul c
  refine (hderiv.congr_of_eventuallyEq heq).congr_deriv ?_
  have hn2 : (n : ℝ) / 2 ≠ 0 := by positivity
  have hsqrt : Real.sqrt π ^ n = π ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    congr 1; ring
  rw [sphereSurfaceArea, ← hsqrt]
  dsimp only [c]
  rw [Real.Gamma_add_one hn2]
  field_simp

private lemma riemannZeta_nat_re_eq_tsum {s : ℕ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ s := by
  have h : riemannZeta (s : ℂ) = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ s : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one hs, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

private lemma riemannZeta_nat_re_pos {s : ℕ} (hs : 1 < s) : 0 < (riemannZeta (s : ℂ)).re := by
  rw [riemannZeta_nat_re_eq_tsum hs]
  exact (Real.summable_one_div_nat_pow.mpr hs).tsum_pos (fun _ => by positivity) 1 (by norm_num)

private lemma one_le_riemannZeta_nat_re {s : ℕ} (hs : 1 < s) : 1 ≤ (riemannZeta (s : ℂ)).re := by
  rw [riemannZeta_nat_re_eq_tsum hs]
  simpa using (Real.summable_one_div_nat_pow.mpr hs).sum_le_tsum ({1} : Finset ℕ)
    (fun _ _ => by positivity)

/-- Euler's formula `|B_{4k}| = (2 * (4k)! / (2 * π)^{4k}) * Re(ζ(4k))` for `k ≥ 1`. -/
theorem abs_bernoulli_four_mul {k : ℕ} (hk : 1 ≤ k) :
    |((bernoulli (4 * k) : ℚ) : ℝ)| =
      2 * ((4 * k)! : ℝ) / (2 * π) ^ (4 * k) * (riemannZeta ((4 * k : ℕ) : ℂ)).re := by
  have hneg : ((bernoulli (4 * k) : ℚ) : ℝ) < 0 := by exact_mod_cast bernoulli_four_mul_neg hk
  rw [abs_of_neg hneg, bernoulli_four_mul_real_eq hk, riemannZeta_nat_re_eq_tsum (by omega)]
  have hpow : (2 : ℝ) ^ (4 * k) = 2 * (2 : ℝ) ^ (4 * k - 1) := by
    conv_lhs => rw [show 4 * k = (4 * k - 1) + 1 by omega, pow_succ']
  rw [mul_pow, hpow]
  field_simp

/-- Divisor-sum bound `σ_{w - 1}(m) ≤ Re(ζ(w - 1)) * m^{w - 1}` for `w ≥ 3`. -/
theorem sigma_le_riemannZeta_mul_pow {w : ℕ} (hw : 3 ≤ w) (m : ℕ) :
    (σ (w - 1) m : ℝ) ≤ (riemannZeta ((w - 1 : ℕ) : ℂ)).re * (m : ℝ) ^ (w - 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [zero_pow (by omega : w - 1 ≠ 0)]
  rw [sigma_eq_sum_div, Nat.cast_sum]
  have hsum_eq :
      (∑ d ∈ m.divisors, (((m / d) ^ (w - 1) : ℕ) : ℝ)) =
        (m : ℝ) ^ (w - 1) * ∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ) ^ (w - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.cast_pow, Nat.cast_div (Nat.dvd_of_mem_divisors hd)
      (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'), div_pow]
    ring
  have hdiv_le :
      (∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ) ^ (w - 1)) ≤ (riemannZeta ((w - 1 : ℕ) : ℂ)).re := by
    rw [riemannZeta_nat_re_eq_tsum (by omega)]
    exact (Real.summable_one_div_nat_pow.mpr (by omega)).sum_le_tsum m.divisors
      (fun _ _ => by positivity)
  rw [hsum_eq, mul_comm]
  gcongr

/-- Exact explicit upper bound on `e_{4k}(m)` via the zeta ratio and `(8k - 1)`-sphere factor
`2 * π^(4k) / (4k - 1)! * (√(2m))^(8k - 2)` for all `k ≥ 1` and `m : ℕ`. -/
theorem eisensteinCoeff_le_zeta_ratio_mul {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (eisensteinCoeff k m : ℝ) ≤
      (riemannZeta ((4 * k - 1 : ℕ) : ℂ)).re / (riemannZeta ((4 * k : ℕ) : ℂ)).re *
        (2 * π ^ (4 * k) / ((4 * k - 1)! : ℝ) * (Real.sqrt (2 * m)) ^ (8 * k - 2)) := by
  have hz_pos : 0 < (riemannZeta ((4 * k : ℕ) : ℂ)).re := riemannZeta_nat_re_pos (by omega)
  have hsig := sigma_le_riemannZeta_mul_pow (w := 4 * k) (by omega) m
  have hsqrt : (Real.sqrt (2 * m)) ^ (8 * k - 2) = (2 * (m : ℝ)) ^ (4 * k - 1) := by
    rw [show 8 * k - 2 = 2 * (4 * k - 1) by omega, pow_mul, Real.sq_sqrt (by positivity)]
  have hfac : ((4 * k)! : ℝ) = (4 * k : ℝ) * ((4 * k - 1)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : 4 * k ≠ 0)).symm
  have hpow2 : (2 * π) ^ (4 * k) = 2 * (2 : ℝ) ^ (4 * k - 1) * π ^ (4 * k) := by
    rw [mul_pow, show (2 : ℝ) ^ (4 * k) = 2 * (2 : ℝ) ^ (4 * k - 1) by
      conv_lhs => rw [show 4 * k = (4 * k - 1) + 1 by omega, pow_succ']]
  have hpre :
      (8 * (k : ℝ) / |((bernoulli (4 * k) : ℚ) : ℝ)|) *
          ((riemannZeta ((4 * k - 1 : ℕ) : ℂ)).re * (m : ℝ) ^ (4 * k - 1)) =
        (riemannZeta ((4 * k - 1 : ℕ) : ℂ)).re / (riemannZeta ((4 * k : ℕ) : ℂ)).re *
          (2 * π ^ (4 * k) / ((4 * k - 1)! : ℝ) * (Real.sqrt (2 * m)) ^ (8 * k - 2)) := by
    rw [abs_bernoulli_four_mul hk, hfac, hpow2, hsqrt, mul_pow]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac0 : ((4 * k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring
  rw [← hpre, show (eisensteinCoeff k m : ℝ) =
      (8 * (k : ℝ) / |((bernoulli (4 * k) : ℚ) : ℝ)|) * (σ (4 * k - 1) m : ℝ) by
    exact_mod_cast eisensteinCoeff_eq_div_abs hk m]
  gcongr

/-- Sphere-area formulation of `eisensteinCoeff_le_zeta_ratio_mul` for `k ≥ 1` and `m ≥ 1`. -/
theorem eisensteinCoeff_le_zeta_ratio_mul_sphereSurfaceArea {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (eisensteinCoeff k m : ℝ) ≤
      (riemannZeta ((4 * k - 1 : ℕ) : ℂ)).re / (riemannZeta ((4 * k : ℕ) : ℂ)).re *
        (sphereSurfaceArea (8 * k) (Real.sqrt (2 * m)) / Real.sqrt (2 * m)) := by
  have hr0 : Real.sqrt (2 * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine (eisensteinCoeff_le_zeta_ratio_mul hk m).trans_eq ?_
  rw [sphereSurfaceArea_eight_mul hk, show 8 * k - 1 = (8 * k - 2) + 1 by omega, pow_succ]
  congr 1
  field_simp

private lemma riemannZeta_three_re_eq_tsum :
    (riemannZeta 3).re = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 := by
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, riemannZeta_nat_re_eq_tsum (by decide)]

private lemma tsum_one_div_pow_eq_one_add {s : ℕ} (hs : 1 < s) :
    (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ s) = 1 + ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ s := by
  have hsumm : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ s :=
    Real.summable_one_div_nat_pow.mpr hs
  have h0 := hsumm.tsum_eq_zero_add
  have h1 := ((summable_nat_add_iff 1).mpr hsumm).tsum_eq_zero_add
  have hs0 : s ≠ 0 := by omega
  have hz0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ s = 0 := by simp [hs0]
  have hz1 : (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ s = 1 := by simp
  rw [h0, hz0, zero_add, h1, hz1]

private lemma riemannZeta_three_re_le : (riemannZeta 3).re ≤ 5 / 4 := by
  let g : ℕ → ℝ := fun n => 1 / (2 * ((n : ℝ) + 1) * (n + 2))
  have hterm (n : ℕ) : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 3 ≤ g n - g (n + 1) := by
    have hp1 : (0 : ℝ) < n + 1 := by positivity
    have hp2 : (0 : ℝ) < n + 2 := by positivity
    have hp3 : (0 : ℝ) < n + 3 := by positivity
    have hdiff : g n - g (n + 1) = 1 / (((n : ℝ) + 1) * (n + 2) * (n + 3)) := by
      dsimp [g]; push_cast; field_simp; ring
    have hprod : ((n : ℝ) + 1) * (n + 2) * (n + 3) ≤ ((n + 2 : ℕ) : ℝ) ^ 3 := by
      cast_linarith [show (0 : ℝ) ≤ n + 2 by positivity,
        show ((n : ℝ) + 1) * (n + 2) * (n + 3) = (n + 2) ^ 3 - (n + 2) by ring]
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) hprod
  have htail : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 3 ≤ 1 / 4 := by
    refine ((summable_nat_add_iff 2).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))).tsum_le_of_sum_le fun s => ?_
    obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
    calc ∑ n ∈ s, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 3
        ≤ ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => by positivity
      _ ≤ ∑ n ∈ Finset.range N, (g n - g (n + 1)) := Finset.sum_le_sum fun n _ => hterm n
      _ = g 0 - g N := Finset.sum_range_sub' g N
      _ ≤ 1 / 4 := by
          have hg : 0 ≤ g N := by dsimp [g]; positivity
          dsimp [g] at hg ⊢; linarith
  rw [riemannZeta_three_re_eq_tsum, tsum_one_div_pow_eq_one_add (by decide)]
  linarith

/-- Strict bound `Re(ζ(3)) / Re(ζ(4)) < 3 / 2`. -/
theorem zeta_three_div_four_lt :
    (riemannZeta 3).re / (riemannZeta 4).re < 3 / 2 := by
  have h4 : (riemannZeta 4).re = π ^ 4 / 90 := by
    rw [riemannZeta_four]
    norm_cast
  have h4_gt : (9 : ℝ) / 10 < (riemannZeta 4).re := by
    rw [h4]
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have hpow : (3 : ℝ) ^ 4 < π ^ 4 := by gcongr
    linarith
  have h3_le : (riemannZeta 3).re ≤ 5 / 4 := riemannZeta_three_re_le
  have h4_pos : 0 < (riemannZeta 4).re := by linarith
  rw [div_lt_iff₀ h4_pos]
  linarith

/-- Universal monotonicity bound `Re(ζ(4k - 1)) / Re(ζ(4k)) ≤ Re(ζ(3)) / Re(ζ(4))`
for all `k ≥ 1`. -/
theorem zeta_ratio_le_three_four {k : ℕ} (hk : 1 ≤ k) :
    (riemannZeta ((4 * k - 1 : ℕ) : ℂ)).re / (riemannZeta ((4 * k : ℕ) : ℂ)).re ≤
      (riemannZeta 3).re / (riemannZeta 4).re := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · norm_num
  have h4k_ge : 1 ≤ (riemannZeta ((4 * k : ℕ) : ℂ)).re := one_le_riemannZeta_nat_re (by omega)
  have htail_le : (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (4 * k - 1)) ≤
      (1 / 16 : ℝ) * ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 3 := by
    rw [← tsum_mul_left]
    refine ((summable_nat_add_iff 2).mpr
        (Real.summable_one_div_nat_pow.mpr (by omega))).tsum_le_tsum (fun n => ?_)
      (((summable_nat_add_iff 2).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide))).mul_left _)
    have hn2 : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hpow : (16 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 3 ≤ ((n + 2 : ℕ) : ℝ) ^ (4 * k - 1) := by
      calc (16 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 3
          = (2 : ℝ) ^ 4 * ((n + 2 : ℕ) : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ (4 * k - 4) * ((n + 2 : ℕ) : ℝ) ^ 3 := by
            gcongr
            · norm_num
            · omega
        _ ≤ ((n + 2 : ℕ) : ℝ) ^ (4 * k - 4) * ((n + 2 : ℕ) : ℝ) ^ 3 := by gcongr
        _ = ((n + 2 : ℕ) : ℝ) ^ (4 * k - 1) := by
            rw [← pow_add, show 4 * k - 4 + 3 = 4 * k - 1 by omega]
    simpa [div_eq_mul_inv, mul_comm, mul_assoc] using
      one_div_le_one_div_of_le (by positivity) hpow
  have htail3 : (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 3) ≤ 1 / 4 := by
    have hz3 := riemannZeta_three_re_le
    rw [riemannZeta_three_re_eq_tsum, tsum_one_div_pow_eq_one_add (by decide)] at hz3
    linarith
  have h4km1_le : (riemannZeta ((4 * k - 1 : ℕ) : ℂ)).re ≤ 65 / 64 := by
    rw [riemannZeta_nat_re_eq_tsum (by omega), tsum_one_div_pow_eq_one_add (by omega)]
    linarith
  have hz3_lb : (9 : ℝ) / 8 ≤ (riemannZeta 3).re := by
    rw [riemannZeta_three_re_eq_tsum]
    have h12 : ({1, 2} : Finset ℕ).sum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) ≤
        ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 :=
      (Real.summable_one_div_nat_pow.mpr (by decide)).sum_le_tsum {1, 2} fun _ _ => by positivity
    linarith [show ({1, 2} : Finset ℕ).sum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) = 9 / 8 by norm_num]
  have hz4_ub : (riemannZeta 4).re < (63 / 20 : ℝ) ^ 4 / 90 := by
    have h4 : (riemannZeta 4).re = π ^ 4 / 90 := by rw [riemannZeta_four]; norm_cast
    have hpi : π < 63 / 20 := by linarith [Real.pi_lt_d2]
    rw [h4]; gcongr
  have hz4_pos : 0 < (riemannZeta 4).re := by
    rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num]
    exact riemannZeta_nat_re_pos (by decide)
  have hlhs : (riemannZeta ((4 * k - 1 : ℕ) : ℂ)).re /
      (riemannZeta ((4 * k : ℕ) : ℂ)).re ≤ 65 / 64 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hrhs : (65 : ℝ) / 64 ≤ (riemannZeta 3).re / (riemannZeta 4).re := by
    rw [le_div_iff₀ hz4_pos]
    have hmul : (65 : ℝ) / 64 * (riemannZeta 4).re < (65 : ℝ) / 64 * ((63 / 20 : ℝ) ^ 4 / 90) := by
      gcongr
    linarith [show (65 : ℝ) / 64 * ((63 / 20 : ℝ) ^ 4 / 90) < 9 / 8 by norm_num]
  exact hlhs.trans hrhs

/-- Strict factor bound `2 * Re(ζ(4k - 1)) / Re(ζ(4k)) < 3` for all `k ≥ 1`. -/
theorem two_mul_zeta_ratio_lt_three {k : ℕ} (hk : 1 ≤ k) :
    2 * ((riemannZeta ((4 * k - 1 : ℕ) : ℂ)).re / (riemannZeta ((4 * k : ℕ) : ℂ)).re) < 3 := by
  linarith [zeta_ratio_le_three_four hk, zeta_three_div_four_lt]

/-! ### 3. Disjoint outward shell thickening and volume bound -/

/-- The `m`-th root-shell radius `r_m = √(2 * m)`. -/
@[expose] noncomputable def shellRadius (m : ℕ) : ℝ := Real.sqrt (2 * m)

/-- Outward shell separation `r_m + 1 / (2 * r_m) < r_{m + 1}` for all `m ≥ 1`. -/
theorem shellRadius_add_half_inv_lt {m : ℕ} (hm : 1 ≤ m) :
    shellRadius m + 1 / (2 * shellRadius m) < shellRadius (m + 1) := by
  have hr : 0 < shellRadius m := Real.sqrt_pos.mpr (by positivity)
  have hr1 : 0 < shellRadius (m + 1) := Real.sqrt_pos.mpr (by positivity)
  refine lt_of_pow_lt_pow_left₀ 2 hr1.le ?_
  have hsq1 : shellRadius m ^ 2 = 2 * (m : ℝ) := Real.sq_sqrt (by positivity)
  have hsq2 : shellRadius (m + 1) ^ 2 = 2 * ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hrecip : 1 / (4 * shellRadius m ^ 2) < 1 := by
    rw [hsq1, div_lt_one (by positivity)]
    linarith
  calc (shellRadius m + 1 / (2 * shellRadius m)) ^ 2
      = shellRadius m ^ 2 + 1 + 1 / (4 * shellRadius m ^ 2) := by
        field_simp
        ring
    _ < 2 * (m : ℝ) + 1 + 1 := by linarith [hsq1, hrecip]
    _ = shellRadius (m + 1) ^ 2 := by rw [hsq2]; push_cast; ring

/-- The outward thickened radial intervals `[r_m, r_m + 1 / (2 * r_m))` (`m ≥ 1`) are pairwise
disjoint. -/
theorem pairwise_disjoint_shellIco :
    (Set.Ici (1 : ℕ)).PairwiseDisjoint
      (fun m => Set.Ico (shellRadius m) (shellRadius m + 1 / (2 * shellRadius m))) := by
  have hle_of_lt : ∀ {i j : ℕ}, 1 ≤ i → i < j →
      shellRadius i + 1 / (2 * shellRadius i) ≤ shellRadius j := by
    intro i j hi hij
    have h1 := (shellRadius_add_half_inv_lt hi).le
    have h2 : shellRadius (i + 1) ≤ shellRadius j :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 2 * (i + 1) ≤ 2 * j))
    exact h1.trans h2
  intro i hi j hj hij
  refine Set.disjoint_left.mpr fun x hxi hxj => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · linarith [hxi.2, hxj.1, hle_of_lt hi h]
  · linarith [hxj.2, hxi.1, hle_of_lt hj h]

/-- The outward thickened Euclidean shells `{x : ℝⁿ | ‖x‖ ∈ [r_m, r_m + 1 / (2 * r_m))}`
(`m ≥ 1`) are pairwise disjoint. -/
theorem pairwise_disjoint_euclideanShell (n : ℕ) :
    (Set.Ici (1 : ℕ)).PairwiseDisjoint
      (fun m => {x : EuclideanSpace ℝ (Fin n) |
        ‖x‖ ∈ Set.Ico (shellRadius m) (shellRadius m + 1 / (2 * shellRadius m))}) :=
  fun _i hi _j hj hij => Set.disjoint_left.mpr fun _x hxi hxj =>
    Set.disjoint_left.mp (pairwise_disjoint_shellIco hi hj hij) hxi hxj

/-- Uniform shell-width bound `1 / (2 * r_m) ≤ 1 / (2 * √2)` for all `m ≥ 1`. -/
theorem shellWidth_le {m : ℕ} (hm : 1 ≤ m) :
    1 / (2 * shellRadius m) ≤ 1 / (2 * Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ≤ shellRadius m :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 2 ≤ 2 * m))
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Radial-factor integral lower bound
`1 / (2 * r_m) ≤ ∫ r in r_m..(r_m + 1 / (2 * r_m)), (r / r_m)^(n - 1)` for all `n` and `m ≥ 1`. -/
theorem integral_shellRatio_ge (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    1 / (2 * shellRadius m) ≤
      ∫ r in shellRadius m..(shellRadius m + 1 / (2 * shellRadius m)),
        (r / shellRadius m) ^ (n - 1) := by
  have hr : 0 < shellRadius m := Real.sqrt_pos.mpr (by positivity)
  have hmono :
      (∫ _r in shellRadius m..(shellRadius m + 1 / (2 * shellRadius m)), (1 : ℝ)) ≤
        ∫ r in shellRadius m..(shellRadius m + 1 / (2 * shellRadius m)),
          (r / shellRadius m) ^ (n - 1) :=
    intervalIntegral.integral_mono_on (by linarith [show 0 ≤ 1 / (2 * shellRadius m) by positivity])
      intervalIntegrable_const
      ((by fun_prop : Continuous fun r : ℝ => (r / shellRadius m) ^ (n - 1)).intervalIntegrable _ _)
      fun _ hr_mem => one_le_pow₀ ((one_le_div hr).mpr hr_mem.1)
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono

/-- Volume comparison for the outward thickened shell: for all `k ≥ 1` and `m ≥ 1`,
`e_{4k}(m) < 3 * volume.real {x : ℝ^(8k) | ‖x‖ ∈ [r_m, r_m + 1 / (2 * r_m))}`. -/
theorem eisensteinCoeff_lt_three_mul_volume_shell {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (eisensteinCoeff k m : ℝ) <
      3 * volume.real {x : EuclideanSpace ℝ (Fin (8 * k)) |
        ‖x‖ ∈ Set.Ico (shellRadius m) (shellRadius m + 1 / (2 * shellRadius m))} := by
  let r : ℝ := shellRadius m
  let R : ℝ := shellRadius m + 1 / (2 * shellRadius m)
  let V : ℝ → ℝ := fun t => volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (8 * k))) t)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrR : r ≤ R := by
    dsimp [r, R]
    linarith [show 0 ≤ 1 / (2 * r) by positivity]
  have hshell : {x : EuclideanSpace ℝ (Fin (8 * k)) | ‖x‖ ∈ Set.Ico r R} =
      Metric.ball 0 R \ Metric.ball 0 r := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_sdiff, Metric.mem_ball, dist_zero_right]
    exact ⟨fun h => ⟨h.2, not_lt.mpr h.1⟩, fun h => ⟨not_lt.mp h.2, h.1⟩⟩
  have hcont : Continuous (sphereSurfaceArea (8 * k)) := by
    rw [funext (sphereSurfaceArea_eight_mul hk)]
    fun_prop
  have hftc : ∫ t in r..R, sphereSurfaceArea (8 * k) t = V R - V r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hasDerivAt_volume_ball (by omega)
        (hr.trans_le (Set.uIcc_of_le hrR ▸ ht).1))
      (hcont.intervalIntegrable r R)
  have hsurf (t : ℝ) : sphereSurfaceArea (8 * k) t =
      sphereSurfaceArea (8 * k) r * (t / r) ^ (8 * k - 1) := by
    simp only [sphereSurfaceArea_eight_mul hk]
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr.ne']
  have hvol : volume.real {x : EuclideanSpace ℝ (Fin (8 * k)) | ‖x‖ ∈ Set.Ico r R} =
      sphereSurfaceArea (8 * k) r * ∫ t in r..R, (t / r) ^ (8 * k - 1) := by
    rw [hshell, measureReal_sdiff (Metric.ball_subset_ball hrR) measurableSet_ball
      measure_ball_lt_top.ne]
    change V R - V r = _
    rw [← hftc, intervalIntegral.integral_congr fun t _ => hsurf t,
      intervalIntegral.integral_const_mul]
  have harea_pos : 0 < sphereSurfaceArea (8 * k) r := by
    rw [sphereSurfaceArea_eight_mul hk]
    positivity
  have harea_lb : sphereSurfaceArea (8 * k) r / (2 * r) ≤
      volume.real {x : EuclideanSpace ℝ (Fin (8 * k)) | ‖x‖ ∈ Set.Ico r R} := by
    rw [hvol, div_eq_mul_inv, ← one_div]
    have := integral_shellRatio_ge (8 * k) hm
    gcongr
  have hzeta : (eisensteinCoeff k m : ℝ) ≤
      (2 * ((riemannZeta ((4 * k - 1 : ℕ) : ℂ)).re / (riemannZeta ((4 * k : ℕ) : ℂ)).re)) *
        (sphereSurfaceArea (8 * k) r / (2 * r)) := by
    have h := eisensteinCoeff_le_zeta_ratio_mul_sphereSurfaceArea hk hm
    rwa [show 2 * ((riemannZeta ((4 * k - 1 : ℕ) : ℂ)).re /
        (riemannZeta ((4 * k : ℕ) : ℂ)).re) * (sphereSurfaceArea (8 * k) r / (2 * r)) =
      (riemannZeta ((4 * k - 1 : ℕ) : ℂ)).re / (riemannZeta ((4 * k : ℕ) : ℂ)).re *
        (sphereSurfaceArea (8 * k) r / r) by ring]
  have hz3 := two_mul_zeta_ratio_lt_three hk
  calc (eisensteinCoeff k m : ℝ)
      ≤ (2 * ((riemannZeta ((4 * k - 1 : ℕ) : ℂ)).re / (riemannZeta ((4 * k : ℕ) : ℂ)).re)) *
          (sphereSurfaceArea (8 * k) r / (2 * r)) := hzeta
    _ < 3 * (sphereSurfaceArea (8 * k) r / (2 * r)) := by gcongr
    _ ≤ 3 * volume.real {x : EuclideanSpace ℝ (Fin (8 * k)) | ‖x‖ ∈ Set.Ico r R} := by gcongr

/-! ### 4. Concrete `E₈ = D₈⁺` even unimodular root lattice and kissing number `240` -/

/-- The `E₈ = D₈⁺` lattice in `EuclideanSpace ℝ (Fin 8)`: vectors `x = y / 2` with `y ∈ ℤ⁸`
having all coordinates of the same parity and `4 ∣ ∑ i, y i`. -/
@[expose] noncomputable def e8Lattice : Submodule ℤ (EuclideanSpace ℝ (Fin 8)) where
  carrier := {x | ∃ y : Fin 8 → ℤ,
    (∀ i, x i = (y i : ℝ) / 2) ∧
    ((∀ i, Even (y i)) ∨ (∀ i, Odd (y i))) ∧
    (4 : ℤ) ∣ ∑ i, y i}
  add_mem' := by
    rintro x₁ x₂ ⟨y₁, hx₁, hp₁, hs₁⟩ ⟨y₂, hx₂, hp₂, hs₂⟩
    refine ⟨y₁ + y₂, fun i => ?_, ?_, ?_⟩
    · simp [hx₁ i, hx₂ i, add_div]
    · rcases hp₁ with h₁ | h₁ <;> rcases hp₂ with h₂ | h₂
      · exact Or.inl fun i => (h₁ i).add (h₂ i)
      · exact Or.inr fun i => (h₁ i).add_odd (h₂ i)
      · exact Or.inr fun i => (h₁ i).add_even (h₂ i)
      · exact Or.inl fun i => (h₁ i).add_odd (h₂ i)
    · simpa [Finset.sum_add_distrib] using dvd_add hs₁ hs₂
  zero_mem' := ⟨0, fun i => by simp, Or.inl fun _ => Even.zero, by simp⟩
  smul_mem' := by
    rintro c x ⟨y, hx, hp, hs⟩
    refine ⟨c • y, fun i => ?_, ?_, ?_⟩
    · simp [hx i, zsmul_eq_mul, mul_div_assoc]
    · rcases Int.even_or_odd c with hc | hc
      · exact Or.inl fun i => hc.mul_right (y i)
      · rcases hp with h | h
        · exact Or.inl fun i => (h i).mul_left c
        · exact Or.inr fun i => hc.mul (h i)
    · simp only [Pi.smul_apply, zsmul_eq_mul, ← Finset.mul_sum]
      exact dvd_mul_of_dvd_right hs c

/-- Coordinate-wise characterization of `e8Lattice` (`ℤ⁸` or `(ℤ + 1/2)⁸` with even sum). -/
theorem mem_e8Lattice_iff {v : EuclideanSpace ℝ (Fin 8)} :
    v ∈ e8Lattice ↔
      ((∀ i : Fin 8, ∃ z : ℤ, v i = z) ∨ (∀ i : Fin 8, ∃ z : ℤ, v i = z + 1 / 2)) ∧
        ∃ s : ℤ, ∑ i : Fin 8, v i = 2 * s := by
  constructor
  · rintro ⟨y, hy, hp, ⟨s, hs⟩⟩
    refine ⟨?_, s, ?_⟩
    · rcases hp with h | h
      · refine Or.inl fun i => ?_
        obtain ⟨z, hz⟩ := h i
        refine ⟨z, ?_⟩
        rw [hy i, hz]
        push_cast
        ring
      · refine Or.inr fun i => ?_
        obtain ⟨z, hz⟩ := h i
        refine ⟨z, ?_⟩
        rw [hy i, hz]
        push_cast
        ring
    · rw [Finset.sum_congr rfl fun i _ => hy i, ← Finset.sum_div, ← Int.cast_sum, hs]
      push_cast
      ring
  · rintro ⟨hpar, s, hs⟩
    rcases hpar with hz | hhalf
    · choose z hz using hz
      refine ⟨fun i => 2 * z i, fun i => ?_, Or.inl fun i => ⟨z i, by ring⟩,
        ⟨s, Int.cast_injective (α := ℝ) ?_⟩⟩
      · rw [hz i]
        push_cast
        ring
      · push_cast
        simp_rw [← Finset.mul_sum, ← hz]
        linarith
    · choose z hz using hhalf
      refine ⟨fun i => 2 * z i + 1, fun i => ?_, Or.inr fun i => ⟨z i, rfl⟩,
        ⟨s, Int.cast_injective (α := ℝ) ?_⟩⟩
      · rw [hz i]
        push_cast
        ring
      · push_cast
        have hsum2 : ∑ i : Fin 8, (2 * (z i : ℝ) + 1) = 2 * ∑ i : Fin 8, ((z i : ℝ) + 1 / 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hsum2]
        simp_rw [← hz]
        linarith

private lemma sum_ite_pair8 {α : Type*} [AddCommMonoid α] {i j : Fin 8} (hij : i ≠ j) (a b : α) :
    (∑ k : Fin 8, if k = i then a else if k = j then b else 0) = a + b := by
  rw [Finset.sum_eq_add i j hij]
  · simp [hij.symm]
  · exact fun _ _ h => by simp [h.1, h.2]
  all_goals simp

/-- Upper-triangular `ℤ`-basis of `e8Lattice` with diagonal `(2, 1, 1, 1, 1, 1, 1, 1 / 2)`. -/
private noncomputable def e8BasisFun (j : Fin 8) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (fun i : Fin 8 =>
    if j = 0 then (if i = 0 then 2 else 0)
    else if j.val < 7 then (if i = 0 ∨ i = j then 1 else 0)
    else 1 / 2)

private lemma e8BasisFun_seven (i : Fin 8) : (e8BasisFun 7).ofLp i = 1 / 2 := by
  simp [e8BasisFun]

private lemma e8BasisFun_mem (j : Fin 8) : e8BasisFun j ∈ e8Lattice := by
  rcases eq_or_ne j 0 with rfl | hj0
  · refine ⟨fun i => if i = 0 then 4 else 0, fun i => ?_,
      Or.inl fun i => by dsimp only; split_ifs <;> decide, by decide⟩
    simp only [e8BasisFun, ↓reduceIte]
    split_ifs <;> norm_num
  · by_cases hj7 : j.val < 7
    · refine ⟨fun i => if i = 0 then 2 else if i = j then 2 else 0, fun i => ?_,
        Or.inl fun i => by dsimp only; split_ifs <;> decide, ?_⟩
      · simp only [e8BasisFun, hj0, hj7, ↓reduceIte]
        split_ifs <;> simp_all
      · rw [sum_ite_pair8 hj0.symm]
        norm_num
    · refine ⟨fun _ => 1, fun i => by simp [e8BasisFun, hj0, hj7],
        Or.inr fun _ => odd_one, by decide⟩

private noncomputable def e8BasisMat : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j => e8BasisFun j i

private lemma e8BasisMat_det : e8BasisMat.det = 1 := by
  have htri : e8BasisMat.IsUpperTriangular := by
    intro i j hij
    have hij' : j.val < i.val := hij
    have hi8 : i.val < 8 := i.isLt
    have hj7 : j.val < 7 := by omega
    have hi0 : i ≠ 0 := Fin.ne_of_val_ne (by omega)
    have hij_ne : i ≠ j := ne_of_gt hij
    dsimp [e8BasisMat, e8BasisFun]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [hi0]
    · simp [hj0, hj7, hi0, hij_ne]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp only [Fin.prod_univ_eight, e8BasisMat, Matrix.of_apply, e8BasisFun]
  norm_num

private lemma e8Lattice_eq_span :
    e8Lattice = Submodule.span ℤ (Set.range e8BasisFun) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.range_subset_iff.mpr e8BasisFun_mem))
  rintro x ⟨y, hx, hp, hs⟩
  let a7 : ℤ := y 7
  let z := x - a7 • e8BasisFun 7
  obtain ⟨yz, hyz, hpz, hsz⟩ := e8Lattice.sub_mem ⟨y, hx, hp, hs⟩
    (e8Lattice.smul_mem a7 (e8BasisFun_mem 7))
  have hyz7 : yz 7 = 0 := by
    have h7 : (yz 7 : ℝ) / 2 = 0 := by
      have hsub : z.ofLp 7 = x.ofLp 7 - (a7 : ℝ) * (e8BasisFun 7).ofLp 7 := by
        simp [z, PiLp.sub_apply, PiLp.smul_apply, zsmul_eq_mul]
      rw [← hyz 7, hsub, hx 7, e8BasisFun_seven]
      dsimp [a7]; ring
    exact Int.cast_eq_zero.mp (show (yz 7 : ℝ) = 0 by linarith)
  have hpz_even : ∀ i, Even (yz i) := by
    rcases hpz with h | h
    · exact h
    · exact absurd (hyz7 ▸ Even.zero) (Int.not_even_iff_odd.mpr (h 7))
  let d : Fin 8 → ℤ := fun k => yz k / 2
  have hd (k : Fin 8) : yz k = 2 * d k := by obtain ⟨r, hr⟩ := hpz_even k; dsimp [d]; omega
  have hd7 : d 7 = 0 := by have := hd 7; omega
  let s : ℤ := d 1 + d 2 + d 3 + d 4 + d 5 + d 6
  let c : Fin 8 → ℤ := fun j =>
    if j = 0 then (d 0 - s) / 2 else if j.val < 7 then d j else a7
  have hc0_int : 2 * c 0 = d 0 - s := by
    have h4sum : (4 : ℤ) ∣ yz 0 + yz 1 + yz 2 + yz 3 + yz 4 + yz 5 + yz 6 := by
      simpa [Fin.sum_univ_eight, hyz7] using hsz
    rw [hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6] at h4sum
    dsimp [c, s]; omega
  have hc0_real : ((c 0 : ℤ) : ℝ) * 2 =
      (d 0 : ℝ) - (d 1 + d 2 + d 3 + d 4 + d 5 + d 6) := by
    have hcast : ((2 * c 0 : ℤ) : ℝ) = ((d 0 - s : ℤ) : ℝ) := by exact_mod_cast hc0_int
    push_cast [s] at hcast; linarith
  have hc_mid (j : Fin 8) (hj0 : j ≠ 0) (hj7 : j.val < 7) : ((c j : ℤ) : ℝ) = d j := by
    simp [c, hj0, hj7]
  have hx_z (k : Fin 8) : x.ofLp k = (d k : ℝ) + (a7 : ℝ) / 2 := by
    have hzk : z.ofLp k = (yz k : ℝ) / 2 := hyz k
    have hz_sub : z.ofLp k = x.ofLp k - (a7 : ℝ) * (e8BasisFun 7).ofLp k := by
      simp [z, PiLp.sub_apply, PiLp.smul_apply, zsmul_eq_mul]
    rw [hz_sub, e8BasisFun_seven, hd k, Int.cast_mul, Int.cast_ofNat] at hzk; linarith
  have hsum : x = ∑ j : Fin 8, c j • e8BasisFun j := by
    ext i
    rw [Fin.sum_univ_eight]
    simp only [PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul]
    fin_cases i <;>
      norm_num [e8BasisFun, hx_z, hd7, hc_mid, show c 7 = a7 from rfl] <;>
      linarith [hc0_real]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private noncomputable def e8RealBasis : Basis (Fin 8) ℝ (EuclideanSpace ℝ (Fin 8)) :=
  let e := (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis
  let f : EuclideanSpace ℝ (Fin 8) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 8) :=
    LinearEquiv.ofLinearMap (Matrix.toLin e e e8BasisMat)
      (Matrix.toLin e e e8BasisMat⁻¹)
      (by rw [← Matrix.toLin_mul, Matrix.mul_nonsing_inv e8BasisMat (e8BasisMat_det ▸ isUnit_one),
        Matrix.toLin_one])
      (by rw [← Matrix.toLin_mul, Matrix.nonsing_inv_mul e8BasisMat (e8BasisMat_det ▸ isUnit_one),
        Matrix.toLin_one])
  e.map f

private lemma e8RealBasis_toMatrix :
    (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.toMatrix e8RealBasis = e8BasisMat := by
  let e := (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis
  ext r j
  change (e.repr (Matrix.toLin e e e8BasisMat (e j))) r = e8BasisMat r j
  rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]

private lemma e8RealBasis_apply (j : Fin 8) : e8RealBasis j = e8BasisFun j := by
  ext r
  simpa [Basis.toMatrix_apply, e8BasisMat] using congrFun (congrFun e8RealBasis_toMatrix r) j

private lemma e8Lattice_eq_span_realBasis :
    e8Lattice = Submodule.span ℤ (Set.range e8RealBasis) := by
  rw [e8Lattice_eq_span, show Set.range e8BasisFun = Set.range e8RealBasis by
    ext x; simp [e8RealBasis_apply]]

/-- `e8Lattice` is discrete in `EuclideanSpace ℝ (Fin 8)`. -/
instance discreteTopology_e8Lattice : DiscreteTopology e8Lattice := by
  rw [e8Lattice_eq_span_realBasis]
  infer_instance

/-- `e8Lattice` is a full-rank `ℤ`-lattice in `EuclideanSpace ℝ (Fin 8)`. -/
instance isZLattice_e8Lattice : IsZLattice ℝ e8Lattice := by
  constructor
  rw [e8Lattice_eq_span_realBasis]
  exact ZSpan.span_top e8RealBasis

/-- `e8Lattice` is unimodular (`covolume e8Lattice volume = 1`). -/
theorem covolume_e8Lattice : covolume e8Lattice volume = 1 := by
  let e := EuclideanSpace.basisFun (Fin 8) ℝ
  let bInt : Basis (Fin 8) ℤ e8Lattice :=
    (e8RealBasis.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ e8Lattice_eq_span_realBasis.symm)
  have hv : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [Measure.real_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis _),
      OrthonormalBasis.coe_toBasis, e.volume_parallelepiped, ENNReal.toReal_one]
  have hcoe : (Subtype.val ∘ ⇑bInt : Fin 8 → EuclideanSpace ℝ (Fin 8)) = e8RealBasis := by
    ext j i
    simp [bInt, Basis.restrictScalars_apply]
  rw [covolume_eq_det_mul_measureReal e8Lattice volume bInt e.toBasis, hv, mul_one, hcoe,
    Basis.det_apply, e8RealBasis_toMatrix, e8BasisMat_det, abs_one]

private lemma norm_sq_half_coords {x : EuclideanSpace ℝ (Fin 8)} {y : Fin 8 → ℤ}
    (hy : ∀ i, x i = (y i : ℝ) / 2) :
    ‖x‖ ^ 2 = ((∑ i : Fin 8, y i ^ 2 : ℤ) : ℝ) / 4 := by
  rw [EuclideanSpace.norm_sq_eq]
  symm
  rw [Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hxi : x.ofLp i = (y i : ℝ) / 2 := hy i
  rw [Real.norm_eq_abs, sq_abs, hxi]
  push_cast
  ring

/-- `e8Lattice` is even: every vector `x ∈ e8Lattice` has even integer squared norm `‖x‖^2 ∈ 2ℤ`. -/
theorem e8Lattice_norm_sq_even {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ e8Lattice) :
    ∃ z : ℤ, ‖x‖ ^ 2 = 2 * z := by
  obtain ⟨u, hxu, hpu, hsu⟩ := hx
  have h8 : (8 : ℤ) ∣ ∑ i : Fin 8, u i ^ 2 := by
    rcases hpu with hu | hu
    · choose a ha using fun i => even_iff_two_dvd.mp (hu i)
      have h2a : (2 : ℤ) ∣ ∑ i : Fin 8, a i := by
        simp_rw [ha, ← Finset.mul_sum] at hsu
        obtain ⟨k, hk⟩ := hsu
        exact ⟨k, by omega⟩
      have h2sq : (2 : ℤ) ∣ ∑ i : Fin 8, (a i ^ 2 - a i) :=
        Finset.dvd_sum fun i _ => by
          rcases Int.even_or_odd (a i) with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨2 * k ^ 2 - k, by rw [hk]; ring⟩
          · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
      rw [Finset.sum_sub_distrib] at h2sq
      obtain ⟨q, hq⟩ := dvd_add h2sq h2a
      refine ⟨q, ?_⟩
      simp_rw [ha, mul_pow, ← Finset.mul_sum]
      linarith
    · have hmod8 : (8 : ℤ) ∣ ∑ i : Fin 8, (u i ^ 2 - 1) :=
        Finset.dvd_sum fun i _ => by
          obtain ⟨a, ha⟩ := hu i
          rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨k * (2 * k + 1), by rw [ha, hk]; ring⟩
          · exact ⟨(2 * k + 1) * (k + 1), by rw [ha, hk]; ring⟩
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one, Nat.cast_ofNat] at hmod8
      obtain ⟨q, hq⟩ := hmod8
      exact ⟨q + 1, by linarith⟩
  obtain ⟨z, hz⟩ := h8
  refine ⟨z, ?_⟩
  rw [norm_sq_half_coords hxu, hz]
  push_cast
  ring

/-- `e8Lattice` is integral: every inner product `⟪x, y⟫` for `x, y ∈ e8Lattice` is an integer. -/
theorem e8Lattice_inner_int {x y : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ e8Lattice) (hy : y ∈ e8Lattice) : ∃ z : ℤ, ⟪x, y⟫ = z := by
  obtain ⟨z₁, hz₁⟩ := e8Lattice_norm_sq_even (e8Lattice.add_mem hx hy)
  obtain ⟨z₂, hz₂⟩ := e8Lattice_norm_sq_even hx
  obtain ⟨z₃, hz₃⟩ := e8Lattice_norm_sq_even hy
  exact ⟨z₁ - z₂ - z₃, by cast_linarith [norm_add_sq_real x y]⟩

private noncomputable def intRoot (p : {p : Fin 8 × Fin 8 // p.1 < p.2}) (s : Bool × Bool) :
    EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (fun k : Fin 8 =>
    if k = p.val.1 then (if s.1 then 1 else -1)
    else if k = p.val.2 then (if s.2 then 1 else -1)
    else 0)

private lemma intRoot_injective : Function.Injective (Function.uncurry intRoot) := by
  rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨s1, s2⟩⟩ ⟨⟨⟨i', j'⟩, hij'⟩, ⟨s1', s2'⟩⟩ h
  dsimp only [Function.uncurry] at h
  have hmem (k : Fin 8) (hk : (intRoot ⟨(i, j), hij⟩ (s1, s2)).ofLp k ≠ 0) : k = i' ∨ k = j' := by
    by_contra! hnot
    refine hk ?_
    rw [congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v.ofLp k) h]
    simp only [intRoot, WithLp.ofLp_toLp, hnot.1, hnot.2, ↓reduceIte]
  have hi_mem := hmem i (by
    simp only [intRoot, WithLp.ofLp_toLp, ↓reduceIte]
    cases s1 <;> norm_num)
  have hj_mem := hmem j (by
    simp only [intRoot, WithLp.ofLp_toLp, hij.ne', ↓reduceIte]
    cases s2 <;> norm_num)
  have hp : i = i' ∧ j = j' := by
    rcases hi_mem with rfl | rfl <;> rcases hj_mem with rfl | rfl
    · exact absurd rfl hij.ne
    · exact ⟨rfl, rfl⟩
    · exact absurd hij' (lt_asymm hij)
    · exact absurd rfl hij.ne
  rcases hp with ⟨rfl, rfl⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v.ofLp i) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v.ofLp j) h
  simp only [intRoot, WithLp.ofLp_toLp, hij.ne', ↓reduceIte] at h1 h2
  have hs1 : s1 = s1' := by cases s1 <;> cases s1' <;> first | rfl | norm_num at h1
  have hs2 : s2 = s2' := by cases s2 <;> cases s2' <;> first | rfl | norm_num at h2
  simp [hs1, hs2]

/-- Explicit `Finset` of the `112` integer roots `±eᵢ ± eⱼ` (`i < j`) of `E₈`. -/
noncomputable def e8IntRoots : Finset (EuclideanSpace ℝ (Fin 8)) :=
  Finset.univ.map ⟨Function.uncurry intRoot, intRoot_injective⟩

/-- Characterization of the `112` integer roots `±eᵢ ± eⱼ` (`i < j`) in `e8IntRoots`. -/
theorem mem_e8IntRoots_iff {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ e8IntRoots ↔
      ∃ (i j : Fin 8) (_ : i < j) (s₁ s₂ : Bool),
        x = WithLp.toLp 2 (fun k : Fin 8 =>
          if k = i then (if s₁ then 1 else -1)
          else if k = j then (if s₂ then 1 else -1)
          else 0) := by
  rw [e8IntRoots, Finset.mem_map]
  constructor
  · rintro ⟨⟨⟨⟨i, j⟩, hij⟩, ⟨s₁, s₂⟩⟩, -, rfl⟩
    exact ⟨i, j, hij, s₁, s₂, rfl⟩
  · rintro ⟨i, j, hij, s₁, s₂, rfl⟩
    exact ⟨⟨⟨(i, j), hij⟩, (s₁, s₂)⟩, Finset.mem_univ _, rfl⟩

private def halfSign (t : Fin 7 → Bool) (i : Fin 8) : Bool :=
  if h : i.val < 7 then t ⟨i.val, h⟩
  else decide ((Finset.univ.filter fun j : Fin 7 => !t j).card % 2 = 0)

private noncomputable def halfRoot (t : Fin 7 → Bool) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (fun i : Fin 8 => if halfSign t i then (1 / 2 : ℝ) else -1 / 2)

private lemma halfRoot_injective : Function.Injective halfRoot := by
  intro t t' h
  ext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v.ofLp ⟨j.val, by omega⟩) h
  simp only [halfRoot, halfSign, j.isLt, ↓reduceDIte] at hj
  cases h1 : t j <;> cases h2 : t' j <;> simp_all <;> norm_num at hj

/-- Explicit `Finset` of the `128` half-integer roots `(±1/2, ..., ±1/2)` with an even number
of negative coordinates in `E₈`. -/
noncomputable def e8HalfRoots : Finset (EuclideanSpace ℝ (Fin 8)) :=
  Finset.univ.map ⟨halfRoot, halfRoot_injective⟩

/-- Characterization of the `128` half-integer roots `(±1/2, ..., ±1/2)` with an even number
of `-1/2` coordinates in `e8HalfRoots`. -/
theorem mem_e8HalfRoots_iff {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ e8HalfRoots ↔
      ∃ s : Fin 8 → Bool,
        (Finset.univ.filter fun k => s k).card % 2 = 0 ∧
          x = WithLp.toLp 2 (fun k => if s k then (-1 / 2 : ℝ) else 1 / 2) := by
  rw [e8HalfRoots, Finset.mem_map]
  constructor
  · rintro ⟨t, -, rfl⟩
    refine ⟨fun k => !(halfSign t k), ?_, ?_⟩
    · rw [Finset.card_filter, Fin.sum_univ_castSucc]
      have h7 : (∑ x : Fin 7, if !(halfSign t x.castSucc) then 1 else 0) =
          (Finset.univ.filter fun j : Fin 7 => !t j).card := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun j _ => by simp [halfSign, j.isLt]
      rw [h7]
      change ((Finset.univ.filter fun j : Fin 7 => !t j).card +
        if !(halfSign t 7) then 1 else 0) % 2 = 0
      simp only [halfSign, Bool.not_eq_true']
      rcases Nat.mod_two_eq_zero_or_one
          (Finset.univ.filter fun j : Fin 7 => t j = false).card with hm | hm <;>
        simp [hm]
      omega
    · ext k
      dsimp [halfRoot]
      rcases Bool.eq_false_or_eq_true (halfSign t k) with h | h <;> simp [h]
  · rintro ⟨s, hpar, rfl⟩
    let t : Fin 7 → Bool := fun j => !(s ⟨j.val, by omega⟩)
    refine ⟨t, Finset.mem_univ _, ?_⟩
    ext k
    dsimp [halfRoot]
    rcases lt_or_ge k.val 7 with hk | hk
    · have hk_eq : (⟨k.val, by omega⟩ : Fin 8) = k := Fin.ext rfl
      simp only [halfSign, hk, ↓reduceDIte, t, hk_eq]
      cases s k <;> simp
    · obtain rfl : k = 7 := Fin.ext (by omega)
      rw [Finset.card_filter, Fin.sum_univ_castSucc, show Fin.last 7 = (7 : Fin 8) from rfl] at hpar
      have hsum7 : (Finset.univ.filter fun j : Fin 7 => !t j).card =
          ∑ x : Fin 7, if s x.castSucc then 1 else 0 := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun j _ => by simp only [t, Bool.not_not]; rfl
      have hhs : halfSign t 7 = !(s 7) := by
        dsimp [halfSign]
        rw [hsum7]
        cases h7 : s 7 <;> simp_all
        omega
      rw [hhs]
      cases s 7 <;> simp

/-- Exact count of the `112` integer roots of `E₈`. -/
theorem card_e8IntRoots : e8IntRoots.card = 112 := by
  rw [e8IntRoots, Finset.card_map, Finset.card_univ, Fintype.card_prod]
  have h1 : Fintype.card {p : Fin 8 × Fin 8 // p.1 < p.2} = 28 := by decide
  have h2 : Fintype.card (Bool × Bool) = 4 := by decide
  rw [h1, h2]

/-- Exact count of the `128` half-integer roots of `E₈`. -/
theorem card_e8HalfRoots : e8HalfRoots.card = 128 := by
  rw [e8HalfRoots, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  norm_num

/-- Integer roots and half-integer roots of `E₈` are disjoint. -/
theorem disjoint_e8IntRoots_e8HalfRoots : Disjoint e8IntRoots e8HalfRoots := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [e8IntRoots, Finset.mem_map] at hx1
  rw [e8HalfRoots, Finset.mem_map] at hx2
  rcases hx1 with ⟨⟨⟨⟨i, j⟩, hij⟩, ⟨s1, s2⟩⟩, -, rfl⟩
  rcases hx2 with ⟨t, -, ht⟩
  dsimp only [Function.Embedding.coeFn_mk, Function.uncurry] at ht
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v.ofLp 0) ht
  simp only [intRoot, halfRoot, WithLp.ofLp_toLp] at h0
  split_ifs at h0 <;> norm_num at h0

/-- Explicit `Finset` of all `240` minimal norm-`√2` roots of `E₈`. -/
noncomputable def e8Roots : Finset (EuclideanSpace ℝ (Fin 8)) :=
  e8IntRoots.disjUnion e8HalfRoots disjoint_e8IntRoots_e8HalfRoots

/-- Decomposition of `e8Roots` into its integer and half-integer parts. -/
theorem e8Roots_eq_union : e8Roots = e8IntRoots ∪ e8HalfRoots :=
  Finset.disjUnion_eq_union _ _ _

/-- Exact kissing number `240` for `E₈`. -/
theorem card_e8Roots : e8Roots.card = 240 := by
  rw [e8Roots, Finset.card_disjUnion, card_e8IntRoots, card_e8HalfRoots]

private lemma sum_sign8_eq (s : Fin 8 → Bool) :
    ∑ k : Fin 8, (if s k then (-1 : ℤ) else 1) =
      8 - 2 * ((Finset.univ.filter fun k => s k).card : ℤ) := by
  have h (k : Fin 8) : (if s k then (-1 : ℤ) else 1) = 1 - 2 * (if s k then (1 : ℤ) else 0) := by
    cases s k <;> decide
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Finset.mul_sum,
    Finset.sum_boole]
  ring

private lemma norm_sq_toLp_fin8 (f : Fin 8 → ℝ) :
    ‖WithLp.toLp 2 f‖ ^ 2 = ∑ k : Fin 8, f k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp]

private lemma e8Roots_subset {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ e8Roots) :
    x ∈ e8Lattice ∧ ‖x‖ ^ 2 = 2 := by
  rw [e8Roots_eq_union, Finset.mem_union] at hx
  rcases hx with hx | hx
  · obtain ⟨i, j, hij, s₁, s₂, rfl⟩ := mem_e8IntRoots_iff.mp hx
    refine ⟨mem_e8Lattice_iff.mpr ⟨Or.inl fun k => ⟨if k = i then (if s₁ then 1 else -1)
        else if k = j then (if s₂ then 1 else -1) else 0,
        by dsimp; split_ifs <;> simp⟩,
      ⟨if s₁ = s₂ then (if s₁ then 1 else -1) else 0, by
        cases s₁ <;> cases s₂ <;> simp [sum_ite_pair8 hij.ne] <;> norm_num⟩⟩, ?_⟩
    cases s₁ <;> cases s₂ <;>
      simp [norm_sq_toLp_fin8, apply_ite (· ^ (2 : ℕ)), sum_ite_pair8 hij.ne] <;> norm_num
  · obtain ⟨s, hpar, rfl⟩ := mem_e8HalfRoots_iff.mp hx
    refine ⟨⟨fun k => if s k then -1 else 1, fun k => by dsimp; cases s k <;> norm_num,
      Or.inr fun k => by dsimp; cases s k <;> decide, by rw [sum_sign8_eq]; omega⟩, ?_⟩
    simp [norm_sq_toLp_fin8, apply_ite (· ^ (2 : ℕ))]; norm_num

/-- Every vector in `e8Roots` lies in `e8Lattice` and has squared norm `2`, and conversely every
vector of `e8Lattice` with squared norm `2` belongs to `e8Roots`. -/
theorem mem_e8Roots_iff {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ e8Roots ↔ x ∈ e8Lattice ∧ ‖x‖ ^ 2 = 2 := by
  refine ⟨e8Roots_subset, ?_⟩
  rintro ⟨⟨y, hy, hp, hsum⟩, hnorm⟩
  have hnorm_y : ∑ i : Fin 8, y i ^ 2 = 8 := by
    rw [norm_sq_half_coords hy] at hnorm
    exact_mod_cast (by linarith : ((∑ i : Fin 8, y i ^ 2 : ℤ) : ℝ) = 8)
  rw [e8Roots_eq_union, Finset.mem_union]
  rcases hp with heven | hodd
  · choose z hyz using fun i => even_iff_two_dvd.mp (heven i)
    have hzsq : ∑ i : Fin 8, z i ^ 2 = 2 := by
      simp_rw [hyz, mul_pow, ← Finset.mul_sum] at hnorm_y; omega
    let S := Finset.univ.filter fun i : Fin 8 => z i ≠ 0
    have hz_pm {i : Fin 8} (hi : z i ≠ 0) : z i = 1 ∨ z i = -1 := by
      have hle := Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
      have : z i < 2 ∧ -2 < z i := ⟨by nlinarith [hzsq], by nlinarith [hzsq]⟩; omega
    have hsumS : (S.card : ℤ) = 2 := by
      rw [← hzsq, ← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _)
        fun i _ hi => by simp_all [S]]
      simpa using Finset.sum_congr rfl fun i hi => show (1 : ℤ) = z i ^ 2 from
        by rcases hz_pm (Finset.mem_filter.mp hi).2 with h | h <;> simp [h]
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp (by exact_mod_cast hsumS)
    have hSab' : S = {min a b, max a b} := by cases le_total a b <;> simp [*, Finset.pair_comm]
    refine Or.inl (mem_e8IntRoots_iff.mpr ⟨min a b, max a b, min_lt_max.mpr hab,
      decide (z (min a b) = 1), decide (z (max a b) = 1), ?_⟩)
    ext k
    rw [hy k, hyz k, WithLp.ofLp_toLp]
    by_cases hk : k ∈ S
    · rcases (by simpa [hSab'] using hk : k = min a b ∨ k = max a b) with rfl | rfl <;>
        rcases hz_pm (Finset.mem_filter.mp hk).2 with h | h <;>
        simp [h, (min_lt_max.mpr hab).ne']
    · have hne : k ≠ min a b ∧ k ≠ max a b := by simpa [hSab'] using hk
      simp [hne.1, hne.2, show z k = 0 by simpa [S] using hk]
  · have hy_sq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ => (1 : ℤ))
      (g := fun i => y i ^ 2) fun i _ => Int.add_one_le_iff.mpr
        (sq_pos_of_ne_zero (fun h => by simpa [h] using hodd i))).mp
      (by simpa using hnorm_y.symm)
    let s : Fin 8 → Bool := fun k => decide (y k = -1)
    have hys (k : Fin 8) : y k = if s k then -1 else 1 := by
      rcases eq_or_eq_neg_of_sq_eq_sq (y k) 1
        (by simpa using (hy_sq k (Finset.mem_univ k)).symm) with h | h <;> simp [s, h]
    have hpar : (Finset.univ.filter fun k => s k).card % 2 = 0 := by
      have h8 : ∑ k : Fin 8, y k = 8 - 2 * ((Finset.univ.filter fun k => s k).card : ℤ) :=
        (Finset.sum_congr rfl fun k _ => hys k).trans (sum_sign8_eq s)
      omega
    refine Or.inr (mem_e8HalfRoots_iff.mpr ⟨s, hpar, ?_⟩)
    ext k
    rw [hy k, hys k, WithLp.ofLp_toLp]
    cases s k <;> norm_num

/-- The kissing number `240` of `E₈` equals the normalized weight-`4` Eisenstein coefficient
`e₄(1)`. -/
theorem card_e8Roots_eq_eisensteinCoeff :
    (e8Roots.card : ℚ) = eisensteinCoeff 1 1 := by
  rw [card_e8Roots, eisensteinCoeff_small_values.1]
  norm_num

/-! ### 5. Boundary and shell witnesses -/

private example : eisensteinCoeff 0 5 = 0 ∧ eisensteinCoeff 1 0 = 0 := by
  simp [eisensteinCoeff]

private example :
    eisensteinCoeff 1 4 = 17520 ∧
      eisensteinCoeff 2 3 = 1050240 ∧
      eisensteinCoeff 3 2 = 134250480 / 691 := by
  have hs14 : σ 3 4 = 73 := by decide
  have hs23 : σ 7 3 = 2188 := by decide
  have hs32 : σ 11 2 = 2049 := by decide
  rw [eisensteinCoeff_one_eq, eisensteinCoeff_two_eq, eisensteinCoeff_three_eq,
    hs14, hs23, hs32]
  norm_num

private example :
    (WithLp.toLp 2 ![1, 1, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 8)) ∈ e8Roots ∧
      (WithLp.toLp 2 ![-1 / 2, -1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2] :
        EuclideanSpace ℝ (Fin 8)) ∈ e8Roots := by
  refine ⟨mem_e8Roots_iff.mpr ⟨?_, ?_⟩, mem_e8Roots_iff.mpr ⟨?_, ?_⟩⟩
  · refine ⟨![2, 2, 0, 0, 0, 0, 0, 0], fun i => ?_, Or.inl fun i => ?_, by decide⟩ <;>
      fin_cases i <;> norm_num
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
    norm_num
  · refine ⟨![-1, -1, 1, 1, 1, 1, 1, 1], fun i => ?_, Or.inr fun i => ?_, by decide⟩ <;>
      fin_cases i <;> norm_num
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
    norm_num

private example :
    (WithLp.toLp 2 ![1, 0, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 8)) ∉ e8Lattice := by
  intro h
  obtain ⟨-, s, hs⟩ := mem_e8Lattice_iff.mp h
  rw [Fin.sum_univ_eight] at hs
  norm_num at hs
  have hs' : (1 : ℤ) = 2 * s := by exact_mod_cast hs
  omega

private example :
    (WithLp.toLp 2 ![-1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2] :
      EuclideanSpace ℝ (Fin 8)) ∉ e8Lattice := by
  intro h
  obtain ⟨-, s, hs⟩ := mem_e8Lattice_iff.mp h
  rw [Fin.sum_univ_eight] at hs
  norm_num at hs
  have hs' : (3 : ℤ) = 2 * s := by exact_mod_cast hs
  omega

private example :
    let v : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![2, 0, 0, 0, 0, 0, 0, 0]
    v ∈ e8Lattice ∧ ‖v‖ ^ 2 = 4 ∧ v ∉ e8Roots := by
  intro v
  have hmem : v ∈ e8Lattice := by
    refine ⟨![4, 0, 0, 0, 0, 0, 0, 0], fun i => ?_, Or.inl fun i => ?_, by decide⟩ <;>
      fin_cases i <;> norm_num [v]
  have hsq : ‖v‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
    norm_num [v]
  refine ⟨hmem, hsq, fun hroot => ?_⟩
  have := (mem_e8Roots_iff.mp hroot).2
  linarith

private example :
    let v₁ : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![1, 1, 0, 0, 0, 0, 0, 0]
    let v₂ : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![2, 0, 0, 0, 0, 0, 0, 0]
    ‖v₁‖ ∈ Set.Ico (shellRadius 1) (shellRadius 1 + 1 / (2 * shellRadius 1)) ∧
      ‖v₂‖ ∉ Set.Ico (shellRadius 1) (shellRadius 1 + 1 / (2 * shellRadius 1)) ∧
      ‖v₂‖ ∈ Set.Ico (shellRadius 2) (shellRadius 2 + 1 / (2 * shellRadius 2)) := by
  intro v₁ v₂
  have h1 : ‖v₁‖ = shellRadius 1 := by
    rw [shellRadius, ← Real.sqrt_sq (norm_nonneg v₁), EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
    norm_num [v₁]
  have h2 : ‖v₂‖ = shellRadius 2 := by
    rw [shellRadius, ← Real.sqrt_sq (norm_nonneg v₂), EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
    norm_num [v₂]
  have hr1 : 0 < shellRadius 1 := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : 0 < shellRadius 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsep := shellRadius_add_half_inv_lt (m := 1) le_rfl
  refine ⟨⟨h1.ge, ?_⟩, ?_, ⟨h2.ge, ?_⟩⟩
  · rw [h1]
    linarith [show 0 < 1 / (2 * shellRadius 1) by positivity]
  · intro hm1
    rw [h2] at hm1
    linarith [hm1.2, hsep]
  · rw [h2]
    linarith [show 0 < 1 / (2 * shellRadius 2) by positivity]

private example :
    volume.real
        {x : EuclideanSpace ℝ (Fin 8) |
          ‖x‖ ∈ Set.Ico (shellRadius 1) (shellRadius 1 + 1 / (2 * shellRadius 1))} >
      (eisensteinCoeff 1 1 : ℝ) / 3 ∧
      (e8Roots.card : ℚ) = eisensteinCoeff 1 1 ∧
      covolume e8Lattice volume = 1 :=
  ⟨by linarith [eisensteinCoeff_lt_three_mul_volume_shell (k := 1) (m := 1) le_rfl le_rfl],
    card_e8Roots_eq_eisensteinCoeff, covolume_e8Lattice⟩

end Cslib.ForMathlib.ZLattice
