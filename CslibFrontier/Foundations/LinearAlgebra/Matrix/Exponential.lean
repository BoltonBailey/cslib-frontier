/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import CslibFrontier.Foundations.Analysis.Normed.Ring.PowSub
import Mathlib.Analysis.Calculus.Deriv.Mul -- shake: keep
import Mathlib.Analysis.Calculus.Deriv.Slope -- shake: keep
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Positivity

/-!
# Matrix Exponential Positivity, Reindexing, and the Lie–Trotter Product Formula

Positive semidefiniteness of `NormedSpace.exp` for Hermitian complex matrices, compatibility of
`NormedSpace.exp` with `Matrix.reindex`, the Lie–Trotter matrix product formula
[Forrester and Thompson, Section 2.2, equation (2.8)][ForresterThompson2014], and the exponential
of a square-zero matrix.

## Main results

* `Matrix.IsHermitian.posSemidef_exp`: positive semidefiniteness of `NormedSpace.exp H` for
  Hermitian complex `H`.
* `Matrix.reindex_exp`: `reindex e e (NormedSpace.exp M) = NormedSpace.exp (reindex e e M)`.
* `Matrix.tendsto_lieTrotter`: the Lie–Trotter matrix product formula
  `(exp ((m : ℝ)⁻¹ • A) * exp ((m : ℝ)⁻¹ • B)) ^ m → exp (A + B)` as `m → ∞`
  [ForresterThompson2014, Section 2.2, equation (2.8)].
* `Matrix.exp_eq_one_add_of_mul_self_eq_zero`: `exp N = 1 + N` for a real `N` with `N * N = 0`.

## References

* [P. J. Forrester, C. J. Thompson, *The Golden–Thompson inequality — historical aspects and
  random matrix applications*][ForresterThompson2014]
-/

public section

namespace Matrix

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix exponential of a Hermitian complex matrix is positive semidefinite. -/
theorem IsHermitian.posSemidef_exp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (NormedSpace.exp H).PosSemidef :=
  nonneg_iff_posSemidef.mp hH.isSelfAdjoint.exp_nonneg

/-- Reindexing a square complex matrix commutes with `NormedSpace.exp`. -/
theorem reindex_exp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    reindex e e (NormedSpace.exp M) = NormedSpace.exp (reindex e e M) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (reindexAlgEquiv ℂ ℂ e)
    (continuous_id.matrix_reindex e e) M
    ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix ι ι ℂ)).symm ▸ edist_lt_top _ _)

/-! ### Lie–Trotter matrix product formula -/

/-- **Lie–Trotter matrix product formula**
[Forrester and Thompson, Section 2.2, equation (2.8)][ForresterThompson2014]: for any square
complex matrices `A` and `B`, `(exp ((m : ℝ)⁻¹ • A) * exp ((m : ℝ)⁻¹ • B)) ^ m` converges to
`exp (A + B)` as `m → ∞`. -/
theorem tendsto_lieTrotter (A B : Matrix ι ι ℂ) :
    Tendsto (fun m : ℕ =>
      (NormedSpace.exp ((m : ℝ)⁻¹ • A) * NormedSpace.exp ((m : ℝ)⁻¹ • B)) ^ m)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  have hexp_le (W : Matrix ι ι ℂ) : ‖NormedSpace.exp W‖ ≤ Real.exp ‖W‖ := by
    rw [NormedSpace.exp_eq_tsum ℂ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' W)).trans <|
      (NormedSpace.norm_expSeries_summable' W).tsum_le_tsum (fun n => ?_)
        (NormedSpace.expSeries_summable' ‖W‖)
    simp only [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (match n with
      | 0 => by simpa using (IsStarProjection.one (R := Matrix ι ι ℂ)).norm_le
      | n + 1 => norm_pow_le' W n.succ_pos) (by positivity)
  let f (t : ℝ) :=
    NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • (A + B))
  have hslope : Tendsto (fun m : ℕ => (m : ℝ) * ‖f (m : ℝ)⁻¹‖) atTop (𝓝 0) := by
    have hf : HasDerivAt f 0 0 := by
      simpa [f, NormedSpace.exp_zero, add_comm] using
        ((hasDerivAt_exp_smul_const A (0 : ℝ)).fun_mul
          (hasDerivAt_exp_smul_const B (0 : ℝ))).fun_sub (hasDerivAt_exp_smul_const (A + B) (0 : ℝ))
    simpa [f, NormedSpace.exp_zero, norm_smul] using (hf.tendsto_slope_zero_right.comp
      (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop)).norm
  let M : ℝ := ‖A‖ + ‖B‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun m : ℕ => Real.exp M * ((m : ℝ) * ‖f (m : ℝ)⁻¹‖))
    ((eventually_ge_atTop 1).mono fun m hm1 => ?_) (by simpa using hslope.const_mul (Real.exp M))
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm1).ne'
  have hcontr {W : Matrix ι ι ℂ} (hW : ‖W‖ ≤ Real.exp (M / m)) :
      ‖(Real.exp (M / m))⁻¹ • W‖ ≤ 1 := by
    simpa [norm_smul] using inv_mul_le_one_of_le₀ hW (Real.exp_nonneg _)
  have hX : ‖NormedSpace.exp ((m : ℝ)⁻¹ • A) * NormedSpace.exp ((m : ℝ)⁻¹ • B)‖ ≤
      Real.exp (M / m) :=
    ((norm_mul_le _ _).trans
      (mul_le_mul (hexp_le _) (hexp_le _) (norm_nonneg _) (Real.exp_nonneg _))).trans_eq <|
      by simp [M, ← Real.exp_add, norm_smul, div_eq_inv_mul, mul_add]
  have hZ : ‖NormedSpace.exp ((m : ℝ)⁻¹ • (A + B))‖ ≤ Real.exp (M / m) :=
    (hexp_le _).trans <| Real.exp_le_exp.mpr <| by
      simpa [M, norm_smul, div_eq_inv_mul, mul_add] using
        norm_add_le ((m : ℝ)⁻¹ • A) ((m : ℝ)⁻¹ • B)
  have hpow := norm_pow_sub_pow_le_of_norm_le_one (hcontr hX) (hcontr hZ) m
  simp only [smul_pow, ← smul_sub, norm_smul, inv_pow, ← Real.exp_natCast_mul,
    mul_div_cancel₀ _ hm_ne, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.exp_pos _),
    inv_mul_le_iff₀ (Real.exp_pos M)] at hpow
  rw [norm_norm, ← show NormedSpace.exp ((m : ℝ)⁻¹ • (A + B)) ^ m = NormedSpace.exp (A + B) by
    simp [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ m, smul_smul, hm_ne]]
  exact hpow.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity))))
    (Nat.cast_nonneg _)) (Real.exp_nonneg _))

end Matrix

/-! ### Square-zero matrices -/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The exponential of a square-zero matrix.** If `N * N = 0`, the exponential series stops after
two terms: `exp N = 1 + N`. -/
theorem exp_eq_one_add_of_mul_self_eq_zero {N : Matrix ι ι ℝ} (h : N * N = 0) :
    NormedSpace.exp N = 1 + N := by
  simp only [NormedSpace.exp_eq_tsum ℝ]
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 (Finset.mem_range.not.1 hk))
    rw [pow_add, sq, h, zero_mul, smul_zero]]
  simp [Finset.sum_range_succ]

end Matrix
