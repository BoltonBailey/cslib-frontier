/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Analysis.InnerProductSpace.Basic

import CslibFrontier.Probability.ChiSquare

/-!
# Statistical closeness of shifted discrete Gaussians on lattices

Shifting the center of a discrete Gaussian `D_{L, s, c}` on a discrete `ℤ`-submodule `L` by a
lattice vector `v ∈ L` changes the distribution by at most `√(exp (2π ‖v‖² / s²) - 1) / 2` in
`CloseTo`. The proof computes the exact extended `χ²` second moment `∑' z, μ_{c + v}(z)² / μ_c(z)`
by completing the square in the Gaussian exponent and transfers to `CloseTo` via
`Cslib.Probability.PMF.closeTo_of_echiSquare_le`, requiring neither a smoothing-parameter bound
nor full rank.

## Main results

* `Cslib.ForMathlib.ZLattice.closeTo_discreteGaussian_shift`: `CloseTo` bound between
  `discreteGaussian L s hs c` and `discreteGaussian L s hs (c + v)` for any center `c : E` and
  lattice shift `v : L`.
-/

public section

open Cslib.Probability ProbabilityTheory ZLattice
open scoped ENNReal

namespace Cslib.ForMathlib.ZLattice

private theorem gaussianWeight_sub_sq_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : ℝ) (hs : 0 < s) (x v : E) :
    gaussianWeight s (x - v) ^ 2 / gaussianWeight s x =
      Real.exp (2 * Real.pi * ‖v‖ ^ 2 / s ^ 2) * gaussianWeight s (x - (2 : ℝ) • v) := by
  unfold gaussianWeight
  rw [sq, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
  congr 1
  simp only [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hs0]
  ring

/-- Shifting a discrete Gaussian `D_{L, s, c}` by a lattice vector `v ∈ L` changes the
distribution by at most `√(exp (2π ‖v‖² / s²) - 1) / 2` in `CloseTo`, proved directly via the
exact `χ²` second moment on `L` without any smoothing-parameter or full-rank hypothesis. -/
theorem closeTo_discreteGaussian_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (c : E) (v : L) :
    CloseTo (discreteGaussian L s hs c) (discreteGaussian L s hs (c + (v : E)))
      (ENNReal.ofReal (Real.sqrt (Real.exp (2 * Real.pi * ‖(v : E)‖ ^ 2 / s ^ 2) - 1) / 2)) := by
  set μ₀ := discreteGaussian L s hs c
  set μ₁ := discreteGaussian L s hs (c + (v : E))
  set μ₂ := discreteGaussian L s hs (c + (((2 : ℤ) • v : L) : E))
  set Z : ℝ := gaussianMass L s c
  have hZ_pos : 0 < Z := gaussianMass_pos L s hs c
  have hZ₁ : gaussianMass L s (c + (v : E)) = Z := gaussianMass_add L s c v
  have hZ₂ : gaussianMass L s (c + (((2 : ℤ) • v : L) : E)) = Z :=
    gaussianMass_add L s c ((2 : ℤ) • v)
  have h2v : (((2 : ℤ) • v : L) : E) = (2 : ℝ) • (v : E) := by
    change (2 : ℤ) • (v : E) = (2 : ℝ) • (v : E)
    rw [← Int.cast_smul_eq_zsmul ℝ]
    norm_num
  have hratio (z : L) :
      μ₁ z ^ 2 / μ₀ z = ENNReal.ofReal (Real.exp (2 * Real.pi * ‖(v : E)‖ ^ 2 / s ^ 2)) * μ₂ z := by
    have hZ0 : gaussianMass L s c = Z := rfl
    simp only [μ₀, μ₁, μ₂, discreteGaussian_apply, hZ₁, hZ₂, hZ0,
      ← ENNReal.ofReal_div_of_pos hZ_pos,
      ← ENNReal.ofReal_pow (div_nonneg (gaussianWeight_pos _ _).le hZ_pos.le),
      ← ENNReal.ofReal_div_of_pos (div_pos (gaussianWeight_pos _ _) hZ_pos),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hg0 : gaussianWeight s ((z : E) - c) ≠ 0 := (gaussianWeight_pos s _).ne'
    have hsub₁ : (z : E) - (c + (v : E)) = ((z : E) - c) - (v : E) := by abel
    have hsub₂ : (z : E) - (c + (((2 : ℤ) • v : L) : E)) = ((z : E) - c) - (2 : ℝ) • (v : E) := by
      rw [h2v]
      abel
    rw [hsub₁, hsub₂]
    calc
      (gaussianWeight s (((z : E) - c) - (v : E)) / Z) ^ 2 /
          (gaussianWeight s ((z : E) - c) / Z)
          = (gaussianWeight s (((z : E) - c) - (v : E)) ^ 2 /
              gaussianWeight s ((z : E) - c)) / Z := by
            field_simp [hg0, hZ_pos.ne']
      _ = Real.exp (2 * Real.pi * ‖(v : E)‖ ^ 2 / s ^ 2) *
            (gaussianWeight s (((z : E) - c) - (2 : ℝ) • (v : E)) / Z) := by
            rw [gaussianWeight_sub_sq_div s hs ((z : E) - c) (v : E), mul_div_assoc]
  have hchi_nonneg : 0 ≤ Real.exp (2 * Real.pi * ‖(v : E)‖ ^ 2 / s ^ 2) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hchi : Cslib.Probability.PMF.echiSquare μ₁ μ₀ =
      ENNReal.ofReal (Real.exp (2 * Real.pi * ‖(v : E)‖ ^ 2 / s ^ 2) - 1) := by
    refine (ENNReal.add_right_inj ENNReal.one_ne_top).mp ?_
    rw [Cslib.Probability.PMF.one_add_echiSquare_eq_tsum, tsum_congr hratio,
      ENNReal.tsum_mul_left, μ₂.tsum_coe, mul_one, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one hchi_nonneg, add_sub_cancel]
  exact (Cslib.Probability.PMF.closeTo_of_echiSquare_le hchi_nonneg hchi.le).symm

end Cslib.ForMathlib.ZLattice
