/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Lattice.Dual
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Foundations.Probability.IndependentSumNorm -- shake: keep

import CslibFrontier.Foundations.Probability.Gaussian.MassBounds
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Discrete Gaussian moments on lattices

This module establishes the first and second moment bounds for discrete Gaussian distributions
on lattices and the corresponding `MemLp 2` and Bochner integral bridges. The general Hilbert-space
second-moment bound for linear combinations of independent random vectors ([MicciancioRegev2007],
Lemma 2.11) lives in `CslibFrontier.Foundations.Probability.IndependentSumNorm`.

## Main results

* `Cslib.ForMathlib.ZLattice.summable_discreteGaussian_mul_inner_sub`,
  `Cslib.ForMathlib.ZLattice.summable_discreteGaussian_mul_inner_sub_sq`: summability of directional
  first and
  second moments for any discrete `ℤ`-submodule at positive width.
* `Cslib.ForMathlib.ZLattice.tsum_discreteGaussian_mul_inner_sub_eq_dual`,
  `Cslib.ForMathlib.ZLattice.tsum_discreteGaussian_mul_inner_sub_sq_sub_eq_dual`: exact dual-lattice
  Fourier
  series for the directional first and centered second moments of a full-rank discrete Gaussian.
* `Cslib.ForMathlib.ZLattice.abs_tsum_discreteGaussian_mul_inner_sub_le`,
  `Cslib.ForMathlib.ZLattice.abs_tsum_discreteGaussian_mul_inner_sub_sq_sub_le`,
  `ZLattice.abs_tsum_discreteGaussian_mul_inner_sub_le_of_smoothingParameter_le`,
  `ZLattice.abs_tsum_discreteGaussian_mul_inner_sub_sq_sub_le_of_smoothingParameter_le`:
  [MicciancioRegev2007], Lemma 4.2 (pp. 13–14), bounding directional mean and second moment
  around `s² / (2π)` in both dual-mass form (`ρ_{2/s}(L* \ {0}) ≤ ε < 1`) and
  smoothing-parameter form (`2 * η_ε(L) ≤ s`, `0 < ε < 1`).
* `Cslib.ForMathlib.ZLattice.norm_tsum_discreteGaussian_smul_sub_sq_le`,
  `Cslib.ForMathlib.ZLattice.tsum_discreteGaussian_mul_norm_sub_sq_le`,
  `ZLattice.norm_tsum_discreteGaussian_smul_sub_sq_le_of_smoothingParameter_le`,
  `ZLattice.tsum_discreteGaussian_mul_norm_sub_sq_le_of_smoothingParameter_le`:
  [MicciancioRegev2007], Lemma 4.3 (p. 14), bounding the squared norm of the mean vector and
  the expected squared norm in both dual-mass and `2 * η_ε(L) ≤ s` forms.
* `Cslib.ForMathlib.ZLattice.memLp_sub_discreteGaussian`,
  `Cslib.ForMathlib.ZLattice.integral_sub_discreteGaussian_eq_tsum`,
  `Cslib.ForMathlib.ZLattice.integral_norm_sub_sq_discreteGaussian_eq_tsum`: `MemLp 2` and Bochner
  integral
  bridges for `(discreteGaussian L s hs c).toMeasure`.

## References

* [MicciancioRegev2007], Definition 3.1 (p. 10), Lemma 4.2 (pp. 13–14), and Lemma 4.3 (p. 14) of
  the December 27, 2005 author version.

The moment bounds are provided in both dual-mass form `gaussianMass D (2 / s) 0 - 1 ≤ ε` (which
also covers `ε = 0` in dimension zero) and smoothing-parameter form
`2 * smoothingParameter L ε ≤ s` (for `0 < ε < 1`).
-/

public section

noncomputable section

open Module MeasureTheory ProbabilityTheory ZLattice
open scoped ENNReal RealInnerProductSpace

namespace Cslib.ForMathlib.ZLattice

section PointwiseDomination

variable {E : Type*} [NormedAddCommGroup E]

private theorem gaussianWeight_mul_exp_three_quarters (s : ℝ) (x : E) :
    Real.exp (3 * Real.pi / 4 * (‖x‖ / s) ^ 2) * gaussianWeight s x =
      gaussianWeight (2 * s) x := by
  real_log [gaussianWeight]

private theorem norm_mul_gaussianWeight_le (s : ℝ) (hs : 0 < s) (x : E) :
    ‖x‖ * gaussianWeight s x ≤ s * gaussianWeight (2 * s) x := by
  rw [← gaussianWeight_mul_exp_three_quarters s x, ← mul_assoc]
  set r := ‖x‖ / s
  have hexp : r ≤ Real.exp (3 * Real.pi / 4 * r ^ 2) := by
    nlinarith [Real.pi_gt_three, sq_nonneg r, sq_nonneg (r - 1 / 2),
      Real.add_one_le_exp (3 * Real.pi / 4 * r ^ 2)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hs).mp hexp) (gaussianWeight_pos s x).le

private theorem norm_sq_mul_gaussianWeight_le (s : ℝ) (hs : 0 < s) (x : E) :
    ‖x‖ ^ 2 * gaussianWeight s x ≤ s ^ 2 * gaussianWeight (2 * s) x := by
  rw [← gaussianWeight_mul_exp_three_quarters s x, ← mul_assoc]
  set r := ‖x‖ / s
  have hexp : r ^ 2 ≤ Real.exp (3 * Real.pi / 4 * r ^ 2) := by
    nlinarith [Real.pi_gt_three, sq_nonneg r, Real.add_one_le_exp (3 * Real.pi / 4 * r ^ 2)]
  have hexp' : ‖x‖ ^ 2 / s ^ 2 ≤ Real.exp (3 * Real.pi / 4 * r ^ 2) := by
    rwa [← div_pow]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' (sq_pos_of_pos hs)).mp hexp')
    (gaussianWeight_pos s x).le

private theorem gaussianWeight_sub_smul_le [NormedSpace ℝ E]
    (s : ℝ) (hs : 0 < s) (x u : E) {t : ℝ} (ht : |t| ≤ 1) :
    gaussianWeight s (x - t • u) ≤
      Real.exp (Real.pi * ‖u‖ ^ 2 / s ^ 2) * gaussianWeight (2 * s) x := by
  rw [gaussianWeight, gaussianWeight, ← Real.exp_add, Real.exp_le_exp]
  have htri : ‖x‖ ≤ ‖x - t • u‖ + ‖u‖ := by
    have h1 : ‖x‖ ≤ ‖x - t • u‖ + ‖t • u‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - t • u) (t • u)
    rw [norm_smul, Real.norm_eq_abs] at h1
    nlinarith [norm_nonneg u]
  have hsq : ‖x‖ ^ 2 ≤ 4 * ‖x - t • u‖ ^ 2 + 4 * ‖u‖ ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg (x - t • u), norm_nonneg u,
      sq_nonneg (‖x - t • u‖ - ‖u‖)]
  rw [mul_pow]
  field_simp [hs.ne']
  nlinarith [Real.pi_pos]

end PointwiseDomination

section SummabilityAndBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem summable_discreteGaussian_smul_sub
    (L : Submodule ℤ E) [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (c : E) :
    Summable fun x : L ↦ (discreteGaussian L s hs c x).toReal • ((x : E) - c) := by
  refine Summable.of_norm_bounded ((summable_gaussianWeight L (2 * s) (by positivity) c).mul_left
    (s / gaussianMass L s c)) fun x ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, discreteGaussian_apply_toReal,
    div_mul_eq_mul_div, mul_comm, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (norm_mul_gaussianWeight_le s hs ((x : E) - c))
    (gaussianMass_pos L s hs c).le

private theorem summable_discreteGaussian_mul_norm_sub_sq
    (L : Submodule ℤ E) [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (c : E) :
    Summable fun x : L ↦ (discreteGaussian L s hs c x).toReal * ‖(x : E) - c‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
    ((summable_gaussianWeight L (2 * s) (by positivity) c).mul_left (s ^ 2 / gaussianMass L s c))
  rw [discreteGaussian_apply_toReal, div_mul_eq_mul_div, mul_comm, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (norm_sq_mul_gaussianWeight_le s hs ((x : E) - c))
    (gaussianMass_pos L s hs c).le

/-- Directional first moments of a discrete Gaussian are summable for every discrete
`ℤ`-submodule `L` and positive width `s`. -/
theorem summable_discreteGaussian_mul_inner_sub
    (L : Submodule ℤ E) [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (c u : E) :
    Summable fun x : L ↦ (discreteGaussian L s hs c x).toReal * ⟪(x : E) - c, u⟫ := by
  refine ((innerSL ℝ u).summable (summable_discreteGaussian_smul_sub L s hs c)).congr fun x ↦ ?_
  simp only [innerSL_apply_apply, inner_smul_right, real_inner_comm]

private theorem inner_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x u : E) :
    ⟪x, u⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
  simpa only [sq, real_inner_self_eq_norm_sq] using real_inner_mul_inner_self_le x u

/-- Directional second moments of a discrete Gaussian are summable for every discrete
`ℤ`-submodule `L` and positive width `s`. -/
theorem summable_discreteGaussian_mul_inner_sub_sq
    (L : Submodule ℤ E) [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (c u : E) :
    Summable fun x : L ↦ (discreteGaussian L s hs c x).toReal * ⟪(x : E) - c, u⟫ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
    ((summable_discreteGaussian_mul_norm_sub_sq L s hs c).mul_right (‖u‖ ^ 2))
  rw [mul_assoc]
  gcongr
  exact inner_sq_le _ _

/-- The centered displacement `x ↦ (x : E) - c` is square-integrable (`MemLp 2`) under
`(discreteGaussian L s hs c).toMeasure` for every discrete `ℤ`-submodule `L`. -/
theorem memLp_sub_discreteGaussian [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (c : E) :
    MemLp (fun x : L ↦ (x : E) - c) 2 (discreteGaussian L s hs c).toMeasure := by
  have _ : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop),
    ← Measure.sum_smul_dirac (discreteGaussian L s hs c).toMeasure]
  refine integrable_sum_dirac (fun _ ↦ measure_ne_top _ _) ?_
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Real.norm_of_nonneg (sq_nonneg _)] using
    summable_discreteGaussian_mul_norm_sub_sq L s hs c

/-- The Bochner expectation of `(x : E) - c` under `(discreteGaussian L s hs c).toMeasure`
equals the probability-weighted `tsum`. -/
theorem integral_sub_discreteGaussian_eq_tsum [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (c : E) :
    ∫ x : L, ((x : E) - c) ∂(discreteGaussian L s hs c).toMeasure =
      ∑' x : L, (discreteGaussian L s hs c x).toReal • ((x : E) - c) :=
  PMF.integral_eq_tsum (discreteGaussian L s hs c) _
    ((memLp_sub_discreteGaussian L s hs c).integrable one_le_two)

/-- The Bochner expectation of `‖(x : E) - c‖ ^ 2` under `(discreteGaussian L s hs c).toMeasure`
equals the probability-weighted `tsum`. -/
theorem integral_norm_sub_sq_discreteGaussian_eq_tsum [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (c : E) :
    ∫ x : L, ‖(x : E) - c‖ ^ 2 ∂(discreteGaussian L s hs c).toMeasure =
      ∑' x : L, (discreteGaussian L s hs c x).toReal * ‖(x : E) - c‖ ^ 2 := by
  simpa only [smul_eq_mul] using PMF.integral_eq_tsum (discreteGaussian L s hs c) _
    ((memLp_two_iff_integrable_sq_norm (by fun_prop)).mp (memLp_sub_discreteGaussian L s hs c))

end SummabilityAndBridges

section DiscreteMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_gaussianWeight_sub_smul (s : ℝ) (x u : E) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ gaussianWeight s (x - y • u))
      (2 * Real.pi / s ^ 2 * ⟪x - t • u, u⟫ * gaussianWeight s (x - t • u)) t := by
  have hquad (y : ℝ) : gaussianWeight s (x - y • u) =
      Real.exp (-Real.pi * (‖x‖ ^ 2 - 2 * ⟪x, u⟫ * y + ‖u‖ ^ 2 * y ^ 2) / s ^ 2) := by
    rw [gaussianWeight, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    congr 2
    ring
  simp_rw [hquad]
  have hd : HasDerivAt (fun y : ℝ ↦ ‖x‖ ^ 2 - 2 * ⟪x, u⟫ * y + ‖u‖ ^ 2 * y ^ 2)
      (0 - 2 * ⟪x, u⟫ * 1 + ‖u‖ ^ 2 * (2 * t ^ (2 - 1))) t :=
    ((hasDerivAt_const t (‖x‖ ^ 2)).sub ((hasDerivAt_id' t).const_mul (2 * ⟪x, u⟫))).add
      ((hasDerivAt_pow 2 t).const_mul (‖u‖ ^ 2))
  convert ((hd.const_mul (-Real.pi)).div_const (s ^ 2)).exp using 1
  rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  ring

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_inner_mul_gaussianWeight_sub_smul (s : ℝ) (x u : E) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 2 * Real.pi / s ^ 2 * ⟪x - y • u, u⟫ * gaussianWeight s (x - y • u))
      (((2 * Real.pi / s ^ 2) ^ 2 * ⟪x - t • u, u⟫ ^ 2 - 2 * Real.pi / s ^ 2 * ‖u‖ ^ 2) *
        gaussianWeight s (x - t • u)) t := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi / s ^ 2 * ⟪x - y • u, u⟫)
      (-(2 * Real.pi / s ^ 2 * ‖u‖ ^ 2)) t := by
    simp_rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    have h0 : HasDerivAt (fun y : ℝ ↦ ⟪x, u⟫ - y * ‖u‖ ^ 2) (0 - 1 * ‖u‖ ^ 2) t :=
      (hasDerivAt_const t ⟪x, u⟫).sub ((hasDerivAt_id' t).mul_const (‖u‖ ^ 2))
    convert h0.const_mul (2 * Real.pi / s ^ 2) using 1
    ring
  convert hd1.mul (hasDerivAt_gaussianWeight_sub_smul s x u t) using 1
  ring

private theorem hasDerivAt_primal_first
    (L : Submodule ℤ E) [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (c u : E)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y : ℝ ↦ gaussianMass L s (c + y • u))
      (∑' z : L, 2 * Real.pi / s ^ 2 * ⟪(z : E) - c - t • u, u⟫ *
        gaussianWeight s ((z : E) - c - t • u)) t := by
  have hrew : (fun y : ℝ ↦ gaussianMass L s (c + y • u)) =
      fun y : ℝ ↦ ∑' z : L, gaussianWeight s ((z : E) - c - y • u) :=
    funext fun y ↦ tsum_congr fun z ↦ by rw [sub_add_eq_sub_sub]
  rw [hrew]
  let C : ℝ := 2 * Real.pi / s * ‖u‖ * Real.exp (Real.pi * ‖u‖ ^ 2 / (2 * s) ^ 2)
  refine hasDerivAt_tsum_of_isPreconnected
    ((summable_gaussianWeight L (4 * s) (by positivity) c).mul_left C) isOpen_Ioo isPreconnected_Ioo
    (fun z y _ ↦ hasDerivAt_gaussianWeight_sub_smul s ((z : E) - c) u y) (fun z y hy ↦ ?_)
    (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)
    (by simpa only [zero_smul, sub_zero] using summable_gaussianWeight L s hs c) ht
  set v := (z : E) - c - y • u
  have h3 := gaussianWeight_sub_smul_le (2 * s) (by positivity) ((z : E) - c) u
    (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
  rw [show 2 * (2 * s) = 4 * s by ring] at h3
  have hw := (gaussianWeight_pos s v).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / s ^ 2),
    abs_of_nonneg hw]
  have h1 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v u) hw
  have h2 := mul_le_mul_of_nonneg_left (norm_mul_gaussianWeight_le s hs v) (norm_nonneg u)
  have h3' := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ‖u‖ * s)
  have htot := mul_le_mul_of_nonneg_left (by linarith : |⟪v, u⟫| * gaussianWeight s v ≤
    ‖u‖ * s * (Real.exp (Real.pi * ‖u‖ ^ 2 / (2 * s) ^ 2) * gaussianWeight (4 * s) ((z : E) - c)))
    (by positivity : 0 ≤ 2 * Real.pi / s ^ 2)
  rw [mul_assoc]
  refine htot.trans_eq ?_
  dsimp only [C]
  field_simp [hs.ne']

private theorem hasDerivAt_primal_second
    (L : Submodule ℤ E) [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (c u : E) :
    HasDerivAt
      (fun y : ℝ ↦ ∑' z : L, 2 * Real.pi / s ^ 2 * ⟪(z : E) - c - y • u, u⟫ *
        gaussianWeight s ((z : E) - c - y • u))
      (∑' z : L,
        ((2 * Real.pi / s ^ 2) ^ 2 * ⟪(z : E) - c, u⟫ ^ 2 - 2 * Real.pi / s ^ 2 * ‖u‖ ^ 2) *
          gaussianWeight s ((z : E) - c)) 0 := by
  let C : ℝ := ((2 * Real.pi / s) ^ 2 * ‖u‖ ^ 2 + 2 * Real.pi / s ^ 2 * ‖u‖ ^ 2) *
    Real.exp (Real.pi * ‖u‖ ^ 2 / (2 * s) ^ 2)
  have h := hasDerivAt_tsum_of_isPreconnected
    ((summable_gaussianWeight L (4 * s) (by positivity) c).mul_left C) isOpen_Ioo isPreconnected_Ioo
    (fun z y _ ↦ hasDerivAt_inner_mul_gaussianWeight_sub_smul s ((z : E) - c) u y) (fun z y hy ↦ ?_)
    (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num) ?_
    (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)
  · simpa only [zero_smul, sub_zero] using h
  · set v := (z : E) - c - y • u
    have hw := (gaussianWeight_pos s v).le
    have h3 := gaussianWeight_sub_smul_le (2 * s) (by positivity) ((z : E) - c) u
      (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
    rw [show 2 * (2 * s) = 4 * s by ring] at h3
    have h1 := mul_le_mul_of_nonneg_right (inner_sq_le v u) hw
    have h2 := mul_le_mul_of_nonneg_left (norm_sq_mul_gaussianWeight_le s hs v) (sq_nonneg ‖u‖)
    have ht1 : (2 * Real.pi / s ^ 2) ^ 2 * ⟪v, u⟫ ^ 2 * gaussianWeight s v ≤
        (2 * Real.pi / s) ^ 2 * ‖u‖ ^ 2 * gaussianWeight (2 * s) v := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (by linarith : ⟪v, u⟫ ^ 2 * gaussianWeight s v ≤
        ‖u‖ ^ 2 * s ^ 2 * gaussianWeight (2 * s) v)
        (sq_nonneg (2 * Real.pi / s ^ 2))).trans_eq (by field_simp [hs.ne'])
    have ht2 := mul_le_mul_of_nonneg_left (gaussianWeight_le_of_le hs (t := 2 * s) (by linarith) v)
      (by positivity : 0 ≤ 2 * Real.pi / s ^ 2 * ‖u‖ ^ 2)
    have habs : |(2 * Real.pi / s ^ 2) ^ 2 * ⟪v, u⟫ ^ 2 - 2 * Real.pi / s ^ 2 * ‖u‖ ^ 2| ≤
        (2 * Real.pi / s ^ 2) ^ 2 * ⟪v, u⟫ ^ 2 + 2 * Real.pi / s ^ 2 * ‖u‖ ^ 2 :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    dsimp only [C]
    nlinarith [mul_le_mul_of_nonneg_right habs hw,
      mul_le_mul_of_nonneg_left h3
        (by positivity : 0 ≤ (2 * Real.pi / s) ^ 2 * ‖u‖ ^ 2 + 2 * Real.pi / s ^ 2 * ‖u‖ ^ 2)]
  · exact ((summable_discreteGaussian_mul_inner_sub L s hs c u).mul_left
      (2 * Real.pi / s ^ 2 * gaussianMass L s c)).congr fun z ↦ by
        simp only [zero_smul, sub_zero, discreteGaussian_apply_toReal]
        field_simp [(gaussianMass_pos L s hs c).ne']

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_dual_phase (c u w : E) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 2 * Real.pi * ⟪c, w⟫ + 2 * Real.pi * ⟪u, w⟫ * z)
      (2 * Real.pi * ⟪u, w⟫) y := by
  simpa only [mul_one] using
    ((hasDerivAt_id' y).const_mul (2 * Real.pi * ⟪u, w⟫)).const_add (2 * Real.pi * ⟪c, w⟫)

omit [FiniteDimensional ℝ E] in
private theorem norm_dual_moment_term_le
    {C a b trig gw gw2 : ℝ} (hC : 0 ≤ C) (ha : |a| ≤ b) (htrig : |trig| ≤ 1)
    (hgw : 0 ≤ gw) (hdom : b * gw ≤ gw2) :
    ‖C * a * gw * trig‖ ≤ C * gw2 := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hC, abs_of_nonneg hgw]
  have hb : 0 ≤ b := (abs_nonneg a).trans ha
  calc C * |a| * gw * |trig| ≤ C * b * gw * 1 := by gcongr
    _ = C * (b * gw) := by ring
    _ ≤ C * gw2 := by gcongr

omit [FiniteDimensional ℝ E] in
private theorem norm_dual_first_term_le (s : ℝ) (hs : 0 < s) (c u w : E) (y : ℝ) :
    ‖-(2 * Real.pi * ⟪u, w⟫) * gaussianWeight (1 / s) w *
        Real.sin (2 * Real.pi * ⟪c, w⟫ + 2 * Real.pi * ⟪u, w⟫ * y)‖ ≤
      (2 * Real.pi * ‖u‖ / s) * gaussianWeight (2 / s) w := by
  have hdom := norm_mul_gaussianWeight_le (1 / s) (one_div_pos.mpr hs) w
  rw [show 2 * (1 / s) = 2 / s by ring] at hdom
  rw [neg_mul, neg_mul, norm_neg]
  exact (norm_dual_moment_term_le (by positivity : 0 ≤ 2 * Real.pi)
    (abs_real_inner_le_norm u w) (Real.abs_sin_le_one _) (gaussianWeight_pos _ _).le
    (gw2 := ‖u‖ * (1 / s * gaussianWeight (2 / s) w))
    (by
      rw [mul_assoc]
      gcongr)).trans_eq (by ring)

private theorem hasDerivAt_dual_first
    (D : Submodule ℤ E) [DiscreteTopology D] (s : ℝ) (hs : 0 < s) (c u : E) (t : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ∑' w : D, gaussianWeight (1 / s) (w : E) *
        Real.cos (2 * Real.pi * ⟪c, (w : E)⟫ + 2 * Real.pi * ⟪u, (w : E)⟫ * y))
      (∑' w : D, -(2 * Real.pi * ⟪u, (w : E)⟫) * gaussianWeight (1 / s) (w : E) *
        Real.sin (2 * Real.pi * ⟪c, (w : E)⟫ + 2 * Real.pi * ⟪u, (w : E)⟫ * t)) t := by
  have hu_sum : Summable fun w : D ↦ (2 * Real.pi * ‖u‖ / s) * gaussianWeight (2 / s) (w : E) := by
    simpa only [sub_zero] using
      (summable_gaussianWeight D (2 / s) (by positivity) 0).mul_left (2 * Real.pi * ‖u‖ / s)
  refine hasDerivAt_tsum (y₀ := (0 : ℝ)) hu_sum (fun w y ↦ ?_)
    (fun w y ↦ norm_dual_first_term_le s hs c u (w : E) y) ?_ t
  · convert ((hasDerivAt_dual_phase c u (w : E) y).cos).const_mul
      (gaussianWeight (1 / s) (w : E)) using 1
    ring
  · refine Summable.of_norm_bounded (g := fun w : D ↦ gaussianWeight (1 / s) (w : E))
      (by simpa only [sub_zero] using summable_gaussianWeight D (1 / s) (one_div_pos.mpr hs) 0)
      fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianWeight_pos _ _).le]
    exact mul_le_of_le_one_right (gaussianWeight_pos _ _).le (Real.abs_cos_le_one _)

private theorem hasDerivAt_dual_second
    (D : Submodule ℤ E) [DiscreteTopology D] (s : ℝ) (hs : 0 < s) (c u : E) (t : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ∑' w : D, -(2 * Real.pi * ⟪u, (w : E)⟫) * gaussianWeight (1 / s) (w : E) *
        Real.sin (2 * Real.pi * ⟪c, (w : E)⟫ + 2 * Real.pi * ⟪u, (w : E)⟫ * y))
      (∑' w : D, -((2 * Real.pi * ⟪u, (w : E)⟫) ^ 2) * gaussianWeight (1 / s) (w : E) *
        Real.cos (2 * Real.pi * ⟪c, (w : E)⟫ + 2 * Real.pi * ⟪u, (w : E)⟫ * t)) t := by
  have hu_sum :
      Summable fun w : D ↦ ((2 * Real.pi * ‖u‖) ^ 2 / s ^ 2) * gaussianWeight (2 / s) (w : E) := by
    simpa only [sub_zero] using
      (summable_gaussianWeight D (2 / s) (by positivity) 0).mul_left
        ((2 * Real.pi * ‖u‖) ^ 2 / s ^ 2)
  refine hasDerivAt_tsum (F := ℝ) (y₀ := (0 : ℝ))
    (g' := fun w : D ↦ fun y : ℝ ↦ -((2 * Real.pi * ⟪u, (w : E)⟫) ^ 2) *
      gaussianWeight (1 / s) (w : E) *
      Real.cos (2 * Real.pi * ⟪c, (w : E)⟫ + 2 * Real.pi * ⟪u, (w : E)⟫ * y))
    hu_sum (fun w y ↦ ?_) (fun w y ↦ ?_) ?_ t
  · convert ((hasDerivAt_dual_phase c u (w : E) y).sin).const_mul
      (-(2 * Real.pi * ⟪u, (w : E)⟫) * gaussianWeight (1 / s) (w : E)) using 1
    ring
  · have hdom := norm_sq_mul_gaussianWeight_le (1 / s) (one_div_pos.mpr hs) (w : E)
    rw [show 2 * (1 / s) = 2 / s by ring] at hdom
    rw [neg_mul, neg_mul, norm_neg, mul_pow]
    refine (norm_dual_moment_term_le (by positivity : 0 ≤ (2 * Real.pi) ^ 2)
      ((abs_of_nonneg (sq_nonneg _)).trans_le (inner_sq_le u (w : E)))
      (Real.abs_cos_le_one _) (gaussianWeight_pos _ _).le
      (gw2 := ‖u‖ ^ 2 * ((1 / s) ^ 2 * gaussianWeight (2 / s) (w : E)))
      (by
        rw [mul_assoc]
        gcongr)).trans_eq ?_
    rw [div_pow, one_pow]
    ring
  · exact Summable.of_norm_bounded
      (by simpa only [sub_zero] using
        (summable_gaussianWeight D (2 / s) (by positivity) 0).mul_left (2 * Real.pi * ‖u‖ / s))
      fun w ↦ norm_dual_first_term_le s hs c u (w : E) 0

private theorem primal_eq_dual_first_deriv [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c u : E) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (∑' z : L, 2 * Real.pi / s ^ 2 * ⟪(z : E) - c - t • u, u⟫ *
        gaussianWeight s ((z : E) - c - t • u)) =
      s ^ finrank ℝ E / covolume L *
        ∑' w : LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
          -(2 * Real.pi * ⟪u, (w : E)⟫) * gaussianWeight (1 / s) (w : E) *
            Real.sin (2 * Real.pi * ⟪c, (w : E)⟫ + 2 * Real.pi * ⟪u, (w : E)⟫ * t) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have _ : DiscreteTopology D := discreteTopology_dualSubmodule L
  have h1 := hasDerivAt_primal_first L s hs c u ht
  have heq :
      (fun y : ℝ ↦ gaussianMass L s (c + y • u)) =
        fun y : ℝ ↦ s ^ finrank ℝ E / covolume L *
          ∑' w : D, gaussianWeight (1 / s) (w : E) *
            Real.cos (2 * Real.pi * ⟪c, (w : E)⟫ + 2 * Real.pi * ⟪u, (w : E)⟫ * y) := by
    funext y
    rw [gaussianMass_eq_tsum_dual_cos L s hs (c + y • u)]
    congr 1
    exact tsum_congr fun w ↦ by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      congr 2
      ring
  rw [heq] at h1
  exact h1.unique ((hasDerivAt_dual_first D s hs c u t).const_mul (s ^ finrank ℝ E / covolume L))

private theorem primal_eq_dual_second_deriv [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c u : E) :
    (∑' z : L,
        ((2 * Real.pi / s ^ 2) ^ 2 * ⟪(z : E) - c, u⟫ ^ 2 - 2 * Real.pi / s ^ 2 * ‖u‖ ^ 2) *
          gaussianWeight s ((z : E) - c)) =
      s ^ finrank ℝ E / covolume L *
        ∑' w : LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
          -((2 * Real.pi * ⟪u, (w : E)⟫) ^ 2) * gaussianWeight (1 / s) (w : E) *
            Real.cos (2 * Real.pi * ⟪c, (w : E)⟫) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have _ : DiscreteTopology D := discreteTopology_dualSubmodule L
  have hcongr :
      (fun y : ℝ ↦ ∑' z : L, 2 * Real.pi / s ^ 2 * ⟪(z : E) - c - y • u, u⟫ *
          gaussianWeight s ((z : E) - c - y • u)) =ᶠ[nhds 0]
        fun y : ℝ ↦ s ^ finrank ℝ E / covolume L *
          ∑' w : D, -(2 * Real.pi * ⟪u, (w : E)⟫) * gaussianWeight (1 / s) (w : E) *
            Real.sin (2 * Real.pi * ⟪c, (w : E)⟫ + 2 * Real.pi * ⟪u, (w : E)⟫ * y) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with y hy
    exact primal_eq_dual_first_deriv L s hs c u hy
  have h := ((hasDerivAt_primal_second L s hs c u).congr_of_eventuallyEq hcongr.symm).unique
    ((hasDerivAt_dual_second D s hs c u 0).const_mul (s ^ finrank ℝ E / covolume L))
  simpa only [mul_zero, add_zero] using h

private theorem abs_tsum_dual_le_of_bound [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c : E) (ε : ℝ) (hε : ε < 1)
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (2 / s) 0 - 1 ≤ ε)
    {C : ℝ} (hC : 0 ≤ C)
    (g : LinearMap.BilinForm.dualSubmodule (innerₗ E) L → ℝ)
    (hg0 : g 0 = 0)
    (hbound : ∀ w, ‖g w‖ ≤ C * gaussianWeight (2 / s) (w : E)) :
    |(s ^ finrank ℝ E / covolume L / gaussianMass L s c) * ∑' w, g w| ≤
      ε / (1 - ε) * C := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have _ : DiscreteTopology D := discreteTopology_dualSubmodule L
  have hcv : 0 < covolume L := covolume_pos L volume
  have hm : 0 < gaussianMass L s c := gaussianMass_pos L s hs c
  have hmono : gaussianMass D (1 / s) 0 - 1 ≤ gaussianMass D (2 / s) 0 - 1 :=
    sub_le_sub_right
      (gaussianMass_le_of_le D (one_div_pos.mpr hs)
        (div_le_div_of_nonneg_right (by norm_num) hs.le) 0) 1
  have hlo := (gaussianMass_mem_Icc_of_dual_mass_le L s hs ε (hmono.trans hdual) c).1
  have h1m : 0 < 1 - ε := sub_pos.mpr hε
  have hscale : s ^ finrank ℝ E / covolume L / gaussianMass L s c ≤ 1 / (1 - ε) := by
    rw [div_le_div_iff₀ hm h1m, one_mul]
    exact hlo
  have hsum_dom : Summable fun w : D ↦ C * gaussianWeight (2 / s) (w : E) := by
    simpa only [sub_zero] using (summable_gaussianWeight D (2 / s) (by positivity) 0).mul_left C
  have hsum_g : Summable g := Summable.of_norm_bounded hsum_dom hbound
  have hsum_abs : |∑' w : D, g w| ≤ C * (gaussianMass D (2 / s) 0 - 1) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {w : D | w ≠ 0}) fun w hw h ↦ hw (h ▸ hg0),
      ← Real.norm_eq_abs, gaussianMass_zero_sub_one_eq_tsum D (2 / s) (by positivity),
      ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm (hsum_g.norm.subtype _)).trans
      (Summable.tsum_le_tsum (fun w ↦ hbound w) (hsum_g.norm.subtype _) (hsum_dom.subtype _))
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc
    (s ^ finrank ℝ E / covolume L / gaussianMass L s c) * |∑' w : D, g w|
        ≤ (1 / (1 - ε)) * (C * (gaussianMass D (2 / s) 0 - 1)) := by gcongr
    _ ≤ (1 / (1 - ε)) * (C * ε) := by gcongr
    _ = ε / (1 - ε) * C := by ring

private theorem tsum_mul_gaussianWeight_eq
    (L : Submodule ℤ E) [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (c : E) (f : L → ℝ) :
    (∑' z : L, f z * gaussianWeight s ((z : E) - c)) =
      gaussianMass L s c * ∑' z : L, (discreteGaussian L s hs c z).toReal * f z := by
  rw [← tsum_mul_left]
  exact tsum_congr fun z ↦ by
    rw [discreteGaussian_apply_toReal]
    field_simp [(gaussianMass_pos L s hs c).ne']

/-- Exact dual-lattice sine series for the directional first moment of a shifted full-rank
discrete Gaussian `D_{L, s, c}`, obtained by differentiating Poisson summation once. -/
theorem tsum_discreteGaussian_mul_inner_sub_eq_dual [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c u : E) :
    (∑' z : L, (discreteGaussian L s hs c z).toReal * ⟪(z : E) - c, u⟫) =
      (s ^ finrank ℝ E / covolume L / gaussianMass L s c) *
        ∑' w : LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
          -(s ^ 2 * ⟪u, (w : E)⟫ * gaussianWeight (1 / s) (w : E) *
            Real.sin (2 * Real.pi * ⟪c, (w : E)⟫)) := by
  have h0 := primal_eq_dual_first_deriv L s hs c u (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)
  simp only [zero_smul, sub_zero, mul_zero, add_zero] at h0
  have hlhs :
      (∑' z : L, 2 * Real.pi / s ^ 2 * ⟪(z : E) - c, u⟫ * gaussianWeight s ((z : E) - c)) =
        2 * Real.pi / s ^ 2 * gaussianMass L s c *
          ∑' z : L, (discreteGaussian L s hs c z).toReal * ⟪(z : E) - c, u⟫ := by
    simp_rw [mul_assoc, tsum_mul_left, tsum_mul_gaussianWeight_eq L s hs c]
  apply mul_left_cancel₀ (mul_ne_zero (by positivity : (2 * Real.pi / s ^ 2 : ℝ) ≠ 0)
    (gaussianMass_pos L s hs c).ne')
  rw [← hlhs, h0, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun w ↦ by
    field_simp [Real.pi_pos.ne', hs.ne', (covolume_pos L volume).ne',
      (gaussianMass_pos L s hs c).ne']

/-- Exact dual-lattice cosine series for the centered directional second moment of a shifted
full-rank discrete Gaussian `D_{L, s, c}`, obtained by differentiating Poisson summation twice. -/
theorem tsum_discreteGaussian_mul_inner_sub_sq_sub_eq_dual [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c u : E) :
    (∑' z : L, (discreteGaussian L s hs c z).toReal * ⟪(z : E) - c, u⟫ ^ 2) -
        ‖u‖ ^ 2 * s ^ 2 / (2 * Real.pi) =
      (s ^ finrank ℝ E / covolume L / gaussianMass L s c) *
        ∑' w : LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
          -(s ^ 4 * ⟪u, (w : E)⟫ ^ 2 * gaussianWeight (1 / s) (w : E) *
            Real.cos (2 * Real.pi * ⟪c, (w : E)⟫)) := by
  have h0 := primal_eq_dual_second_deriv L s hs c u
  have hsum_sq : Summable fun z : L ↦ ⟪(z : E) - c, u⟫ ^ 2 * gaussianWeight s ((z : E) - c) :=
    ((summable_discreteGaussian_mul_inner_sub_sq L s hs c u).mul_left (gaussianMass L s c)).congr
      fun z ↦ by
        rw [discreteGaussian_apply_toReal]
        field_simp [(gaussianMass_pos L s hs c).ne']
  have hlhs :
      (∑' z : L, ((2 * Real.pi / s ^ 2) ^ 2 * ⟪(z : E) - c, u⟫ ^ 2 -
          2 * Real.pi / s ^ 2 * ‖u‖ ^ 2) * gaussianWeight s ((z : E) - c)) =
        (2 * Real.pi / s ^ 2) ^ 2 * gaussianMass L s c *
          ((∑' z : L, (discreteGaussian L s hs c z).toReal * ⟪(z : E) - c, u⟫ ^ 2) -
            ‖u‖ ^ 2 * s ^ 2 / (2 * Real.pi)) := by
    simp_rw [sub_mul, mul_assoc]
    rw [(hsum_sq.mul_left _).tsum_sub
        (((summable_gaussianWeight L s hs c).mul_left (‖u‖ ^ 2)).mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_gaussianWeight_eq L s hs c]
    change (2 * Real.pi / s ^ 2) ^ 2 * (gaussianMass L s c * _) -
      2 * Real.pi / s ^ 2 * (‖u‖ ^ 2 * gaussianMass L s c) = _
    field_simp [Real.pi_pos.ne', hs.ne']
  apply mul_left_cancel₀ (mul_ne_zero (by positivity : ((2 * Real.pi / s ^ 2) ^ 2 : ℝ) ≠ 0)
    (gaussianMass_pos L s hs c).ne')
  rw [← hlhs, h0, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun w ↦ by
    field_simp [Real.pi_pos.ne', hs.ne', (covolume_pos L volume).ne',
      (gaussianMass_pos L s hs c).ne']

/-- Dual-mass step toward [MicciancioRegev2007], Lemma 4.2 (first moment, pp. 13–14 of the
December 27, 2005 author version), stated directly under `ρ_{2/s}(L* \ {0}) ≤ ε < 1` rather than
the `2 * η_ε(L) ≤ s` endpoint: for any full-rank discrete lattice `L`, width `s > 0`, center `c`,
unit vector `u`, and `ε < 1` with `ρ_{2/s}(L* \ {0}) ≤ ε` (which automatically implies `0 ≤ ε`),
the directional expectation `|𝔼_{x ~ D_{L,s,c}}[⟪x - c, u⟫]|` is at most `ε / (1 - ε) * s`.
Holds in all dimensions including `0`. -/
theorem abs_tsum_discreteGaussian_mul_inner_sub_le
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c u : E) (hu : ‖u‖ = 1) (ε : ℝ) (hε : ε < 1)
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (2 / s) 0 - 1 ≤ ε) :
    |∑' x : L, (discreteGaussian L s hs c x).toReal * ⟪(x : E) - c, u⟫| ≤
      ε / (1 - ε) * s := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  rw [tsum_discreteGaussian_mul_inner_sub_eq_dual L s hs c u]
  refine abs_tsum_dual_le_of_bound L s hs c ε hε hdual hs.le _ (by simp) fun w ↦ ?_
  have hdom := norm_mul_gaussianWeight_le (1 / s) (one_div_pos.mpr hs) (w : E)
  rw [show 2 * (1 / s) = 2 / s by ring] at hdom
  rw [norm_neg]
  exact (norm_dual_moment_term_le (sq_nonneg s)
    (by simpa only [hu, one_mul] using abs_real_inner_le_norm u (w : E))
    (Real.abs_sin_le_one _) (gaussianWeight_pos _ _).le hdom).trans_eq (by field_simp [hs.ne'])

/-- Dual-mass step toward [MicciancioRegev2007], Lemma 4.2 (second moment, pp. 13–14 of the
December 27, 2005 author version), stated directly under `ρ_{2/s}(L* \ {0}) ≤ ε < 1` rather than
the `2 * η_ε(L) ≤ s` endpoint: for any full-rank discrete lattice `L`, width `s > 0`, center `c`,
unit vector `u`, and `ε < 1` with `ρ_{2/s}(L* \ {0}) ≤ ε` (which automatically implies `0 ≤ ε`),
`|𝔼_{x ~ D_{L,s,c}}[⟪x - c, u⟫²] - s² / (2π)| ≤ ε / (1 - ε) * s²`.
Holds in all dimensions including `0`. -/
theorem abs_tsum_discreteGaussian_mul_inner_sub_sq_sub_le
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c u : E) (hu : ‖u‖ = 1) (ε : ℝ) (hε : ε < 1)
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (2 / s) 0 - 1 ≤ ε) :
    |(∑' x : L, (discreteGaussian L s hs c x).toReal * ⟪(x : E) - c, u⟫ ^ 2) -
        s ^ 2 / (2 * Real.pi)| ≤
      ε / (1 - ε) * s ^ 2 := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hval := tsum_discreteGaussian_mul_inner_sub_sq_sub_eq_dual L s hs c u
  rw [hu, one_pow, one_mul] at hval
  rw [hval]
  refine abs_tsum_dual_le_of_bound L s hs c ε hε hdual (sq_nonneg s) _ (by simp) fun w ↦ ?_
  have hdom := norm_sq_mul_gaussianWeight_le (1 / s) (one_div_pos.mpr hs) (w : E)
  rw [show 2 * (1 / s) = 2 / s by ring] at hdom
  rw [norm_neg]
  exact (norm_dual_moment_term_le (by positivity : 0 ≤ s ^ 4)
    (by
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [hu, one_pow, one_mul] using inner_sq_le u (w : E))
    (Real.abs_cos_le_one _) (gaussianWeight_pos _ _).le hdom).trans_eq (by field_simp [hs.ne'])

/-- Dual-mass step toward [MicciancioRegev2007], Lemma 4.3 (squared norm of mean, p. 14 of the
December 27, 2005 author version), stated directly under `ρ_{2/s}(L* \ {0}) ≤ ε < 1` rather than
the `2 * η_ε(L) ≤ s` endpoint: `‖𝔼_{x ~ D_{L,s,c}}[x - c]‖² ≤ (ε / (1 - ε))² * s² * finrank ℝ E`.
Holds in all dimensions including `0`. -/
theorem norm_tsum_discreteGaussian_smul_sub_sq_le
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c : E) (ε : ℝ) (hε : ε < 1)
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (2 / s) 0 - 1 ≤ ε) :
    ‖∑' x : L, (discreteGaussian L s hs c x).toReal • ((x : E) - c)‖ ^ 2 ≤
      (ε / (1 - ε)) ^ 2 * s ^ 2 * finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  rw [← b.sum_sq_inner_left]
  refine (Finset.sum_le_card_nsmul Finset.univ _ ((ε / (1 - ε) * s) ^ 2) fun i _ ↦ ?_).trans_eq ?_
  · have hmap : ⟪∑' x : L, (discreteGaussian L s hs c x).toReal • ((x : E) - c), b i⟫ =
        ∑' x : L, (discreteGaussian L s hs c x).toReal * ⟪(x : E) - c, b i⟫ := by
      rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ) (b i),
        (innerSL ℝ (b i)).map_tsum (summable_discreteGaussian_smul_sub L s hs c)]
      exact tsum_congr fun x ↦ by
        simp only [innerSL_apply_apply, real_inner_comm, inner_smul_left, RCLike.conj_to_real]
    rw [hmap, ← sq_abs]
    gcongr
    exact abs_tsum_discreteGaussian_mul_inner_sub_le L s hs c (b i) (b.orthonormal.1 i) ε hε hdual
  · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- Dual-mass step toward [MicciancioRegev2007], Lemma 4.3 (expected squared norm, p. 14 of the
December 27, 2005 author version), stated directly under `ρ_{2/s}(L* \ {0}) ≤ ε < 1` rather than
the `2 * η_ε(L) ≤ s` endpoint:
`𝔼_{x ~ D_{L,s,c}}[‖x - c‖²] ≤ (1 / (2π) + ε / (1 - ε)) * s² * finrank ℝ E`.
Holds in all dimensions including `0`. -/
theorem tsum_discreteGaussian_mul_norm_sub_sq_le
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c : E) (ε : ℝ) (hε : ε < 1)
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (2 / s) 0 - 1 ≤ ε) :
    (∑' x : L, (discreteGaussian L s hs c x).toReal * ‖(x : E) - c‖ ^ 2) ≤
      (1 / (2 * Real.pi) + ε / (1 - ε)) * s ^ 2 * finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hrew : (fun x : L ↦ (discreteGaussian L s hs c x).toReal * ‖(x : E) - c‖ ^ 2) =
      fun x : L ↦ ∑ i : Fin (finrank ℝ E),
        (discreteGaussian L s hs c x).toReal * ⟪(x : E) - c, b i⟫ ^ 2 :=
    funext fun x ↦ by rw [← b.sum_sq_inner_left, Finset.mul_sum]
  rw [hrew, Summable.tsum_finsetSum fun i _ ↦
    summable_discreteGaussian_mul_inner_sub_sq L s hs c (b i)]
  refine (Finset.sum_le_card_nsmul Finset.univ _ ((1 / (2 * Real.pi) + ε / (1 - ε)) * s ^ 2)
    fun i _ ↦ ?_).trans_eq ?_
  · have := (abs_le.mp (abs_tsum_discreteGaussian_mul_inner_sub_sq_sub_le L s hs c (b i)
      (b.orthonormal.1 i) ε hε hdual)).2
    linarith [show s ^ 2 / (2 * Real.pi) + ε / (1 - ε) * s ^ 2 =
      (1 / (2 * Real.pi) + ε / (1 - ε)) * s ^ 2 by ring]
  · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

private theorem dual_mass_two_div_le_of_two_mul_smoothingParameter_le
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s ε : ℝ} (hs : 0 < s) (hε0 : 0 < ε) (hη : 2 * smoothingParameter L ε ≤ s) :
    gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (2 / s) 0 - 1 ≤ ε := by
  have h := (smoothingParameter_le_iff L (half_pos hs) hε0).mp (by linarith)
  simpa only [one_div_div] using h

end DiscreteMoments

end Cslib.ForMathlib.ZLattice

namespace ZLattice

open Cslib.ForMathlib.ZLattice

section DiscreteMomentsSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Micciancio–Regev Lemma 4.2 (first directional moment, [MicciancioRegev2007], pp. 13–14 of
the December 27, 2005 author version): for any full-rank discrete lattice `L`, width `s > 0`,
center `c`, unit vector `u`, and `0 < ε < 1` with `2 * η_ε(L) ≤ s`,
`|𝔼_{x ~ D_{L,s,c}}[⟪x - c, u⟫]| ≤ ε / (1 - ε) * s`. Holds in all dimensions including `0`. -/
theorem abs_tsum_discreteGaussian_mul_inner_sub_le_of_smoothingParameter_le
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c u : E) (hu : ‖u‖ = 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1) (hη : 2 * smoothingParameter L ε ≤ s) :
    |∑' x : L, (discreteGaussian L s hs c x).toReal * ⟪(x : E) - c, u⟫| ≤
      ε / (1 - ε) * s :=
  abs_tsum_discreteGaussian_mul_inner_sub_le L s hs c u hu ε hε
    (dual_mass_two_div_le_of_two_mul_smoothingParameter_le L hs hε0 hη)

/-- Micciancio–Regev Lemma 4.2 (second directional moment, [MicciancioRegev2007], pp. 13–14 of
the December 27, 2005 author version): for any full-rank discrete lattice `L`, width `s > 0`,
center `c`, unit vector `u`, and `0 < ε < 1` with `2 * η_ε(L) ≤ s`,
`|𝔼_{x ~ D_{L,s,c}}[⟪x - c, u⟫²] - s² / (2π)| ≤ ε / (1 - ε) * s²`. Holds in all dimensions
including `0`. -/
theorem abs_tsum_discreteGaussian_mul_inner_sub_sq_sub_le_of_smoothingParameter_le
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c u : E) (hu : ‖u‖ = 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1) (hη : 2 * smoothingParameter L ε ≤ s) :
    |(∑' x : L, (discreteGaussian L s hs c x).toReal * ⟪(x : E) - c, u⟫ ^ 2) -
        s ^ 2 / (2 * Real.pi)| ≤
      ε / (1 - ε) * s ^ 2 :=
  abs_tsum_discreteGaussian_mul_inner_sub_sq_sub_le L s hs c u hu ε hε
    (dual_mass_two_div_le_of_two_mul_smoothingParameter_le L hs hε0 hη)

/-- Micciancio–Regev Lemma 4.3 (squared norm of mean, [MicciancioRegev2007], p. 14 of the
December 27, 2005 author version): for any full-rank discrete lattice `L`, width `s > 0`,
center `c`, and `0 < ε < 1` with `2 * η_ε(L) ≤ s`,
`‖𝔼_{x ~ D_{L,s,c}}[x - c]‖² ≤ (ε / (1 - ε))² * s² * finrank ℝ E`. Holds in all dimensions
including `0`. -/
theorem norm_tsum_discreteGaussian_smul_sub_sq_le_of_smoothingParameter_le
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c : E)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1) (hη : 2 * smoothingParameter L ε ≤ s) :
    ‖∑' x : L, (discreteGaussian L s hs c x).toReal • ((x : E) - c)‖ ^ 2 ≤
      (ε / (1 - ε)) ^ 2 * s ^ 2 * finrank ℝ E :=
  norm_tsum_discreteGaussian_smul_sub_sq_le L s hs c ε hε
    (dual_mass_two_div_le_of_two_mul_smoothingParameter_le L hs hε0 hη)

/-- Micciancio–Regev Lemma 4.3 (expected squared norm, [MicciancioRegev2007], p. 14 of the
December 27, 2005 author version): for any full-rank discrete lattice `L`, width `s > 0`,
center `c`, and `0 < ε < 1` with `2 * η_ε(L) ≤ s`,
`𝔼_{x ~ D_{L,s,c}}[‖x - c‖²] ≤ (1 / (2π) + ε / (1 - ε)) * s² * finrank ℝ E`. Holds in all
dimensions including `0`. -/
theorem tsum_discreteGaussian_mul_norm_sub_sq_le_of_smoothingParameter_le
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c : E)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1) (hη : 2 * smoothingParameter L ε ≤ s) :
    (∑' x : L, (discreteGaussian L s hs c x).toReal * ‖(x : E) - c‖ ^ 2) ≤
      (1 / (2 * Real.pi) + ε / (1 - ε)) * s ^ 2 * finrank ℝ E :=
  tsum_discreteGaussian_mul_norm_sub_sq_le L s hs c ε hε
    (dual_mass_two_div_le_of_two_mul_smoothingParameter_le L hs hε0 hη)

end DiscreteMomentsSmoothing

end ZLattice
