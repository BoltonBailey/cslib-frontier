/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Analysis.Lattice.Dual
import CslibFrontier.Foundations.Analysis.Lattice.Fourier
import CslibFrontier.Foundations.Probability.Gaussian.Poisson
import CslibFrontier.Foundations.Probability.Gaussian.Transference

/-!
# Lattice Fourier, periodization, and Poisson summation: boundary regressions

Checks a nonorthogonal sheared lattice of covolume `2` (including a non-dual coordinate frequency
counterexample and opposite phase signs `±i`), a rank-zero lattice `⊥`, and zero-dimensional
(`Fin 0`) Poisson summation.
-/

open MeasureTheory Module ProbabilityTheory
open Cslib.ForMathlib.SchwartzMap (tsum_eq_tsum_fourier_lattice)
open scoped FourierTransform Matrix RealInnerProductSpace

noncomputable section

namespace CslibFrontierTests.LatticePoisson

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def shear : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![2 * x 0 + x 1 / 2, x 1]
  invFun x := ![(x 0 - x 1 / 2) / 2, x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> dsimp; ring
  map_add' x y := by ext i; fin_cases i <;> dsimp; ring
  map_smul' c x := by ext i; fin_cases i <;> dsimp; ring

private def skewBasis : Basis (Fin 2) ℝ Plane :=
  ((Pi.basisFun ℝ (Fin 2)).map shear).map
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv

private abbrev skewLattice : Submodule ℤ Plane := Submodule.span ℤ (Set.range skewBasis)
private def skewBasisInt : Basis (Fin 2) ℤ skewLattice := skewBasis.restrictScalars ℤ

private theorem covolume_skew : ZLattice.covolume skewLattice = 2 := by
  rw [ZLattice.covolume_eq_det_mul_measureReal skewLattice volume skewBasisInt
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
  have hv : volume.real (parallelepiped ℝ (EuclideanSpace.basisFun (Fin 2) ℝ)) = 1 := by
    rw [measureReal_def, OrthonormalBasis.volume_parallelepiped, ENNReal.toReal_one]
  change |_| * volume.real (parallelepiped ℝ (EuclideanSpace.basisFun (Fin 2) ℝ)) = 2
  rw [hv]
  norm_num [skewBasisInt, skewBasis, shear, Basis.det_apply, Matrix.det_fin_two,
    Function.comp_def, Basis.toMatrix_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis_repr]

private def frequency : Plane := WithLp.toLp 2 ![1 / 2, -1 / 4]
private def center : Plane := WithLp.toLp 2 ![1 / 2, 0]

private theorem pairing : ⟪center, frequency⟫ = (1 / 4 : ℝ) := by
  norm_num [center, frequency, PiLp.inner_apply, Fin.sum_univ_two]

-- The standard coordinate vector `(1, 0)` is NOT dual to the sheared lattice (`⟨b₁, e₁⟩ = 1/2`).
example : WithLp.toLp 2 ![1, 0] ∉
    LinearMap.BilinForm.dualSubmodule (innerₗ Plane) skewLattice := by
  intro hw
  have h := Cslib.ForMathlib.ZLattice.fourierChar_inner_eq_one hw
    (⟨skewBasis 1, Submodule.subset_span ⟨1, rfl⟩⟩ : skewLattice)
  have hi : ⟪skewBasis 1, WithLp.toLp 2 ![1, 0]⟫ = (1 / 2 : ℝ) := by
    norm_num [skewBasis, shear, PiLp.inner_apply, Fin.sum_univ_two]
  change Real.fourierChar ⟪skewBasis 1, WithLp.toLp 2 ![1, 0]⟫ = 1 at h
  rw [hi, Real.fourierChar_apply', show 2 * Real.pi * (1 / 2) = Real.pi by ring] at h
  exact Circle.exp_pi_ne_one h

-- Phase signs distinguish `+⟪c, w⟫` (`i`) from `-⟪c, w⟫` (`-i`).
example :
    (Real.fourierChar ⟪center, frequency⟫ : ℂ) = Complex.I ∧
    (Real.fourierChar (-⟪center, frequency⟫) : ℂ) = -Complex.I := by
  refine ⟨?_, ?_⟩
  · rw [pairing, Real.fourierChar_apply]
    convert Complex.exp_pi_div_two_mul_I using 1; congr 1; push_cast; ring
  · rw [pairing, Real.fourierChar_apply]
    convert Complex.exp_neg_pi_div_two_mul_I using 1; congr 1; push_cast; ring

-- Nonunit covolume prefactor `2 ^ 2 / 2 = 2` for width 2 on the sheared lattice.
example : (ZLattice.gaussianMass skewLattice 2 center : ℂ) = 2 *
    ∑' w : LinearMap.BilinForm.dualSubmodule (innerₗ Plane) skewLattice,
      (gaussianWeight (1 / 2) (w : Plane) : ℂ) *
        (Real.fourierChar (-⟪center, (w : Plane)⟫) : ℂ) := by
  have h := ZLattice.gaussianMass_eq_tsum_dual skewLattice 2 (by norm_num) center
  norm_num [covolume_skew] at h
  exact h

-- Rank-zero lattice `⊥` requires no full-rank hypothesis.
example :
    Continuous (ZLattice.gaussianMass (⊥ : Submodule ℤ ℝ) 2) ∧
    Summable (fun w : (⊥ : Submodule ℤ ℝ) =>
      𝓕 (fun x : ℝ => (gaussianWeight 2 x : ℂ)) (w : ℝ)) :=
  ⟨ZLattice.continuous_gaussianMass _ _ (by norm_num),
   Cslib.ForMathlib.ZLattice.summable_fourier_gaussianWeight ⊥ 2 (by norm_num)⟩

-- Zero-dimensional (`Fin 0`) Poisson summation and Gaussian mass `= 1`.
private abbrev Point := EuclideanSpace ℝ (Fin 0)
private def pointBasis : Basis (Fin 0) ℝ Point := (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis
private abbrev pointLattice : Submodule ℤ Point := Submodule.span ℤ (Set.range pointBasis)

private theorem covolume_point : ZLattice.covolume pointLattice = 1 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain pointLattice volume
    (ZSpan.isAddFundamentalDomain pointBasis volume)]
  have hf : ZSpan.fundamentalDomain pointBasis = Set.univ := by
    ext x; simp [ZSpan.fundamentalDomain]
  rw [hf, measureReal_def, volume_euclideanSpace_eq_dirac]; simp

example (f : SchwartzMap Point ℂ) (s : ℝ) (hs : 0 < s) :
    (∑' z : pointLattice, f z) =
      (∑' w : LinearMap.BilinForm.dualSubmodule (innerₗ Point) pointLattice,
        𝓕 (f : Point → ℂ) w) ∧
    (ZLattice.gaussianMass pointLattice s 0 : ℂ) = 1 := by
  refine ⟨by simpa [covolume_point] using tsum_eq_tsum_fourier_lattice f pointLattice 0, ?_⟩
  have h := ZLattice.gaussianMass_eq_tsum_dual pointLattice s hs 0
  have ht : (∑' w : LinearMap.BilinForm.dualSubmodule (innerₗ Point) pointLattice,
      (gaussianWeight (1 / s) (w : Point) : ℂ) *
        (Real.fourierChar (-⟪(0 : Point), (w : Point)⟫) : ℂ)) = 1 := by
    rw [tsum_eq_single 0]
    · simp [gaussianWeight]
    · intro w hw; exact False.elim (hw (Subsingleton.elim _ _))
  rw [ht] at h
  simpa [covolume_point] using h

-- Asymmetric-matrix witness exercising `(B⁻¹)ᵀ` vs `B⁻¹`, dual covolume, and `λ₁ · λ₂` transference
-- on the sheared 2D lattice `skewLattice`.
private def skewMat : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1 / 2; 0, 1]

private theorem skewMat_det : skewMat.det = 2 := by
  norm_num [skewMat, Matrix.det_fin_two]

private theorem skewMat_inv : skewMat⁻¹ = !![1 / 2, -1 / 4; 0, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [skewMat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem skewLattice_eq_span_cols :
    skewLattice =
      Submodule.span ℤ (Set.range fun j : Fin 2 ↦ WithLp.toLp 2 (fun i ↦ skewMat i j)) := by
  have hcol : (skewBasis : Fin 2 → Plane) =
      fun j : Fin 2 ↦ WithLp.toLp 2 (fun i ↦ skewMat i j) := by
    funext j
    ext i
    fin_cases j <;> fin_cases i <;> norm_num [skewBasis, shear, skewMat]
  exact congrArg (fun f : Fin 2 → Plane ↦ Submodule.span ℤ (Set.range f)) hcol

example :
    frequency ∈ LinearMap.BilinForm.dualSubmodule (innerₗ Plane) skewLattice ∧
    WithLp.toLp 2 ![1 / 2, 0] ∉ LinearMap.BilinForm.dualSubmodule (innerₗ Plane) skewLattice ∧
    ZLattice.covolume (LinearMap.BilinForm.dualSubmodule (innerₗ Plane) skewLattice) = 1 / 2 ∧
    1 ≤ ZLattice.minimum skewLattice *
      ZLattice.successiveMinimum (LinearMap.BilinForm.dualSubmodule (innerₗ Plane) skewLattice) 2 ∧
    ZLattice.minimum skewLattice *
      ZLattice.successiveMinimum (LinearMap.BilinForm.dualSubmodule (innerₗ Plane) skewLattice) 2 ≤
        2 := by
  have hdual := skewLattice_eq_span_cols ▸
    ZLattice.dualSubmodule_span_matrix_cols (B := skewMat) (by rw [skewMat_det]; norm_num)
  have hfreq : frequency ∈ LinearMap.BilinForm.dualSubmodule (innerₗ Plane) skewLattice := by
    rw [hdual]
    refine Submodule.subset_span ⟨0, ?_⟩
    ext i
    fin_cases i <;> norm_num [frequency, skewMat_inv]
  have hnot : WithLp.toLp 2 ![1 / 2, 0] ∉
      LinearMap.BilinForm.dualSubmodule (innerₗ Plane) skewLattice := by
    intro hw
    obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hw (skewBasis 1) (Submodule.subset_span ⟨1, rfl⟩))
    have hi : ⟪WithLp.toLp 2 ![1 / 2, 0], skewBasis 1⟫ = (1 / 4 : ℝ) := by
      norm_num [skewBasis, shear, PiLp.inner_apply, Fin.sum_univ_two]
    have hkeq : (k : ℝ) = 1 / 4 := by
      simpa only [innerₗ_apply_apply, algebraMap_int_eq, eq_intCast, hi] using hk
    have hk4 : (4 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (4 : ℝ) * (k : ℝ) = 1)
    omega
  have hcov : ZLattice.covolume (LinearMap.BilinForm.dualSubmodule (innerₗ Plane) skewLattice) =
      1 / 2 := by
    rw [ZLattice.covolume_dualSubmodule skewLattice, covolume_skew]
    norm_num
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have hlo := Cslib.ForMathlib.ZLattice.one_le_minimum_mul_successiveMinimum_dual skewLattice
  have hhi := Cslib.ForMathlib.ZLattice.minimum_mul_successiveMinimum_dual_le skewLattice
  rw [hdim] at hlo hhi
  exact ⟨hfreq, hnot, hcov, hlo, by simpa using hhi⟩

end CslibFrontierTests.LatticePoisson
