/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Invariance
public import CslibFrontier.Init
import CslibFrontier.Foundations.Probability.Gaussian.CarberyWright.Anticoncentration
import CslibFrontier.Foundations.Probability.Gaussian.PolynomialDense
import CslibFrontier.Foundations.Probability.LevyDistance

/-!
# Multilinear Carbery–Wright anticoncentration and O'Donnell's CDF invariance principle

This module applies multivariate Gaussian Carbery–Wright anticoncentration
(`CarberyWright.Anticoncentration`) to multilinear polynomials and completes the all-degree CDF
invariance principle on the Boolean hypercube
([O'Donnell, §11.6, Theorem 11.71, p. 364][ODonnell2014]):

1. **Multilinear Carbery–Wright anticoncentration**
   (`Cslib.ForMathlib.ProbabilityTheory.measureReal_pi_gaussianReal_abs_multilinearEval_sub_le`):
   translating `multilinearEval c` into an `MvPolynomial ι ℝ` of degree at most `k` gives
   `Pr[|multilinearEval c G - t| ≤ ε √Var] ≤ 13 k² ε^(1 / k)` for `k ≥ 1`.
2. **All-degree CDF invariance for Hypothesis 11.65 product laws**
   (`Cslib.ForMathlib.ProbabilityTheory.abs_measureReal_multilinearEval_le_sub_gaussian_le`):
   combining multilinear Carbery–Wright with the `C⁴` mollified CDF bound
   (`measureReal_le_le_add_div_pow_of_forall_contDiff`) and optimizing the smoothing width `η`
   (as in [O'Donnell, §11.8, Exercise 11.45, p. 381][ODonnell2014]) yields
   `|Pr[P(Z) ≤ u] - Pr[P(G) ≤ u]| ≤ 91 k² ε^(1 / (4 k + 1))`.
3. **Boolean-cube CDF invariance (O'Donnell Theorem 11.71)**
   (`Cslib.BitString.abs_dens_le_sub_measureReal_multilinearEval_le` and
   `Cslib.BitString.abs_dens_le_sub_measureReal_multilinearEval_le_of_var_eq_zero`): specializing
   to Rademacher coordinates with rescaling for arbitrary positive `Var[f]` (and exact CDF
   equality when `Var[f] = 0`).

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.measureReal_pi_gaussianReal_abs_multilinearEval_sub_le`:
  Carbery–Wright anticoncentration for multilinear forms `multilinearEval c`.
* `Cslib.ForMathlib.ProbabilityTheory.abs_measureReal_multilinearEval_le_sub_gaussian_le`:
  all-degree CDF invariance `≤ 91 k² ε^(1 / (4 k + 1))` for general Hypothesis 11.65 product
  measures.
* `Cslib.BitString.abs_dens_le_sub_measureReal_multilinearEval_le`: O'Donnell Theorem 11.71 on
  the Boolean cube for all `k ≥ 1` and `Var[f] > 0`.
* `Cslib.BitString.abs_dens_le_sub_measureReal_multilinearEval_le_of_var_eq_zero`: exact CDF
  equality for zero-variance functions on the Boolean cube.

## Implementation notes

* Isolating this module from `CarberyWright.Anticoncentration` keeps Boolean Fourier analysis and
  Lévy-distance smoothing imports out of the pure Gaussian polynomial anticoncentration layer.
* The smoothing-width optimization (`targetB_const_le`, `invariance_eta_opt`) stages intermediate
  exponent identities explicitly before combining the `C⁴` mollifier and anticoncentration bounds.

## References

* [A. Carbery and J. Wright, *Distributional and $L^q$ Norm Inequalities for Polynomials over
  Convex Bodies in $\mathbb{R}^n$*, *Math. Res. Lett.* 8(3):233–248, 2001][CarberyWright2001]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], arXiv:2105.10386v1, Section 11.6
  (pp. 363–364) and Section 11.8 (Exercise 11.45, p. 381).
-/

public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal NNReal

namespace Cslib.ForMathlib.ProbabilityTheory

noncomputable section

/-! ### Multilinear Carbery–Wright anticoncentration -/

section MultilinearCarberyWright

variable {ι : Type*} [Fintype ι]

private def multilinearToMvPoly (c : Finset ι → ℝ) : MvPolynomial ι ℝ :=
  ∑ S : Finset ι, MvPolynomial.C (c S) * ∏ i ∈ S, MvPolynomial.X i

private theorem eval_multilinearToMvPoly (c : Finset ι → ℝ) (y : ι → ℝ) :
    MvPolynomial.eval y (multilinearToMvPoly c) = multilinearEval c y := by
  simp only [multilinearToMvPoly, multilinearEval_def, map_sum, map_mul, map_prod,
    MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem totalDegree_multilinearToMvPoly_le {k : ℕ} {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) :
    (multilinearToMvPoly c).totalDegree ≤ k := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun S _ => ?_)
  by_cases hS : #S ≤ k
  · have hC : (MvPolynomial.C (c S) * ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial ι ℝ)).totalDegree ≤
        (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial ι ℝ)).totalDegree :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])
    have hprod : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial ι ℝ)).totalDegree ≤ #S :=
      (MvPolynomial.totalDegree_finsetProd S _).trans (by simp [MvPolynomial.totalDegree_X])
    exact (hC.trans hprod).trans hS
  · rw [hc S (not_le.1 hS), map_zero, zero_mul, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le k

private theorem integral_multilinearEval_gaussian (c : Finset ι → ℝ) :
    ∫ y, multilinearEval c y ∂Measure.pi (fun _ : ι => gaussianReal 0 1) = c ∅ := by
  classical
  let γ := Measure.pi fun _ : ι => gaussianReal 0 1
  simp only [multilinearEval_def]
  rw [integral_finsetSum Finset.univ fun S _ => by
    have h1 := (memLp_eval_pi_gaussianReal
      (MvPolynomial.C (c S) * ∏ i ∈ S, MvPolynomial.X i)).integrable one_le_two
    simpa [map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X] using h1]
  rw [Finset.sum_eq_single ∅]
  · simp [probReal_univ]
  · intro S _ hSne
    rw [integral_const_mul]
    obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.1 hSne
    have hprod :
        ∫ y, ∏ i ∈ S, y i ∂γ = ∏ i : ι, ∫ t, (if i ∈ S then t else 1) ∂gaussianReal 0 1 := by
      have hpt (y : ι → ℝ) : ∏ i ∈ S, y i = ∏ i : ι, (if i ∈ S then y i else 1) := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
      simp_rw [hpt]
      exact integral_fintype_prod_eq_prod fun i t => if i ∈ S then t else 1
    rw [hprod, Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, integral_id_gaussianReal]),
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ ∅) h

private theorem integral_sub_empty_sq_multilinearEval_gaussian [DecidableEq ι] (c : Finset ι → ℝ) :
    ∫ y, (multilinearEval c y - c ∅) ^ 2 ∂Measure.pi (fun _ : ι => gaussianReal 0 1) =
      ∑ S with S ≠ ∅, c S ^ 2 := by
  let c' : Finset ι → ℝ := fun S => if S = ∅ then 0 else c S
  have heq (y : ι → ℝ) : multilinearEval c y - c ∅ = multilinearEval c' y := by
    simp only [multilinearEval_def, c']
    have hsplit : ∑ S : Finset ι, c S * ∏ i ∈ S, y i =
        c ∅ + ∑ S : Finset ι, (if S = ∅ then 0 else c S) * ∏ i ∈ S, y i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
      simp only [Finset.prod_empty, mul_one]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
      simp only [↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hS)]
    linarith
  simp_rw [heq]
  rw [integral_multilinearEval_sq_of_hasInvarianceMoments
    (fun _ : ι => gaussianReal 0 1) (fun _ => hasInvarianceMoments_gaussianReal) c',
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S = ∅ <;> simp [c', hS]

/-- **Carbery–Wright anticoncentration for multilinear forms**
([CarberyWright2001]; [O'Donnell, §11.6, p. 363][ODonnell2014]): if `c : Finset ι → ℝ` is supported
on sets of size at most `k ≥ 1` with positive variance `∑_{S ≠ ∅} c S ^ 2`, then for every `t : ℝ`
and `ε ≥ 0`, `Pr[|multilinearEval c G - t| ≤ ε √Var] ≤ 13 k² ε^(1 / k)` (with explicit prefactor
`13 k²` in place of `C k`). -/
theorem measureReal_pi_gaussianReal_abs_multilinearEval_sub_le
    [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k) {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) (hvar : 0 < ∑ S with S ≠ ∅, c S ^ 2) (t : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {y | |multilinearEval c y - t| ≤ ε * √(∑ S with S ≠ ∅, c S ^ 2)} ≤
      13 * (k : ℝ) ^ 2 * ε ^ (1 / (k : ℝ)) := by
  let p := multilinearToMvPoly c
  have hp (y : ι → ℝ) : MvPolynomial.eval y p = multilinearEval c y :=
    eval_multilinearToMvPoly c y
  have hmean : ∫ y, MvPolynomial.eval y p ∂Measure.pi (fun _ : ι => gaussianReal 0 1) = c ∅ := by
    simp_rw [hp]
    exact integral_multilinearEval_gaussian c
  have hvar_eq :
      ∫ y, (MvPolynomial.eval y p -
          ∫ z, MvPolynomial.eval z p ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2
        ∂Measure.pi (fun _ : ι => gaussianReal 0 1) = ∑ S with S ≠ ∅, c S ^ 2 := by
    rw [hmean]
    simp_rw [hp]
    exact integral_sub_empty_sq_multilinearEval_gaussian c
  have hmain := carberyWright_gaussian_anticoncentration hk p
    (totalDegree_multilinearToMvPoly_le hc) (hvar_eq ▸ hvar) t hε
  rw [hvar_eq] at hmain
  simpa only [hp] using hmain

end MultilinearCarberyWright

/-! ### Smoothing-width optimization and all-degree CDF invariance -/

section InvarianceOptimization

/-- Constant bound for optimizing the `C⁴` mollification width against Carbery–Wright. -/
private theorem targetB_const_le {k : ℕ} (hk : 1 ≤ k) :
    2 * (13 * (k : ℝ) ^ 2) ^ (4 * (k : ℝ) / (4 * k + 1)) *
      ((1250 / (3 * 16 : ℝ)) * (k : ℝ) * 9 ^ k) ^ (1 / (4 * (k : ℝ) + 1)) ≤
        91 * (k : ℝ) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by positivity
  have hden : (0 : ℝ) < 4 * (k : ℝ) + 1 := by positivity
  set p : ℝ := 4 * (k : ℝ) / (4 * k + 1)
  set q : ℝ := 1 / (4 * (k : ℝ) + 1)
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one hden]
    linarith
  have h13 : (13 : ℝ) ^ p ≤ 13 := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 13) hp1
  have hk_pow : ((k : ℝ) ^ 2) ^ p * (k : ℝ) ^ q ≤ (k : ℝ) ^ 2 := by
    have hk2 : (k : ℝ) ^ 2 = (k : ℝ) ^ (2 : ℝ) := by norm_cast
    have hexp : 2 * p + q = (8 * (k : ℝ) + 1) / (4 * k + 1) := by
      simp only [p, q]
      ring
    rw [hk2, ← rpow_mul hk0.le, ← rpow_add hk0]
    refine rpow_le_rpow_of_exponent_le hk1 ?_
    rw [hexp, div_le_iff₀ hden]
    linarith
  have hc_le : (1250 / (3 * 16 : ℝ)) ^ q ≤ 2 := by
    have hq5 : (5 : ℝ) * q ≤ 1 := by
      rw [mul_one_div, div_le_one hden]
      linarith
    calc (1250 / (3 * 16 : ℝ)) ^ q ≤ ((2 : ℝ) ^ (5 : ℝ)) ^ q :=
          rpow_le_rpow (by norm_num) (by norm_num) hq0
      _ = (2 : ℝ) ^ (5 * q) := by rw [← rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hq5
      _ = 2 := rpow_one 2
  have h9_le : ((9 : ℝ) ^ k) ^ q ≤ 7 / 4 := by
    have hkq : (k : ℝ) * q ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ hden (by norm_num)]
      linarith
    have h9_4 : (9 : ℝ) ^ (1 / 4 : ℝ) = √3 := by
      have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h9, ← rpow_mul (by norm_num), sqrt_eq_rpow]
      norm_num
    calc ((9 : ℝ) ^ k) ^ q = ((9 : ℝ) ^ (k : ℝ)) ^ q := by rw [rpow_natCast]
      _ = (9 : ℝ) ^ ((k : ℝ) * q) := by rw [← rpow_mul (by norm_num)]
      _ ≤ (9 : ℝ) ^ (1 / 4 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hkq
      _ = √3 := h9_4
      _ ≤ 7 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity)]
  calc 2 * ((13 : ℝ) ^ p * ((k : ℝ) ^ 2) ^ p) *
        (((1250 / (3 * 16 : ℝ)) ^ q * (k : ℝ) ^ q) * ((9 : ℝ) ^ k) ^ q)
      = 2 * (13 : ℝ) ^ p * (((k : ℝ) ^ 2) ^ p * (k : ℝ) ^ q) *
          (1250 / (3 * 16 : ℝ)) ^ q * ((9 : ℝ) ^ k) ^ q := by ring
    _ ≤ 2 * 13 * (k : ℝ) ^ 2 * 2 * (7 / 4) := by gcongr
    _ = 91 * (k : ℝ) ^ 2 := by ring

private theorem measureReal_gaussian_multilinearEval_Ioc_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k) {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) (hvar : ∑ S with S ≠ ∅, c S ^ 2 = 1) (a : ℝ)
    {η : ℝ} (hη : 0 < η) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {y | multilinearEval c y ≤ a + η} -
      (Measure.pi fun _ : ι => gaussianReal 0 1).real {y | multilinearEval c y ≤ a} ≤
        13 * (k : ℝ) ^ 2 * (η / 2) ^ (1 / (k : ℝ)) := by
  let γ := Measure.pi fun _ : ι => gaussianReal 0 1
  have hsub : {y | multilinearEval c y ≤ a + η} ⊆
      {y | multilinearEval c y ≤ a} ∪ {y | |multilinearEval c y - (a + η / 2)| ≤ η / 2} := by
    intro y hy
    by_cases hle : multilinearEval c y ≤ a
    · exact Or.inl hle
    · refine Or.inr ?_
      change |multilinearEval c y - (a + η / 2)| ≤ η / 2
      have hgt : a < multilinearEval c y := lt_of_not_ge hle
      have hy' : multilinearEval c y ≤ a + η := hy
      rw [abs_le]
      constructor <;> linarith
  have hu : γ.real {y | multilinearEval c y ≤ a + η} ≤
      γ.real {y | multilinearEval c y ≤ a} +
        γ.real {y | |multilinearEval c y - (a + η / 2)| ≤ η / 2} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hanti := measureReal_pi_gaussianReal_abs_multilinearEval_sub_le hk hc
    (by linarith) (a + η / 2) (ε := η / 2) (by positivity)
  rw [hvar, Real.sqrt_one, mul_one] at hanti
  linarith

private theorem invariance_eta_opt {k : ℕ} (hk : 1 ≤ k) {ε x : ℝ} (hεpos : 0 < ε)
    (hstep : ∀ η > 0, x ≤ 13 * (k : ℝ) ^ 2 * (η / 2) ^ (1 / (k : ℝ)) +
      (1250 / 3 : ℝ) * (k : ℝ) * 9 ^ k * ε / η ^ 4) :
    x ≤ 91 * (k : ℝ) ^ 2 * ε ^ (1 / (4 * (k : ℝ) + 1)) := by
  -- Choose `η = (D / A)^(k / (4k + 1))` to equate the anticoncentration and smoothing terms.
  let A : ℝ := 13 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (-(1 / (k : ℝ)))
  let D : ℝ := (1250 / 3 : ℝ) * (k : ℝ) * 9 ^ k * ε
  have hA : 0 < A := by positivity
  have hD : 0 < D := by positivity
  have hkpos : (0 : ℝ) < k := by positivity
  have hden : (0 : ℝ) < 4 * (k : ℝ) + 1 := by positivity
  let η : ℝ := (D / A) ^ ((k : ℝ) / (4 * (k : ℝ) + 1))
  have hη : 0 < η := by positivity
  have h1sub : 1 - 1 / (4 * (k : ℝ) + 1) = 4 * (k : ℝ) / (4 * (k : ℝ) + 1) := by
    field_simp [hden.ne']
    ring
  have h2sub : 1 - 4 * (k : ℝ) / (4 * (k : ℝ) + 1) = 1 / (4 * (k : ℝ) + 1) := by
    field_simp [hden.ne']
    ring
  have hterm1 : 13 * (k : ℝ) ^ 2 * (η / 2) ^ (1 / (k : ℝ)) =
      A ^ (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * D ^ (1 / (4 * (k : ℝ) + 1)) := by
    have hA_mul : 13 * (k : ℝ) ^ 2 * (η ^ (1 / (k : ℝ)) * (2 : ℝ) ^ (-(1 / (k : ℝ)))) =
        A * η ^ (1 / (k : ℝ)) := by
      dsimp only [A]
      ring
    have hexp1 : (k : ℝ) / (4 * (k : ℝ) + 1) * (1 / (k : ℝ)) = 1 / (4 * (k : ℝ) + 1) := by
      field_simp [hkpos.ne', hden.ne']
    rw [Real.div_rpow hη.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), hA_mul]
    rw [← Real.rpow_mul (by positivity), hexp1, Real.div_rpow hD.le hA.le, mul_div_left_comm,
      ← Real.rpow_one_sub' hA.le (h1sub.symm ▸ (by positivity : (0 : ℝ) < _).ne'), h1sub, mul_comm]
  have hterm2 : D / η ^ 4 =
      A ^ (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * D ^ (1 / (4 * (k : ℝ) + 1)) := by
    have hexp2 : (k : ℝ) / (4 * (k : ℝ) + 1) * ((4 : ℕ) : ℝ) = 4 * (k : ℝ) / (4 * (k : ℝ) + 1) := by
      push_cast
      ring
    rw [← Real.rpow_natCast η 4, ← Real.rpow_mul (by positivity), hexp2, Real.div_rpow hD.le hA.le,
      div_div_eq_mul_div, mul_comm D, mul_div_assoc,
      ← Real.rpow_one_sub' hD.le (h2sub.symm ▸ (by positivity : (0 : ℝ) < _).ne'), h2sub]
  have hsum : x ≤ 2 * (A ^ (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * D ^ (1 / (4 * (k : ℝ) + 1))) := by
    have h := hstep η hη
    rw [hterm1] at h
    change x ≤ _ + D / η ^ 4 at h
    rw [hterm2] at h
    linarith
  -- Collect factors of `k` and constants and apply `targetB_const_le`.
  have hA_exp : A ^ (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) =
      (13 * (k : ℝ) ^ 2) ^ (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) *
        (1 / 16 : ℝ) ^ (1 / (4 * (k : ℝ) + 1)) := by
    dsimp only [A]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
    congr 1
    have h16 : (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) := by
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    rw [h16, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp [hkpos.ne', hden.ne']
  have hcomb : (1 / 16 : ℝ) ^ (1 / (4 * (k : ℝ) + 1)) *
      ((1250 / 3 : ℝ) * (k : ℝ) * 9 ^ k) ^ (1 / (4 * (k : ℝ) + 1)) =
      ((1250 / (3 * 16 : ℝ)) * (k : ℝ) * 9 ^ k) ^ (1 / (4 * (k : ℝ) + 1)) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    ring
  have hD_pow : D ^ (1 / (4 * (k : ℝ) + 1)) =
      ((1250 / 3 : ℝ) * (k : ℝ) * 9 ^ k) ^ (1 / (4 * (k : ℝ) + 1)) *
        ε ^ (1 / (4 * (k : ℝ) + 1)) :=
    Real.mul_rpow (by positivity) hεpos.le
  have hprod_eq : 2 * (A ^ (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * D ^ (1 / (4 * (k : ℝ) + 1))) =
      (2 * (13 * (k : ℝ) ^ 2) ^ (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) *
        ((1250 / (3 * 16 : ℝ)) * (k : ℝ) * 9 ^ k) ^ (1 / (4 * (k : ℝ) + 1))) *
        ε ^ (1 / (4 * (k : ℝ) + 1)) := by
    rw [hA_exp, hD_pow, ← hcomb]
    ring
  rw [hprod_eq] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (targetB_const_le hk) (by positivity))

/-- **All-degree CDF invariance for multilinear forms**
[O'Donnell, §11.6, Theorem 11.71, p. 364, and §11.8, Exercise 11.45, p. 381][ODonnell2014]: if
`μ i` satisfy Hypothesis 11.65 (`HasInvarianceMoments`), `c` has degree at most `k ≥ 1`, unit
variance `∑_{S ≠ ∅} c S ^ 2 = 1`, and every influence at most `ε`, then for every `u : ℝ`,
`|Pr[multilinearEval c Z ≤ u] - Pr[multilinearEval c G ≤ u]| ≤ 91 k² ε^(1 / (4 k + 1))`.

Generalizes Theorem 11.71 (p. 364) from uniform bits to any Hypothesis 11.65 product law, with
explicit prefactor `91 k²` (from the `13 k²` Carbery–Wright prefactor) in place of `O(k)`. -/
theorem abs_measureReal_multilinearEval_le_sub_gaussian_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, HasInvarianceMoments (μ i)) {k : ℕ} (hk : 1 ≤ k) {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) (hvar : ∑ S with S ≠ ∅, c S ^ 2 = 1)
    {ε : ℝ} (hε : ∀ i, multilinearInfluence c i ≤ ε) (u : ℝ) :
    |(Measure.pi μ).real {z | multilinearEval c z ≤ u} -
      (Measure.pi fun _ : ι => gaussianReal 0 1).real {z | multilinearEval c z ≤ u}| ≤
      91 * (k : ℝ) ^ 2 * ε ^ (1 / (4 * (k : ℝ) + 1)) := by
  have hε0 : 0 ≤ ε := by
    have hne : (Finset.univ.filter fun S : Finset ι => S ≠ ∅).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.1 hempty, Finset.sum_empty] at hvar
      norm_num at hvar
    obtain ⟨S, hS⟩ := hne
    obtain ⟨i, _⟩ := Finset.ne_empty_iff_nonempty.1 (Finset.mem_filter.1 hS).2
    exact (multilinearInfluence_nonneg c i).trans (hε i)
  let γ := Measure.pi fun _ : ι => gaussianReal 0 1
  -- Combine `C⁴` mollified invariance and Gaussian anticoncentration for any `η > 0`.
  have hstep (η : ℝ) (hη : 0 < η) :
      |(Measure.pi μ).real {z | multilinearEval c z ≤ u} -
        γ.real {z | multilinearEval c z ≤ u}| ≤
        13 * (k : ℝ) ^ 2 * (η / 2) ^ (1 / (k : ℝ)) +
          (1250 / 3 : ℝ) * (k : ℝ) * 9 ^ k * ε / η ^ 4 := by
    have hup_levy := measureReal_le_le_add_div_pow_of_forall_contDiff (m := 4)
      (B := (k : ℝ) * 9 ^ k * ε / 12) (continuous_multilinearEval c).aemeasurable
      (continuous_multilinearEval c).aemeasurable (fun φ C hφ hC =>
        (abs_integral_comp_multilinearEval_sub_le_of_influence_le μ
          (fun _ : ι => gaussianReal 0 1) hμ (fun _ => hasInvarianceMoments_gaussianReal) hc
          hvar.le hε0 hε hφ hC).trans_eq (by ring)) u hη
    have hlo_levy := measureReal_le_le_add_div_pow_of_forall_contDiff (m := 4)
      (B := (k : ℝ) * 9 ^ k * ε / 12) (continuous_multilinearEval c).aemeasurable
      (continuous_multilinearEval c).aemeasurable (fun φ C hφ hC => by
        rw [abs_sub_comm]
        exact (abs_integral_comp_multilinearEval_sub_le_of_influence_le μ
          (fun _ : ι => gaussianReal 0 1) hμ (fun _ => hasInvarianceMoments_gaussianReal) hc
          hvar.le hε0 hε hφ hC).trans_eq (by ring)) (u - η) hη
    rw [sub_add_cancel] at hlo_levy
    have hconst : (2 : ℝ) ^ (4 - 1) * ((4 : ℕ) + 1 : ℝ) ^ 4 * ((k : ℝ) * 9 ^ k * ε / 12) / η ^ 4 =
        (1250 / 3 : ℝ) * (k : ℝ) * 9 ^ k * ε / η ^ 4 := by
      norm_num
      ring
    rw [hconst] at hup_levy hlo_levy
    have hI1 := measureReal_gaussian_multilinearEval_Ioc_le hk hc hvar u hη
    have hI2 := measureReal_gaussian_multilinearEval_Ioc_le hk hc hvar (u - η) hη
    rw [sub_add_cancel] at hI2
    rw [abs_sub_le_iff]
    constructor <;> linarith
  rcases hε0.eq_or_lt with rfl | hεpos
  · rw [Real.zero_rpow (by positivity), mul_zero]
    have htend : Filter.Tendsto (fun r : ℕ =>
        13 * (k : ℝ) ^ 2 * ((((r : ℝ) + 1)⁻¹) / 2) ^ (1 / (k : ℝ)))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun r : ℕ => (((r : ℝ) + 1)⁻¹) / 2) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h1.div_const 2
      have hr :=
        (Real.continuous_rpow_const (by positivity : 0 ≤ (1 : ℝ) / k)).continuousAt.tendsto.comp h0
      rw [Real.zero_rpow (by positivity)] at hr
      simpa using hr.const_mul (13 * (k : ℝ) ^ 2)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun r => by
      simpa using hstep (((r : ℝ) + 1)⁻¹) (by positivity)
  · exact invariance_eta_opt hk hεpos hstep

end InvarianceOptimization

end

end Cslib.ForMathlib.ProbabilityTheory

open Cslib.ForMathlib.ProbabilityTheory

namespace Cslib.BitString

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators

section BooleanCDFInvariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **O'Donnell Theorem 11.71 (all degrees `k ≥ 1`, arbitrary positive variance)**
[O'Donnell, §11.6, Theorem 11.71, p. 364][ODonnell2014]: for `f : (ι → Bool) → ℝ` of degree at
most `k ≥ 1` with `Var[f] > 0` and every influence at most `ε`, the CDFs of `f(x)` on the
uniform Boolean cube and of its multilinear extension `f(G)` at independent standard Gaussians
satisfy `|Pr[f(x) ≤ u] - Pr[f(G) ≤ u]| ≤ 91 k² (ε / Var[f])^(1 / (4 k + 1))`.

Extends Theorem 11.71 (p. 364, which assumes `Var[f] = 1`) to arbitrary `0 < Var[f]` via
normalization, and yields explicit prefactor `91 k²` (from `13 k²` in
`measureReal_pi_gaussianReal_abs_multilinearEval_sub_le`) in place of `O(k)`. -/
theorem abs_dens_le_sub_measureReal_multilinearEval_le
    {f : (ι → Bool) → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hf : totalDegree f ≤ k) (hvar : 0 < 𝔼 x, (f x - 𝔼 y, f y) ^ 2)
    {ε : ℝ} (hε : ∀ i, influence i f ≤ ε) (u : ℝ) :
    |(dens {x | f x ≤ u} : ℝ) -
        (Measure.pi fun _ : ι => gaussianReal 0 1).real
          {y | multilinearEval (fourierCoeff f) y ≤ u}| ≤
      91 * (k : ℝ) ^ 2 * (ε / (𝔼 x, (f x - 𝔼 y, f y) ^ 2)) ^ (1 / (4 * (k : ℝ) + 1)) := by
  let v : ℝ := 𝔼 x, (f x - 𝔼 y, f y) ^ 2
  let s : ℝ := √v
  have hs : 0 < s := Real.sqrt_pos.2 hvar
  have hsq : s ^ 2 = v := Real.sq_sqrt hvar.le
  let c' : Finset ι → ℝ := fun S => fourierCoeff f S / s
  have hc' : ∀ S, k < #S → c' S = 0 := fun S hS => by
    simp [c', totalDegree_le_iff_fourierCoeff_eq_zero.1 hf S hS]
  have hvar_sum : ∑ S with S ≠ ∅, fourierCoeff f S ^ 2 = v :=
    (expect_sub_expect_sq_eq_sum_fourierCoeff_sq f).symm
  have hpt (S : Finset ι) : c' S ^ 2 = fourierCoeff f S ^ 2 / v := by
    dsimp only [c']
    rw [div_pow, hsq]
  have hvar' : ∑ S with S ≠ ∅, c' S ^ 2 = 1 := by
    have hvne : v ≠ 0 := hvar.ne'
    simp_rw [hpt, ← Finset.sum_div, hvar_sum, div_self hvne]
  have hε' : ∀ i, multilinearInfluence c' i ≤ ε / v := by
    intro i
    have hinf : multilinearInfluence c' i = influence i f / v := by
      rw [← multilinearInfluence_fourierCoeff f i]
      simp only [multilinearInfluence_def]
      simp_rw [hpt, ← Finset.sum_div]
    rw [hinf]
    exact div_le_div_of_nonneg_right (hε i) hvar.le
  have hscale (z : ι → ℝ) : multilinearEval c' z = multilinearEval (fourierCoeff f) z / s := by
    simp only [multilinearEval_def, c', div_mul_eq_mul_div, ← Finset.sum_div]
  have hset : {z : ι → ℝ | multilinearEval c' z ≤ u / s} =
      {z : ι → ℝ | multilinearEval (fourierCoeff f) z ≤ u} := by
    ext z
    simp only [Set.mem_ofPred_eq, hscale, div_le_div_iff_of_pos_right hs]
  have hmain := abs_measureReal_multilinearEval_le_sub_gaussian_le (fun _ : ι => rademacher)
    (fun _ => hasInvarianceMoments_rademacher) hk hc' hvar' hε' (u / s)
  rw [hset, measureReal_pi_rademacher_multilinearEval_le] at hmain
  exact hmain

/-- **Zero-variance CDF equality**: if `Var[f] = 0` on the Boolean cube, then `f` is
constant and its CDF on the cube equals the CDF of its Gaussian multilinear extension
at every threshold `u : ℝ`. -/
theorem abs_dens_le_sub_measureReal_multilinearEval_le_of_var_eq_zero
    {f : (ι → Bool) → ℝ} (hvar : 𝔼 x, (f x - 𝔼 y, f y) ^ 2 = 0) (u : ℝ) :
    (dens {x | f x ≤ u} : ℝ) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {y | multilinearEval (fourierCoeff f) y ≤ u} := by
  rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq] at hvar
  have hcoeff0 : ∀ S : Finset ι, S ≠ ∅ → fourierCoeff f S = 0 := by
    intro S hS
    have hsq0 : fourierCoeff f S ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun T _ => sq_nonneg (fourierCoeff f T)).1 hvar S
        (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩)
    exact sq_eq_zero_iff.1 hsq0
  have heval (y : ι → ℝ) : multilinearEval (fourierCoeff f) y = fourierCoeff f ∅ := by
    rw [multilinearEval_def, Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      simp [hcoeff0 S hS]
    · intro h
      exact absurd (Finset.mem_univ ∅) h
  rw [← measureReal_pi_rademacher_multilinearEval_le]
  simp_rw [heval]
  by_cases h : fourierCoeff f ∅ ≤ u
  · simp only [h, Set.ofPred_true, probReal_univ]
  · simp only [h, Set.ofPred_false, measureReal_empty]

end BooleanCDFInvariance

end Cslib.BitString
