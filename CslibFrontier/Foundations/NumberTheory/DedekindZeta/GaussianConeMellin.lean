/-
Copyright (c) 2026 Axiom Math, The FLT Project, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, The FLT Project, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Archimedean Gaussian Mellin transforms and radial Jacobian identities

Computes the place-wise Mellin integrals of the Gaussian kernel
`q ↦ q ^ (n_v * s - 1) * exp (-π * n_v * q ^ 2 * v(x) ^ 2)` over `(0, ∞)` at real and complex
infinite places of a number field `K` (`Gammaℝ s` and `Gammaℂ s`), takes their Fubini product
over `InfinitePlace K` (`integral_mixedMellinGaussian`, `integral_norm_mixedMellinGaussian`), and
relates `mixedRadialJacobian K y * mixedMellinGaussian K x s (expMapBasis y)` to the centered
Gaussian `mixedGaussian` on `realSpace K` ([Hecke1917Zeta, §3, pp. 85–86]).

Adapted from `AxiomMath/DedekindZetaZeroFree`
(`https://github.com/AxiomMath/DedekindZetaZeroFree`, commit
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, Apache 2.0, `ArchimedeanGaussianMellin`,
`ArchimedeanGaussianFactors`, `MixedRadialJacobian`, and `MixedGaussianProduct`, with square
Gaussian computations adapted from `LeanPool/lean-pool` commit
`68aa6ee63d20ad76bcc15f595adfc72949991f06`).

## Main definitions

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.mixedGaussian`: place-wise Gaussian exponential
  `exp (-π * ∑ v, v.mult * q v ^ 2 * v x ^ 2)`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.mixedMellinGaussian`: place-wise Mellin-weighted
  Gaussian kernel over `InfinitePlace K`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.mixedRadialJacobian`: radial-angular Jacobian factor
  along `expMapBasis`.

## Main results

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.mixedRadialJacobian_mul_mixedMellinGaussian`:
  factorization of `(mixedRadialJacobian K y : ℂ) * mixedMellinGaussian K x s (expMapBasis y)`
  ([Hecke1917Zeta, §3, eq. (5), p. 86]).
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.integrable_mixedMellinGaussian` and
  `Cslib.ForMathlib.NumberTheory.DedekindZeta.integral_mixedMellinGaussian`: Fubini product
  evaluation yielding `(1 / 2) ^ r₁ * (1 / 4) ^ r₂ * Gammaℝ s ^ r₁ * Gammaℂ s ^ r₂ * |N(x)| ^ (-s)`
  ([Hecke1917Zeta, §3, eq. (4), p. 85]).
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.integral_norm_mixedMellinGaussian`: exact
  norm-integral identity for `mixedMellinGaussian`.

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §3,
  pp. 85–86.
-/

public section

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone

namespace Cslib.ForMathlib.NumberTheory.DedekindZeta

variable (K : Type*) [Field K] [NumberField K]

/-! ### One-dimensional squared Gaussian Mellin integrals -/

private theorem integrableOn_sq_gaussian {z : ℂ} (hz : 0 < z.re) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun q : ℝ ↦ (q : ℂ) ^ (2 * z - 1) * Complex.exp (-((r * q ^ 2 : ℝ) : ℂ)))
      (Set.Ioi 0) := by
  have hbase : MellinConvergent (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) z := by
    rw [MellinConvergent]
    convert Complex.GammaIntegral_convergent hz using 1
    ext t
    simp [mul_comm]
  have hscaled : MellinConvergent (fun t : ℝ ↦ Complex.exp (-((r * t : ℝ) : ℂ))) z := by
    simpa only [Complex.ofReal_mul] using
      (MellinConvergent.comp_mul_left (f := fun t : ℝ ↦ Complex.exp (-(t : ℂ))) (s := z) hr).2
        hbase
  have hsq : MellinConvergent (fun t : ℝ ↦ Complex.exp (-((r * t ^ 2 : ℝ) : ℂ))) (2 * z) := by
    simpa only [Real.rpow_two] using
      (MellinConvergent.comp_rpow (f := fun t : ℝ ↦ Complex.exp (-((r * t : ℝ) : ℂ)))
        (s := 2 * z) (a := 2) (by norm_num)).2 (by simpa [two_ne_zero] using hscaled)
  simpa only [MellinConvergent, smul_eq_mul] using hsq

private theorem integral_sq_gaussian {z : ℂ} (hz : 0 < z.re) {r : ℝ} (hr : 0 < r) :
    (∫ q : ℝ in Set.Ioi 0, (q : ℂ) ^ (2 * z - 1) * Complex.exp (-((r * q ^ 2 : ℝ) : ℂ))) =
      (2 : ℂ)⁻¹ * (r : ℂ) ^ (-z) * Complex.Gamma z := by
  have hsq := mellin_comp_rpow (f := fun t : ℝ ↦ Complex.exp (-(r * t))) (2 * z) 2
  rw [show (2 * z) / (2 : ℝ) = z by norm_num] at hsq
  have hgamma := Complex.integral_cpow_mul_exp_neg_mul_Ioi hz hr
  rw [mellin, mellin] at hsq
  simp only [smul_eq_mul, Complex.real_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_two] at hsq
  rw [hgamma, one_div, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg hr.le]
    exact Real.pi_ne_zero.symm), ← Complex.cpow_neg] at hsq
  simpa only [Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_pow,
    mul_assoc] using hsq

omit [NumberField K] in
private theorem integrableOn_place_mellin (s : ℂ) (hs : 0 < s.re) (a : ℝ) (ha : 0 < a)
    (v : InfinitePlace K) :
    IntegrableOn (fun q : ℝ ↦ (q : ℂ) ^ ((v.mult : ℂ) * s - 1) *
      Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) * (q : ℂ) ^ 2 * (a : ℂ) ^ 2))
      (Set.Ioi 0) := by
  rcases isReal_or_isComplex v with hv | hv
  · rw [hv.mult_eq_one, Nat.cast_one, one_mul]
    have hs' : 0 < (s / 2).re := by simpa using half_pos hs
    have hpow_exp : (2 : ℂ) * (s / 2) - 1 = s - 1 := by ring
    have hexp (q : ℝ) : -((Real.pi * a ^ 2 * q ^ 2 : ℝ) : ℂ) =
        -(Real.pi : ℂ) * 1 * (q : ℂ) ^ 2 * (a : ℂ) ^ 2 := by
      push_cast; ring
    refine (integrableOn_sq_gaussian hs' (mul_pos Real.pi_pos (sq_pos_of_pos ha))).congr_fun
      (fun q _ ↦ by dsimp only; rw [hpow_exp, hexp q]) measurableSet_Ioi
  · rw [hv.mult_eq_two, Nat.cast_ofNat]
    have hpos : 0 < 2 * Real.pi * a ^ 2 := by positivity
    have hexp (q : ℝ) : -((2 * Real.pi * a ^ 2 * q ^ 2 : ℝ) : ℂ) =
        -(Real.pi : ℂ) * 2 * (q : ℂ) ^ 2 * (a : ℂ) ^ 2 := by
      push_cast; ring
    refine (integrableOn_sq_gaussian hs hpos).congr_fun
      (fun q _ ↦ by dsimp only; rw [hexp q]) measurableSet_Ioi

omit [NumberField K] in
open Classical in
private theorem integral_place_mellin (s : ℂ) (hs : 0 < s.re) (a : ℝ) (ha : 0 < a)
    (v : InfinitePlace K) :
    (∫ q : ℝ in Set.Ioi 0, (q : ℂ) ^ ((v.mult : ℂ) * s - 1) *
      Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) * (q : ℂ) ^ 2 * (a : ℂ) ^ 2)) =
      (if IsReal v then (1 / 2 : ℂ) * Complex.Gammaℝ s else (1 / 4 : ℂ) * Complex.Gammaℂ s) *
        ((a ^ v.mult : ℝ) : ℂ) ^ (-s) := by
  have hpow : ((a ^ v.mult : ℝ) : ℂ) ^ (-s) = (a : ℂ) ^ ((v.mult : ℂ) * (-s)) := by
    rw [← Real.rpow_natCast, ← Complex.cpow_mul_ofReal_nonneg ha.le]
    simp
  have hplace (z : ℂ) (hz' : 0 < z.re) (c : ℝ) (hc : 0 < c)
      (hm : (v.mult : ℂ) * s = 2 * z) (hvc : (v.mult : ℂ) = c) :
      (∫ q : ℝ in Set.Ioi 0, (q : ℂ) ^ ((v.mult : ℂ) * s - 1) *
        Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) * (q : ℂ) ^ 2 * (a : ℂ) ^ 2)) =
        (2 : ℂ)⁻¹ * (c * Real.pi : ℂ) ^ (-z) * (a : ℂ) ^ (-(2 * z)) * Complex.Gamma z := by
    have hcongr : (∫ q : ℝ in Set.Ioi 0, (q : ℂ) ^ ((v.mult : ℂ) * s - 1) *
        Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) * (q : ℂ) ^ 2 * (a : ℂ) ^ 2)) =
        ∫ q : ℝ in Set.Ioi 0, (q : ℂ) ^ (2 * z - 1) *
          Complex.exp (-((c * Real.pi * a ^ 2 * q ^ 2 : ℝ) : ℂ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ by
        rw [hm]
        congr 2
        rw [hvc]
        push_cast
        ring
    rw [hcongr, integral_sq_gaussian hz' (mul_pos (mul_pos hc Real.pi_pos) (sq_pos_of_pos ha)),
      show ((c * Real.pi * a ^ 2 : ℝ) : ℂ) = ((c * Real.pi : ℝ) : ℂ) * ((a * a : ℝ) : ℂ) by
        push_cast
        ring,
      Complex.ofReal_mul_cpow (mul_nonneg hc.le Real.pi_pos.le),
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul_cpow ha.le,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'),
      show -z + -z = -(2 * z) by ring]
    ring
  rw [hpow]
  rcases isReal_or_isComplex v with hv | hv
  · simp only [hv, ↓reduceIte, hv.mult_eq_one, Nat.cast_one, one_mul] at *
    rw [hplace (s / 2) (by simpa using half_pos hs) 1 one_pos (by ring) (by simp),
      Complex.Gammaℝ_def]
    push_cast
    rw [one_mul, show -(2 * (s / 2)) = -s by ring, show -s / 2 = -(s / 2) by ring]
    ring
  · simp only [not_isReal_iff_isComplex.mpr hv, ↓reduceIte, hv.mult_eq_two, Nat.cast_ofNat] at *
    rw [hplace s hs 2 two_pos rfl rfl, Complex.Gammaℂ_def]
    push_cast
    rw [show -(2 * s) = 2 * -s by ring]
    ring

/-! ### Mixed Gaussian kernels and radial Jacobian -/

/-- Place-wise Gaussian exponential `exp (-π * ∑ v, v.mult * q v ^ 2 * v x ^ 2)`. -/
@[expose] def mixedGaussian (x : K) (q : InfinitePlace K → ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) *
    ((∑ v : InfinitePlace K, (v.mult : ℝ) * (q v) ^ 2 * (v x) ^ 2 : ℝ) : ℂ))

/-- Place-wise Mellin-weighted Gaussian kernel over `InfinitePlace K`. -/
@[expose] def mixedMellinGaussian (x : K) (s : ℂ) (q : InfinitePlace K → ℝ) : ℂ :=
  ∏ v : InfinitePlace K, (q v : ℂ) ^ ((v.mult : ℂ) * s - 1) *
    Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) * (q v : ℂ) ^ 2 * (v x : ℂ) ^ 2)

open Classical in
/-- Radial-angular Jacobian multiplier along `expMapBasis`. -/
@[expose] def mixedRadialJacobian (y : realSpace K) : ℝ :=
  Real.exp ((Module.finrank ℚ K : ℝ) * y dirichletUnitTheorem.w₀) *
    (∏ v : {v : InfinitePlace K // IsComplex v}, expMapBasis y v.val)⁻¹ *
    (2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) * regulator K

private theorem radialJacobian_eq_prod (y : realSpace K) :
    mixedRadialJacobian K y = (∏ v, expMapBasis y v) *
      ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) * regulator K) := by
  classical
  have hp : Real.exp ((Module.finrank ℚ K : ℝ) * y dirichletUnitTheorem.w₀) =
      (∏ v, expMapBasis y v) *
        (∏ v : {v : InfinitePlace K // IsComplex v}, expMapBasis y v.val) := by
    rw [Real.exp_natCast_mul, ← prod_expMapBasis_pow,
      prod_eq_prod_mul_prod (fun v ↦ expMapBasis y v ^ v.mult)]
    simp only [mult_isReal, mult_isComplex, pow_one]
    rw [prod_eq_prod_mul_prod (fun v ↦ expMapBasis y v), Finset.prod_pow, pow_two]
    ring
  unfold mixedRadialJacobian
  rw [hp]
  have hn : (∏ v : {v : InfinitePlace K // IsComplex v}, expMapBasis y v.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ (expMapBasis_pos y v.val).ne'
  field_simp

private theorem weighted_log_sum (y : realSpace K) :
    ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (expMapBasis y v) =
      (Module.finrank ℚ K : ℝ) * y dirichletUnitTheorem.w₀ := by
  have h := congrArg Real.log (prod_expMapBasis_pow y)
  rw [Real.log_prod (fun v _ ↦ pow_ne_zero _ (expMapBasis_pos y v).ne'),
    Real.log_pow, Real.log_exp] at h
  simpa only [Real.log_pow] using h

/-- Factorization of `(mixedRadialJacobian K y : ℂ) * mixedMellinGaussian K x s (expMapBasis y)`
([Hecke1917Zeta, §3, eq. (5), p. 86]). -/
theorem mixedRadialJacobian_mul_mixedMellinGaussian (y : realSpace K) (x : K) (s : ℂ) :
    (mixedRadialJacobian K y : ℂ) * mixedMellinGaussian K x s (expMapBasis y) =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) * regulator K : ℝ) : ℂ) *
        Complex.exp ((Module.finrank ℚ K : ℂ) * s * (y dirichletUnitTheorem.w₀ : ℂ)) *
        mixedGaussian K x (expMapBasis y) := by
  have hp : (∏ v : InfinitePlace K, (expMapBasis y v : ℂ)) *
      (∏ v : InfinitePlace K, (expMapBasis y v : ℂ) ^ ((v.mult : ℂ) * s - 1)) =
      Complex.exp ((Module.finrank ℚ K : ℂ) * s * (y dirichletUnitTheorem.w₀ : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    have he (v : InfinitePlace K) : (expMapBasis y v : ℂ) *
        (expMapBasis y v : ℂ) ^ ((v.mult : ℂ) * s - 1) =
        Complex.exp (((v.mult : ℂ) * (Real.log (expMapBasis y v) : ℂ)) * s) := by
      have hn : (expMapBasis y v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (expMapBasis_pos y v).ne'
      rw [Complex.cpow_sub _ _ hn, Complex.cpow_one, mul_div_cancel₀ _ hn,
        Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log (expMapBasis_pos y v).le]
      congr 1; ring
    simp_rw [he, ← Complex.exp_sum, ← Finset.sum_mul]
    have hs : (∑ v : InfinitePlace K, (v.mult : ℂ) * (Real.log (expMapBasis y v) : ℂ)) =
        (Module.finrank ℚ K : ℂ) * (y dirichletUnitTheorem.w₀ : ℂ) := by
      exact_mod_cast weighted_log_sum K y
    rw [hs]; congr 1; ring
  have hg : (∏ v : InfinitePlace K, Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) *
      (expMapBasis y v : ℂ) ^ 2 * (v x : ℂ) ^ 2)) = mixedGaussian K x (expMapBasis y) := by
    rw [← Complex.exp_sum, mixedGaussian]
    congr 1
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [radialJacobian_eq_prod, mixedMellinGaussian, Finset.prod_mul_distrib]
  push_cast
  rw [← mul_assoc, mul_right_comm (∏ v : InfinitePlace K, (expMapBasis y v : ℂ)), mul_assoc, hp, hg]
  ring

/-- Pointwise norm of `mixedMellinGaussian K x s q` for positive coordinates `q`. -/
theorem norm_mixedMellinGaussian (x : K) (s : ℂ) (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v) :
    ‖mixedMellinGaussian K x s q‖ =
      ∏ v : InfinitePlace K, (q v) ^ ((v.mult : ℝ) * s.re - 1) *
        Real.exp (-Real.pi * (v.mult : ℝ) * (q v) ^ 2 * (v x) ^ 2) := by
  unfold mixedMellinGaussian
  rw [norm_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hq v), Complex.norm_exp]
  congr 2 <;> simp [Complex.mul_re, ← Complex.ofReal_pow]

/-! ### Product Mellin integration over infinite places -/

/-- `mixedMellinGaussian K x s` is integrable on the positive cone of `InfinitePlace K → ℝ` for
`x ≠ 0` and `0 < s.re`. -/
theorem integrable_mixedMellinGaussian (x : K) (hx : x ≠ 0) (s : ℂ) (hs : 0 < s.re) :
    Integrable (mixedMellinGaussian K x s)
      (Measure.pi (fun _v : InfinitePlace K ↦ (volume : Measure ℝ).restrict (Set.Ioi 0))) := by
  classical
  unfold mixedMellinGaussian
  refine Integrable.fintype_prod (f := fun (v : InfinitePlace K) (q : ℝ) ↦
    (q : ℂ) ^ ((v.mult : ℂ) * s - 1) *
      Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) * (q : ℂ) ^ 2 * (v x : ℂ) ^ 2)) fun v ↦ ?_
  exact integrableOn_place_mellin K s hs (v x) (pos_iff.mpr hx) v

/-- Product Mellin integral of `mixedMellinGaussian K x s` ([Hecke1917Zeta, §3, eq. (4), p. 85]).
-/
theorem integral_mixedMellinGaussian (x : K) (hx : x ≠ 0) (s : ℂ) (hs : 0 < s.re) :
    (∫ q : InfinitePlace K → ℝ, mixedMellinGaussian K x s q
      ∂Measure.pi (fun _v : InfinitePlace K ↦ (volume : Measure ℝ).restrict (Set.Ioi 0))) =
      (1 / 2 : ℂ) ^ nrRealPlaces K * (1 / 4 : ℂ) ^ nrComplexPlaces K *
        Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K *
        ((|Algebra.norm ℚ x| : ℚ) : ℂ) ^ (-s) := by
  classical
  unfold mixedMellinGaussian
  rw [integral_fintype_prod_eq_prod (fun (v : InfinitePlace K) (q : ℝ) ↦
    (q : ℂ) ^ ((v.mult : ℂ) * s - 1) *
      Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) * (q : ℂ) ^ 2 * (v x : ℂ) ^ 2))]
  rw [Finset.prod_congr rfl fun v _ ↦ integral_place_mellin K s hs (v x) (pos_iff.mpr hx) v]
  rw [Finset.prod_mul_distrib]
  have hprod : (∏ v : InfinitePlace K, ((v x ^ v.mult : ℝ) : ℂ) ^ (-s)) =
      ((|Algebra.norm ℚ x| : ℚ) : ℂ) ^ (-s) := by
    have hpow : (∏ v : InfinitePlace K, ((v x ^ v.mult : ℝ) : ℂ) ^ (-s)) =
        ((∏ v : InfinitePlace K, v x ^ v.mult : ℝ) : ℂ) ^ (-s) := by
      clear hs hx
      induction (Finset.univ : Finset (InfinitePlace K)) using Finset.induction_on with
      | empty => simp
      | @insert v t hv ih =>
        rw [Finset.prod_insert hv, Finset.prod_insert hv, Complex.ofReal_mul,
          Complex.ofReal_mul_cpow (pow_nonneg (apply_nonneg _ _) _), ih]
    rw [hpow, prod_eq_abs_norm, Rat.cast_abs]
    norm_cast
  have hc : (∏ v : InfinitePlace K, if IsReal v then (1 / 2 : ℂ) * Complex.Gammaℝ s
        else (1 / 4 : ℂ) * Complex.Gammaℂ s) =
      ((1 / 2 : ℂ) * Complex.Gammaℝ s) ^ nrRealPlaces K *
        ((1 / 4 : ℂ) * Complex.Gammaℂ s) ^ nrComplexPlaces K := by
    rw [prod_eq_prod_mul_prod]
    have hr (v : {v : InfinitePlace K // IsReal v}) : IsReal v.val := v.property
    have hi (v : {v : InfinitePlace K // IsComplex v}) : ¬IsReal v.val :=
      not_isReal_iff_isComplex.mpr v.property
    simp only [hr, hi, ite_true, ite_false, Finset.prod_const, Finset.card_univ,
      nrRealPlaces, nrComplexPlaces]
  rw [hprod, hc]
  ring

private theorem positive_coordinates_ae :
    ∀ᵐ q : InfinitePlace K → ℝ ∂Measure.pi (fun _v : InfinitePlace K ↦
      (volume : Measure ℝ).restrict (Set.Ioi 0)), ∀ v, 0 < q v :=
  Filter.eventually_all.mpr fun v ↦
    (Measure.tendsto_eval_ae_ae (i := v)).eventually (ae_restrict_mem measurableSet_Ioi)

/-- Norm integral of `mixedMellinGaussian K x s` over the positive cone. -/
theorem integral_norm_mixedMellinGaussian (x : K) (hx : x ≠ 0) (s : ℂ) (hs : 0 < s.re) :
    (∫ q : InfinitePlace K → ℝ, ‖mixedMellinGaussian K x s q‖
      ∂Measure.pi (fun _v : InfinitePlace K ↦ (volume : Measure ℝ).restrict (Set.Ioi 0))) =
      (1 / 2 : ℝ) ^ nrRealPlaces K * (1 / 4 : ℝ) ^ nrComplexPlaces K *
        ‖Complex.Gammaℝ (s.re : ℂ)‖ ^ nrRealPlaces K *
        ‖Complex.Gammaℂ (s.re : ℂ)‖ ^ nrComplexPlaces K *
        ((|Algebra.norm ℚ x| : ℚ) : ℝ) ^ (-s.re) := by
  let μ := Measure.pi (fun _v : InfinitePlace K ↦ (volume : Measure ℝ).restrict (Set.Ioi 0))
  have heq : (∫ q, ‖mixedMellinGaussian K x s q‖ ∂μ) =
      ∫ q, ‖mixedMellinGaussian K x (s.re : ℂ) q‖ ∂μ :=
    integral_congr_ae <| (positive_coordinates_ae K).mono fun q hq ↦ by
      dsimp only
      rw [norm_mixedMellinGaussian K x s q hq, norm_mixedMellinGaussian K x (s.re : ℂ) q hq]
      simp
  have hreal (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v) :
      mixedMellinGaussian K x (s.re : ℂ) q = (‖mixedMellinGaussian K x (s.re : ℂ) q‖ : ℂ) := by
    rw [norm_mixedMellinGaussian K x (s.re : ℂ) q hq]
    unfold mixedMellinGaussian
    simp only [Complex.ofReal_re, Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast]
    exact Finset.prod_congr rfl fun v _ ↦ by
      rw [Complex.ofReal_cpow (hq v).le]; push_cast; ring_nf
  have hi : (∫ q, mixedMellinGaussian K x (s.re : ℂ) q ∂μ) =
      (((∫ q, ‖mixedMellinGaussian K x (s.re : ℂ) q‖ ∂μ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae <| (positive_coordinates_ae K).mono fun q hq ↦ hreal q hq
  have hn : ‖∫ q, mixedMellinGaussian K x (s.re : ℂ) q ∂μ‖ =
      ∫ q, ‖mixedMellinGaussian K x (s.re : ℂ) q‖ ∂μ := by
    rw [hi, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  change (∫ q, ‖mixedMellinGaussian K x s q‖ ∂μ) = _
  rw [heq, ← hn]
  rw [integral_mixedMellinGaussian K x hx (s.re : ℂ) (by simpa using hs)]
  simp only [norm_mul, norm_pow]
  have hnorm : 0 < ((|Algebra.norm ℚ x| : ℚ) : ℝ) := by
    have hprod : 0 < ∏ v : InfinitePlace K, v x ^ v.mult :=
      Finset.prod_pos fun v _ ↦ pow_pos (pos_iff.mpr hx) _
    rwa [prod_eq_abs_norm] at hprod
  rw [show (-(s.re : ℂ)) = ((-s.re : ℝ) : ℂ) by simp, ← Complex.ofReal_ratCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hnorm]
  norm_num

end Cslib.ForMathlib.NumberTheory.DedekindZeta

end
