/-
Copyright (c) 2026 Axiom Math, The FLT Project, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, The FLT Project, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.DedekindZeta.AngularAverageDecay
public import CslibFrontier.Foundations.NumberTheory.DedekindZeta.IdealClassConeSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq

import CslibFrontier.Foundations.NumberTheory.DedekindZeta.MixedConeMellin

/-!
# Weak functional-equation pairs for ideal-class theta averages

Packages `(mixedAngularAverage K I, mixedAngularAverage K (traceDualIdealUnit K I))` into
Mathlib's `WeakFEPair ℂ` (`classThetaPair`), and identifies `(classThetaPair K (mk0 K J)).Λ s` on
`1 < s.re` with the completed partial Dedekind zeta function
([Hecke1917Zeta, §§3–4, pp. 85–88]).

Adapted from `AxiomMath/DedekindZetaZeroFree`
(`https://github.com/AxiomMath/DedekindZetaZeroFree`, commit
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, Apache 2.0, `MixedThetaFunctionalEquationPair`,
`MixedThetaPairMellin`, `MixedThetaMellinModel`, and `IdealClassThetaMellin`), directly targeting
Mathlib's `WeakFEPair`.

## Main definitions

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.zetaGammaFactor`: archimedean and discriminant
  factor `|discr K|^{s/2} * Γ_ℝ(s)^{r₁} * Γ_ℂ(s)^{r₂}`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.classThetaPair`: `WeakFEPair ℂ` for the angular
  average `mixedAngularAverage K I` (`k = 1`, `ε = 1`, `f₀ = g₀ = 1`).

## Main results

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.classThetaPair_lambda_eq_of_mk0`: evaluation of
  `(classThetaPair K (mk0 K J)).Λ s` on `1 < s.re` in terms of `zetaGammaFactor K s` and
  `partialDedekindZeta K C s` ([Hecke1917Zeta, §§3–4, pp. 85–88]).

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §§3–4,
  pp. 85–88.
-/

public section

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone
open Cslib.ForMathlib.NumberTheory.NumberFieldTheta
open scoped nonZeroDivisors

namespace Cslib.ForMathlib.NumberTheory.DedekindZeta

variable (K : Type*) [Field K] [NumberField K]

/-- Completed archimedean Gamma and discriminant factor
`|discr K|^{s/2} * Γ_ℝ(s)^{r₁} * Γ_ℂ(s)^{r₂}` ([Hecke1917Zeta, §4, p. 88]). -/
@[expose] def zetaGammaFactor (s : ℂ) : ℂ :=
  (Real.sqrt |(discr K : ℝ)| : ℂ) ^ s *
    Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K

/-- Normalized class theta-pair `(mixedAngularAverage K I, mixedAngularAverage K I*)` as a
`WeakFEPair ℂ` of weight `k = 1`, root number `ε = 1`, and constant terms `1`
([Hecke1917Zeta, §3, pp. 86–88]). -/
@[expose] def classThetaPair (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : WeakFEPair ℂ where
  f := mixedAngularAverage K I
  g := mixedAngularAverage K (traceDualIdealUnit K I)
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := locallyIntegrableOn_mixedAngularAverage K I
  hg_int := locallyIntegrableOn_mixedAngularAverage K (traceDualIdealUnit K I)
  hk := one_pos
  hε := one_ne_zero
  h_feq t ht := by
    rw [one_mul, Real.rpow_one]
    simpa [smul_eq_mul] using mixedAngularAverage_poisson K I ht
  hf_top r := mixedAngularAverage_sub_one_isBigO K I r
  hg_top r := mixedAngularAverage_sub_one_isBigO K (traceDualIdealUnit K I) r

private lemma mixedThetaCovolume_mk0 (J : (Ideal (𝓞 K))⁰) :
    mixedThetaCovolume K (FractionalIdeal.mk0 K J) =
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) * Real.sqrt |(discr K : ℝ)| := by
  rw [mixedThetaCovolume, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_natCast]

private lemma fractionalShapeIdealTheta_congr (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {q₁ q₂ : InfinitePlace K → ℝ} {h₁ : ∀ w, q₁ w ≠ 0} {h₂ : ∀ w, q₂ w ≠ 0} (h : q₁ = q₂) :
    fractionalShapeIdealTheta K I q₁ h₁ = fractionalShapeIdealTheta K I q₂ h₂ := by
  cases h
  rfl

open Classical in
private theorem mellin_mixedAngularAverage_sub_one
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t ↦ mixedAngularAverage K (FractionalIdeal.mk0 K J) t - 1) s =
      (Module.finrank ℚ K : ℂ) *
        (mixedThetaCovolume K (FractionalIdeal.mk0 K J) : ℂ) ^ s *
        ∫ y in unitFundamentalParamSet K,
          Complex.exp ((Module.finrank ℚ K : ℂ) * s * (y w₀ : ℂ)) *
            (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) (expMapBasis y)
              (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1) := by
  let I := FractionalIdeal.mk0 K J
  let n : ℝ := (Module.finrank ℚ K : ℝ)
  let cov : ℝ := mixedThetaCovolume K I
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hcov : 0 < cov := mixedThetaCovolume_pos K I
  let g : ℝ → ℂ := fun x ↦
    Complex.exp (s * (x : ℂ)) * (mixedAngularAverage K I (Real.exp x) - 1)
  have hmellin_exp : mellin (fun t ↦ mixedAngularAverage K I t - 1) s = ∫ x : ℝ, g x := by
    rw [mellin, ← integral_comp_exp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpos : (Real.exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
    have hexp : (Real.exp x : ℂ) * (Real.exp x : ℂ) ^ (s - 1) = Complex.exp (s * (x : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hpos, ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp,
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      ring
    dsimp only [g]
    rw [Complex.real_smul, smul_eq_mul, ← mul_assoc, hexp]
  have hshift : (∫ x : ℝ, g x) = (n : ℂ) * ∫ a : ℝ, g (n * a + Real.log cov) := by
    have hsc := Measure.integral_comp_mul_left (fun x ↦ g (x + Real.log cov)) n
    rw [abs_of_pos (inv_pos.mpr hn_pos), Complex.real_smul, Complex.ofReal_inv] at hsc
    rw [← integral_add_right_eq_self g (Real.log cov), hsc, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn_pos.ne'), one_mul]
  have hang (a : ℝ) : g (n * a + Real.log cov) = (cov : ℂ) ^ s *
      ∫ u in unitAngularParamSet K,
        Complex.exp ((n : ℂ) * s * (a : ℂ)) *
          (fractionalShapeIdealTheta K I (expMapBasis (unitSlabCoordinates a u))
            (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1) := by
    have hcexp : Complex.exp (s * ((n * a + Real.log cov : ℝ) : ℂ)) =
        (cov : ℂ) ^ s * Complex.exp ((n : ℂ) * s * (a : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hcov.ne'),
        ← Complex.ofReal_log hcov.le, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hshape (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
        mixedRadialTheta K I (Real.exp (n * a + Real.log cov)) u =
          fractionalShapeIdealTheta K I (expMapBasis (unitSlabCoordinates a u))
            (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) := by
      rw [mixedRadialTheta]
      refine fractionalShapeIdealTheta_congr K I ?_
      rw [mixedThetaShape, Real.log_exp, add_sub_cancel_right,
        mul_div_cancel_left₀ _ hn_pos.ne']
    dsimp only [g]
    rw [hcexp, mixedAngularAverage_sub_one_eq, mul_assoc, ← integral_const_mul]
    congr 1
    exact setIntegral_congr_fun measurableSet_unitAngularParamSet fun u _ ↦ by rw [hshape u]
  rw [hmellin_exp, hshift]
  simp_rw [hang, integral_const_mul, ← mul_assoc]
  congr 1
  symm
  convert setIntegral_unitFundamentalParamSet_eq_radialAngular _
    (integrableOn_fractionalShapeIdealTheta_logMellin K J hs) using 2
  ext a
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_unitAngularParamSet fun u _ ↦ ?_
  rw [unitSlabCoordinates_apply_w₀]
  rfl

/-- For `1 < s.re`, `(classThetaPair K (mk0 K J)).Λ s` equals a nonzero constant times
`zetaGammaFactor K s * partialDedekindZeta K C s` whenever `ClassGroup.mk0 J = C⁻¹`
([Hecke1917Zeta, §§3–4, pp. 85–88]). -/
theorem classThetaPair_lambda_eq_of_mk0 (C : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) {s : ℂ} (hs : 1 < s.re) :
    (classThetaPair K (FractionalIdeal.mk0 K J)).Λ s =
      ((2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) *
        (torsionOrder K : ℂ) / (Units.regulator K : ℂ)) *
        zetaGammaFactor K s * partialDedekindZeta K C s := by
  have hm := ((classThetaPair K (FractionalIdeal.mk0 K J)).hasMellin hs).right
  change mellin (fun t ↦ mixedAngularAverage K (FractionalIdeal.mk0 K J) t - 1) s =
    (classThetaPair K (FractionalIdeal.mk0 K J)).Λ s at hm
  rw [← hm, mellin_mixedAngularAverage_sub_one K J hs,
    setIntegral_fractionalShapeIdealTheta_logMellin K J hs,
    partialDedekindZeta_eq_normalized_fundamentalConeZeta_of_mk0 K C J hJ hs,
    mixedThetaCovolume_mk0 K J]
  have hnorm_nonneg : (0 : ℝ) ≤ Ideal.absNorm (J : Ideal (𝓞 K)) := Nat.cast_nonneg _
  have hcov_cpow : (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) *
      Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) ^ s =
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s * (Real.sqrt |(discr K : ℝ)| : ℂ) ^ s := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hnorm_nonneg, Complex.ofReal_natCast]
  have hn_ne : (Module.finrank ℚ K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hreg_ne : (Units.regulator K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Units.regulator_pos K).ne'
  have ht_ne : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  rw [hcov_cpow, zetaGammaFactor]
  field_simp [hn_ne, hreg_ne, ht_ne]

private example : (classThetaPair ℚ 1).k = 1 := rfl

end Cslib.ForMathlib.NumberTheory.DedekindZeta

end
