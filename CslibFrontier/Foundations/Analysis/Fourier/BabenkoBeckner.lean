/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

import CslibFrontier.Foundations.Analysis.Fourier.MehlerHermite
import CslibFrontier.Foundations.MeasureTheory.Integral.MinkowskiIntegral
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Babenko-Beckner Sharp Hausdorff-Young Inequality

This module proves Beckner's sharp Hausdorff-Young inequality ([Beckner1975], Theorem 1,
eqs. `[5]`-`[6]`) in 1D and `n` dimensions, together with its `L^p -> L^q` continuous linear
extension and compatibility with Mathlib's `L^1` and `L^2` Fourier transforms.

## Main definitions

* `Cslib.ForMathlib.Analysis.Fourier.becknerConst`: the sharp Babenko-Beckner constant
  `((p ^ (1 / p)) / (q ^ (1 / q))) ^ (1 / 2)`.
* `Cslib.ForMathlib.Analysis.Fourier.becknerFourierNDCLM`: the continuous linear extension of the
  Fourier transform from Schwartz functions to `L^p(V) ->L[ℂ] L^q(V)` on any finite-dimensional
  real inner product space `V` for `1 < p ≤ 2`.

## Main statements

* `Cslib.ForMathlib.Analysis.Fourier.becknerConst_eq`, `becknerConst_two`, and `becknerConst_pos`:
  characterization, normalization (`becknerConst 2 = 1`), and positivity of the sharp constant.
* `Cslib.ForMathlib.Analysis.Fourier.eLpNorm_fourier_real_le_beckner`: 1D Babenko-Beckner
  inequality `‖𝓕 f‖_{L^q(ℝ)} ≤ becknerConst p * ‖f‖_{L^p(ℝ)}` for integrable functions.
* `Cslib.ForMathlib.Analysis.Fourier.eLpNorm_fourier_euclidean_le_beckner` and
  `eLpNorm_fourier_le_beckner`: `n`-dimensional Babenko-Beckner inequality on
  `EuclideanSpace ℝ (Fin n)` and any finite-dimensional real inner product space `V`, proved by
  product kernel tensorization (`eLpNorm_kernelOp_prod_le`).
* `Cslib.ForMathlib.Analysis.Fourier.norm_becknerFourierNDCLM_le` and
  `eLpNorm_becknerFourierNDCLM_le`: operator norm and `eLpNorm` bounds
  `‖becknerFourierNDCLM V p q‖ ≤ becknerConst p ^ finrank ℝ V`.
* `Cslib.ForMathlib.Analysis.Fourier.becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_one`
  and `becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_two`: a.e. agreement of
  `becknerFourierNDCLM` with `Real.Lp.fourierTransform` on `L^1 ∩ L^p` and
  `MeasureTheory.Lp.fourierTransformₗᵢ` on `L^2 ∩ L^p`.

## References

* [W. Beckner, *Inequalities in Fourier Analysis on $R^n$*][Beckner1975], Proc. Nat. Acad. Sci.
  USA 72(2), 1975, pp. 638-641, Theorem 1 (eqs. `[5]`-`[6]`, with the Fourier transform
  normalized as in eq. `[3]`).
-/

open MeasureTheory Filter Complex ProbabilityTheory Cslib.ForMathlib.MeasureTheory
open scoped Topology FourierTransform NNReal ENNReal SchwartzMap

namespace Cslib.ForMathlib.Analysis.Fourier

public section

section BecknerConst

/-- The 1D Babenko-Beckner sharp Hausdorff-Young constant `((p ^ (1/p)) / (q ^ (1/q))) ^ (1/2)`
expressed as a function of `p` (with `q = p / (p - 1)`). -/
noncomputable def becknerConst (p : ℝ) : ℝ :=
  let q := p / (p - 1)
  (p ^ (1 / p) / q ^ (1 / q)) ^ (1 / 2 : ℝ)

/-- Expression of `becknerConst p` in terms of a Hölder conjugate pair `(p, q)`. -/
theorem becknerConst_eq {p q : ℝ} (hpq : Real.HolderConjugate p q) :
    becknerConst p = (p ^ (1 / p) / q ^ (1 / q)) ^ (1 / 2 : ℝ) := by
  have hp1 : 1 < p := hpq.lt
  have hinv : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hp0 : p ≠ 0 := by linarith
  have hp_sub : p - 1 ≠ 0 := by linarith
  have hq_eq : p / (p - 1) = q := by
    have h1 : q⁻¹ = (p - 1) / p := by
      field_simp [hp0] at hinv ⊢
      linarith
    calc p / (p - 1) = ((p - 1) / p)⁻¹ := by field_simp [hp0, hp_sub]
    _ = (q⁻¹)⁻¹ := by rw [h1]
    _ = q := inv_inv q
  simp only [becknerConst, hq_eq]

/-- At `p = 2`, the Babenko-Beckner constant equals `1` (Plancherel's theorem). -/
theorem becknerConst_two : becknerConst 2 = 1 := by
  rw [becknerConst_eq Real.HolderConjugate.two_two]
  norm_num

/-- `becknerConst p` is strictly positive for `1 < p`. -/
theorem becknerConst_pos {p : ℝ} (hp1 : 1 < p) : 0 < becknerConst p := by
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have hp0 : 0 < p := by linarith
  unfold becknerConst
  exact Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos hq _)) _

end BecknerConst

section OneDimBabenkoBeckner

private lemma continuous_fourier_of_integrable {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℂ} (hf : Integrable f volume) : Continuous (𝓕 f) := by
  have h1 : MemLp f 1 volume := memLp_one_iff_integrable.2 hf
  rw [← Real.fourierTransform_toLp h1]
  exact (Real.Lp.fourierTransform (h1.toLp f)).continuous

private lemma ae_eq_of_forall_schwartz_integral_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f g : V → ℂ} (hf_loc : LocallyIntegrable f volume) (hg_loc : LocallyIntegrable g volume)
    (hInt_f : ∀ ψ : 𝓢(V, ℂ), Integrable (fun x : V => ψ x • f x) volume)
    (hInt_g : ∀ ψ : 𝓢(V, ℂ), Integrable (fun x : V => ψ x • g x) volume)
    (hEq : ∀ ψ : 𝓢(V, ℂ), ∫ x : V, ψ x • f x = ∫ x : V, ψ x • g x) :
    f =ᵐ[volume] g := by
  have hdiff : f - g =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf_loc.sub hg_loc) fun φ hφ hsupp => ?_
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ φ) := by fun_prop
    have hsupp_c : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hsupp.comp_left rfl
    let ψ : 𝓢(V, ℂ) := hsupp_c.toSchwartzMap hcd
    have h_sub : (fun x : V => φ x • (f - g) x) =
        fun x : V => ψ x • f x - ψ x • g x := by
      ext x; simp [ψ, Pi.sub_apply, real_smul, smul_eq_mul, mul_sub]
    rw [h_sub, integral_sub (hInt_f ψ) (hInt_g ψ), hEq ψ, sub_self]
  exact hdiff.mono fun x hx => sub_eq_zero.1 hx

private lemma fourier_integral_pairing_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f₁ : Lp ℂ 1 (volume : Measure V)) (ψ : 𝓢(V, ℂ)) :
    ∫ ξ : V, ψ ξ • (Real.Lp.fourierTransform f₁ : V → ℂ) ξ =
      ∫ x : V, (𝓕 ψ x) • (f₁ : V → ℂ) x := by
  have h1_int : Integrable (f₁ : V → ℂ) volume := memLp_one_iff_integrable.1 (Lp.memLp f₁)
  have h_psi : Integrable (ψ : V → ℂ) (volume : Measure V) := ψ.integrable
  have h_fub : Integrable (Function.uncurry fun ξ x : V =>
      Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * I) * (ψ ξ * (f₁ : V → ℂ) x))
      (volume.prod volume) := by
    refine (h_psi.mul_prod h1_int).norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul
        (continuous_inner.comp (continuous_snd.prodMk continuous_fst)))).mul
        continuous_const)).aestronglyMeasurable.mul
        ((ψ.continuous.comp continuous_fst).aestronglyMeasurable.mul
          (h1_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
    · dsimp only [Function.uncurry]
      rw [Complex.norm_mul, show (↑(-2 * Real.pi * inner ℝ p.2 p.1) * I : ℂ) =
          (((-2 * Real.pi * inner ℝ p.2 p.1 : ℝ) : ℂ) * I) by rfl,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_mul]
  calc ∫ ξ : V, ψ ξ • (Real.Lp.fourierTransform f₁ : V → ℂ) ξ
    _ = ∫ ξ : V, ∫ x : V,
          Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * I) * (ψ ξ * (f₁ : V → ℂ) x) := by
        congr 1; ext ξ
        rw [Real.Lp.fourierTransform_apply, Real.fourier_eq']
        simp_rw [smul_eq_mul]
        rw [← integral_const_mul]
        congr 1; ext x; ring
    _ = ∫ x : V, ∫ ξ : V,
          Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * I) * (ψ ξ * (f₁ : V → ℂ) x) :=
        integral_integral_swap h_fub
    _ = ∫ x : V, (𝓕 ψ x) • (f₁ : V → ℂ) x := by
        congr 1; ext x
        rw [SchwartzMap.fourier_coe, Real.fourier_eq']
        simp_rw [smul_eq_mul]
        rw [← integral_mul_const]
        congr 1; ext ξ
        rw [real_inner_comm]
        ring

private lemma fourierTransformₗᵢ_ae_eq_fourier {f : ℝ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      𝓕 f := by
  have h1 : MemLp f 1 volume := memLp_one_iff_integrable.2 hf1
  refine ae_eq_of_forall_schwartz_integral_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    (continuous_fourier_of_integrable hf1).locallyIntegrable
    (fun ψ => (ψ.memLp 2 (by norm_num) volume).integrable_mul (Lp.memLp _))
    (fun ψ => ψ.integrable.mul_bdd (continuous_fourier_of_integrable hf1).aestronglyMeasurable
      (.of_forall fun ξ => Real.norm_fourier_le_integral_norm f ξ)) fun ψ => ?_
  rw [← Lp.toTemperedDistribution_apply,
    show Lp.toTemperedDistribution ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) (hf2.toLp f)) =
      𝓕 (Lp.toTemperedDistribution (hf2.toLp f)) from (Lp.fourier_toTemperedDistribution_eq _).symm,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  have h_pair := (fourier_integral_pairing_eq (h1.toLp f) ψ).symm
  rw [Real.fourierTransform_toLp h1] at h_pair
  have h1_int : (∫ x : ℝ, (𝓕 ψ) x • (h1.toLp f : ℝ → ℂ) x) = ∫ x : ℝ, (𝓕 ψ) x • f x :=
    integral_congr_ae (h1.coeFn_toLp.mono fun x hx => by simp [hx])
  have h2_int : (∫ x : ℝ, (𝓕 ψ) x • (hf2.toLp f : ℝ → ℂ) x) = ∫ x : ℝ, (𝓕 ψ) x • f x :=
    integral_congr_ae (hf2.coeFn_toLp.mono fun x hx => by simp [hx])
  exact h2_int.trans (h1_int.symm.trans h_pair)

private lemma lintegral_mul_exp_eq_gaussianReal {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ z : ℝ, f z * ENNReal.ofReal (Real.exp (-z ^ 2 / 2)) ∂volume =
      ENNReal.ofReal (√(2 * Real.pi)) * ∫⁻ z : ℝ, f z ∂gaussianReal 0 1 := by
  have hgm : Measurable fun z : ℝ => ENNReal.ofReal (gaussianPDFReal 0 1 z) := by
    simp_rw [gaussianPDFReal_def]; fun_prop
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀' hgm.aemeasurable
      (hf.mono_ac (withDensity_absolutelyContinuous _ _)),
    ← lintegral_const_mul'' _ (hgm.aemeasurable.mul hf)]
  refine lintegral_congr_ae <| .of_forall fun z => ?_
  simp only [Pi.mul_apply, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc (√(2 * Real.pi)),
    mul_inv_cancel₀ (by positivity), one_mul, mul_comm (f z)]

private lemma lintegral_comp_mul_left {a : ℝ} (ha : a ≠ 0) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f x ∂volume = ENNReal.ofReal |a| * ∫⁻ y : ℝ, f (a * y) ∂volume := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (isUnit_iff_ne_zero.2 ha).unit).toMeasurableEquiv
  have he_map : Measure.map e volume = ENNReal.ofReal |a|⁻¹ • volume := by
    have hfun : (e : ℝ → ℝ) = (a • ·) := funext fun _ => rfl
    simpa [hfun, Module.finrank_self, abs_inv] using
      Measure.map_addHaar_smul (volume : Measure ℝ) ha
  have h := lintegral_map_equiv (μ := volume) f e
  rw [he_map, lintegral_smul_measure, smul_eq_mul] at h
  have heq : (∫⁻ y : ℝ, f (a * y) ∂volume) = (∫⁻ y : ℝ, f (e y) ∂volume) := rfl
  rw [heq, ← h, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg a),
    mul_inv_cancel₀ (abs_ne_zero.2 ha), ENNReal.ofReal_one, one_mul]

private lemma gaussianPDFReal_std_eq (z : ℝ) :
    gaussianPDFReal 0 1 z = (√(2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2) := by
  simp [gaussianPDFReal_def]

private lemma fourier_gaussian_eq_mehlerOp {p : ℝ} (hp1 : 1 < p) (h : ℝ → ℂ) (ξ : ℝ) :
    let x : ℝ := -(2 * Real.pi * p / √(p - 1)) * ξ
    let g : ℝ → ℂ := fun y : ℝ => h y * ↑(Real.exp (-y ^ 2 / (2 * p)))
    mehlerOp (I * ↑(√(p - 1))) h x =
      ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) : ℝ) *
        Complex.exp (((p - 1) / (2 * p) * x ^ 2 : ℝ) : ℂ) * 𝓕 g ξ := by
  intro x g
  have hp0 : 0 < p := by linarith
  have hsub : 0 < p - 1 := by linarith
  have hω2 : (I * (√(p - 1) : ℂ)) ^ 2 = -((p - 1 : ℝ) : ℂ) := by
    rw [mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hsub.le]; ring
  have h1ω2 : 1 - (I * (√(p - 1) : ℂ)) ^ 2 = (p : ℂ) := by rw [hω2]; push_cast; ring
  have hconst : ((√(2 * Real.pi))⁻¹ * p ^ (-(1 / 2 : ℝ)) : ℝ) =
      (p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      ← Real.mul_rpow (by positivity) hp0.le, mul_comm (2 * Real.pi) p]
  have hx_c : (√(p - 1) : ℂ) * (x : ℂ) = ((-2 * Real.pi * ξ * p : ℝ) : ℂ) := by
    exact_mod_cast (by dsimp only [x]; field_simp [(Real.sqrt_pos.2 hsub).ne'] :
      √(p - 1) * x = -2 * Real.pi * ξ * p)
  rw [mehlerOp_apply, integral_gaussianReal_eq_integral_smul one_ne_zero,
    Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  refine integral_congr_ae <| .of_forall fun y => ?_
  have hexp : ((-(y ^ 2) / 2 : ℝ) : ℂ) +
      (-((I * (√(p - 1) : ℂ)) ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) -
          2 * (I * (√(p - 1) : ℂ)) * x * y) /
        (2 * (1 - (I * (√(p - 1) : ℂ)) ^ 2))) =
      (((p - 1) / (2 * p) * x ^ 2 : ℝ) : ℂ) + (↑(-2 * Real.pi * y * ξ) * I) +
        ((-(y ^ 2) / (2 * p) : ℝ) : ℂ) := by
    have hcp : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp0.ne'
    rw [h1ω2, hω2, show 2 * (I * (√(p - 1) : ℂ)) * x * y =
      2 * I * ((√(p - 1) : ℂ) * x) * y by ring, hx_c]
    push_cast; field_simp; ring
  dsimp only [g]
  rw [real_smul, smul_eq_mul, gaussianPDFReal_std_eq, mehlerKernel_apply,
    show (1 - (I * (√(p - 1) : ℂ)) ^ 2) ^ (-(1 / 2 : ℂ)) = ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) by
      rw [h1ω2, show -(1 / 2 : ℂ) = ↑(-(1 / 2 : ℝ)) by norm_num, ← Complex.ofReal_cpow hp0.le],
    Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp, ← hconst, Complex.ofReal_mul,
    show (((-(2 * Real.pi * p / √(p - 1)) : ℝ) : ℂ) * (ξ : ℂ)) = (x : ℂ) by simp [x]]
  set E : ℂ := -((I * (√(p - 1) : ℂ)) ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) -
    2 * (I * (√(p - 1) : ℂ)) * x * y) / (2 * (1 - (I * (√(p - 1) : ℂ)) ^ 2))
  have hexp_mul : cexp (((-(y ^ 2) / 2 : ℝ) : ℂ)) * cexp E =
      cexp (((p - 1) / (2 * p) * x ^ 2 : ℝ) : ℂ) * cexp (↑(-2 * Real.pi * y * ξ) * I) *
        cexp (((-(y ^ 2) / (2 * p) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, hexp, Complex.exp_add, Complex.exp_add]
  rw [Complex.ofReal_mul]
  linear_combination (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) * ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    h y * hexp_mul

private lemma eLpNorm_mul_exp_eq_gaussianReal {p : ℝ} (hp0 : 0 < p) {h : ℝ → ℂ}
    (hm_vol : AEStronglyMeasurable h volume) (hm : AEStronglyMeasurable h (gaussianReal 0 1)) :
    eLpNorm (fun y : ℝ => h y * ↑(Real.exp (-y ^ 2 / (2 * p)))) (ENNReal.ofReal p) volume =
      ENNReal.ofReal ((2 * Real.pi) ^ (1 / (2 * p))) *
        eLpNorm h (ENNReal.ofReal p) (gaussianReal 0 1) := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
      (show AEStronglyMeasurable (fun y : ℝ => h y * ↑(Real.exp (-y ^ 2 / (2 * p)))) volume from
        hm_vol.mul (by fun_prop : Continuous _).aestronglyMeasurable),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp0.le, lintegral_congr fun y : ℝ => by
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ofReal_norm
          (Real.exp (-y ^ 2 / (2 * p)) : ℂ), Complex.norm_real, Real.norm_of_nonneg
          (Real.exp_pos _).le, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp0.le,
        ← Real.exp_mul, show -y ^ 2 / (2 * p) * p = -y ^ 2 / 2 by field_simp [hp0.ne']],
    lintegral_mul_exp_eq_gaussianReal (hm_vol.eNorm.pow_const p), ENNReal.mul_rpow_of_nonneg _ _
      (by positivity), ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (1 / p) = 1 / (2 * p)
      by ring]

private lemma rpow_scale_eq_becknerConst {p q : ℝ} (hpq : Real.HolderConjugate p q) :
    (√(2 * Real.pi) / ((2 * Real.pi * p / √(p - 1)) *
        ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q)) ^ q⁻¹ =
      becknerConst p * (2 * Real.pi) ^ (1 / (2 * p)) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hinv := hpq.inv_add_inv_eq_one
  have hpq_div : p - 1 = p / q := by
    field_simp [hp0.ne', hq0.ne'] at hinv ⊢
    linarith
  rw [becknerConst_eq hpq, hpq_div]
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_sqrt]
  field_simp [hp0.ne', hq0.ne'] at hinv ⊢
  linear_combination -(Real.log 2 + Real.log Real.pi + Real.log p) * hinv

private lemma norm_mehlerOp_rpow_eq {p q : ℝ} (hpq : Real.HolderConjugate p q) (h : ℝ → ℂ)
    (ξ : ℝ) :
    let c₁ : ℝ := 2 * Real.pi * p / √(p - 1)
    let g : ℝ → ℂ := fun y : ℝ => h y * ↑(Real.exp (-y ^ 2 / (2 * p)))
    ‖mehlerOp (I * ↑(√(p - 1))) h (-c₁ * ξ)‖ ^ q * Real.exp (-((-c₁ * ξ) ^ 2) / 2) =
      ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q * ‖𝓕 g ξ‖ ^ q := by
  intro c₁ g
  have hp0 : 0 < p := hpq.pos
  have hinv := hpq.inv_add_inv_eq_one
  have hqp : (p - 1) / (2 * p) * (-c₁ * ξ) ^ 2 * q + -((-c₁ * ξ) ^ 2) / 2 = 0 := by
    have : (p - 1) / p * q = 1 := by
      field_simp [hp0.ne', hpq.symm.pos.ne'] at hinv ⊢
      linarith
    linear_combination (-c₁ * ξ) ^ 2 / 2 * this
  rw [fourier_gaussian_eq_mehlerOp hpq.lt h ξ, Complex.norm_mul, Complex.norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp, Complex.ofReal_re,
    Real.mul_rpow (by positivity) (norm_nonneg _),
    Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
    mul_right_comm _ (Real.exp _), mul_assoc _ (Real.exp _), ← Real.exp_add, hqp,
    Real.exp_zero, mul_one]

private lemma eLpNorm_fourier_gaussian_le {p q : ℝ} (hp2 : p < 2)
    (hpq : Real.HolderConjugate p q) {h : ℝ → ℂ} (hm_meas : Measurable h)
    (hm : MemLp h 2 (gaussianReal 0 1))
    (hg1 : Integrable (fun y : ℝ => h y * ↑(Real.exp (-y ^ 2 / (2 * p)))) volume) :
    let g : ℝ → ℂ := fun y : ℝ => h y * ↑(Real.exp (-y ^ 2 / (2 * p)))
    eLpNorm (𝓕 g) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p) * eLpNorm g (ENNReal.ofReal p) volume := by
  intro g
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hsub : 0 < p - 1 := sub_pos.2 hpq.lt
  let c₁ : ℝ := 2 * Real.pi * p / √(p - 1)
  let M : ℝ → ℂ := mehlerOp (I * ↑(√(p - 1))) h
  let D : ℝ := ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q
  have hc₁ : 0 < c₁ := by positivity
  have hD : 0 < D := by positivity
  have hM_meas : Measurable M :=
    (show M = fun x => ∫ y, mehlerKernel (I * ↑(√(p - 1))) x y * h y ∂gaussianReal 0 1 from
      funext (mehlerOp_apply _ _)) ▸ (StronglyMeasurable.integral_prod_right
        ((show Continuous fun r : ℝ × ℝ => mehlerKernel (I * ↑(√(p - 1))) r.1 r.2 from by
          simp_rw [mehlerKernel_apply]; fun_prop).stronglyMeasurable.mul
          (hm_meas.comp measurable_snd).stronglyMeasurable)).measurable
  have h_pt (ξ : ℝ) : ‖M (-c₁ * ξ)‖ₑ ^ q * ENNReal.ofReal (Real.exp (-((-c₁ * ξ) ^ 2) / 2)) =
      ENNReal.ofReal D * ‖𝓕 g ξ‖ₑ ^ q := by
    rw [← ofReal_norm (M _), ← ofReal_norm (𝓕 g ξ),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (M _)) hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (𝓕 g ξ)) hq0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hD.le,
      norm_mehlerOp_rpow_eq hpq h ξ]
  have hlint : ENNReal.ofReal (c₁ * D) * ∫⁻ ξ : ℝ, ‖𝓕 g ξ‖ₑ ^ q ∂volume =
      ENNReal.ofReal (√(2 * Real.pi)) * ∫⁻ x : ℝ, ‖M x‖ₑ ^ q ∂gaussianReal 0 1 := by
    rw [ENNReal.ofReal_mul hc₁.le, mul_assoc, ← lintegral_const_mul'' _
        ((continuous_fourier_of_integrable hg1).aestronglyMeasurable.eNorm.pow_const q),
      ← lintegral_congr h_pt, show ENNReal.ofReal c₁ = ENNReal.ofReal |-c₁| by
        rw [abs_neg, abs_of_pos hc₁], ← lintegral_comp_mul_left (neg_ne_zero.2 hc₁.ne')
        (fun x => ‖M x‖ₑ ^ q * ENNReal.ofReal (Real.exp (-x ^ 2 / 2))),
      lintegral_mul_exp_eq_gaussianReal (hM_meas.eNorm.pow_const q).aemeasurable]
  have hint_eq := congrArg (ENNReal.ofReal (c₁ * D)⁻¹ * ·) hlint
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (mul_pos hc₁ hD).ne',
    ENNReal.ofReal_one, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_eq_div] at hint_eq
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne ENNReal.ofReal_ne_top
      (continuous_fourier_of_integrable hg1).aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le,
    hint_eq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_nonneg
      (by positivity) (by positivity), ← ENNReal.toReal_ofReal hq0.le,
    ← eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne ENNReal.ofReal_ne_top
      hM_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  refine (mul_le_mul_right (eLpNorm_mehlerOp_le hp2 hpq hm) _).trans_eq ?_
  rw [one_div, rpow_scale_eq_becknerConst hpq, ENNReal.ofReal_mul (becknerConst_pos hpq.lt).le,
    mul_assoc, ← eLpNorm_mul_exp_eq_gaussianReal hp0 hm_meas.aestronglyMeasurable
      hm.aestronglyMeasurable]

private lemma eLpNorm_fourier_two_le (f : ℝ → ℂ) (hf : Integrable f volume) :
    eLpNorm (𝓕 f) 2 volume ≤ eLpNorm f 2 volume := by
  by_cases h_inf : eLpNorm f 2 volume = ⊤
  · rw [h_inf]
    exact le_top
  have hf2 : MemLp f 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 h_inf)
  rw [eLpNorm_congr_ae (fourierTransformₗᵢ_ae_eq_fourier hf hf2).symm]
  have hn := congrArg ENNReal.ofReal
    ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (hf2.toLp f))
  rw [Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne,
    ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne, eLpNorm_congr_ae hf2.coeFn_toLp] at hn
  exact hn.le

private lemma eLpNorm_fourier_bdd_supp_le {p q : ℝ} (hp2 : p < 2)
    (hpq : Real.HolderConjugate p q) {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℂ} (hg_m : Measurable g)
    (hg1 : Integrable g volume) (hg_bd : ∀ y, ‖g y‖ ≤ R) (hg_supp : ∀ y, R < |y| → g y = 0) :
    eLpNorm (𝓕 g) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p) * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := hpq.pos
  let h : ℝ → ℂ := fun y => g y * ↑(Real.exp (y ^ 2 / (2 * p)))
  have hh : Measurable h := hg_m.mul (by fun_prop)
  have h_eq : (fun y : ℝ => h y * ↑(Real.exp (-y ^ 2 / (2 * p)))) = g := funext fun y => by
    rw [show h y = g y * ↑(Real.exp (y ^ 2 / (2 * p))) from rfl, mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, mul_one]
  simpa only [h_eq] using eLpNorm_fourier_gaussian_le hp2 hpq hh (MemLp.of_bound
    hh.aestronglyMeasurable (R * Real.exp (R ^ 2 / (2 * p))) (.of_forall fun y => by
      by_cases hy : |y| ≤ R
      · rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hy2 : y ^ 2 ≤ R ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
        exact mul_le_mul (hg_bd y) (Real.exp_le_exp.2 (by gcongr)) (Real.exp_pos _).le hR
      · simp [h, hg_supp y (lt_of_not_ge hy), mul_nonneg hR (Real.exp_pos _).le]))
    (by simpa only [h_eq] using hg1)

private lemma tendsto_fourier_trunc {f f₀ : ℝ → ℂ} (hf : Integrable f volume)
    (hf_ae : f =ᵐ[volume] f₀) (fn : ℕ → ℝ → ℂ)
    (hfn : ∀ n y, fn n y = if |y| ≤ (n : ℝ) ∧ ‖f₀ y‖ ≤ (n : ℝ) then f₀ y else 0)
    (hfn_m : ∀ n, Measurable (fn n)) (ξ : ℝ) :
    Tendsto (fun n => 𝓕 (fn n) ξ) atTop (𝓝 (𝓕 f ξ)) := by
  simp_rw [Real.fourier_real_eq_integral_exp_smul]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖f y‖) (fun n => (by fun_prop :
    Continuous fun y : ℝ => Complex.exp (↑(-2 * Real.pi * y * ξ) * I)).aestronglyMeasurable.smul
    (hfn_m n).aestronglyMeasurable) hf.norm (fun n => hf_ae.mono fun y hy => by
    rw [norm_smul, show (↑(-2 * Real.pi * y * ξ) * I : ℂ) =
      (((-2 * Real.pi * y * ξ : ℝ) : ℂ) * I) by rfl, Complex.norm_exp_ofReal_mul_I, one_mul, hfn]
    split_ifs <;> simp [hy]) (hf_ae.mono fun y hy => by
    obtain ⟨N, hN⟩ := exists_nat_ge (max |y| ‖f₀ y‖)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hle : max |y| ‖f₀ y‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.2 hn)
    simp [hfn, hy, (le_max_left _ _).trans hle, (le_max_right _ _).trans hle])

/-- **Babenko-Beckner Sharp Hausdorff-Young Inequality (1D)** ([Beckner1975], Theorem 1,
eqs. `[5]`-`[6]`): for `1 < p ≤ 2` with Hölder conjugate `q` and integrable `f : ℝ → ℂ`,
`‖𝓕 f‖_{L^q(ℝ)} ≤ ((p^(1/p)) / (q^(1/q)))^(1/2) * ‖f‖_{L^p(ℝ)}`. -/
theorem eLpNorm_fourier_real_le_beckner {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (f : ℝ → ℂ) (hf : Integrable f volume) :
    eLpNorm (𝓕 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hq0 : 0 < q := hpq.symm.pos
  by_cases h_inf : eLpNorm f (ENNReal.ofReal p) volume = ⊤
  · rw [h_inf, ENNReal.mul_top (ENNReal.ofReal_pos.2 (becknerConst_pos hpq.lt)).ne']
    exact le_top
  rcases hp2.eq_or_lt with rfl | hp2_lt
  · have hq2 : q = 2 := by
      have hinv := hpq.inv_add_inv_eq_one
      field_simp [hq0.ne'] at hinv
      linarith
    subst hq2
    rw [becknerConst_two, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_ofNat 2]
    exact eLpNorm_fourier_two_le f hf
  · let f₀ : ℝ → ℂ := hf.aestronglyMeasurable.mk f
    have hf_ae : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
    have hf0_m : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    let fn : ℕ → ℝ → ℂ := fun n y => if |y| ≤ (n : ℝ) ∧ ‖f₀ y‖ ≤ (n : ℝ) then f₀ y else 0
    have hfn_m (n : ℕ) : Measurable (fn n) := hf0_m.ite
      ((measurableSet_le continuous_abs.measurable measurable_const).inter
        (measurableSet_le hf0_m.norm measurable_const)) measurable_const
    have hfn_int (n : ℕ) : Integrable (fn n) volume :=
      hf.norm.mono' (hfn_m n).aestronglyMeasurable (hf_ae.mono fun y hy => by
        dsimp only [fn]
        split_ifs <;> simp [hy])
    have hq_pos : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
    have h_lim (n : ℕ) : ∫⁻ ξ : ℝ, ‖𝓕 (fn n) ξ‖ₑ ^ q ∂volume ≤
        (ENNReal.ofReal (becknerConst p) * eLpNorm f (ENNReal.ofReal p) volume) ^ q := by
      have h_g := eLpNorm_fourier_bdd_supp_le hp2_lt hpq n.cast_nonneg (hfn_m n) (hfn_int n)
        (fun y => by
          dsimp only [fn]
          split_ifs with h <;> simp [h, n.cast_nonneg])
        (fun y hy => by simp [fn, not_le_of_gt hy])
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_pos ENNReal.ofReal_ne_top
          (continuous_fourier_of_integrable (hfn_int n)).aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le] at h_g
      have hfn_le : eLpNorm (fn n) (ENNReal.ofReal p) volume ≤
          eLpNorm f (ENNReal.ofReal p) volume :=
        (eLpNorm_mono_eNorm (hfn_m n).aestronglyMeasurable fun y => by
          dsimp only [fn]
          split_ifs <;> simp).trans_eq (eLpNorm_congr_ae hf_ae.symm)
      have h_pow := ENNReal.rpow_le_rpow
        (h_g.trans (mul_le_mul_of_nonneg_left hfn_le bot_le)) hq0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h_pow
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_pos ENNReal.ofReal_ne_top
        (continuous_fourier_of_integrable hf).aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    refine (ENNReal.rpow_le_rpow ((lintegral_congr fun ξ =>
      ((ENNReal.continuous_rpow_const.tendsto _).comp (continuous_eNorm.continuousAt.tendsto.comp
        (tendsto_fourier_trunc hf hf_ae fn (fun _ _ => rfl) hfn_m ξ))).liminf_eq.symm) ▸
      (lintegral_liminf_le' fun n => ((continuous_fourier_of_integrable
        (hfn_int n)).measurable.eNorm.pow_const q).aemeasurable).trans
        (Filter.liminf_le_of_frequently_le (Frequently.of_forall h_lim) (by isBoundedDefault)))
      (by positivity)).trans_eq ?_
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

end OneDimBabenkoBeckner

section HigherDimBabenkoBeckner

/-- The `n`-dimensional Fourier integral operator on `Fin n → ℝ`. -/
private noncomputable def fourierPiOp (n : ℕ) (f : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) : ℂ :=
  kernelOp volume
    (fun η x : Fin n → ℝ => ∏ i : Fin n, Complex.exp (↑(-2 * Real.pi * x i * η i) * I)) f ξ

private lemma aestronglyMeasurable_kernelOp_of_cont {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [TopologicalSpace α] [TopologicalSpace β] [OpensMeasurableSpace α]
    [OpensMeasurableSpace β] [SecondCountableTopologyEither β α] {μ : Measure α} {ν : Measure β}
    [SFinite μ] {K : β → α → ℂ} (hK : Continuous (Function.uncurry K)) {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (kernelOp μ K f) ν := by
  have : kernelOp μ K f = fun y => ∫ x, K y x * f x ∂μ := funext (kernelOp_apply μ K f)
  rw [this]
  exact AEStronglyMeasurable.integral_prod_right' (f := fun p : β × α => K p.1 p.2 * f p.2)
    (hK.aestronglyMeasurable.mul
      (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))

private lemma eLpNorm_fourierPiOp_succ {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (n : ℕ)
    (ih : ∀ f : (Fin n → ℝ) → ℂ, Integrable f volume →
      eLpNorm (fourierPiOp n f) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (becknerConst p ^ n) * eLpNorm f (ENNReal.ofReal p) volume)
    (f : (Fin (n + 1) → ℝ) → ℂ) (hf : Integrable f volume) :
    eLpNorm (fourierPiOp (n + 1) f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ (n + 1)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp_le_q : p ≤ q := hp2.trans (by nlinarith [hpq.mul_eq_add, hpq.lt])
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e₀ volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let K₁ : ℝ → ℝ → ℂ := fun ξ₁ y₁ => cexp (↑(-2 * Real.pi * y₁ * ξ₁) * I)
  let K₂ : (Fin n → ℝ) → (Fin n → ℝ) → ℂ :=
    fun ξ₂ y₂ => ∏ j : Fin n, cexp (↑(-2 * Real.pi * y₂ j * ξ₂ j) * I)
  have hf_c : Integrable (f ∘ e₀.symm) (volume.prod volume) :=
    (Measure.volume_eq_prod ℝ (Fin n → ℝ)) ▸ hmp.symm.integrable_comp_of_integrable hf
  have hK₁_n (ξ₁ y₁) : ‖K₁ ξ₁ y₁‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hK₂_n (ξ₂ y₂) : ‖K₂ ξ₂ y₂‖ = 1 := by
    simp only [K₂, norm_prod, Complex.norm_exp_ofReal_mul_I, Finset.prod_const_one]
  have hFub : ∀ᵐ η : ℝ × (Fin n → ℝ) ∂volume.prod volume,
      Integrable (fun z : ℝ × (Fin n → ℝ) => K₁ η.1 z.1 * K₂ η.2 z.2 * (f ∘ e₀.symm) z)
        (volume.prod volume) := .of_forall fun _ => hf_c.norm.mono'
    ((by fun_prop : Continuous _).aestronglyMeasurable.mul hf_c.aestronglyMeasurable)
    (.of_forall fun z => by simp [hK₁_n, hK₂_n])
  have hInt₁ : ∀ᵐ ξ₂ : Fin n → ℝ ∂volume,
      Integrable (fun y₁ : ℝ => kernelOp volume K₂ (fun y₂ => (f ∘ e₀.symm) (y₁, y₂)) ξ₂)
        volume := .of_forall fun ξ₂ => hf_c.norm.integral_prod_left.mono' (by
      simp_rw [kernelOp_apply]
      exact AEStronglyMeasurable.integral_prod_right' (f := fun p : ℝ × (Fin n → ℝ) =>
        K₂ ξ₂ p.2 * (f ∘ e₀.symm) p) ((by fun_prop : Continuous fun p : ℝ × (Fin n → ℝ) =>
          K₂ ξ₂ p.2).aestronglyMeasurable.mul hf_c.aestronglyMeasurable)) <|
      .of_forall fun y₁ => by
        rw [kernelOp_apply]
        exact (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (.of_forall fun y₂ => by simp [hK₂_n]))
  have hprod := eLpNorm_kernelOp_prod_le hpq.pos hp_le_q (C₁ := ENNReal.ofReal (becknerConst p))
    (C₂ := ENNReal.ofReal (becknerConst p ^ n))
    (by fun_prop : Continuous (Function.uncurry K₁)).aestronglyMeasurable
    (by fun_prop : Continuous (Function.uncurry K₂)).aestronglyMeasurable (fun g₁ hg₁ => by
      rw [show kernelOp volume K₁ g₁ = 𝓕 g₁ from funext fun ξ₁ => by
        simp [kernelOp_apply, K₁, Real.fourier_real_eq_integral_exp_smul]]
      exact eLpNorm_fourier_real_le_beckner hp2 hpq g₁ hg₁)
    ih hf_c.aestronglyMeasurable hFub hInt₁ hf_c.prod_right_ae
  rw [← eLpNorm_comp_measurePreserving (show AEStronglyMeasurable (fourierPiOp (n + 1) f) volume
      from aestronglyMeasurable_kernelOp_of_cont (by fun_prop) hf.aestronglyMeasurable) hmp.symm,
    show fourierPiOp (n + 1) f ∘ e₀.symm = kernelOp (volume.prod volume)
      (fun y x => K₁ y.1 x.1 * K₂ y.2 x.2) (f ∘ e₀.symm) from by
      ext ⟨ξ₁, ξ₂⟩
      rw [Function.comp_apply, fourierPiOp, kernelOp_apply, kernelOp_apply,
        ← Measure.volume_eq_prod, ← hmp.symm.integral_comp']
      exact integral_congr_ae <| .of_forall fun ⟨y₁, y₂⟩ => by
        simp [Fin.prod_univ_succ, K₁, K₂, e₀],
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp.symm,
    Measure.volume_eq_prod ℝ (Fin n → ℝ), pow_succ',
    ENNReal.ofReal_mul (becknerConst_pos hpq.lt).le]
  exact hprod

/-- **Babenko-Beckner Inequality on `Fin n → ℝ`** ([Beckner1975], Theorem 1): proved by induction
on `n` via `eLpNorm_kernelOp_prod_le` (Beckner's Lemma 2). -/
private theorem eLpNorm_fourierPiOp_le {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (n : ℕ) (f : (Fin n → ℝ) → ℂ) (hf : Integrable f volume) :
    eLpNorm (fourierPiOp n f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ n) * eLpNorm f (ENNReal.ofReal p) volume := by
  induction n with
  | zero =>
      have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
        rw [volume_pi, Measure.pi_of_empty]
        exact congrArg Measure.dirac (Subsingleton.elim _ _)
      have hop : fourierPiOp 0 f = fun _ => f 0 := funext fun _ => by
        simp [fourierPiOp, kernelOp_apply, hvol]
      have hfc : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
      rw [pow_zero, ENNReal.ofReal_one, one_mul, hop]
      conv_rhs => rw [hfc]
      simp [hvol, eLpNorm_const, (ENNReal.ofReal_pos.2 hpq.pos).ne',
        (ENNReal.ofReal_pos.2 hpq.symm.pos).ne', Measure.dirac_ne_zero]
  | succ n ih => exact eLpNorm_fourierPiOp_succ hp2 hpq n ih f hf

private lemma fourier_euclidean_eq_fourierPiOp (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (w : EuclideanSpace ℝ (Fin n)) :
    𝓕 f w = fourierPiOp n (f ∘ WithLp.toLp 2) (WithLp.ofLp w) := by
  have hmp_to : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  rw [Real.fourier_eq', fourierPiOp, kernelOp_apply,
    ← hmp_to.integral_comp' (f := MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (g := fun y : EuclideanSpace ℝ (Fin n) =>
        Complex.exp (↑(-2 * Real.pi * inner ℝ y w) * I) • f y)]
  congr 1; ext y
  have hy : (MeasurableEquiv.toLp 2 (Fin n → ℝ)) y = WithLp.toLp 2 y := rfl
  rw [hy, smul_eq_mul, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hsum : (↑(-2 * Real.pi * ∑ i : Fin n, w.ofLp i * y i) * I : ℂ) =
      ∑ i : Fin n, (↑(-2 * Real.pi * y i * w.ofLp i) * I : ℂ) := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, Complex.exp_sum]
  rfl

/-- **Babenko-Beckner Sharp Hausdorff-Young Inequality on `EuclideanSpace ℝ (Fin n)`**
([Beckner1975], Theorem 1). -/
theorem eLpNorm_fourier_euclidean_le_beckner {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : Integrable f volume) :
    eLpNorm (𝓕 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ n) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hmp_to := PiLp.volume_preserving_toLp (Fin n)
  have hmp_of := PiLp.volume_preserving_ofLp (Fin n)
  have hf_pi : Integrable (f ∘ WithLp.toLp 2) volume :=
    hmp_to.integrable_comp_of_integrable hf
  have hF_eq : 𝓕 f = (fourierPiOp n (f ∘ WithLp.toLp 2)) ∘ WithLp.ofLp :=
    funext (fourier_euclidean_eq_fourierPiOp n f)
  have hF_pi_meas : AEStronglyMeasurable (fourierPiOp n (f ∘ WithLp.toLp 2)) volume := by
    have : 𝓕 f ∘ WithLp.toLp 2 = fourierPiOp n (f ∘ WithLp.toLp 2) := by
      ext ξ; simp [hF_eq]
    rw [← this]
    exact ((continuous_fourier_of_integrable hf).measurable.comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable).aestronglyMeasurable
  rw [hF_eq, eLpNorm_comp_measurePreserving hF_pi_meas hmp_of,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp_to]
  exact eLpNorm_fourierPiOp_le hp2 hpq n _ hf_pi

/-- **Babenko-Beckner Sharp Hausdorff-Young Inequality on `V`** ([Beckner1975], Theorem 1):
for any finite-dimensional real inner product space `V`, `1 < p ≤ 2` with Hölder conjugate `q`,
and integrable `f : V → ℂ`,
`‖𝓕 f‖_{L^q(V)} ≤ (((p^(1/p)) / (q^(1/q)))^(1/2))^(finrank ℝ V) * ‖f‖_{L^p(V)}`. -/
theorem eLpNorm_fourier_le_beckner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : ℝ}
    (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q) (f : V → ℂ) (hf : Integrable f volume) :
    eLpNorm (𝓕 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ V) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  let b := stdOrthonormalBasis ℝ V
  let A : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃ₗᵢ[ℝ] V := b.repr.symm
  have hmpA : MeasurePreserving A volume volume := A.measurePreserving
  have hmpB : MeasurePreserving A.symm volume volume := A.symm.measurePreserving
  have hfA : Integrable (f ∘ A) volume := hmpA.integrable_comp_of_integrable hf
  have hF_eq : 𝓕 f = (𝓕 (f ∘ A)) ∘ A.symm := by
    ext w
    rw [Function.comp_apply, Real.fourier_comp_linearIsometry A f (A.symm w),
      A.apply_symm_apply]
  have hFA_meas : AEStronglyMeasurable (𝓕 (f ∘ A)) volume :=
    (continuous_fourier_of_integrable hfA).aestronglyMeasurable
  rw [hF_eq, eLpNorm_comp_measurePreserving hFA_meas hmpB,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmpA]
  exact eLpNorm_fourier_euclidean_le_beckner hp2 hpq (Module.finrank ℝ V) (f ∘ A) hfA

end HigherDimBabenkoBeckner

section LpExtension

private lemma denseRange_toLpCLM_complex (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    DenseRange
      ⇑((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure V)).toLinearMap) := by
  have h_eq : (⇑((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure V)).toLinearMap)) =
      ⇑(SchwartzMap.toLpCLM ℝ ℂ (ENNReal.ofReal p) (volume : Measure V)) := by
    ext1 ψ
    exact (SchwartzMap.toLpCLM_apply (f := ψ)).trans
      (SchwartzMap.toLpCLM_apply (f := ψ)).symm
  rw [h_eq]
  exact SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top

private noncomputable def schwartzFourierLpLM (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] :
    𝓢(V, ℂ) →ₗ[ℂ] Lp ℂ (ENNReal.ofReal q) (volume : Measure V) :=
  ((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal q) (volume : Measure V)).comp
    (FourierTransform.fourierCLM ℂ 𝓢(V, ℂ))).toLinearMap

private lemma schwartzFourierLpLM_apply (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (ψ : 𝓢(V, ℂ)) :
    schwartzFourierLpLM V q ψ = (𝓕 ψ).toLp (ENNReal.ofReal q) volume := by
  rw [schwartzFourierLpLM, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    FourierTransform.fourierCLM_apply, SchwartzMap.toLpCLM_apply]

/-- Continuous linear extension of the Fourier transform `L^p(V) →L[ℂ] L^q(V)` on any
finite-dimensional real inner product space `V` for `1 < p ≤ 2` and Hölder conjugate `q`. -/
noncomputable def becknerFourierNDCLM (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (p q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    Lp ℂ (ENNReal.ofReal p) (volume : Measure V) →L[ℂ]
      Lp ℂ (ENNReal.ofReal q) (volume : Measure V) :=
  (schwartzFourierLpLM V q).extendOfNorm
    (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap

private lemma schwartzFourierLpLM_norm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p q : ℝ} (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (ψ : 𝓢(V, ℂ)) :
    ‖schwartzFourierLpLM V q ψ‖ ≤
      becknerConst p ^ Module.finrank ℝ V *
        ‖(SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap ψ‖ := by
  have hC0 : 0 ≤ becknerConst p ^ Module.finrank ℝ V :=
    pow_nonneg (becknerConst_pos hpq.lt).le _
  rw [schwartzFourierLpLM_apply]
  change ‖(𝓕 ψ : 𝓢(V, ℂ)).toLp (ENNReal.ofReal q) (volume : Measure V)‖ ≤
    becknerConst p ^ Module.finrank ℝ V * ‖ψ.toLp (ENNReal.ofReal p) (volume : Measure V)‖
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, SchwartzMap.fourier_coe]
  have hbd := eLpNorm_fourier_le_beckner hp2 hpq (ψ : V → ℂ) ψ.integrable
  have hψ_nt :=
    (ψ.memLp (ENNReal.ofReal p) (ENNReal.ofReal_pos.2 hpq.pos).ne' volume).eLpNorm_lt_top.ne
  ennreal_to_real using hbd

/-- Operator norm bound for `becknerFourierNDCLM`:
`‖becknerFourierNDCLM V p q‖ ≤ becknerConst p ^ finrank ℝ V`. -/
theorem norm_becknerFourierNDCLM_le (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : ℝ}
    (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ‖becknerFourierNDCLM V p q‖ ≤ becknerConst p ^ Module.finrank ℝ V := by
  unfold becknerFourierNDCLM
  exact (schwartzFourierLpLM V q).opNorm_extendOfNorm_le
    (e := (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap)
    (denseRange_toLpCLM_complex V) (pow_nonneg (becknerConst_pos hpq.lt).le _)
    (schwartzFourierLpLM_norm_le hp2 hpq)

/-- `becknerFourierNDCLM` maps the `L^p` class of a Schwartz function `ψ` to `(𝓕 ψ).toLp`. -/
theorem becknerFourierNDCLM_schwartz (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : ℝ}
    (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (ψ : 𝓢(V, ℂ)) :
    becknerFourierNDCLM V p q (ψ.toLp (ENNReal.ofReal p) volume) =
      (𝓕 ψ).toLp (ENNReal.ofReal q) volume := by
  have heq : becknerFourierNDCLM V p q
      ((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap ψ) =
      schwartzFourierLpLM V q ψ := by
    unfold becknerFourierNDCLM
    exact (schwartzFourierLpLM V q).extendOfNorm_eq
      (e := (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap)
      (denseRange_toLpCLM_complex V)
      ⟨becknerConst p ^ Module.finrank ℝ V, schwartzFourierLpLM_norm_le hp2 hpq⟩ ψ
  have h_toLp : (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure V)).toLinearMap ψ =
      ψ.toLp (ENNReal.ofReal p) volume := rfl
  rw [h_toLp, schwartzFourierLpLM_apply] at heq
  exact heq

/-- `eLpNorm` form of `norm_becknerFourierNDCLM_le`. -/
theorem eLpNorm_becknerFourierNDCLM_le (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : ℝ}
    (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure V)) :
    eLpNorm (becknerFourierNDCLM V p q f : V → ℂ) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ V) *
        eLpNorm (f : V → ℂ) (ENNReal.ofReal p) volume := by
  have hnorm : ‖becknerFourierNDCLM V p q f‖ ≤
      becknerConst p ^ Module.finrank ℝ V * ‖f‖ :=
    (becknerFourierNDCLM V p q).le_opNorm f |>.trans
      (mul_le_mul_of_nonneg_right (norm_becknerFourierNDCLM_le V hp2 hpq) (norm_nonneg f))
  rw [Lp.norm_def, Lp.norm_def] at hnorm
  have hC0 : 0 ≤ becknerConst p ^ Module.finrank ℝ V :=
    pow_nonneg (becknerConst_pos hpq.lt).le _
  have h1 := (Lp.eLpNorm_lt_top (becknerFourierNDCLM V p q f)).ne
  have h2 := (Lp.eLpNorm_lt_top f).ne
  ennreal_to_real
  exact hnorm

/-- `becknerFourierNDCLM` agrees with the tempered-distribution Fourier transform on `L^p(V)`. -/
theorem toTemperedDistribution_becknerFourierNDCLM (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p q : ℝ} (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure V)) :
    Lp.toTemperedDistribution (becknerFourierNDCLM V p q f) =
      𝓕 (Lp.toTemperedDistribution f) := by
  let L₁ : Lp ℂ (ENNReal.ofReal p) (volume : Measure V) → 𝓢'(V, ℂ) :=
    fun g => Lp.toTemperedDistribution (becknerFourierNDCLM V p q g)
  let L₂ : Lp ℂ (ENNReal.ofReal p) (volume : Measure V) → 𝓢'(V, ℂ) :=
    fun g => 𝓕 (Lp.toTemperedDistribution g)
  have hL₁ : Continuous L₁ :=
    (Lp.toTemperedDistributionCLM ℂ (volume : Measure V) (ENNReal.ofReal q)).continuous.comp
      (becknerFourierNDCLM V p q).continuous
  have hL₂ : Continuous L₂ :=
    (ContinuousFourier.continuous_fourier (E := 𝓢'(V, ℂ))).comp
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure V) (ENNReal.ofReal p)).continuous
  have h_eq : L₁ = L₂ :=
    (denseRange_toLpCLM_complex V).equalizer hL₁ hL₂ (funext fun ψ => by
      dsimp only [L₁, L₂, Function.comp_apply]
      have h_arg :
          ((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure V)).toLinearMap) ψ =
            ψ.toLp (ENNReal.ofReal p) volume := rfl
      rw [h_arg, becknerFourierNDCLM_schwartz V hp2 hpq ψ,
        Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
        TemperedDistribution.fourier_toTemperedDistributionCLM_eq])
  exact congrFun h_eq f

private lemma holderTriple_ofReal {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : Real.HolderConjugate p q) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
    ← ENNReal.ofReal_add (inv_pos.2 hp0).le (inv_pos.2 hq0).le,
    hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]

private lemma becknerFourierNDCLM_ae_eq_of_pairing (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (fp : Lp ℂ (ENNReal.ofReal p) (volume : Measure V)) {g : V → ℂ}
    (hg_loc : LocallyIntegrable g volume)
    (hInt_g : ∀ ψ : 𝓢(V, ℂ), Integrable (fun x : V => ψ x • g x) volume)
    (hpair : ∀ ψ : 𝓢(V, ℂ), ∫ ξ : V, ψ ξ • g ξ = (Lp.toTemperedDistribution fp) (𝓕 ψ)) :
    (becknerFourierNDCLM V p q fp : V → ℂ) =ᵐ[volume] g := by
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 :=
    holderTriple_ofReal hpq.pos hpq.symm.pos hpq
  refine ae_eq_of_forall_schwartz_integral_eq ((Lp.memLp _).locallyIntegrable Fact.out) hg_loc
    (fun ψ => (ψ.memLp (ENNReal.ofReal p) (ENNReal.ofReal_pos.2 hpq.pos).ne'
      volume).integrable_mul (Lp.memLp _)) hInt_g fun ψ => ?_
  rw [← Lp.toTemperedDistribution_apply, toTemperedDistribution_becknerFourierNDCLM V hp2 hpq,
    TemperedDistribution.fourier_apply, hpair]

/-- Compatibility of `becknerFourierNDCLM` with Mathlib's `L^1` Fourier transform on `L^1 ∩ L^p`. -/
theorem becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_one (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f₁ : Lp ℂ 1 (volume : Measure V)) (fp : Lp ℂ (ENNReal.ofReal p) (volume : Measure V))
    (h_ae : (f₁ : V → ℂ) =ᵐ[volume] (fp : V → ℂ)) :
    (becknerFourierNDCLM V p q fp : V → ℂ) =ᵐ[volume]
      (Real.Lp.fourierTransform f₁ : V → ℂ) :=
  becknerFourierNDCLM_ae_eq_of_pairing V hp2 hpq fp
    (Real.Lp.fourierTransform f₁).continuous.locallyIntegrable
    (fun ψ => ψ.integrable.mul_bdd (Real.Lp.fourierTransform f₁).continuous.aestronglyMeasurable
      (.of_forall fun x => (Real.Lp.fourierTransform f₁).norm_coe_le_norm x))
    fun ψ => by
      rw [fourier_integral_pairing_eq f₁ ψ, Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (h_ae.mono fun x hx => by simp [hx])

/-- Compatibility of `becknerFourierNDCLM` with Mathlib's `L^2` unitary Fourier transform
`MeasureTheory.Lp.fourierTransformₗᵢ` on `L^2 ∩ L^p`. -/
theorem becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_two (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f₂ : Lp ℂ 2 (volume : Measure V)) (fp : Lp ℂ (ENNReal.ofReal p) (volume : Measure V))
    (h_ae : (f₂ : V → ℂ) =ᵐ[volume] (fp : V → ℂ)) :
    (becknerFourierNDCLM V p q fp : V → ℂ) =ᵐ[volume]
      ((MeasureTheory.Lp.fourierTransformₗᵢ V ℂ f₂ : Lp ℂ 2 (volume : Measure V)) : V → ℂ) :=
  becknerFourierNDCLM_ae_eq_of_pairing V hp2 hpq fp ((Lp.memLp _).locallyIntegrable (by norm_num))
    (fun ψ => (ψ.memLp 2 (by norm_num) volume).integrable_mul (Lp.memLp _))
    fun ψ => by
      rw [← Lp.toTemperedDistribution_apply,
        show Lp.toTemperedDistribution ((MeasureTheory.Lp.fourierTransformₗᵢ V ℂ) f₂) =
          𝓕 (Lp.toTemperedDistribution f₂) from (Lp.fourier_toTemperedDistribution_eq f₂).symm,
        TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
        Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (h_ae.mono fun x hx => by simp [hx])

end LpExtension

section SaturationWitnesses

private lemma memLp_ofReal_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f : Lp ℂ 2 (volume : Measure V)) :
    MemLp (f : V → ℂ) (ENNReal.ofReal 2) volume := by
  rw [ENNReal.ofReal_ofNat 2]
  exact Lp.memLp f

-- Plancherel saturation witness at `p = 2` on any finite-dimensional real inner product space `V`.
private example (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Fact (1 ≤ ENNReal.ofReal 2)] (f : Lp ℂ 2 (volume : Measure V)) :
    becknerConst 2 ^ Module.finrank ℝ V = 1 ∧
      ‖becknerFourierNDCLM V 2 2
        ((memLp_ofReal_two f).toLp (f : V → ℂ))‖ = ‖f‖ := by
  let fp : Lp ℂ (ENNReal.ofReal 2) (volume : Measure V) :=
    (memLp_ofReal_two f).toLp (f : V → ℂ)
  have hae : (f : V → ℂ) =ᵐ[volume] (fp : V → ℂ) := (MemLp.coeFn_toLp (memLp_ofReal_two f)).symm
  refine ⟨by rw [becknerConst_two, one_pow], ?_⟩
  have hF := becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_two V le_rfl
    Real.HolderConjugate.two_two f fp hae
  rw [Lp.norm_def, eLpNorm_congr_ae hF, ENNReal.ofReal_ofNat 2, ← Lp.norm_def]
  simp

-- Gaussian saturation witness: `g(x) = exp(-π x^2)` achieves exact equality in 1D Babenko-Beckner
-- for every Hölder conjugate pair `(p, q)`.
private example {p q : ℝ} (hpq : Real.HolderConjugate p q) :
    let g : ℝ → ℂ := fun x => Complex.exp (-↑Real.pi * ↑x ^ 2)
    eLpNorm (𝓕 g) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (becknerConst p) * eLpNorm g (ENNReal.ofReal p) volume := by
  intro g
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hF : 𝓕 g = g := by
    simpa [g] using fourier_gaussian_pi (b := 1) (by norm_num)
  have hnorm_r {r : ℝ} (hr0 : 0 < r) :
      eLpNorm g (ENNReal.ofReal r) volume = ENNReal.ofReal (r ^ (-(1 / (2 * r)))) := by
    have h_eq : (fun x : ℝ => ‖g x‖ ^ r) = fun x : ℝ => Real.exp (-(Real.pi * r) * x ^ 2) := by
      ext x
      dsimp only [g]
      rw [Complex.norm_exp]
      have hre : (-(Real.pi : ℂ) * (x : ℂ) ^ 2).re = -(Real.pi * x ^ 2) := by norm_cast; ring
      rw [hre, ← Real.exp_mul]
      congr 1; ring
    have h_int : Integrable (fun x : ℝ => ‖g x‖ ^ r) volume := by
      rw [h_eq]
      exact integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hr0)
    have hmem : MemLp g (ENNReal.ofReal r) volume :=
      (integrable_norm_rpow_iff (by dsimp only [g]; fun_prop : Continuous g).aestronglyMeasurable
        (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top).1 (by
        simpa only [ENNReal.toReal_ofReal hr0.le] using h_int)
    rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le, h_eq, integral_gaussian (Real.pi * r),
      show Real.pi / (Real.pi * r) = r⁻¹ by field_simp [Real.pi_ne_zero],
      Real.sqrt_eq_rpow, Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le, ← Real.rpow_mul hr0.le]
    congr 1
    field_simp [hr0.ne']
  rw [hF, hnorm_r hq0, hnorm_r hp0, ← ENNReal.ofReal_mul (becknerConst_pos hpq.lt).le,
    becknerConst_eq hpq]
  congr 1
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hp0.le,
    ← Real.rpow_mul hq0.le, div_eq_mul_inv (p ^ _), ← Real.rpow_neg hq0.le]
  symm
  calc p ^ (1 / p * (1 / 2)) * q ^ (-(1 / q * (1 / 2))) * p ^ (-(1 / (2 * p)))
    _ = (p ^ (1 / p * (1 / 2)) * p ^ (-(1 / (2 * p)))) * q ^ (-(1 / q * (1 / 2))) := by ring
    _ = p ^ (1 / p * (1 / 2) + -(1 / (2 * p))) * q ^ (-(1 / q * (1 / 2))) := by
        rw [← Real.rpow_add hp0]
    _ = q ^ (-(1 / (2 * q))) := by
        have hexp : 1 / p * (1 / 2) + -(1 / (2 * p)) = 0 := by field_simp [hp0.ne']; ring
        rw [hexp, Real.rpow_zero, one_mul]
        congr 1
        ring

end SaturationWitnesses

end

end Cslib.ForMathlib.Analysis.Fourier
