/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Davide Paglieri
-/
module

-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Foundations.MeasureTheory.Group.QuotientDensity
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.AntiConcentration.BallSincIntegral
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Keith Ball (1986) Cube-Slicing & Uniform-Sum Anti-Concentration

This module proves Keith Ball's cube-slicing / uniform-sum density and slab
anti-concentration inequalities [Ball1986] (Proc. Amer. Math. Soc. 97(3):465–473; exact
theorem/page locator unverified against the journal PDF), wired unconditionally to
`Cslib.Probability.AntiConcentration.BallSincIntegral.integral_abs_sinc_mul_rpow_le`.

Geometrically, for any nonzero normal `a : Fin n → ℝ` with Euclidean norm `σ = √(∑ i, a i ^ 2)`,
the marginal density of `u ↦ ∑ i, a i * u i` on the unit cube `[-1/2, 1/2]^n` at `t` equals
`σ⁻¹` times the `(n - 1)`-dimensional volume of the hyperplane section
`{u ∈ [-1/2, 1/2]^n | ⟨a / σ, u⟩ = t / σ}`. Thus `ball_density_le` (marginal density `≤ √2 / σ`
on every interval `[c, d]`) is the integrated form of Ball's sharp `√2` section-volume bound on
the unit cube; equality characterization (central sections perpendicular to
`(±1/√2, ±1/√2, 0, …, 0)`) is not formalized here.

## Main definitions

- `uniformHalf`: canonical uniform probability measure `volume.restrict (Set.Icc (-1 / 2) (1 / 2))`.

## Main results

- `charFun_uniformHalf`: `charFun uniformHalf t = (Real.sinc (t / 2) : ℂ)`.
- `charFun_uniformHalf_sum`: characteristic function of weighted sums of i.i.d. `uniformHalf`
  coordinates equals `∏ i, (Real.sinc (a i * t / 2) : ℂ)`.
- `measureReal_Icc_le_of_integrable_charFun`: Gaussian-mollified Fourier density bound
  `μ.real (Set.Icc a b) ≤ ((1 / (2 * π)) * ∫ t, ‖charFun μ t‖) * (b - a)`.
- `ball_density_le`: unconditional sharp `√2 / σ` cube-slicing density theorem [Ball1986].
- `ball_cube_slicing_le`: unconditional sharp `2 * √2 * Δ / σ` cube-slicing slab theorem [Ball1986].

## References

- [K. Ball, *Cube slicing in $\mathbb{R}^n$*][Ball1986]
-/

public section

namespace Cslib.Probability.AntiConcentration.BallCubeSlicing

open MeasureTheory ProbabilityTheory Complex

/-! ### Part 1: Canonical uniform measure on `[-1/2, 1/2]` and its characteristic function -/

/-- Canonical uniform probability measure on `[-1/2, 1/2] ⊆ ℝ`. -/
@[expose] noncomputable def uniformHalf : Measure ℝ :=
  volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))

/-- The canonical uniform measure on `[-1/2, 1/2]` is a probability measure. -/
instance isProbabilityMeasure_uniformHalf : IsProbabilityMeasure uniformHalf where
  measure_univ := by
    rw [uniformHalf, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

/-- Characteristic function of `uniformHalf` is `t ↦ Real.sinc (t / 2)`. -/
theorem charFun_uniformHalf (t : ℝ) :
    charFun uniformHalf t = (Real.sinc (t / 2) : ℂ) := by
  by_cases ht : t = 0
  · simp [ht, charFun_zero, Real.sinc_zero]
  · rw [charFun_apply_real, uniformHalf, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ => Complex.exp (↑u * I)) (a := -1 / 2) (b := 1 / 2) ht
    simp only [Complex.real_smul, Complex.ofReal_mul, show t * (-1 / 2) = -(t / 2) by ring,
      show t * (1 / 2) = t / 2 by ring, integral_exp_mul_I_eq_sinc] at hsub
    rw [hsub]
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    push_cast
    field_simp [htc]

/-- Characteristic function of a weighted sum `∑ i, a i * U_i` of i.i.d. `uniformHalf` variables. -/
theorem charFun_uniformHalf_sum {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    charFun (Measure.map (fun u : Fin n → ℝ => ∑ i, a i * u i)
      (Measure.pi fun _ : Fin n => uniformHalf)) t =
      ∏ i : Fin n, (Real.sinc (a i * t / 2) : ℂ) := by
  have : ∀ i : Fin n, IsProbabilityMeasure (Measure.map (fun x : ℝ => a i * x) uniformHalf) :=
    fun i => (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  change charFun (Measure.map
    ((fun v : Fin n → ℝ => ∑ i, v i) ∘ fun (u : Fin n → ℝ) i => a i * u i) _) t = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), Measure.pi_map_pi fun i => by fun_prop,
    congrFun (ProbabilityTheory.charFun_map_sum_pi_eq_prod _) t, Finset.prod_apply]
  exact Finset.prod_congr rfl fun i _ => by rw [charFun_map_mul, charFun_uniformHalf]

/-! ### Part 2: Generalized multi-factor Hölder inequality -/

/-- Multi-factor Hölder integrability and Bochner-integral bound for a finite product of
nonnegative functions with `L^{p_i}` integrability (`∑ (p_i)⁻¹ = 1`), derived from Mathlib's
`ENNReal.lintegral_prod_norm_pow_le`. -/
private theorem integrable_and_integral_prod_le_prod_integral_rpow {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ) (p : ι → ℝ)
    (hf_nn : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hf_int : ∀ i ∈ s, Integrable (fun x => f i x ^ p i) μ)
    (hp : ∀ i ∈ s, 0 < p i)
    (hsum : ∑ i ∈ s, (p i)⁻¹ = 1) :
    Integrable (fun x => ∏ i ∈ s, f i x) μ ∧
      ∫ x, ∏ i ∈ s, f i x ∂μ ≤ ∏ i ∈ s, (∫ x, f i x ^ p i ∂μ) ^ (p i)⁻¹ := by
  have hf_meas : ∀ i ∈ s, AEStronglyMeasurable (f i) μ := fun i hi =>
    ((Real.continuous_rpow_const (inv_nonneg.mpr (hp i hi).le)).comp_aestronglyMeasurable
      (hf_int i hi).aestronglyMeasurable).congr <| .of_forall fun x => by
        dsimp only
        rw [← Real.rpow_mul (hf_nn i hi x), mul_inv_cancel₀ (hp i hi).ne', Real.rpow_one]
  have h_prod_nn (x : α) : 0 ≤ ∏ i ∈ s, f i x := Finset.prod_nonneg fun i hi => hf_nn i hi x
  have h_int_nn (i : ι) (hi : i ∈ s) : 0 ≤ ∫ x, f i x ^ p i ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (hf_nn i hi x) _
  have h_lin : ∫⁻ x, ‖∏ i ∈ s, f i x‖ₑ ∂μ ≤
      ENNReal.ofReal (∏ i ∈ s, (∫ x, f i x ^ p i ∂μ) ^ (p i)⁻¹) :=
    calc ∫⁻ x, ‖∏ i ∈ s, f i x‖ₑ ∂μ
        = ∫⁻ x, ∏ i ∈ s, (ENNReal.ofReal (f i x) ^ p i) ^ (p i)⁻¹ ∂μ :=
          lintegral_congr fun x => by
            rw [Real.eNorm_eq_ofReal (h_prod_nn x),
              ENNReal.ofReal_prod_of_nonneg fun i hi => hf_nn i hi x]
            exact Finset.prod_congr rfl fun i hi => by
              rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (hp i hi).ne', ENNReal.rpow_one]
      _ ≤ ∏ i ∈ s, (∫⁻ x, ENNReal.ofReal (f i x) ^ p i ∂μ) ^ (p i)⁻¹ :=
          ENNReal.lintegral_prod_norm_pow_le s
            (fun i hi => ((hf_meas i hi).aemeasurable.ennreal_ofReal).pow_const (p i))
            hsum fun i hi => inv_nonneg.mpr (hp i hi).le
      _ = ENNReal.ofReal (∏ i ∈ s, (∫ x, f i x ^ p i ∂μ) ^ (p i)⁻¹) := by
          rw [ENNReal.ofReal_prod_of_nonneg fun i hi => Real.rpow_nonneg (h_int_nn i hi) _]
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [← ENNReal.ofReal_rpow_of_nonneg (h_int_nn i hi) (inv_nonneg.mpr (hp i hi).le),
            ofReal_integral_eq_lintegral_ofReal (hf_int i hi)
              (.of_forall fun x => Real.rpow_nonneg (hf_nn i hi x) _)]
          exact congrArg (· ^ (p i)⁻¹) (lintegral_congr fun x =>
            ENNReal.ofReal_rpow_of_nonneg (hf_nn i hi x) (hp i hi).le)
  have hint : Integrable (fun x => ∏ i ∈ s, f i x) μ :=
    ⟨Finset.aestronglyMeasurable_fun_prod s hf_meas, h_lin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff
    (Finset.prod_nonneg fun i hi => Real.rpow_nonneg (h_int_nn i hi) _)).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hint (.of_forall h_prod_nn),
    ← lintegral_congr fun x => Real.eNorm_eq_ofReal (h_prod_nn x)]

/-! ### Part 3: Single-coordinate conditioning / Fubini bound -/

/-- Conditioning on all coordinates except one nonzero coordinate `i₀` bounds the probability
that `∑ i, a i * u i ∈ [c, d]` by `(d - c) / |a i₀|`. -/
private theorem uniformHalf_sum_Icc_le_of_ne_zero {n : ℕ} (a : Fin n → ℝ) (i₀ : Fin n)
    (ha : a i₀ ≠ 0) {c d : ℝ} (hcd : c ≤ d) :
    (Measure.pi fun _ : Fin n => uniformHalf).real {u | ∑ i, a i * u i ∈ Set.Icc c d} ≤
      (d - c) / |a i₀| := by
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀
    let E : Set (ℝ × (Fin m → ℝ)) :=
      {p | a i₀ * p.1 + ∑ j : Fin m, a (i₀.succAbove j) * p.2 j ∈ Set.Icc c d}
    have hE : MeasurableSet E := isClosed_Icc.measurableSet.preimage (by fun_prop)
    have hpre : e ⁻¹' E = {u | ∑ i, a i * u i ∈ Set.Icc c d} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, e]
      rw [Fin.sum_univ_succAbove (fun i => a i * u i) i₀]
      rfl
    refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (sub_nonneg.mpr hcd) (abs_nonneg _)) ?_
    rw [← hpre, ← Measure.map_apply e.measurable hE,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => uniformHalf) i₀).map_eq,
      Measure.prod_apply_symm hE]
    calc ∫⁻ v, uniformHalf ((fun x => (x, v)) ⁻¹' E) ∂(Measure.pi fun _ : Fin m => uniformHalf)
        ≤ ∫⁻ _, ENNReal.ofReal ((d - c) / |a i₀|) ∂(Measure.pi fun _ : Fin m => uniformHalf) :=
          lintegral_mono fun v =>
            calc uniformHalf ((fun x => (x, v)) ⁻¹' E)
                ≤ volume ((a i₀ * ·) ⁻¹' ((· + ∑ j, a (i₀.succAbove j) * v j) ⁻¹' Set.Icc c d)) :=
                  Measure.restrict_apply_le _ _
              _ = ENNReal.ofReal ((d - c) / |a i₀|) := by
                  rw [Real.volume_preimage_mul_left ha, abs_inv, measure_preimage_add_right,
                    Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
      _ = ENNReal.ofReal ((d - c) / |a i₀|) := by simp

/-! ### Part 4: Elementary Fourier density bound via Gaussian mollification -/

/-- Fourier representation of the centered Gaussian density `gaussianPDFReal 0 v y` for `v ≠ 0`:
`gaussianPDFReal 0 v y = (1 / (2 * π)) * ∫ t, exp (-v * t ^ 2 / 2) * exp (i * (-y * t))`. -/
private theorem gaussianPDFReal_eq_fourier_integral {v : NNReal} (hv : v ≠ 0) (y : ℝ) :
    ((gaussianPDFReal 0 v y : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) * Complex.exp (↑(-y * t) * I) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := v⁻¹) (-y)
  rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul (inv_ne_zero hv)] at hcf
  have h_int (t : ℝ) :
      gaussianPDFReal 0 v⁻¹ t • Complex.exp (↑(-y) * ↑t * I) =
        (((√(2 * Real.pi * (v : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) *
          ((Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) * Complex.exp (↑(-y * t) * I)) := by
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_inv, Complex.real_smul, Complex.ofReal_mul,
      mul_assoc]
    congr 3
    field_simp [hv_pos.ne']
  have h_exp : Complex.exp (↑(-y) * ↑(0 : ℝ) * I - ↑((v : ℝ)⁻¹) * ↑(-y) ^ 2 / 2) =
      (Real.exp (-y ^ 2 / (2 * (v : ℝ))) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp [hv_pos.ne']
    ring
  simp_rw [h_int, integral_const_mul] at hcf
  rw [NNReal.coe_inv, h_exp] at hcf
  simp only [gaussianPDFReal_def, sub_zero]
  rw [Complex.ofReal_mul, ← hcf, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [← mul_inv, ← Real.sqrt_mul (by positivity),
    show 2 * Real.pi * (v : ℝ) * (2 * Real.pi * (v : ℝ)⁻¹) = (2 * Real.pi) ^ 2 by
      field_simp [hv_pos.ne'],
    Real.sqrt_sq (by positivity), one_div]

private theorem integrable_gaussianPDFReal_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (v : NNReal) (x : ℝ) : Integrable (fun y : ℝ => gaussianPDFReal 0 v (x - y)) μ :=
  Integrable.of_bound
    ((continuous_gaussianPDFReal 0 v).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
    (√(2 * Real.pi * v))⁻¹ (.of_forall fun _ =>
      (Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)).trans_le (gaussianPDFReal_le _ _ _))

/-- Fourier bounded-density theorem: if a probability measure `μ` on `ℝ` has integrable
characteristic function, then every closed interval `[a, b]` has measure at most
`((1 / (2 * π)) * ∫ t, ‖charFun μ t‖) * (b - a)`. -/
theorem measureReal_Icc_le_of_integrable_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hInt : Integrable (charFun μ) volume) {a b : ℝ} (hab : a ≤ b) :
    μ.real (Set.Icc a b) ≤ ((1 / (2 * Real.pi)) * ∫ t : ℝ, ‖charFun μ t‖) * (b - a) := by
  let M : ℝ := (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖charFun μ t‖
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hp_bound (v : NNReal) (hv : v ≠ 0) (x : ℝ) :
      ∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ ≤ M := by
    have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hK_int : Integrable (fun p : ℝ × ℝ =>
        (Real.exp (-(v : ℝ) * p.2 ^ 2 / 2) : ℂ) * Complex.exp (↑(-(x - p.1) * p.2) * I))
        (μ.prod volume) :=
      Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod
        (integrable_exp_neg_mul_sq (half_pos hv_pos))) (by fun_prop)
        (.of_forall fun ⟨_, t⟩ => le_of_eq <| by
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_exp_ofReal_mul_I, mul_one, one_mul]
          congr 1
          ring)
    have h_cast : ((∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ : ℝ) : ℂ) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
          (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) * Complex.exp (↑(-x * t) * I) * charFun μ t := by
      rw [← Complex.ofRealCLM_apply,
        ← Complex.ofRealCLM.integral_comp_comm (integrable_gaussianPDFReal_sub μ v x)]
      simp_rw [Complex.ofRealCLM_apply, gaussianPDFReal_eq_fourier_integral hv]
      rw [integral_const_mul, integral_integral_swap hK_int]
      refine congrArg _ (integral_congr_ae <| .of_forall fun t => ?_)
      simp_rw [show ∀ y : ℝ, (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) *
          Complex.exp (↑(-(x - y) * t) * I) =
          ((Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) * Complex.exp (↑(-x * t) * I)) *
            Complex.exp (↑t * ↑y * I) from fun y => by
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring, integral_const_mul, charFun_apply_real]
    calc ∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ
        ≤ ‖((∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ : ℝ) : ℂ)‖ :=
          Complex.norm_real _ ▸ Real.le_norm_self _
      _ = (1 / (2 * Real.pi)) * ‖∫ t : ℝ, (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) *
            Complex.exp (↑(-x * t) * I) * charFun μ t‖ := by
          rw [h_cast, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ M := mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans <|
          integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hInt.norm <|
          .of_forall fun t => by
            simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))) (by positivity)
  have h_delta (δ : ℝ) (hδ : 0 < δ) : μ.real (Set.Icc a b) ≤ M * (b - a + 2 * δ) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let v : NNReal := ⟨δ ^ 2 * ε, by positivity⟩
    have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (ne_of_gt (by positivity : (0 : ℝ) < δ ^ 2 * ε))
    have h_lower : μ (Set.Icc a b) * gaussianReal 0 v (Set.Icc (-δ) δ) ≤
        (μ ∗ gaussianReal 0 v) (Set.Icc (a - δ) (b + δ)) := by
      rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Icc, ← Measure.prod_prod]
      exact measure_mono fun p ⟨⟨_, _⟩, ⟨_, _⟩⟩ => ⟨by linarith, by linarith⟩
    have h_upper : (μ ∗ gaussianReal 0 v) (Set.Icc (a - δ) (b + δ)) ≤
        ENNReal.ofReal (M * (b - a + 2 * δ)) := by
      rw [gaussianReal_of_var_ne_zero 0 hv,
        conv_withDensity_eq_withDensity_lintegral (measurable_gaussianPDF 0 v),
        withDensity_apply _ measurableSet_Icc]
      refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal M) measurableSet_Icc fun x _ =>
        ?_).trans_eq ?_
      · simp_rw [gaussianPDF, neg_add_eq_sub,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal_sub μ v x)
            (.of_forall fun _ => gaussianPDFReal_nonneg _ _ _)]
        exact ENNReal.ofReal_le_ofReal (hp_bound v hv x)
      · rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hM_nn]
        congr 1
        ring
    have h_prod : μ.real (Set.Icc a b) * (gaussianReal 0 v).real (Set.Icc (-δ) δ) ≤
        M * (b - a + 2 * δ) := by
      simpa only [ENNReal.toReal_mul, ← measureReal_def] using
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM_nn (by linarith)) (h_lower.trans h_upper)
    have h_tail : 1 - ε ≤ (gaussianReal 0 v).real (Set.Icc (-δ) δ) := by
      have hle := ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono (s := (Set.Icc (-δ) δ)ᶜ) (t := {x : ℝ | δ ≤ |x - 0|}) fun x hx => by
          simp only [Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le] at hx
          simpa only [Set.mem_ofPred_eq, sub_zero] using hx.le).trans
          (ProbabilityTheory.gaussianReal_meas_ge_le 0 v hδ))
      rw [← measureReal_def,
        show (v : ℝ) / δ ^ 2 = ε from mul_div_cancel_left₀ ε (by positivity)] at hle
      linarith only [hle, probReal_compl_eq_one_sub (μ := gaussianReal 0 v)
        (s := Set.Icc (-δ) δ) measurableSet_Icc]
    nlinarith only [h_prod, h_tail,
      (measureReal_mono (μ := μ) (Set.subset_univ (Set.Icc a b))).trans_eq probReal_univ,
      hε, measureReal_nonneg (μ := μ) (s := Set.Icc a b)]
  refine le_of_forall_pos_le_add fun ε hε =>
    (h_delta (ε / (2 * (M + 1))) (by positivity)).trans ?_
  have : 2 * M * (ε / (2 * (M + 1))) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith only [this]

/-! ### Part 5: Ball's Cube-Slicing Theorems -/

/-- Unconditional Keith Ball sharp cube-slicing bounded-density theorem [Ball1986] (Proc. Amer.
Math. Soc. 97(3):465–473; exact theorem/page locator unverified against the journal PDF):
for any `a : Fin n → ℝ` with `σ = √(∑ i, a i ^ 2) > 0` and `c ≤ d`,
`(Measure.pi fun _ => uniformHalf).real {u | ∑ i, a i * u i ∈ Set.Icc c d} ≤ (√2 / σ) * (d - c)`.
For unit normal `a / σ`, this is the integrated form of Ball's `√2` upper bound on the
`(n - 1)`-dimensional volume of hyperplane sections of the unit cube `[-1/2, 1/2]^n`. -/
theorem ball_density_le {n : ℕ} (a : Fin n → ℝ)
    (hσ : 0 < Real.sqrt (∑ i, a i ^ 2)) {c d : ℝ} (hcd : c ≤ d) :
    (Measure.pi fun _ : Fin n => uniformHalf).real {u | ∑ i, a i * u i ∈ Set.Icc c d} ≤
      (Real.sqrt 2 / Real.sqrt (∑ i, a i ^ 2)) * (d - c) := by
  let σ := Real.sqrt (∑ i, a i ^ 2)
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  by_cases hbig : ∃ i₀ : Fin n, 1 / Real.sqrt 2 ≤ |a i₀| / σ
  · obtain ⟨i₀, hi₀⟩ := hbig
    have h2 : σ / Real.sqrt 2 ≤ |a i₀| :=
      (div_le_iff₀ hsqrt2).mpr (by linarith [(div_le_div_iff₀ hsqrt2 hσ).mp hi₀])
    refine (uniformHalf_sum_Icc_le_of_ne_zero a i₀
      (abs_pos.mp (lt_of_lt_of_le (by positivity) h2)) hcd).trans ?_
    calc (d - c) / |a i₀|
        ≤ (d - c) / (σ / Real.sqrt 2) := by gcongr
      _ = (Real.sqrt 2 / σ) * (d - c) := by field_simp [hsqrt2.ne', hσ.ne']
  · push Not at hbig
    have hmeas : Measurable fun u : Fin n → ℝ => ∑ i, a i * u i := by fun_prop
    let μ_sum : Measure ℝ := Measure.map (fun u : Fin n → ℝ => ∑ i, a i * u i)
      (Measure.pi fun _ : Fin n => uniformHalf)
    have : IsProbabilityMeasure μ_sum :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    rw [show (Measure.pi fun _ : Fin n => uniformHalf).real {u | ∑ i, a i * u i ∈ Set.Icc c d} =
        μ_sum.real (Set.Icc c d) from
      congrArg ENNReal.toReal (Measure.map_apply hmeas measurableSet_Icc).symm]
    let S : Finset (Fin n) := Finset.univ.filter (a · ≠ 0)
    have hS_sum : ∑ i ∈ S, a i ^ 2 = σ ^ 2 :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
        rw [show a i = 0 by simpa [S] using hi, zero_pow two_ne_zero]).trans
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    let p : Fin n → ℝ := fun i => σ ^ 2 / a i ^ 2
    have hp_ge2 {i} (hi : i ∈ S) : 2 ≤ p i := by
      have hsq := mul_self_lt_mul_self (by positivity)
        (by simpa [one_mul] using (div_lt_div_iff₀ hσ hsqrt2).mp (hbig i) : |a i| * Real.sqrt 2 < σ)
      refine (le_div_iff₀ (sq_pos_of_ne_zero (Finset.mem_filter.mp hi).2)).mpr ?_
      nlinarith [Real.mul_self_sqrt zero_le_two, sq_abs (a i)]
    have hp_sum : ∑ i ∈ S, (p i)⁻¹ = 1 := by
      simpa only [p, inv_div, ← Finset.sum_div, hS_sum] using div_self (sq_pos_of_pos hσ).ne'
    let f : Fin n → ℝ → ℝ := fun i t => |Real.sinc ((a i / 2) * t)|
    have hnorm_cf (t : ℝ) : ‖charFun μ_sum t‖ = ∏ i ∈ S, f i t := by
      rw [charFun_uniformHalf_sum, norm_prod]
      simp_rw [Complex.norm_real, Real.norm_eq_abs, ← div_mul_eq_mul_div]
      exact (Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi => by
        simp [Real.sinc_zero, show a i = 0 by simpa [S] using hi]).symm
    obtain ⟨hprod_int, h_holder⟩ := integrable_and_integral_prod_le_prod_integral_rpow S f p
      (fun _ _ _ => abs_nonneg _)
      (fun i hi => (BallSincIntegral.integrable_abs_sinc_rpow (p := p i)
        (by linarith [hp_ge2 hi])).comp_mul_left'
        (div_ne_zero (Finset.mem_filter.mp hi).2 two_ne_zero))
      (fun _ hi => two_pos.trans_le (hp_ge2 hi)) hp_sum
    refine (measureReal_Icc_le_of_integrable_charFun μ_sum
      (Integrable.mono' hprod_int stronglyMeasurable_charFun.aestronglyMeasurable
        (.of_forall fun t => le_of_eq (hnorm_cf t))) hcd).trans
      (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hcd))
    calc (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖charFun μ_sum t‖
        ≤ (1 / (2 * Real.pi)) * ∏ i ∈ S, (∫ t : ℝ, f i t ^ p i) ^ (p i)⁻¹ :=
          mul_le_mul_of_nonneg_left (by simpa only [hnorm_cf] using h_holder) (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * ∏ i ∈ S, (2 * Real.pi * Real.sqrt 2 / σ) ^ (p i)⁻¹ := by
          gcongr with i hi
          have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).2
          refine (BallSincIntegral.integral_abs_sinc_mul_rpow_le
            (div_ne_zero hai two_ne_zero) (hp_ge2 hi)).trans_eq ?_
          simp only [p, Real.sqrt_div zero_le_two, Real.sqrt_div (sq_nonneg σ),
            Real.sqrt_sq_eq_abs, abs_of_pos (show 0 < σ from hσ), abs_div,
            abs_of_pos (two_pos : (0 : ℝ) < 2)]
          field_simp [abs_pos.mpr hai |>.ne', hσ.ne']
      _ = Real.sqrt 2 / σ := by
          rw [← Real.rpow_sum_of_pos (by positivity), hp_sum, Real.rpow_one]
          field_simp [Real.pi_pos.ne']

/-- Unconditional Keith Ball sharp cube-slicing slab anti-concentration theorem [Ball1986] (Proc.
Amer. Math. Soc. 97(3):465–473; exact theorem/page locator unverified against the journal PDF):
for any `a : Fin n → ℝ` with `σ = √(∑ i, a i ^ 2) > 0`, `θ : ℝ`, and `0 ≤ Δ`,
`(Measure.pi fun _ => uniformHalf).real {u | |∑ i, a i * u i - θ| ≤ Δ} ≤ 2 * √2 * Δ / σ`.
Obtained by instantiating `ball_density_le` on the symmetric slab `[θ - Δ, θ + Δ]`. -/
theorem ball_cube_slicing_le {n : ℕ} (a : Fin n → ℝ)
    (hσ : 0 < Real.sqrt (∑ i, a i ^ 2)) (θ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (Measure.pi fun _ : Fin n => uniformHalf).real {u | |∑ i, a i * u i - θ| ≤ Δ} ≤
      2 * Real.sqrt 2 * Δ / Real.sqrt (∑ i, a i ^ 2) := by
  have hset : {u : Fin n → ℝ | |∑ i, a i * u i - θ| ≤ Δ} =
      {u | ∑ i, a i * u i ∈ Set.Icc (θ - Δ) (θ + Δ)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_sub_le_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  rw [hset]
  exact (ball_density_le a hσ (by linarith)).trans_eq (by ring)

end Cslib.Probability.AntiConcentration.BallCubeSlicing
