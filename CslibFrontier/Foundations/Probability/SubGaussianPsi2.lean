/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBennett
import CslibFrontier.Foundations.Probability.IndepExpSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-Gaussian $\psi_2$ Random Variables, Squared Bernstein Bounds, and Sub-Gaussian Vectors

This module develops a self-contained probability API for $\psi_2$ sub-Gaussian random variables
and random vectors, decoupled from matrix singular values and finite nets, following Vershynin
[Vershynin2012] (`arXiv:1011.3027v7`):

* **Normalization convention**: [Vershynin2012], Definition 5.7 defines the moment-growth norm
  $\|X\|_{\psi_2} = \sup_{p \ge 1} p^{-1/2} (\mathbb{E}|X|^p)^{1/p}$ ([Vershynin2012],
  Lemma 5.5(2)), which is equivalent up to absolute constants to the exponential-integrability scale
  $\mathbb{E}[\exp((X / K)^2)] \le e$ of [Vershynin2012], Lemma 5.5(3) / eq. `(5.12)`.
  `Cslib.ForMathlib.Probability.HasSubgaussianPsi2` encodes the latter Lemma 5.5(3) normalization
  `𝔼[exp ((X / K) ^ 2)] ≤ exp 1`, and all explicit numerical constants below (`12 * K ^ 2`,
  `5 * K ^ 4`, `20 * K ^ 4`, `4 * K ^ 2`, `10 * K`) are wrt this parameter `K`.
* **Lemma 5.5 equivalences**: we prove the tail/exponential equivalence `(1) ↔ (3)`
  (`HasSubgaussianPsi2.tail_le`, `hasSubgaussianPsi2_of_tail`), the unconditional `(4) ⇒ (3)` MGF
  implication (`hasSubgaussianPsi2_of_hasSubgaussianMGF`, cf. [Vershynin2012], Remark 5.6(2)), and
  the zero-mean `(3) ⇒ (4)` MGF implication
  (`HasSubgaussianPsi2.hasSubgaussianMGF_of_integral_eq_zero`).
* **Centered-square ($\psi_2^2$) Bernstein steps**: [Vershynin2012], Lemma 5.15 and Corollary 5.17
  apply to general centered sub-exponential ($\psi_1$) variables; here we prove the centered-square
  special cases `X ^ 2 - 𝔼[X ^ 2]` for `HasSubgaussianPsi2` variables
  (`HasSubgaussianPsi2.mgf_sq_sub_integral_le`, `measureReal_abs_sum_sq_sub_integral_ge_le`).
* **Second moments, isotropy, and independent-coordinate vectors**: `HasSecondMomentMatrix`,
  `IsIsotropicVec` ([Vershynin2012], Definition 5.19), `HasSubgaussianVecPsi2` ([Vershynin2012],
  Definition 5.22), isotropy of centered unit-variance independent coordinates
  (`isIsotropicVec_of_iIndepFun_coords`, [Vershynin2012], Example 5.21(3)), and sub-Gaussianity
  of vectors with independent centered $\psi_2$ coordinates
  (`hasSubgaussianVecPsi2_of_iIndepFun_coords`, [Vershynin2012], Lemma 5.24).
-/

@[expose] public section

open scoped BigOperators NNReal

open Matrix MeasureTheory ProbabilityTheory Real

namespace Cslib.ForMathlib.Probability

/-! ### Scalar $\psi_2$ sub-Gaussian random variables and Lemma 5.5 equivalences -/

section SubgaussianPsi2

/-- Orlicz-type $\psi_2$ sub-Gaussian predicate at scale `K > 0`: `X` is `AEMeasurable` and
`𝔼[exp ((X / K) ^ 2)] ≤ e` ([Vershynin2012], Lemma 5.5(3) / eq. `(5.12)`, equivalent up to
absolute constants to the moment-growth norm of [Vershynin2012], Definition 5.7). -/
structure HasSubgaussianPsi2 {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (K : ℝ) (μ : Measure Ω) : Prop where
  pos : 0 < K
  aemeasurable : AEMeasurable X μ
  integrable_exp_sq : Integrable (fun ω => Real.exp ((X ω / K) ^ 2)) μ
  integral_exp_sq_le : ∫ ω, Real.exp ((X ω / K) ^ 2) ∂μ ≤ Real.exp 1

lemma HasSubgaussianPsi2.neg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {K : ℝ}
    {μ : Measure Ω} (hX : HasSubgaussianPsi2 X K μ) :
    HasSubgaussianPsi2 (-X) K μ where
  pos := hX.pos
  aemeasurable := hX.aemeasurable.neg
  integrable_exp_sq := by
    simpa only [Pi.neg_apply, neg_div, neg_sq] using hX.integrable_exp_sq
  integral_exp_sq_le := by
    simpa only [Pi.neg_apply, neg_div, neg_sq] using hX.integral_exp_sq_le

lemma HasSubgaussianPsi2.mono {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {K K' : ℝ}
    {μ : Measure Ω} (hX : HasSubgaussianPsi2 X K μ) (hK : K ≤ K') :
    HasSubgaussianPsi2 X K' μ := by
  have hK' : 0 < K' := lt_of_lt_of_le hX.pos hK
  have hpt (ω : Ω) : Real.exp ((X ω / K') ^ 2) ≤ Real.exp ((X ω / K) ^ 2) := by
    rw [Real.exp_le_exp, ← sq_abs (X ω / K'), ← sq_abs (X ω / K),
      sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), abs_div, abs_div, abs_of_pos hK',
      abs_of_pos hX.pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hX.pos hK
  exact
    { pos := hK'
      aemeasurable := hX.aemeasurable
      integrable_exp_sq := Integrable.mono' hX.integrable_exp_sq
        (((hX.aemeasurable.div_const K').pow_const 2).exp.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact hpt ω)
      integral_exp_sq_le := le_trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hX.integrable_exp_sq
        (Filter.Eventually.of_forall hpt)) hX.integral_exp_sq_le }

lemma HasSubgaussianPsi2.const_mul {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {K c : ℝ}
    {μ : Measure Ω} (hX : HasSubgaussianPsi2 X K μ) (hc : c ≠ 0) :
    HasSubgaussianPsi2 (fun ω => c * X ω) (|c| * K) μ := by
  have heq (ω : Ω) : Real.exp ((c * X ω / (|c| * K)) ^ 2) = Real.exp ((X ω / K) ^ 2) := by
    congr 1
    rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
    field_simp [hc, hX.pos.ne']
  exact
    { pos := mul_pos (abs_pos.mpr hc) hX.pos
      aemeasurable := hX.aemeasurable.const_mul c
      integrable_exp_sq :=
        hX.integrable_exp_sq.congr (Filter.Eventually.of_forall fun ω => (heq ω).symm)
      integral_exp_sq_le := by
        calc
          ∫ ω, Real.exp ((c * X ω / (|c| * K)) ^ 2) ∂μ = ∫ ω, Real.exp ((X ω / K) ^ 2) ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall heq)
          _ ≤ Real.exp 1 := hX.integral_exp_sq_le }

lemma HasSubgaussianPsi2.comp_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Ω'} {g : Ω' → ℝ} {K : ℝ}
    (hf : MeasurePreserving f μ ν) (hg : HasSubgaussianPsi2 g K ν) :
    HasSubgaussianPsi2 (g ∘ f) K μ where
  pos := hg.pos
  aemeasurable := hg.aemeasurable.comp_quasiMeasurePreserving hf.quasiMeasurePreserving
  integrable_exp_sq := hf.integrable_comp_of_integrable hg.integrable_exp_sq
  integral_exp_sq_le := by
    have h : ∫ ω, Real.exp ((g (f ω) / K) ^ 2) ∂μ = ∫ x, Real.exp ((g x / K) ^ 2) ∂ν := by
      rw [← hf.map_eq, integral_map hf.aemeasurable
        (hf.map_eq ▸ hg.integrable_exp_sq.aestronglyMeasurable)]
    simpa only [Function.comp_apply, h] using hg.integral_exp_sq_le

theorem hasSubgaussianPsi2_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 < K) :
    HasSubgaussianPsi2 (fun _ : Ω => (0 : ℝ)) K μ where
  pos := hK
  aemeasurable := aemeasurable_const
  integrable_exp_sq := by
    simpa only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero]
      using integrable_const (1 : ℝ)
  integral_exp_sq_le := by
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero,
      integral_const, probReal_univ, smul_eq_mul, mul_one, Real.one_le_exp_iff, zero_le_one]

theorem hasSubgaussianPsi2_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {K : ℝ} (hK : 0 < K) (hmeas : AEMeasurable X μ)
    (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ K) :
    HasSubgaussianPsi2 X K μ := by
  have hpt : ∀ᵐ ω ∂μ, Real.exp ((X ω / K) ^ 2) ≤ Real.exp 1 := by
    filter_upwards [hbound] with ω hω
    rw [Real.exp_le_exp]
    have h1 : |X ω / K| ≤ 1 := by
      rw [abs_div, abs_of_pos hK]
      exact (div_le_one hK).mpr hω
    nlinarith [sq_abs (X ω / K), abs_nonneg (X ω / K)]
  exact
    { pos := hK
      aemeasurable := hmeas
      integrable_exp_sq := Integrable.mono' (integrable_const (Real.exp 1))
        (((hmeas.div_const K).pow_const 2).exp.aestronglyMeasurable) (by
          filter_upwards [hpt] with ω hω
          simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using hω)
      integral_exp_sq_le := (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (integrable_const (Real.exp 1)) hpt).trans_eq (by
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]) }

/-- Tail probability bound implied by `HasSubgaussianPsi2` ([Vershynin2012], Lemma 5.5,
`(3) ⇒ (1)`). -/
theorem HasSubgaussianPsi2.tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {K : ℝ} (hX : HasSubgaussianPsi2 X K μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤ Real.exp (1 - (t / K) ^ 2) := by
  have hint1 : Integrable (fun _ : Ω => (1 : ℝ)) μ :=
    hX.integrable_exp_sq.mono' aestronglyMeasurable_const (Filter.Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs, abs_one] using Real.one_le_exp (sq_nonneg (X ω / K)))
  have : IsFiniteMeasure μ := (integrable_const_iff.mp hint1).resolve_left one_ne_zero
  have hmul : Real.exp ((t / K) ^ 2) * μ.real {ω | t ≤ |X ω|} ≤
      ∫ ω, Real.exp ((X ω / K) ^ 2) ∂μ := by
    have h1 : Real.exp ((t / K) ^ 2) * μ.real {ω | t ≤ |X ω|} ≤
        Real.exp ((t / K) ^ 2) *
          μ.real {ω | Real.exp ((t / K) ^ 2) ≤ Real.exp ((X ω / K) ^ 2)} :=
      mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => by
        simp only [Set.mem_ofPred_eq, Real.exp_le_exp] at hω ⊢
        rw [← sq_abs (X ω / K), sq_le_sq₀ (div_nonneg ht hX.pos.le) (abs_nonneg _), abs_div,
          abs_of_pos hX.pos]
        exact div_le_div_of_nonneg_right hω hX.pos.le) (Real.exp_pos _).le
    exact h1.trans (MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hX.integrable_exp_sq
      (Real.exp ((t / K) ^ 2)))
  have hle : Real.exp ((t / K) ^ 2) * μ.real {ω | t ≤ |X ω|} ≤ Real.exp 1 :=
    hmul.trans hX.integral_exp_sq_le
  rw [Real.exp_sub, div_eq_inv_mul]
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hle

private lemma lintegral_ofReal_exp_Ioi_le {C : ℝ} (hC : 0 ≤ C) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (C * 2 * u * Real.exp (-(C + 1) * u ^ 2)) ∂volume =
      ENNReal.ofReal (C / (C + 1)) := by
  have hb : 0 < C + 1 := by linarith
  have hint_on :
      IntegrableOn (fun u : ℝ => C * 2 * u * Real.exp (-(C + 1) * u ^ 2)) (Set.Ioi 0) volume := by
    simpa only [mul_assoc] using ((integrable_mul_exp_neg_mul_sq hb).const_mul (C * 2)).integrableOn
  have hbase_val :
      ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(C + 1) * u ^ 2) = (2 * (C + 1))⁻¹ := by
    rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
    simpa only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat] using
      integral_mul_cexp_neg_mul_sq (b := ((C + 1 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; exact hb)
  have hint_val :
      ∫ u in Set.Ioi (0 : ℝ), C * 2 * u * Real.exp (-(C + 1) * u ^ 2) = C / (C + 1) := by
    rw [show (fun u : ℝ => C * 2 * u * Real.exp (-(C + 1) * u ^ 2)) =
        fun u => (2 * C) * (u * Real.exp (-(C + 1) * u ^ 2)) by ext u; ring,
      integral_const_mul, hbase_val]
    field_simp [hb.ne']
  rw [← hint_val, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
      simp only [Set.mem_Ioi] at hu; positivity)]

private lemma tail_const_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {C K : ℝ}
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ C * Real.exp (-(t / K) ^ 2)) :
    0 ≤ C := by
  have h0 := htail 0 le_rfl
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    Real.exp_zero, mul_one] at h0
  exact measureReal_nonneg.trans h0

private lemma lintegral_ofReal_exp_sq_sub_one_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {K C : ℝ} (hK : 0 < K)
    (hmeas : AEMeasurable X μ)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ C * Real.exp (-(t / K) ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω / (K * √(C + 2))) ^ 2) - 1) ∂μ ≤
      ENNReal.ofReal (C / (C + 1)) := by
  have hC : 0 ≤ C := tail_const_nonneg htail
  let K' := K * √(C + 2)
  have hK' : 0 < K' := mul_pos hK (Real.sqrt_pos.mpr (by linarith))
  let f : Ω → ℝ := fun ω => |X ω| / K'
  let g : ℝ → ℝ := fun u => 2 * u * Real.exp (u ^ 2)
  have hg_cont : Continuous g := ((continuous_const.mul continuous_id).mul
    (Real.continuous_exp.comp (continuous_pow 2)))
  have h_ftc (ω : Ω) : ∫ u in (0 : ℝ)..f ω, g u = Real.exp ((X ω / K') ^ 2) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ =>
      (hasDerivAt_pow 2 x).exp.congr_deriv (by simp only [g]; ring))
      (hg_cont.intervalIntegrable 0 (f ω))]
    simp [f, div_pow, sq_abs]
  have hlayer := MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul μ
    (Filter.Eventually.of_forall fun ω => div_nonneg (abs_nonneg (X ω)) hK'.le)
    ((continuous_abs.measurable.comp_aemeasurable hmeas).div_const K')
    (fun t _ => hg_cont.intervalIntegrable 0 t)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
      simp only [Set.mem_Ioi] at hu; positivity)
  dsimp only [f] at h_ftc
  simp_rw [h_ftc] at hlayer
  rw [hlayer, ← lintegral_ofReal_exp_Ioi_le hC]
  refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
  simp only [Set.mem_Ioi] at hu
  have hset : {a : Ω | u ≤ f a} = {a : Ω | u * K' ≤ |X a|} := by
    ext a; exact le_div_iff₀ hK'
  have hmu : μ {a | u ≤ f a} ≤ ENNReal.ofReal (C * Real.exp (-(C + 2) * u ^ 2)) := by
    rw [hset, ← ENNReal.ofReal_toReal (measure_lt_top μ _).ne, ← MeasureTheory.measureReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : -((u * K') / K) ^ 2 = -(C + 2) * u ^ 2 := by
      dsimp only [K']
      field_simp [hK.ne']
      rw [Real.sq_sqrt (by linarith)]
    exact hexp ▸ htail (u * K') (mul_nonneg hu.le hK'.le)
  calc
    μ {a | u ≤ f a} * ENNReal.ofReal (g u) ≤
        ENNReal.ofReal (C * Real.exp (-(C + 2) * u ^ 2)) * ENNReal.ofReal (g u) := by gcongr
    _ = ENNReal.ofReal (C * 2 * u * Real.exp (-(C + 1) * u ^ 2)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_pos _).le)]
      congr 1
      calc
        C * Real.exp (-(C + 2) * u ^ 2) * (2 * u * Real.exp (u ^ 2)) =
            C * 2 * u * (Real.exp (-(C + 2) * u ^ 2) * Real.exp (u ^ 2)) := by ring
        _ = C * 2 * u * Real.exp (-(C + 1) * u ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring

/-- Sub-Gaussian equivalence from Gaussian tail bound to Orlicz-type `ψ₂` bound
([Vershynin2012], Lemma 5.5, `(1) ⇒ (3)`). -/
theorem hasSubgaussianPsi2_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {C K : ℝ} (hmeas : AEMeasurable X μ) (hK : 0 < K)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ C * Real.exp (-(t / K) ^ 2)) :
    HasSubgaussianPsi2 X (K * √(C + 2)) μ := by
  have hC : 0 ≤ C := tail_const_nonneg htail
  let K' := K * √(C + 2)
  have hK' : 0 < K' := mul_pos hK (Real.sqrt_pos.mpr (by linarith))
  let h : Ω → ℝ := fun ω => Real.exp ((X ω / K') ^ 2) - 1
  have hh_nn : ∀ ω, 0 ≤ h ω := fun ω => sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _))
  have hh_lint := lintegral_ofReal_exp_sq_sub_one_le hK hmeas htail
  have hh_int : Integrable h μ :=
    ⟨(((hmeas.div_const K').pow_const 2).exp.sub_const 1).aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, fun ω => Real.eNorm_of_nonneg (hh_nn ω)] using
        hh_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have hh_le : ∫ ω, h ω ∂μ ≤ C / (C + 1) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (div_nonneg hC (by linarith)),
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hh_int (Filter.Eventually.of_forall hh_nn)]
    exact hh_lint
  have hint_exp : Integrable (fun ω => Real.exp ((X ω / K') ^ 2)) μ :=
    (hh_int.add (integrable_const (1 : ℝ))).congr (Filter.Eventually.of_forall fun ω => by
      simp only [Pi.add_apply, h]; ring)
  refine ⟨hK', hmeas, hint_exp, ?_⟩
  rw [show (fun ω => Real.exp ((X ω / K') ^ 2)) = fun ω => h ω + 1 by ext ω; ring,
    integral_add hh_int (integrable_const (1 : ℝ)), integral_const, probReal_univ, smul_eq_mul,
    mul_one]
  have hdiv : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- Unconditional implication from Mathlib's `HasSubgaussianMGF` to `HasSubgaussianPsi2` whenever
`8 * c ≤ K ^ 2` ([Vershynin2012], Lemma 5.5, `(4) ⇒ (3)`, cf. Remark 5.6(2)). -/
theorem hasSubgaussianPsi2_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ)
    {K : ℝ} (hK : 0 < K) (hKc : 8 * (c : ℝ) ≤ K ^ 2) :
    HasSubgaussianPsi2 X K μ := by
  rcases eq_or_lt_of_le c.coe_nonneg with hc0 | hcpos
  · have hc_zero : c = 0 := NNReal.coe_injective hc0.symm
    subst hc_zero
    have hae : X =ᵐ[μ] 0 := hX.ae_eq_zero_of_hasSubgaussianMGF_zero
    exact hasSubgaussianPsi2_of_ae_abs_le hK hX.aemeasurable
      (hae.mono fun ω hω => by simp only [hω, Pi.zero_apply, abs_zero, hK.le])
  · let K₀ := √(2 * (c : ℝ))
    have hK₀ : 0 < K₀ := Real.sqrt_pos.mpr (by linarith)
    have htail : ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-(t / K₀) ^ 2) := by
      intro t ht
      have hsub : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := fun ω hω => by
        change t ≤ |X ω| at hω
        exact le_abs.mp hω
      have h1 := hX.measure_ge_le ht
      have h2 : μ.real {ω | t ≤ -X ω} ≤ Real.exp (-t ^ 2 / (2 * (c : ℝ))) :=
        hX.neg.measure_ge_le ht
      have hexp : -(t / K₀) ^ 2 = -t ^ 2 / (2 * (c : ℝ)) := by
        rw [div_pow, Real.sq_sqrt (by linarith)]; ring
      rw [hexp]
      refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
      linarith
    have hpsi := hasSubgaussianPsi2_of_tail hX.aemeasurable hK₀ htail
    refine hpsi.mono ?_
    have hK₀_sq : (K₀ * √(2 + 2)) ^ 2 = 8 * (c : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)]; ring
    exact (sq_le_sq₀ (by positivity) hK.le).mp (hK₀_sq.symm ▸ hKc)

private lemma HasSubgaussianPsi2.integrable_div_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {K : ℝ} (hX : HasSubgaussianPsi2 X K μ) :
    Integrable (fun ω => (X ω / K) ^ 2) μ := by
  refine Integrable.mono' hX.integrable_exp_sq
    (((hX.aemeasurable.div_const K).pow_const 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  linarith [Real.add_one_le_exp ((X ω / K) ^ 2)]

lemma HasSubgaussianPsi2.integrable_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {K : ℝ} (hX : HasSubgaussianPsi2 X K μ) :
    Integrable (fun ω => X ω ^ 2) μ := by
  rw [show (fun ω => X ω ^ 2) = fun ω => K ^ 2 * (X ω / K) ^ 2 by
    ext ω; field_simp [hX.pos.ne']]
  exact hX.integrable_div_sq.const_mul (K ^ 2)

lemma HasSubgaussianPsi2.integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {K : ℝ} (hX : HasSubgaussianPsi2 X K μ) :
    Integrable X μ := by
  refine Integrable.mono' (hX.integrable_exp_sq.const_mul K) hX.aemeasurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  have hle : |X ω / K| ≤ Real.exp ((X ω / K) ^ 2) := by
    have h1 : |X ω / K| ≤ 1 + (X ω / K) ^ 2 := by
      nlinarith [sq_nonneg (|X ω / K| - 1), sq_abs (X ω / K)]
    linarith [Real.add_one_le_exp ((X ω / K) ^ 2)]
  calc
    |X ω| = K * |X ω / K| := by
      rw [abs_div, abs_of_pos hX.pos, mul_div_cancel₀ _ hX.pos.ne']
    _ ≤ K * Real.exp ((X ω / K) ^ 2) := mul_le_mul_of_nonneg_left hle hX.pos.le

lemma HasSubgaussianPsi2.integral_div_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {K : ℝ} (hX : HasSubgaussianPsi2 X K μ) :
    ∫ ω, (X ω / K) ^ 2 ∂μ ≤ Real.exp 1 - 1 := by
  have h1 := integral_mono ((integrable_const (1 : ℝ)).add hX.integrable_div_sq)
    hX.integrable_exp_sq fun ω => by
      dsimp only [Pi.add_apply]
      linarith [Real.add_one_le_exp ((X ω / K) ^ 2)]
  change ∫ ω, 1 + (X ω / K) ^ 2 ∂μ ≤ _ at h1
  rw [integral_add (integrable_const (1 : ℝ)) hX.integrable_div_sq, integral_const, probReal_univ,
    smul_eq_mul, mul_one] at h1
  linarith [hX.integral_exp_sq_le]

private lemma HasSubgaussianPsi2.exp_mul_le_exp_add_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {K : ℝ} (hX : HasSubgaussianPsi2 X K μ) (t : ℝ) (ω : Ω) :
    Real.exp (t * X ω) ≤ Real.exp ((t * K) ^ 2 / 2) * Real.exp ((X ω / K) ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hid : (t * K) ^ 2 / 2 + (X ω / K) ^ 2 - t * X ω =
      (t * K - X ω / K) ^ 2 / 2 + (X ω / K) ^ 2 / 2 := by
    field_simp [hX.pos.ne']; ring
  linarith [sq_nonneg (t * K - X ω / K), sq_nonneg (X ω / K)]

lemma HasSubgaussianPsi2.integrable_exp_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {K : ℝ} (hX : HasSubgaussianPsi2 X K μ) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X ω)) μ := by
  refine Integrable.mono' (hX.integrable_exp_sq.const_mul (Real.exp ((t * K) ^ 2 / 2)))
    ((hX.aemeasurable.const_mul t).exp.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hX.exp_mul_le_exp_add_sq t ω

private lemma exp_le_one_add_add_sq_mul_exp_sq (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp (x ^ 2) := by
  have hge1 : 1 ≤ Real.exp (x ^ 2) := Real.one_le_exp (sq_nonneg x)
  rcases le_total x 0 with hx0 | hx0
  · have hquad := Cslib.ForMathlib.Real.exp_sub_one_sub_le_half_sq_of_nonpos hx0
    nlinarith [sq_nonneg x]
  · rcases le_or_gt x 1 with hx1 | hx1
    · have h1 : Real.exp x - 1 - x ≤ x ^ 2 :=
        (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨by linarith, hx1⟩))
      nlinarith [sq_nonneg x]
    · have hexp : Real.exp x ≤ Real.exp (x ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
      have hx1sq : 1 ≤ x ^ 2 := by nlinarith
      nlinarith [Real.exp_pos (x ^ 2)]

private lemma mgf_le_of_psi2_small {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {K t : ℝ} (hX : HasSubgaussianPsi2 X K μ)
    (hmean : ∫ ω, X ω ∂μ = 0) (hsmall : (t * K) ^ 2 ≤ 1 / 2) :
    mgf X μ t ≤ Real.exp (6 * K ^ 2 * t ^ 2) := by
  have hpoint : ∀ ω, Real.exp (t * X ω) ≤
      1 + t * X ω + 2 * (t * K) ^ 2 * Real.exp ((X ω / K) ^ 2) := by
    intro ω
    have h1 := exp_le_one_add_add_sq_mul_exp_sq (t * X ω)
    have h2 : (t * X ω) ^ 2 = (t * K) ^ 2 * (X ω / K) ^ 2 := by field_simp [hX.pos.ne']
    have h3 : (t * X ω) ^ 2 ≤ (X ω / K) ^ 2 / 2 := by rw [h2]; nlinarith [sq_nonneg (X ω / K)]
    have h4 : (X ω / K) ^ 2 * Real.exp ((X ω / K) ^ 2 / 2) ≤ 2 * Real.exp ((X ω / K) ^ 2) := by
      have hlin := Real.add_one_le_exp ((X ω / K) ^ 2 / 2)
      have hsplit : Real.exp ((X ω / K) ^ 2) =
          Real.exp ((X ω / K) ^ 2 / 2) * Real.exp ((X ω / K) ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos ((X ω / K) ^ 2 / 2)]
    have h5 : (t * X ω) ^ 2 * Real.exp ((t * X ω) ^ 2) ≤
        2 * (t * K) ^ 2 * Real.exp ((X ω / K) ^ 2) := by
      calc
        (t * X ω) ^ 2 * Real.exp ((t * X ω) ^ 2) ≤
            (t * K) ^ 2 * ((X ω / K) ^ 2 * Real.exp ((X ω / K) ^ 2 / 2)) := by
          rw [h2, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by rw [← h2]; exact h3)) (sq_nonneg _)) (sq_nonneg _)
        _ ≤ (t * K) ^ 2 * (2 * Real.exp ((X ω / K) ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = 2 * (t * K) ^ 2 * Real.exp ((X ω / K) ^ 2) := by ring
    linarith
  have hint1a : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have hint1b : Integrable (fun ω => t * X ω) μ := hX.integrable.const_mul t
  have hint1 : Integrable (fun ω => 1 + t * X ω) μ := hint1a.add hint1b
  have hint2 : Integrable (fun ω => 2 * (t * K) ^ 2 * Real.exp ((X ω / K) ^ 2)) μ :=
    hX.integrable_exp_sq.const_mul _
  calc
    mgf X μ t ≤ ∫ ω, (1 + t * X ω + 2 * (t * K) ^ 2 * Real.exp ((X ω / K) ^ 2)) ∂μ :=
      integral_mono (hX.integrable_exp_mul t) (hint1.add hint2) hpoint
    _ = 1 + t * ∫ ω, X ω ∂μ + 2 * (t * K) ^ 2 * ∫ ω, Real.exp ((X ω / K) ^ 2) ∂μ := by
      rw [integral_add hint1 hint2, integral_add hint1a hint1b, integral_const_mul,
        integral_const_mul]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    _ ≤ 1 + 2 * (t * K) ^ 2 * Real.exp 1 := by
      rw [hmean, mul_zero, add_zero]
      gcongr
      exact hX.integral_exp_sq_le
    _ ≤ 1 + 6 * K ^ 2 * t ^ 2 := by nlinarith [Real.exp_one_lt_d9, sq_nonneg (t * K)]
    _ ≤ Real.exp (6 * K ^ 2 * t ^ 2) := by linarith [Real.add_one_le_exp (6 * K ^ 2 * t ^ 2)]

private lemma mgf_le_of_psi2_large {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {K t : ℝ} (hX : HasSubgaussianPsi2 X K μ) (hbig : 1 / 2 < (t * K) ^ 2) :
    mgf X μ t ≤ Real.exp (6 * K ^ 2 * t ^ 2) := by
  calc
    mgf X μ t ≤ ∫ ω, Real.exp ((t * K) ^ 2 / 2) * Real.exp ((X ω / K) ^ 2) ∂μ :=
      integral_mono (hX.integrable_exp_mul t) (hX.integrable_exp_sq.const_mul _)
        (hX.exp_mul_le_exp_add_sq t)
    _ = Real.exp ((t * K) ^ 2 / 2) * ∫ ω, Real.exp ((X ω / K) ^ 2) ∂μ :=
      integral_const_mul _ _
    _ ≤ Real.exp ((t * K) ^ 2 / 2) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left hX.integral_exp_sq_le (Real.exp_pos _).le
    _ = Real.exp ((t * K) ^ 2 / 2 + 1) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (6 * K ^ 2 * t ^ 2) := Real.exp_le_exp.mpr (by nlinarith)

/-- From Orlicz-type `ψ₂` bound and zero mean to Mathlib's `HasSubgaussianMGF` with variance proxy
`12 * K ^ 2` ([Vershynin2012], Lemma 5.5, `(3) ⇒ (4)`). -/
theorem HasSubgaussianPsi2.hasSubgaussianMGF_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {K : ℝ}
    (hX : HasSubgaussianPsi2 X K μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    HasSubgaussianMGF X (Real.toNNReal (12 * K ^ 2)) μ where
  integrable_exp_mul := hX.integrable_exp_mul
  mgf_le t := by
    rw [show (Real.toNNReal (12 * K ^ 2) : ℝ) * t ^ 2 / 2 = 6 * K ^ 2 * t ^ 2 by
      rw [Real.coe_toNNReal _ (by positivity)]; ring]
    by_cases hsmall : (t * K) ^ 2 ≤ 1 / 2
    · exact mgf_le_of_psi2_small hX hmean hsmall
    · exact mgf_le_of_psi2_large hX (lt_of_not_ge hsmall)

/-- Centered-square ($\psi_2^2$) specialization of [Vershynin2012], Lemma 5.15: for a $\psi_2$
sub-Gaussian random variable `X` at scale `K`, `X ^ 2 - 𝔼[X ^ 2]` satisfies the sub-exponential
MGF bound `mgf (fun ω => X ω ^ 2 - ∫ y, X y ^ 2 ∂μ) μ θ ≤ exp (5 * K ^ 4 * θ ^ 2)` for
`|θ| ≤ 1 / (2 * K ^ 2)`. -/
theorem HasSubgaussianPsi2.mgf_sq_sub_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {K : ℝ}
    (hX : HasSubgaussianPsi2 X K μ) {θ : ℝ} (hθ : |θ| ≤ 1 / (2 * K ^ 2)) :
    Integrable (fun ω => Real.exp (θ * (X ω ^ 2 - ∫ y, X y ^ 2 ∂μ))) μ ∧
      mgf (fun ω => X ω ^ 2 - ∫ y, X y ^ 2 ∂μ) μ θ ≤ Real.exp (5 * K ^ 4 * θ ^ 2) := by
  let U : Ω → ℝ := fun ω => (X ω / K) ^ 2
  let m : ℝ := ∫ ω, U ω ∂μ
  let s : ℝ := θ * K ^ 2
  have hK2pos : 0 < K ^ 2 := sq_pos_of_pos hX.pos
  have hs_abs : |s| ≤ 1 / 2 := by
    rw [show |s| = |θ| * K ^ 2 by simp only [s, abs_mul, abs_of_pos hK2pos]]
    have hle := (le_div_iff₀ (mul_pos two_pos hK2pos)).mp hθ
    nlinarith
  have hs_le1 : s ≤ 1 := by linarith [(abs_le.mp hs_abs).2]
  have hm_nn : 0 ≤ m := integral_nonneg fun ω => sq_nonneg _
  have hm_le : m ≤ Real.exp 1 - 1 := hX.integral_div_sq_le
  have hm_eq : ∫ y, X y ^ 2 ∂μ = K ^ 2 * m := by
    rw [show (fun y => X y ^ 2) = fun y => K ^ 2 * U y by
        ext y; simp only [U]; field_simp [hX.pos.ne'],
      integral_const_mul]
  have hdiff_eq (ω : Ω) : θ * (X ω ^ 2 - ∫ y, X y ^ 2 ∂μ) = s * (U ω - m) := by
    rw [hm_eq]; simp only [U, s]; field_simp [hX.pos.ne']
  have hU_int : Integrable U μ := hX.integrable_div_sq
  have hU_exp_int : Integrable (fun ω => Real.exp (s * U ω)) μ := by
    refine Integrable.mono' hX.integrable_exp_sq
      ((((hX.aemeasurable.div_const K).pow_const 2).const_mul s).exp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_of_le_one_left (sq_nonneg _) hs_le1
  have hint_diff : Integrable (fun ω => Real.exp (θ * (X ω ^ 2 - ∫ y, X y ^ 2 ∂μ))) μ := by
    simp_rw [hdiff_eq]
    refine (hU_exp_int.const_mul (Real.exp (-s * m))).congr
      (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  refine ⟨hint_diff, ?_⟩
  have hpoint (ω : Ω) :
      Real.exp (s * U ω) ≤ 1 + s * U ω + s ^ 2 * (Real.exp (U ω) - 1 - U ω) := by
    rcases eq_or_lt_of_le (sq_nonneg (X ω / K)) with hU0 | hUpos
    · change 0 = U ω at hU0
      simp [← hU0]
    · have hben := Real.exp_sub_one_sub_le_mul_sq hUpos (mul_le_of_le_one_left hUpos.le hs_le1)
      rw [mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hUpos.ne')] at hben
      linarith
  have hint_lin : Integrable (fun ω => 1 + s * U ω) μ :=
    (integrable_const (1 : ℝ)).add (hU_int.const_mul s)
  have hint_sub1 : Integrable (fun ω => Real.exp (U ω) - 1) μ :=
    hX.integrable_exp_sq.sub (integrable_const 1)
  have hint_sub2 : Integrable (fun ω => Real.exp (U ω) - 1 - U ω) μ := hint_sub1.sub hU_int
  have hint_tail : Integrable (fun ω => s ^ 2 * (Real.exp (U ω) - 1 - U ω)) μ :=
    hint_sub2.const_mul (s ^ 2)
  have h_int_u : ∫ ω, Real.exp (s * U ω) ∂μ ≤ 1 + s * m + s ^ 2 * (Real.exp 1 - 1 - m) := by
    calc
      ∫ ω, Real.exp (s * U ω) ∂μ ≤
          ∫ ω, (1 + s * U ω + s ^ 2 * (Real.exp (U ω) - 1 - U ω)) ∂μ :=
        integral_mono hU_exp_int (hint_lin.add hint_tail) hpoint
      _ = 1 + s * m + s ^ 2 * (∫ ω, Real.exp (U ω) ∂μ - 1 - m) := by
        rw [integral_add hint_lin hint_tail,
          integral_add (integrable_const (1 : ℝ)) (hU_int.const_mul s),
          integral_const_mul, integral_const_mul, integral_sub hint_sub1 hU_int,
          integral_sub hX.integrable_exp_sq (integrable_const 1)]
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, U, m]
      _ ≤ 1 + s * m + s ^ 2 * (Real.exp 1 - 1 - m) := by gcongr; exact hX.integral_exp_sq_le
  have hneg_sm : -s * m ≤ 1 := by
    have : -s * m ≤ (1 / 2) * (Real.exp 1 - 1) := by
      nlinarith [(abs_le.mp hs_abs).1, hm_nn, hm_le]
    linarith [Real.exp_one_lt_d9]
  have hprod : Real.exp (-s * m) * (Real.exp 1 - 1 - m) ≤ 5 := by
    have hexp : Real.exp (-s * m) ≤ Real.exp 1 := Real.exp_le_exp.mpr hneg_sm
    have hdiff_nn : 0 ≤ Real.exp 1 - 1 - m := by linarith
    calc
      Real.exp (-s * m) * (Real.exp 1 - 1 - m) ≤ Real.exp 1 * (Real.exp 1 - 1) := by
        nlinarith [Real.exp_pos (-s * m)]
      _ ≤ 5 := by nlinarith [Real.exp_one_lt_d9]
  have hlin : Real.exp (-s * m) * (1 + s * m) ≤ 1 := by
    have h1 := Real.add_one_le_exp (s * m)
    have : Real.exp (-s * m) * Real.exp (s * m) = 1 := by
      rw [← Real.exp_add, show -s * m + s * m = 0 by ring, Real.exp_zero]
    nlinarith [Real.exp_pos (-s * m)]
  calc
    mgf (fun ω => X ω ^ 2 - ∫ y, X y ^ 2 ∂μ) μ θ = ∫ ω, Real.exp (s * (U ω - m)) ∂μ := by
      simp only [mgf, hdiff_eq]
    _ = Real.exp (-s * m) * ∫ ω, Real.exp (s * U ω) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [show s * (U ω - m) = -s * m + s * U ω by ring, Real.exp_add]
    _ ≤ Real.exp (-s * m) * (1 + s * m + s ^ 2 * (Real.exp 1 - 1 - m)) :=
      mul_le_mul_of_nonneg_left h_int_u (Real.exp_pos _).le
    _ = Real.exp (-s * m) * (1 + s * m) + s ^ 2 * (Real.exp (-s * m) * (Real.exp 1 - 1 - m)) := by
      ring
    _ ≤ 1 + s ^ 2 * 5 := by nlinarith [sq_nonneg s]
    _ ≤ Real.exp (5 * s ^ 2) := by linarith [Real.add_one_le_exp (5 * s ^ 2)]
    _ = Real.exp (5 * K ^ 4 * θ ^ 2) := congrArg Real.exp (by dsimp only [s]; ring)

private lemma measureReal_signed_sum_sq_ge_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ι → Ω → ℝ} {K η θ : ℝ}
    (hθ_nn : 0 ≤ θ) (hindepY : iIndepFun Y μ)
    (hmeasY : ∀ i, AEMeasurable (Y i) μ)
    (hint : ∀ i : ι, Integrable (fun ω => Real.exp (θ * Y i ω)) μ)
    (hmgf : ∀ i : ι, mgf (Y i) μ θ ≤ Real.exp (5 * K ^ 4 * θ ^ 2))
    (hquad : min (η ^ 2 / (20 * K ^ 4)) (η / (4 * K ^ 2)) ≤ θ * η - 5 * K ^ 4 * θ ^ 2) :
    μ.real {ω | η * Fintype.card ι ≤ (∑ i : ι, Y i) ω} ≤
      Real.exp (-(Fintype.card ι : ℝ) * min (η ^ 2 / (20 * K ^ 4)) (η / (4 * K ^ 2))) := by
  have : IsProbabilityMeasure μ := hindepY.isProbabilityMeasure
  have hintS := integrable_exp_mul_sum_of_aemeasurable hindepY hmeasY (u := Finset.univ)
    (t := θ) fun i _ => hint i
  have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (η * Fintype.card ι) hθ_nn hintS
  have hmgfS : mgf (∑ i : ι, Y i) μ θ ≤ Real.exp ((Fintype.card ι : ℝ) * (5 * K ^ 4 * θ ^ 2)) := by
    rw [hindepY.mgf_sum₀ hmeasY Finset.univ]
    calc
      ∏ i ∈ (Finset.univ : Finset ι), mgf (Y i) μ θ ≤
          ∏ _i ∈ (Finset.univ : Finset ι), Real.exp (5 * K ^ 4 * θ ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) fun i _ => hmgf i
      _ = Real.exp ((Fintype.card ι : ℝ) * (5 * K ^ 4 * θ ^ 2)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_natCast_mul]
  calc
    μ.real {ω | η * Fintype.card ι ≤ (∑ i : ι, Y i) ω} ≤
        Real.exp (-θ * (η * Fintype.card ι)) * mgf (∑ i : ι, Y i) μ θ := hch
    _ ≤ Real.exp (-θ * (η * Fintype.card ι)) *
        Real.exp ((Fintype.card ι : ℝ) * (5 * K ^ 4 * θ ^ 2)) :=
      mul_le_mul_of_nonneg_left hmgfS (Real.exp_pos _).le
    _ = Real.exp (-(Fintype.card ι : ℝ) * (θ * η - 5 * K ^ 4 * θ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(Fintype.card ι : ℝ) * min (η ^ 2 / (20 * K ^ 4)) (η / (4 * K ^ 2))) :=
      Real.exp_le_exp.mpr (by nlinarith)

/-- Bernstein-type concentration inequality for centered sums of squares of independent $\psi_2$
sub-Gaussian random variables (centered-square ($\psi_2^2$) special case of [Vershynin2012],
Corollary 5.17). -/
theorem measureReal_abs_sum_sq_sub_integral_ge_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ} {K : ℝ}
    (hindep : iIndepFun X μ) (hsub : ∀ i, HasSubgaussianPsi2 (X i) K μ)
    {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | η * Fintype.card ι ≤ |∑ i : ι, (X i ω ^ 2 - ∫ y, X i y ^ 2 ∂μ)|} ≤
      2 * Real.exp (-(Fintype.card ι : ℝ) * min (η ^ 2 / (20 * K ^ 4)) (η / (4 * K ^ 2))) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hN0 | hNpos
  · simp only [hN0, Nat.cast_zero]
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact le_trans measureReal_le_one (by norm_num)
  have hKpos : 0 < K := (hsub (Fintype.equivFin ι |>.symm ⟨0, hNpos⟩)).pos
  let Y : ι → Ω → ℝ := fun i ω => X i ω ^ 2 - ∫ y, X i y ^ 2 ∂μ
  let Y' : ι → Ω → ℝ := fun i ω => -Y i ω
  let θ := min (η / (10 * K ^ 4)) (1 / (2 * K ^ 2))
  have hθ_nn : 0 ≤ θ := le_min (div_nonneg hη (by positivity)) (by positivity)
  have hθ_abs : |θ| ≤ 1 / (2 * K ^ 2) := abs_le.mpr ⟨by
    have h0 : 0 ≤ θ := hθ_nn
    linarith [min_le_right (η / (10 * K ^ 4)) (1 / (2 * K ^ 2))], min_le_right _ _⟩
  have hnegθ_abs : |-θ| ≤ 1 / (2 * K ^ 2) := by simpa only [abs_neg] using hθ_abs
  have hquad : min (η ^ 2 / (20 * K ^ 4)) (η / (4 * K ^ 2)) ≤ θ * η - 5 * K ^ 4 * θ ^ 2 := by
    by_cases hcase : η / (10 * K ^ 4) ≤ 1 / (2 * K ^ 2)
    · dsimp only [θ]; rw [min_eq_left hcase]; refine (min_le_left _ _).trans_eq ?_
      field_simp [hKpos.ne']; ring
    · have hgt : 1 / (2 * K ^ 2) < η / (10 * K ^ 4) := lt_of_not_ge hcase
      dsimp only [θ]; rw [min_eq_right hgt.le]; refine (min_le_right _ _).trans ?_
      have hη_gt : 5 * K ^ 2 < η := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hgt
        nlinarith [sq_pos_of_pos hKpos]
      rw [show (1 / (2 * K ^ 2)) * η - 5 * K ^ 4 * (1 / (2 * K ^ 2)) ^ 2 =
          (2 * η - 5 * K ^ 2) / (4 * K ^ 2) by field_simp [hKpos.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hindepY : iIndepFun Y μ :=
    hindep.comp (fun i x => x ^ 2 - ∫ y, X i y ^ 2 ∂μ) (fun _ => by fun_prop)
  have hmeasY : ∀ i, AEMeasurable (Y i) μ := fun i =>
    ((hsub i).aemeasurable.pow_const 2).sub_const _
  have hupper := measureReal_signed_sum_sq_ge_le hθ_nn hindepY hmeasY
    (fun i => ((hsub i).mgf_sq_sub_integral_le hθ_abs).1)
    (fun i => ((hsub i).mgf_sq_sub_integral_le hθ_abs).2) hquad
  have hlower := measureReal_signed_sum_sq_ge_le hθ_nn
    (show iIndepFun Y' μ from hindepY.comp (fun _ x => -x) (fun _ => by fun_prop))
    (fun i => (hmeasY i).neg)
    (fun i => (((hsub i).mgf_sq_sub_integral_le hnegθ_abs).1).congr
      (Filter.Eventually.of_forall fun ω => by simp only [Y', Y, mul_neg, neg_mul]))
    (fun i => by
      change mgf (-Y i) μ θ ≤ _
      rw [ProbabilityTheory.mgf_neg]
      have h0 := ((hsub i).mgf_sq_sub_integral_le hnegθ_abs).2
      simpa only [neg_sq] using h0) hquad
  have hsub_union : {ω | η * Fintype.card ι ≤ |∑ i : ι, (X i ω ^ 2 - ∫ y, X i y ^ 2 ∂μ)|} ⊆
      {ω | η * Fintype.card ι ≤ (∑ i : ι, Y i) ω} ∪
        {ω | η * Fintype.card ι ≤ (∑ i : ι, Y' i) ω} := by
    intro ω hω
    change η * Fintype.card ι ≤ |∑ i : ι, Y i ω| at hω
    simpa only [Set.mem_union, Set.mem_ofPred_eq, Y', Finset.sum_apply,
      Finset.sum_neg_distrib] using le_abs.mp hω
  exact (measureReal_mono hsub_union (measure_lt_top _ _).ne).trans
    ((measureReal_union_le _ _).trans (by linarith))

end SubgaussianPsi2

/-! ### Random vectors, second-moment matrices, and independent coordinates -/

section SubgaussianVec

/-- Predicate asserting that `X : Ω → n → ℝ` has symmetric second-moment matrix `cov`, i.e.,
`covᵀ = cov` and `𝔼[(u ⬝ᵥ X)^2] = u ⬝ᵥ (cov *ᵥ u)` for every `u : n → ℝ`. -/
structure HasSecondMomentMatrix {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    (X : Ω → n → ℝ) (μ : Measure Ω) (cov : Matrix n n ℝ) : Prop where
  aemeasurable : ∀ i : n, AEMeasurable (fun ω => X ω i) μ
  integrable_sq : ∀ i : n, Integrable (fun ω => X ω i ^ 2) μ
  symm : covᵀ = cov
  quad_eq : ∀ u : n → ℝ, ∫ ω, (u ⬝ᵥ X ω) ^ 2 ∂μ = u ⬝ᵥ (cov *ᵥ u)

lemma HasSecondMomentMatrix.posSemidef {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {X : Ω → n → ℝ} {μ : Measure Ω} {cov : Matrix n n ℝ}
    (hX : HasSecondMomentMatrix X μ cov) : cov.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hX.symm,
      fun u => ?_⟩
  simpa only [star_trivial, ← hX.quad_eq u] using integral_nonneg fun ω => sq_nonneg (u ⬝ᵥ X ω)

/-- Isotropic random vector ([Vershynin2012], Definition 5.19): `cov = 1`. -/
abbrev IsIsotropicVec {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (X : Ω → n → ℝ) (μ : Measure Ω) : Prop :=
  HasSecondMomentMatrix X μ 1

/-- Sub-Gaussian random vector at scale `K > 0` ([Vershynin2012], Definition 5.22, in the
Lemma 5.5(3) `𝔼[exp (((u ⬝ᵥ X) / K) ^ 2)] ≤ e` normalization): every unit direction `u ⬝ᵥ u = 1`
gives `HasSubgaussianPsi2 (fun ω => u ⬝ᵥ X ω) K μ`. -/
def HasSubgaussianVecPsi2 {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    (X : Ω → n → ℝ) (K : ℝ) (μ : Measure Ω) : Prop :=
  0 < K ∧ ∀ u : n → ℝ, u ⬝ᵥ u = 1 → HasSubgaussianPsi2 (fun ω => u ⬝ᵥ X ω) K μ

lemma HasSubgaussianVecPsi2.mono {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {X : Ω → n → ℝ} {K K' : ℝ} {μ : Measure Ω}
    (hX : HasSubgaussianVecPsi2 X K μ) (hK : K ≤ K') :
    HasSubgaussianVecPsi2 X K' μ :=
  ⟨lt_of_lt_of_le hX.1 hK, fun u hu => (hX.2 u hu).mono hK⟩

lemma HasSubgaussianVecPsi2.dotProduct_of_norm_eq {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {X : Ω → n → ℝ} {K : ℝ} {μ : Measure Ω} (hX : HasSubgaussianVecPsi2 X K μ)
    {u : EuclideanSpace ℝ n} (hu : ‖u‖ = 1) :
    HasSubgaussianPsi2 (fun ω => u.ofLp ⬝ᵥ X ω) K μ := by
  refine hX.2 u.ofLp ?_
  have h1 : ‖u‖ ^ 2 = 1 := by simp only [hu, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq] at h1
  simpa only [dotProduct, sq] using h1

/-- Independent centered unit-variance coordinates form an isotropic random vector
([Vershynin2012], Example 5.21(3)). First-moment integrability is derived from `hmeas`, `hint2`,
and `hindep.isProbabilityMeasure`. -/
theorem isIsotropicVec_of_iIndepFun_coords {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] {μ : Measure Ω} {X : Ω → n → ℝ}
    (hindep : iIndepFun (fun i ω => X ω i) μ)
    (hmeas : ∀ i : n, AEMeasurable (fun ω => X ω i) μ)
    (hint2 : ∀ i : n, Integrable (fun ω => X ω i ^ 2) μ)
    (hmean : ∀ i : n, ∫ ω, X ω i ∂μ = 0)
    (hvar : ∀ i : n, ∫ ω, X ω i ^ 2 ∂μ = 1) :
    IsIsotropicVec X μ := by
  have := hindep.isProbabilityMeasure
  have hint1 : ∀ i : n, Integrable (fun ω => X ω i) μ := fun i =>
    ((memLp_two_iff_integrable_sq (hmeas i).aestronglyMeasurable).2 (hint2 i)).integrable one_le_two
  refine ⟨hmeas, hint2, Matrix.transpose_one, fun u => ?_⟩
  simp only [Matrix.one_mulVec, dotProduct]
  have hint_prod : ∀ i j : n, Integrable (fun ω => X ω i * X ω j) μ := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simpa only [sq] using hint2 i
    · exact (hindep.indepFun hij).integrable_mul (hint1 i) (hint1 j)
  have hexp : (fun ω => (∑ i : n, u i * X ω i) ^ 2) =
      fun ω => ∑ i : n, ∑ j : n, (u i * u j) * (X ω i * X ω j) := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (hint_prod i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint_prod i j).const_mul _]
  have hsingle : ∀ j : n, ∫ ω, (u i * u j) * (X ω i * X ω j) ∂μ =
      if i = j then u i * u i else 0 := by
    intro j
    rw [integral_const_mul]
    rcases eq_or_ne i j with rfl | hij
    · simp only [ite_true]
      simp_rw [← sq]
      rw [hvar i, mul_one]
    · rw [ite_eq_right_iff.mpr fun h => (hij h).elim]
      change (u i * u j) * ∫ ω, ((fun ω => X ω i) * (fun ω => X ω j)) ω ∂μ = 0
      rw [(hindep.indepFun hij).integral_mul_eq_mul_integral
        (hint1 i).aestronglyMeasurable (hint1 j).aestronglyMeasurable,
        hmean i, hmean j, mul_zero, mul_zero]
  simp_rw [hsingle, Finset.sum_ite_eq]
  rw [ite_eq_left_iff.mpr fun h => (h (Finset.mem_univ i)).elim]

/-- A random vector with independent centered $\psi_2$ sub-Gaussian coordinates at scale `K` is
a $\psi_2$ sub-Gaussian random vector at scale `10 * K` (wrt the Lemma 5.5(3) `exp((·/K)^2) ≤ e`
normalization; [Vershynin2012], Lemma 5.24). -/
theorem hasSubgaussianVecPsi2_of_iIndepFun_coords {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {μ : Measure Ω} {X : Ω → n → ℝ} {K : ℝ}
    (hK : 0 < K)
    (hindep : iIndepFun (fun i ω => X ω i) μ)
    (hsub : ∀ i : n, HasSubgaussianPsi2 (fun ω => X ω i) K μ)
    (hmean : ∀ i : n, ∫ ω, X ω i ∂μ = 0) :
    HasSubgaussianVecPsi2 X (10 * K) μ := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  refine ⟨mul_pos (by norm_num) hK, fun u hu => ?_⟩
  let c₀ : ℝ≥0 := Real.toNNReal (12 * K ^ 2)
  let c : n → ℝ≥0 := fun i => Real.toNNReal (u i ^ 2) * c₀
  have h12 : (c₀ : ℝ) = 12 * K ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hcoord : ∀ i : n, HasSubgaussianMGF (fun ω => u i * X ω i) (c i) μ := fun i => by
    have h := ((hsub i).hasSubgaussianMGF_of_integral_eq_zero (hmean i)).const_mul (u i)
    convert h using 2
    apply NNReal.eq
    change (c i : ℝ) = u i ^ 2 * (c₀ : ℝ)
    simp only [c, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
  have hindep_u : iIndepFun (fun i ω => u i * X ω i) μ :=
    hindep.comp (fun i x => u i * x) (fun _ => by fun_prop)
  have hsum := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hindep_u
    (s := Finset.univ) fun i _ => hcoord i
  have hcsum : ((∑ i ∈ (Finset.univ : Finset n), c i : ℝ≥0) : ℝ) = 12 * K ^ 2 := by
    have hudot : ∑ i : n, u i ^ 2 = 1 := by simpa only [dotProduct, sq] using hu
    calc
      ((∑ i ∈ (Finset.univ : Finset n), c i : ℝ≥0) : ℝ) = ∑ i : n, u i ^ 2 * (12 * K ^ 2) := by
        simp only [c, NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), h12]
      _ = (∑ i : n, u i ^ 2) * (12 * K ^ 2) := (Finset.sum_mul _ _ _).symm
      _ = 12 * K ^ 2 := by rw [hudot, one_mul]
  have hK10 : 0 < 10 * K := mul_pos (by norm_num) hK
  have hKc : 8 * ((∑ i ∈ (Finset.univ : Finset n), c i : ℝ≥0) : ℝ) ≤ (10 * K) ^ 2 := by
    rw [hcsum]; nlinarith [sq_nonneg K]
  simpa only [dotProduct] using hasSubgaussianPsi2_of_hasSubgaussianMGF hsum hK10 hKc

end SubgaussianVec

end Cslib.ForMathlib.Probability
