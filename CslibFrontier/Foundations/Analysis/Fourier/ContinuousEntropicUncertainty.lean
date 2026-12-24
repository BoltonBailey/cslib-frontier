/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.BabenkoBeckner
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Białynicki-Birula–Mycielski Entropic Uncertainty Inequality

This module formalizes the 1D and `n`-dimensional continuous entropic uncertainty inequalities of
Białynicki-Birula and Mycielski ([BBM1975], normalized Eq. `(1)` via Eqs. `(2)`–`(4)`; cf.
[BialynickiBirulaRudnicki2010], §3.3 normalized 1D Eq. `(89)` under Eq. `(90)`, `α, β → 1` in
Eqs. `(87)`–`(88)`), derived by differentiating the sharp Babenko–Beckner Hausdorff–Young
inequality (`eLpNorm_fourier_le_beckner` / `eLpNorm_becknerFourierNDCLM_le`) at `p = 2⁻` via
dominated convergence.

Under Mathlib's unitary Fourier normalization `𝓕 f ξ = ∫ x, 𝐞 (-⟪x, ξ⟫) • f x` (versus the
`(2π)^{-n/2} ∫ exp (-i k·r) Ψ(r)` convention in [BBM1975]), the sharp uncertainty lower bound is
`n * Real.log (Real.exp 1 / 2)` instead of `n * (1 + Real.log Real.pi)`.

## Main definitions

* `Cslib.ForMathlib.Analysis.Fourier.diffEntropy`: differential (continuous Shannon) entropy
  `∫ x, Real.negMulLog (ρ x) ∂μ` in nats.

## Main results

* `Cslib.ForMathlib.Analysis.Fourier.hasDerivAt_becknerConst_two`: derivative of the sharp
  Babenko–Beckner constant at `p = 2`.
* `Cslib.ForMathlib.Analysis.Fourier.hasDerivWithinAt_integral_norm_rpow_two_left`: rigorous
  one-sided left derivative of `∫ ‖f‖^p` at `p = 2` under `L² ∩ L^{p₀}` and entropy
  integrability hypotheses.
* `Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourier_ge_of_memLp` and
  `diffEntropy_add_fourier_ge_of_memLp_fourier`: `n`-D Białynicki-Birula–Mycielski inequality on
  any finite-dimensional real inner product space `V` for `L²` functions belonging (either in
  position or in momentum/frequency) to `L^{p₀}` for some `1 < p₀ < 2`.
* `Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourier_euclidean_ge_of_memLp` and
  `diffEntropy_add_fourier_real_ge_of_memLp`: `EuclideanSpace ℝ (Fin n)` and 1D `ℝ`
  specializations.
* `Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourierIntegral_ge` and
  `diffEntropy_add_fourier_schwartz_ge`: specializations for `L¹ ∩ L²` Fourier integrals and
  Schwartz functions.

## References

* Iwo Białynicki-Birula and Jerzy Mycielski, *Uncertainty Relations for Information Entropy in
  Wave Mechanics*, Comm. Math. Phys. 44, pp. 129–132, 1975 (`[BBM1975]`).
* Iwo Białynicki-Birula and Łukasz Rudnicki, *Entropic Uncertainty Relations in Quantum Physics*,
  arXiv:1001.4668v2, 2011 (`[BialynickiBirulaRudnicki2010]`).
-/

open MeasureTheory Filter Complex
open scoped Topology FourierTransform NNReal ENNReal SchwartzMap

namespace Cslib.ForMathlib.Analysis.Fourier

public section

section DifferentialEntropy

/-- Differential (continuous Shannon) entropy `h(ρ) = -∫ ρ(x) log ρ(x) dμ(x)` in nats,
defined via Mathlib's `Real.negMulLog`. -/
@[expose] noncomputable def diffEntropy {V : Type*} [MeasurableSpace V]
    (μ : Measure V := by volume_tac) (ρ : V → ℝ) : ℝ :=
  ∫ x, Real.negMulLog (ρ x) ∂μ

/-- Almost everywhere equal densities have the same differential entropy. -/
theorem diffEntropy_congr_ae {V : Type*} [MeasurableSpace V] {μ : Measure V} {ρ₁ ρ₂ : V → ℝ}
    (h : ρ₁ =ᵐ[μ] ρ₂) : diffEntropy μ ρ₁ = diffEntropy μ ρ₂ :=
  integral_congr_ae (h.mono fun _ hx => by simp only [hx])

/-- Differential entropy is invariant under measure-preserving measurable embeddings. -/
theorem diffEntropy_comp_measurePreserving {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    {μ : Measure V} {ν : Measure W} {φ : V → W} (hφ : MeasurePreserving φ μ ν)
    (hφ_emb : MeasurableEmbedding φ) (ρ : W → ℝ) :
    diffEntropy μ (ρ ∘ φ) = diffEntropy ν ρ :=
  hφ.integral_comp hφ_emb (fun y => Real.negMulLog (ρ y))

/-- Scaling law for differential entropy: `h(c * ρ) = c * h(ρ) + negMulLog c * ∫ ρ`. -/
theorem diffEntropy_const_mul {V : Type*} [MeasurableSpace V] {μ : Measure V} {ρ : V → ℝ}
    (hρ : Integrable ρ μ) (h_ent : Integrable (fun x => Real.negMulLog (ρ x)) μ) (c : ℝ) :
    diffEntropy μ (fun x => c * ρ x) =
      c * diffEntropy μ ρ + Real.negMulLog c * ∫ x, ρ x ∂μ := by
  have h_eq : (fun x => Real.negMulLog (c * ρ x)) =
      fun x => c * Real.negMulLog (ρ x) + Real.negMulLog c * ρ x := by
    ext x
    rw [Real.negMulLog_mul, add_comm, mul_comm (ρ x)]
  rw [diffEntropy, h_eq, integral_add (h_ent.const_mul c) (hρ.const_mul (Real.negMulLog c)),
    integral_const_mul, integral_const_mul]
  rfl

end DifferentialEntropy

section BecknerConstDeriv

private lemma becknerConst_eq_exp_of_one_lt {p : ℝ} (hp1 : 1 < p) :
    becknerConst p =
      Real.exp (((2 - p) * Real.log p + (p - 1) * Real.log (p - 1)) / (2 * p)) := by
  have hp0 : 0 < p := by linarith
  have hp_sub : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp_sub
  have hpq : Real.HolderConjugate p q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  rw [becknerConst_eq hpq, Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hq0, ← Real.exp_sub,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  have hlog_q : Real.log q = Real.log p - Real.log (p - 1) := Real.log_div hp0.ne' hp_sub.ne'
  rw [hlog_q]
  dsimp only [q]
  field_simp [hp0.ne', hp_sub.ne']
  ring

/-- Derivative of the 1D Babenko–Beckner constant `becknerConst` at `p = 2`:
`(d/dp)|_{p=2} becknerConst p = Real.log (Real.exp 1 / 2) / 4`. -/
theorem hasDerivAt_becknerConst_two :
    HasDerivAt becknerConst (Real.log (Real.exp 1 / 2) / 4) 2 := by
  let g : ℝ → ℝ := fun p => (2 - p) * Real.log p + (p - 1) * Real.log (p - 1)
  have hg_deriv : HasDerivAt g (1 - Real.log 2) 2 := by
    have h1 : HasDerivAt (fun p : ℝ => (2 - p) * Real.log p)
        ((-1) * Real.log 2 + (2 - 2) * (2 : ℝ)⁻¹) 2 := by
      simpa using ((hasDerivAt_id (2 : ℝ)).const_sub (2 : ℝ)).fun_mul
        (Real.hasDerivAt_log (by norm_num))
    have h2 : HasDerivAt (fun p : ℝ => (p - 1) * Real.log (p - 1))
        (1 * Real.log (2 - 1) + (2 - 1) * (((2 - 1 : ℝ)⁻¹) * 1)) 2 := by
      refine ((hasDerivAt_id (2 : ℝ)).sub_const (1 : ℝ)).fun_mul ?_
      exact (Real.hasDerivAt_log (by norm_num : (2 - 1 : ℝ) ≠ 0)).comp (2 : ℝ)
        ((hasDerivAt_id (2 : ℝ)).sub_const (1 : ℝ))
    convert h1.fun_add h2 using 1
    norm_num
    ring
  have hdiv : HasDerivAt (fun p : ℝ => g p / (2 * p))
      (((1 - Real.log 2) * (2 * 2) - g 2 * 2) / (2 * 2) ^ 2) 2 := by
    have hden : HasDerivAt (fun p : ℝ => 2 * p) 2 2 := by
      simpa using (hasDerivAt_id (2 : ℝ)).const_mul 2
    exact hg_deriv.fun_div hden (by norm_num)
  have hg2 : g 2 = 0 := by simp only [g]; norm_num
  have hexp : HasDerivAt (fun p : ℝ => Real.exp (g p / (2 * p)))
      (Real.log (Real.exp 1 / 2) / 4) 2 := by
    have hval : Real.exp (g 2 / (2 * 2)) = 1 := by simp [hg2]
    have hd : Real.exp (g 2 / (2 * 2)) *
        (((1 - Real.log 2) * (2 * 2) - g 2 * 2) / (2 * 2) ^ 2) =
        Real.log (Real.exp 1 / 2) / 4 := by
      rw [hval, hg2, Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
      ring
    exact hd ▸ hdiv.exp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)] with p hp
  exact becknerConst_eq_exp_of_one_lt hp

/-- Derivative of `p ↦ (becknerConst p) ^ n` at `p = 2`:
`(d/dp)|_{p=2} (becknerConst p)^n = n * Real.log (Real.exp 1 / 2) / 4`. -/
private theorem hasDerivAt_becknerConst_pow_two (n : ℕ) :
    HasDerivAt (fun p : ℝ => becknerConst p ^ n)
      ((n : ℝ) * Real.log (Real.exp 1 / 2) / 4) 2 := by
  convert hasDerivAt_becknerConst_two.pow n using 1
  rw [becknerConst_two, one_pow, mul_one]
  ring

end BecknerConstDeriv

section NormRpowDerivative

private lemma integrable_norm_rpow_of_memLp {V F : Type*} [MeasurableSpace V] {μ : Measure V}
    [NormedAddCommGroup F] {f : V → F} {a : ℝ} (ha : 0 < a) (hf : MemLp f (ENNReal.ofReal a) μ) :
    Integrable (fun x => ‖f x‖ ^ a) μ := by
  simpa only [ENNReal.toReal_ofReal ha.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top

private lemma memLp_of_memLp_le_of_le {V F : Type*} [MeasurableSpace V] {μ : Measure V}
    [NormedAddCommGroup F] {f : V → F} {a b p : ℝ} (ha : 0 < a) (hap : a ≤ p) (hpb : p ≤ b)
    (hfa : MemLp f (ENNReal.ofReal a) μ) (hfb : MemLp f (ENNReal.ofReal b) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := lt_of_lt_of_le ha hap
  have hp_int : Integrable (fun x => ‖f x‖ ^ p) μ := by
    refine ((integrable_norm_rpow_of_memLp ha hfa).add
      (integrable_norm_rpow_of_memLp (lt_of_lt_of_le hp0 hpb) hfb)).mono'
      ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable hfa.aestronglyMeasurable.norm)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases le_or_gt ‖f x‖ 1 with hx | hx
    · exact le_add_of_le_of_nonneg
        (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hx ha.le hap)
        (Real.rpow_nonneg (norm_nonneg _) _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_le_rpow_of_exponent_le hx.le hpb)
  rw [← integrable_norm_rpow_iff hfa.aestronglyMeasurable (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  exact hp_int

private lemma interval_mem_nhds_two {c : ℝ} (hc2 : c ≠ 2) :
    (if c < 2 then Set.Ico c 2 else Set.Ioc 2 c) ∈
      𝓝[if c < 2 then Set.Iio 2 else Set.Ioi 2] 2 := by
  split_ifs with h
  · exact Ico_mem_nhdsLT h
  · exact Ioc_mem_nhdsGT (lt_of_le_of_ne (not_lt.1 h) hc2.symm)

private lemma pos_of_mem_interval {c p : ℝ} (hc : 0 < c)
    (hp : p ∈ if c < 2 then Set.Ico c 2 else Set.Ioc 2 c) : 0 < p := by
  split_ifs at hp
  · exact lt_of_lt_of_le hc hp.1
  · exact lt_trans (by norm_num) hp.1

private lemma hasDerivAt_rpow_two {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun p : ℝ => r ^ p) (-(1 / 2) * Real.negMulLog (r ^ 2)) 2 := by
  refine ((hasDerivAt_id (2 : ℝ)).const_rpow hr).congr_deriv ?_
  rw [id_eq, Real.negMulLog, Real.rpow_two, Real.log_pow]
  push_cast
  ring

private lemma abs_slope_rpow_two_le {r c p : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hc2 : c ≠ 2)
    (hp : p ∈ if c < 2 then Set.Ico c 2 else Set.Ioc 2 c) :
    |slope (fun q : ℝ => r ^ q) 2 p| ≤
      (r ^ c + r ^ (2 : ℝ)) / |c - 2| + (1 / 2) * |Real.negMulLog (r ^ 2)| := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [slope_def_field, Real.zero_rpow (pos_of_mem_interval hc hp).ne', Real.rpow_two,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_div, abs_zero]
    positivity
  have hconv := convexOn_rpow_left hr_pos
  have hd := hasDerivAt_rpow_two hr_pos
  have hsc : |slope (fun q : ℝ => r ^ q) 2 c| ≤ (r ^ c + r ^ (2 : ℝ)) / |c - 2| := by
    rw [slope_def_field, abs_div]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans_eq ?_) (abs_nonneg _)
    simp [Real.rpow_nonneg hr_pos.le]
  have hbd : |-(1 / 2) * Real.negMulLog (r ^ 2)| = (1 / 2) * |Real.negMulLog (r ^ 2)| := by
    simp [abs_mul]
  have hmid : ∀ {a b x : ℝ}, a ≤ x → x ≤ b → |x| ≤ |a| + |b| := fun {a b _} hax hxb =>
    abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b], by linarith [le_abs_self b, abs_nonneg a]⟩
  split_ifs at hp with h
  · have h1 := hconv.secant_mono trivial trivial trivial h.ne hp.2.ne hp.1
    have h2 := hconv.slope_le_of_hasDerivAt trivial trivial hp.2 hd
    rw [← slope_def_field, ← slope_def_field] at h1
    rw [slope_comm] at h2
    exact (hmid h1 h2).trans (by linarith)
  · have h1 := hconv.le_slope_of_hasDerivAt trivial trivial hp.1 hd
    have h2 := hconv.secant_mono trivial trivial trivial hp.1.ne' hc2 hp.2
    rw [← slope_def_field, ← slope_def_field] at h2
    exact (hmid h1 h2).trans (by linarith)

private lemma memLp_of_mem_interval {V F : Type*} [MeasurableSpace V] {μ : Measure V}
    [NormedAddCommGroup F] {f : V → F} {c p : ℝ} (hc : 0 < c) (hf₂ : MemLp f 2 μ)
    (hfc : MemLp f (ENNReal.ofReal c) μ)
    (hp : p ∈ (if c < 2 then Set.Ico c 2 else Set.Ioc 2 c)) :
    MemLp f (ENNReal.ofReal p) μ := by
  split_ifs at hp with h
  · exact memLp_of_memLp_le_of_le hc hp.1 hp.2.le hfc
      (by simpa only [ENNReal.ofReal_ofNat] using hf₂)
  · exact memLp_of_memLp_le_of_le (by norm_num) hp.1.le hp.2
      (by simpa only [ENNReal.ofReal_ofNat] using hf₂) hfc

private lemma hasDerivWithinAt_integral_norm_rpow_two_aux {V F : Type*} [MeasurableSpace V]
    {μ : Measure V} [NormedAddCommGroup F] {f : V → F} {c : ℝ} (hc : 0 < c) (hc2 : c ≠ 2)
    (hf₂ : MemLp f 2 μ) (hfc : MemLp f (ENNReal.ofReal c) μ)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖f x‖ ^ 2)) μ) :
    HasDerivWithinAt (fun p : ℝ => ∫ x, ‖f x‖ ^ p ∂μ)
      (-(1 / 2) * diffEntropy μ (fun x => ‖f x‖ ^ 2))
      (if c < 2 then Set.Iio 2 else Set.Ioi 2) 2 := by
  let s : Set ℝ := if c < 2 then Set.Iio 2 else Set.Ioi 2
  have hs2 : (2 : ℝ) ∉ s := by
    dsimp only [s]
    split_ifs <;> simp
  rw [hasDerivWithinAt_iff_tendsto_slope' hs2, diffEntropy, ← integral_const_mul]
  have hI_mem := interval_mem_nhds_two hc2
  have hf2_int : Integrable (fun x => ‖f x‖ ^ (2 : ℝ)) μ :=
    integrable_norm_rpow_of_memLp (a := 2) (by norm_num)
      (by simpa only [ENNReal.ofReal_ofNat] using hf₂)
  have h_slope_int : ∀ p ∈ if c < 2 then Set.Ico c 2 else Set.Ioc 2 c,
      Integrable (fun x => slope (fun q : ℝ => ‖f x‖ ^ q) 2 p) μ := by
    intro p hp
    have hfp := integrable_norm_rpow_of_memLp (pos_of_mem_interval hc hp)
      (memLp_of_mem_interval hc hf₂ hfc hp)
    simpa only [slope_def_field, Pi.sub_apply] using (hfp.sub hf2_int).div_const (p - 2)
  have h_bound : Integrable (fun x =>
      (‖f x‖ ^ c + ‖f x‖ ^ (2 : ℝ)) / |c - 2| + (1 / 2) * |Real.negMulLog (‖f x‖ ^ 2)|) μ :=
    (((integrable_norm_rpow_of_memLp hc hfc).add hf2_int).div_const _).add (hf_ent.norm.const_mul _)
  refine (tendsto_integral_filter_of_dominated_convergence (F := fun p x =>
      slope (fun q : ℝ => ‖f x‖ ^ q) 2 p) _ ?_ ?_ h_bound ?_).congr' ?_
  · exact eventually_of_mem hI_mem fun p hp => (h_slope_int p hp).aestronglyMeasurable
  · exact eventually_of_mem hI_mem fun p hp => Eventually.of_forall fun x =>
      (Real.norm_eq_abs _).trans_le (abs_slope_rpow_two_le (norm_nonneg _) hc hc2 hp)
  · refine Eventually.of_forall fun x => ?_
    rcases (norm_nonneg (f x)).eq_or_lt with hx | hx
    · refine tendsto_const_nhds.congr' (eventually_of_mem hI_mem fun p hp => ?_)
      simp [← hx, slope_def_field, Real.zero_rpow (pos_of_mem_interval hc hp).ne']
    · exact (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_rpow_two hx)).mono_left
        (nhdsWithin_mono 2 fun _ hy h => hs2 (h ▸ hy))
  · filter_upwards [hI_mem] with p hp
    have hfp := integrable_norm_rpow_of_memLp (pos_of_mem_interval hc hp)
      (memLp_of_mem_interval hc hf₂ hfc hp)
    simp only [slope_def_field, integral_div, integral_sub hfp hf2_int]

/-- Left derivative at `p = 2` of `p ↦ ∫ x, ‖f x‖ ^ p ∂μ` along `Set.Iio 2`. -/
theorem hasDerivWithinAt_integral_norm_rpow_two_left {V F : Type*} [MeasurableSpace V]
    {μ : Measure V} [NormedAddCommGroup F] {f : V → F} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀2 : p₀ < 2)
    (hf₂ : MemLp f 2 μ) (hfp₀ : MemLp f (ENNReal.ofReal p₀) μ)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖f x‖ ^ 2)) μ) :
    HasDerivWithinAt (fun p : ℝ => ∫ x, ‖f x‖ ^ p ∂μ)
      (-(1 / 2) * diffEntropy μ (fun x => ‖f x‖ ^ 2)) (Set.Iio 2) 2 := by
  simpa only [ite_eq_left hp₀2] using
    hasDerivWithinAt_integral_norm_rpow_two_aux hp₀ hp₀2.ne hf₂ hfp₀ hf_ent

private lemma hasDerivWithinAt_eLpNorm_toReal_two_aux {V F : Type*} [MeasurableSpace V]
    {μ : Measure V} [NormedAddCommGroup F] {f : V → F} {c : ℝ} (hc : 0 < c) (hc2 : c ≠ 2)
    (hf_norm : eLpNorm f 2 μ = 1) (hfc : MemLp f (ENNReal.ofReal c) μ)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖f x‖ ^ 2)) μ) :
    HasDerivWithinAt (fun p : ℝ => (eLpNorm f (ENNReal.ofReal p) μ).toReal)
      (-(1 / 4) * diffEntropy μ (fun x => ‖f x‖ ^ 2))
      (if c < 2 then Set.Iio 2 else Set.Ioi 2) 2 := by
  have hf₂ : MemLp f 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hf_norm ▸ ENNReal.one_lt_top)
  have hI2 : ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ = 1 := by
    have h2 := hf₂.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
    rw [hf_norm] at h2
    ennreal_to_real at h2
    have h_sq := congrArg (fun t : ℝ => t ^ (2 : ℝ)) h2.symm
    rw [Real.one_rpow, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)] at h_sq
    norm_num at h_sq
    simpa only [Real.rpow_two] using h_sq
  have hI_deriv := hasDerivWithinAt_integral_norm_rpow_two_aux hc hc2 hf₂ hfc hf_ent
  have hinv_deriv : HasDerivWithinAt (fun p : ℝ => (1 : ℝ) / p) (-(1 / 4))
      (if c < 2 then Set.Iio 2 else Set.Ioi 2) 2 := by
    have h1 : HasDerivAt (fun p : ℝ => (1 : ℝ) / p) (-1 / (2 : ℝ) ^ 2) 2 := by
      simpa only [one_div, neg_div] using hasDerivAt_inv (by norm_num : (2 : ℝ) ≠ 0)
    convert h1.hasDerivWithinAt using 1
    ring
  have hrpow : HasDerivWithinAt (fun p : ℝ => (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p))
      (-(1 / 4) * diffEntropy μ (fun x => ‖f x‖ ^ 2))
      (if c < 2 then Set.Iio 2 else Set.Ioi 2) 2 := by
    convert hI_deriv.rpow hinv_deriv (hI2 ▸ zero_lt_one) using 1
    rw [hI2, Real.log_one, mul_zero, add_zero, Real.one_rpow, mul_one]
    ring
  refine hrpow.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [interval_mem_nhds_two hc2] with p hp
    have hp0 := pos_of_mem_interval hc hp
    have hfp := memLp_of_mem_interval hc hf₂ hfc hp
    rw [hfp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top]
    ennreal_to_real
    rw [one_div]
  · rw [ENNReal.ofReal_ofNat, hf_norm, ENNReal.toReal_one, hI2, Real.one_rpow]

/-- Left derivative at `p = 2` of `p ↦ (eLpNorm f (ENNReal.ofReal p) μ).toReal` along `Set.Iio 2`
for an `L²`-normalized function `f` in `L^{p₀}` (`0 < p₀ < 2`). -/
private theorem hasDerivWithinAt_eLpNorm_toReal_two_left {V F : Type*} [MeasurableSpace V]
    {μ : Measure V} [NormedAddCommGroup F] {f : V → F} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀2 : p₀ < 2)
    (hf_norm : eLpNorm f 2 μ = 1) (hfp₀ : MemLp f (ENNReal.ofReal p₀) μ)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖f x‖ ^ 2)) μ) :
    HasDerivWithinAt (fun p : ℝ => (eLpNorm f (ENNReal.ofReal p) μ).toReal)
      (-(1 / 4) * diffEntropy μ (fun x => ‖f x‖ ^ 2)) (Set.Iio 2) 2 := by
  simpa only [ite_eq_left hp₀2] using
    hasDerivWithinAt_eLpNorm_toReal_two_aux hp₀ hp₀2.ne hf_norm hfp₀ hf_ent

/-- Left derivative at `p = 2` of the conjugate `L^q` norm `p ↦ ‖g‖_{p / (p - 1)}` along
`Set.Iio 2` for an `L²`-normalized function `g` in `L^{q₀}` (`2 < q₀`). -/
private theorem hasDerivWithinAt_eLpNorm_conj_toReal_two_left {V F : Type*} [MeasurableSpace V]
    {μ : Measure V} [NormedAddCommGroup F] {g : V → F} {q₀ : ℝ} (hq₀ : 2 < q₀)
    (hg_norm : eLpNorm g 2 μ = 1) (hgq₀ : MemLp g (ENNReal.ofReal q₀) μ)
    (hg_ent : Integrable (fun ξ => Real.negMulLog (‖g ξ‖ ^ 2)) μ) :
    HasDerivWithinAt (fun p : ℝ => (eLpNorm g (ENNReal.ofReal (p / (p - 1))) μ).toReal)
      ((1 / 4) * diffEntropy μ (fun ξ => ‖g ξ‖ ^ 2)) (Set.Iio 2) 2 := by
  have hg_right : HasDerivWithinAt (fun q : ℝ => (eLpNorm g (ENNReal.ofReal q) μ).toReal)
      (-(1 / 4) * diffEntropy μ (fun ξ => ‖g ξ‖ ^ 2)) (Set.Ioi 2) 2 := by
    simpa only [ite_eq_right (not_lt.2 hq₀.le)] using
      hasDerivWithinAt_eLpNorm_toReal_two_aux (by linarith) hq₀.ne' hg_norm hgq₀ hg_ent
  have hq_deriv : HasDerivAt (fun p : ℝ => p / (p - 1)) (-1) 2 := by
    have hq : HasDerivAt (fun p : ℝ => p / (p - 1))
        ((1 * (2 - 1) - 2 * 1) / (2 - 1) ^ 2) 2 :=
      (hasDerivAt_id (2 : ℝ)).fun_div ((hasDerivAt_id (2 : ℝ)).sub_const (1 : ℝ)) (by norm_num)
    convert hq using 1
    norm_num
  have h2_eq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  have hg_right' : HasDerivWithinAt (fun q : ℝ => (eLpNorm g (ENNReal.ofReal q) μ).toReal)
      (-(1 / 4) * diffEntropy μ (fun ξ => ‖g ξ‖ ^ 2)) (Set.Ioi 2) (2 / (2 - 1)) := by
    rwa [h2_eq]
  have h_comp : HasDerivWithinAt (fun p : ℝ => (eLpNorm g (ENNReal.ofReal (p / (p - 1))) μ).toReal)
      ((-(1 / 4) * diffEntropy μ (fun ξ => ‖g ξ‖ ^ 2)) * (-1)) (Set.Ioo 1 2) 2 := by
    refine HasDerivWithinAt.comp (2 : ℝ) hg_right'
      (hq_deriv.hasDerivWithinAt.mono (Set.subset_univ _)) ?_
    intro p hp
    rw [Set.mem_Ioi, lt_div_iff₀ (sub_pos.2 hp.1)]
    linarith [hp.2]
  have h_mul : (-(1 / 4) * diffEntropy μ (fun ξ => ‖g ξ‖ ^ 2)) * (-1) =
      (1 / 4) * diffEntropy μ (fun ξ => ‖g ξ‖ ^ 2) := by ring
  rw [h_mul] at h_comp
  exact h_comp.mono_of_mem_nhdsWithin (Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2))

end NormRpowDerivative

section EntropicUncertainty

private lemma abs_negMulLog_sq_le {r : ℝ} (hr : 0 ≤ r) :
    |Real.negMulLog (r ^ 2)| ≤ 2 * r + r ^ 4 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  rcases le_or_gt r 1 with hr1 | hr1
  · have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith
    rw [abs_of_nonneg (Real.negMulLog_nonneg hr2_nn hr2_le), Real.negMulLog, Real.log_pow]
    push_cast
    have hlog : -Real.log r ≤ r⁻¹ := by
      rw [← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.2 hr_pos)).trans (by linarith)
    calc -(r ^ 2) * (2 * Real.log r) = 2 * r ^ 2 * (-Real.log r) := by ring
      _ ≤ 2 * r ^ 2 * r⁻¹ := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 2 * r := by field_simp [hr_pos.ne']
      _ ≤ 2 * r + r ^ 4 := le_add_of_nonneg_right (by positivity)
  · have hr2_gt : 1 < r ^ 2 := by nlinarith
    have hlog_pos : 0 < Real.log (r ^ 2) := Real.log_pos hr2_gt
    have hneg : Real.negMulLog (r ^ 2) ≤ 0 := by
      rw [Real.negMulLog]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg r)) hlog_pos.le
    rw [abs_of_nonpos hneg, Real.negMulLog]
    have hlog : Real.log (r ^ 2) ≤ r ^ 2 :=
      (Real.log_le_sub_one_of_pos (sq_pos_of_pos hr_pos)).trans (by linarith)
    calc -(-r ^ 2 * Real.log (r ^ 2)) = r ^ 2 * Real.log (r ^ 2) := by ring
      _ ≤ r ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left hlog (sq_nonneg r)
      _ = r ^ 4 := by ring
      _ ≤ 2 * r + r ^ 4 := le_add_of_nonneg_left (by positivity)

private lemma integrable_negMulLog_norm_sq_of_memLp_one_four {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {f : V → ℂ} (hf1 : Integrable f μ) (hf4 : MemLp f 4 μ) :
    Integrable (fun x => Real.negMulLog (‖f x‖ ^ 2)) μ := by
  have hf4_int : Integrable (fun x => ‖f x‖ ^ 4) μ := by
    simpa only [ENNReal.toReal_ofNat, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] using hf4.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  refine ((hf1.norm.const_mul 2).add hf4_int).mono'
    (Real.continuous_negMulLog.comp_aestronglyMeasurable
      (hf1.aestronglyMeasurable.norm.pow 2))
    (Eventually.of_forall fun x => ?_)
  exact abs_negMulLog_sq_le (norm_nonneg _)

private lemma fourier_compMeasurePreserving_neg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (h : Lp ℂ 2 (volume : Measure V)) :
    𝓕 (MeasureTheory.Lp.compMeasurePreserving ⇑(LinearIsometryEquiv.neg ℝ (E := V))
      (LinearIsometryEquiv.neg ℝ (E := V)).measurePreserving h) = 𝓕⁻ h := by
  let R : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.neg ℝ
  let L₁ : Lp ℂ 2 (volume : Measure V) → Lp ℂ 2 (volume : Measure V) :=
    fun f => 𝓕 (MeasureTheory.Lp.compMeasurePreserving R R.measurePreserving f)
  let L₂ : Lp ℂ 2 (volume : Measure V) → Lp ℂ 2 (volume : Measure V) := fun f => 𝓕⁻ f
  have hL₁ : Continuous L₁ := by
    refine (Lp.fourierTransformₗᵢ V ℂ).continuous.comp ?_
    exact (Lp.isometry_compMeasurePreserving (E := ℂ) (p := 2) R.measurePreserving).continuous
  have hL₂ : Continuous L₂ := (Lp.fourierTransformₗᵢ V ℂ).symm.continuous
  have h_eq : L₁ = L₂ :=
    (SchwartzMap.denseRange_toLpCLM (p := 2) (E := V) (F := ℂ)
      ENNReal.ofNat_ne_top).equalizer hL₁ hL₂ (funext fun ψ => by
      dsimp only [L₁, L₂, Function.comp_apply]
      have h_toLp : (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure V)) ψ = ψ.toLp 2 volume := rfl
      let ψ' : 𝓢(V, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R ψ
      have h_cmp : MeasureTheory.Lp.compMeasurePreserving R
          R.measurePreserving (ψ.toLp 2 volume) = ψ'.toLp 2 volume := by
        apply Lp.ext
        have hψ_ae : (ψ.toLp 2 volume : V → ℂ) =ᵐ[volume] ψ :=
          SchwartzMap.coeFn_toLp ψ two_ne_zero volume
        filter_upwards [Lp.coeFn_compMeasurePreserving (ψ.toLp 2 volume) R.measurePreserving,
          SchwartzMap.coeFn_toLp ψ' two_ne_zero volume,
          R.measurePreserving.quasiMeasurePreserving.ae_eq_comp hψ_ae] with x hx1 hx2 hx_neg
        rw [hx1, hx2]
        exact hx_neg
      rw [h_toLp, h_cmp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourierInv_eq]
      congr 1
      ext ξ
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe]
      change 𝓕 (ψ ∘ R) ξ = 𝓕⁻ (ψ : V → ℂ) ξ
      rw [Real.fourier_comp_linearIsometry R ψ ξ, Real.fourierInv_eq_fourier_neg]
      rfl)
  exact congrFun h_eq h

private lemma eLpNorm_eq_one_of_lp_norm_eq_one {V : Type*} [MeasurableSpace V] {μ : Measure V}
    {f : Lp ℂ 2 μ} (hf : ‖f‖ = 1) : eLpNorm (f : V → ℂ) 2 μ = 1 := by
  have h_ne : eLpNorm (f : V → ℂ) 2 μ ≠ ⊤ := (Lp.memLp f).eLpNorm_lt_top.ne
  rw [← ENNReal.ofReal_toReal h_ne, ← Lp.norm_def, hf, ENNReal.ofReal_one]

private lemma fourier_conj_memLp_and_bound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f : Lp ℂ 2 (volume : Measure V)) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hfp : MemLp (f : V → ℂ) (ENNReal.ofReal p) volume) :
    MemLp ((𝓕 f : Lp ℂ 2 volume) : V → ℂ) (ENNReal.ofReal (p / (p - 1))) volume ∧
      (eLpNorm ((𝓕 f : Lp ℂ 2 volume) : V → ℂ) (ENNReal.ofReal (p / (p - 1))) volume).toReal ≤
        becknerConst p ^ Module.finrank ℝ V *
          (eLpNorm (f : V → ℂ) (ENNReal.ofReal p) volume).toReal := by
  set q : ℝ := p / (p - 1)
  have hpq : Real.HolderConjugate p q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div (sub_pos.2 hp1)]; linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq1.le⟩
  let fp : Lp ℂ (ENNReal.ofReal p) (volume : Measure V) := hfp.toLp (f : V → ℂ)
  have h_ae_in : (fp : V → ℂ) =ᵐ[volume] (f : V → ℂ) := hfp.coeFn_toLp
  have h_ae_out : (becknerFourierNDCLM V p q fp : V → ℂ) =ᵐ[volume]
      ((𝓕 f : Lp ℂ 2 volume) : V → ℂ) :=
    becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_two V hp2.le hpq f fp h_ae_in.symm
  refine ⟨(Lp.memLp (becknerFourierNDCLM V p q fp)).ae_eq h_ae_out, ?_⟩
  have h_ineq := eLpNorm_becknerFourierNDCLM_le V hp2.le hpq fp
  rw [eLpNorm_congr_ae h_ae_out, eLpNorm_congr_ae h_ae_in] at h_ineq
  have _ : eLpNorm (f : V → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ := hfp.eLpNorm_lt_top.ne
  have _ : 0 ≤ becknerConst p ^ Module.finrank ℝ V := pow_nonneg (becknerConst_pos hp1).le _
  ennreal_to_real using h_ineq

/-- **Continuous Białynicki-Birula–Mycielski entropic uncertainty inequality** on any
finite-dimensional real inner product space `V` for an `L²`-normalized wave function `f : Lp ℂ 2`
lying in `L^{p₀}(V)` for some `1 < p₀ < 2`, assuming integrable Shannon entropies.

With Mathlib's unitary Fourier transform `𝓕 f`, the lower bound is `n * log (e / 2)` where
`n = Module.finrank ℝ V`. -/
theorem diffEntropy_add_fourier_ge_of_memLp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : Lp ℂ 2 (volume : Measure V)} (hf_norm : ‖f‖ = 1)
    {p₀ : ℝ} (hp₀1 : 1 < p₀) (hp₀2 : p₀ < 2)
    (hfp₀ : MemLp (f : V → ℂ) (ENNReal.ofReal p₀) volume)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖(f : V → ℂ) x‖ ^ 2)) volume)
    (hFf_ent : Integrable (fun ξ => Real.negMulLog (‖((𝓕 f : Lp ℂ 2 volume) : V → ℂ) ξ‖ ^ 2))
      volume) :
    (Module.finrank ℝ V : ℝ) * Real.log (Real.exp 1 / 2) ≤
      diffEntropy volume (fun x => ‖(f : V → ℂ) x‖ ^ 2) +
        diffEntropy volume (fun ξ => ‖((𝓕 f : Lp ℂ 2 volume) : V → ℂ) ξ‖ ^ 2) := by
  let n : ℕ := Module.finrank ℝ V
  let g : V → ℂ := ((𝓕 f : Lp ℂ 2 volume) : V → ℂ)
  have hf_eLp : eLpNorm (f : V → ℂ) 2 volume = 1 := eLpNorm_eq_one_of_lp_norm_eq_one hf_norm
  have hg_norm : ‖(𝓕 f : Lp ℂ 2 volume)‖ = 1 := by rw [Lp.norm_fourier_eq, hf_norm]
  have hg_eLp : eLpNorm g 2 volume = 1 := eLpNorm_eq_one_of_lp_norm_eq_one hg_norm
  have hg_q₀ : MemLp g (ENNReal.ofReal (p₀ / (p₀ - 1))) volume :=
    (fourier_conj_memLp_and_bound f hp₀1 hp₀2 hfp₀).1
  have hq₀2 : 2 < p₀ / (p₀ - 1) := by
    rw [lt_div_iff₀ (sub_pos.2 hp₀1)]; linarith
  let W : ℝ → ℝ := fun p =>
    becknerConst p ^ n * (eLpNorm (f : V → ℂ) (ENNReal.ofReal p) volume).toReal -
      (eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume).toReal
  have hW2 : W 2 = 0 := by
    dsimp only [W]
    rw [becknerConst_two, one_pow, one_mul, show (2 : ℝ) / (2 - 1) = 2 by norm_num,
      ENNReal.ofReal_ofNat, hf_eLp, hg_eLp, ENNReal.toReal_one, sub_self]
  have hW_nonneg : ∀ p ∈ Set.Ioo p₀ 2, 0 ≤ W p := by
    intro p hp
    have hfp : MemLp (f : V → ℂ) (ENNReal.ofReal p) volume :=
      memLp_of_memLp_le_of_le (by linarith) hp.1.le hp.2.le hfp₀
        (by simpa only [ENNReal.ofReal_ofNat] using Lp.memLp f)
    exact sub_nonneg.2 (fourier_conj_memLp_and_bound f (lt_trans hp₀1 hp.1) hp.2 hfp).2
  have hd_f := hasDerivWithinAt_eLpNorm_toReal_two_left (by linarith) hp₀2 hf_eLp hfp₀ hf_ent
  have hd_g := hasDerivWithinAt_eLpNorm_conj_toReal_two_left hq₀2 hg_eLp hg_q₀ hFf_ent
  have hd_k := (hasDerivAt_becknerConst_pow_two n).hasDerivWithinAt (s := Set.Iio 2)
  have hval_k : becknerConst 2 ^ n = 1 := by rw [becknerConst_two, one_pow]
  have hval_f : (eLpNorm (f : V → ℂ) (ENNReal.ofReal 2) volume).toReal = 1 := by
    rw [ENNReal.ofReal_ofNat, hf_eLp, ENNReal.toReal_one]
  have hd_prod : HasDerivWithinAt
      (fun p => becknerConst p ^ n * (eLpNorm (f : V → ℂ) (ENNReal.ofReal p) volume).toReal)
      ((n : ℝ) * Real.log (Real.exp 1 / 2) / 4 -
        (1 / 4) * diffEntropy volume (fun x => ‖(f : V → ℂ) x‖ ^ 2)) (Set.Iio 2) 2 := by
    convert hd_k.mul hd_f using 1
    rw [hval_k, hval_f]
    ring
  have hd_W : HasDerivWithinAt W
      ((n : ℝ) * Real.log (Real.exp 1 / 2) / 4 -
        (1 / 4) * (diffEntropy volume (fun x => ‖(f : V → ℂ) x‖ ^ 2) +
          diffEntropy volume (fun ξ => ‖g ξ‖ ^ 2))) (Set.Iio 2) 2 := by
    convert hd_prod.sub hd_g using 1
    ring
  have h_tendsto := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (2 : ℝ) ∉ Set.Iio 2)).1 hd_W
  have h_nonpos : ∀ᶠ p in 𝓝[Set.Iio 2] 2, slope W 2 p ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT hp₀2] with p hp
    rw [slope_def_field, hW2, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hW_nonneg p hp) (sub_nonpos.2 hp.2.le)
  have hd_le : (n : ℝ) * Real.log (Real.exp 1 / 2) / 4 -
      (1 / 4) * (diffEntropy volume (fun x => ‖(f : V → ℂ) x‖ ^ 2) +
        diffEntropy volume (fun ξ => ‖g ξ‖ ^ 2)) ≤ 0 :=
    le_of_tendsto h_tendsto h_nonpos
  linarith

private lemma lp_compNeg_compNeg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f : Lp ℂ 2 (volume : Measure V)) :
    MeasureTheory.Lp.compMeasurePreserving ⇑(LinearIsometryEquiv.neg ℝ (E := V))
      (LinearIsometryEquiv.neg ℝ (E := V)).measurePreserving
      (MeasureTheory.Lp.compMeasurePreserving ⇑(LinearIsometryEquiv.neg ℝ (E := V))
        (LinearIsometryEquiv.neg ℝ (E := V)).measurePreserving f) = f := by
  let R : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.neg ℝ
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving
    (MeasureTheory.Lp.compMeasurePreserving R R.measurePreserving f) R.measurePreserving
  have h2 := R.measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f R.measurePreserving)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]
  simp [R]

private lemma fourier_fourier_eq_compNeg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f : Lp ℂ 2 (volume : Measure V)) :
    𝓕 (𝓕 f) = MeasureTheory.Lp.compMeasurePreserving ⇑(LinearIsometryEquiv.neg ℝ (E := V))
      (LinearIsometryEquiv.neg ℝ (E := V)).measurePreserving f := by
  let R : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.neg ℝ
  let fneg := MeasureTheory.Lp.compMeasurePreserving R R.measurePreserving f
  have h_inv : 𝓕⁻ fneg = 𝓕 f := by
    rw [← fourier_compMeasurePreserving_neg fneg, lp_compNeg_compNeg f]
  calc 𝓕 (𝓕 f)
    _ = 𝓕 (𝓕⁻ fneg) := by rw [h_inv]
    _ = fneg := (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply fneg

/-- **Continuous Białynicki-Birula–Mycielski entropic uncertainty inequality** assuming the
`L^{p₀}` (`1 < p₀ < 2`) condition on the Fourier transform `𝓕 f` rather than `f`. -/
theorem diffEntropy_add_fourier_ge_of_memLp_fourier {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : Lp ℂ 2 (volume : Measure V)} (hf_norm : ‖f‖ = 1)
    {p₀ : ℝ} (hp₀1 : 1 < p₀) (hp₀2 : p₀ < 2)
    (hFf_p₀ : MemLp ((𝓕 f : Lp ℂ 2 volume) : V → ℂ) (ENNReal.ofReal p₀) volume)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖(f : V → ℂ) x‖ ^ 2)) volume)
    (hFf_ent : Integrable (fun ξ => Real.negMulLog (‖((𝓕 f : Lp ℂ 2 volume) : V → ℂ) ξ‖ ^ 2))
      volume) :
    (Module.finrank ℝ V : ℝ) * Real.log (Real.exp 1 / 2) ≤
      diffEntropy volume (fun x => ‖(f : V → ℂ) x‖ ^ 2) +
        diffEntropy volume (fun ξ => ‖((𝓕 f : Lp ℂ 2 volume) : V → ℂ) ξ‖ ^ 2) := by
  let R : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.neg ℝ
  have hFF_ae : ((𝓕 (𝓕 f) : Lp ℂ 2 volume) : V → ℂ) =ᵐ[volume] fun x => (f : V → ℂ) (R x) := by
    rw [fourier_fourier_eq_compNeg f]
    exact Lp.coeFn_compMeasurePreserving f R.measurePreserving
  have hFF_ent_eq : (fun x => Real.negMulLog (‖((𝓕 (𝓕 f) : Lp ℂ 2 volume) : V → ℂ) x‖ ^ 2))
      =ᵐ[volume] fun x => Real.negMulLog (‖(f : V → ℂ) (R x)‖ ^ 2) :=
    hFF_ae.mono fun _ hx => by simp only [hx]
  have hFF_ent : Integrable
      (fun x => Real.negMulLog (‖((𝓕 (𝓕 f) : Lp ℂ 2 volume) : V → ℂ) x‖ ^ 2)) volume :=
    (R.measurePreserving.integrable_comp_emb R.toHomeomorph.measurableEmbedding).2 hf_ent
      |>.congr hFF_ent_eq.symm
  have h_ineq := diffEntropy_add_fourier_ge_of_memLp (f := 𝓕 f)
    (by rw [Lp.norm_fourier_eq, hf_norm]) hp₀1 hp₀2 hFf_p₀ hFf_ent hFF_ent
  have h_ent_eq : diffEntropy volume (fun x => ‖((𝓕 (𝓕 f) : Lp ℂ 2 volume) : V → ℂ) x‖ ^ 2) =
      diffEntropy volume (fun x => ‖(f : V → ℂ) x‖ ^ 2) := by
    have h_d :
        diffEntropy volume (fun x => ‖((𝓕 (𝓕 f) : Lp ℂ 2 volume) : V → ℂ) x‖ ^ 2) =
          diffEntropy volume (fun x => ‖(f : V → ℂ) (R x)‖ ^ 2) :=
      diffEntropy_congr_ae (hFF_ae.mono fun _ hx => by simp only [hx])
    rw [h_d]
    exact diffEntropy_comp_measurePreserving R.measurePreserving R.toHomeomorph.measurableEmbedding
      (fun x => ‖(f : V → ℂ) x‖ ^ 2)
  linarith

/-- `n`-dimensional Białynicki-Birula–Mycielski inequality on `EuclideanSpace ℝ (Fin n)`. -/
theorem diffEntropy_add_fourier_euclidean_ge_of_memLp {n : ℕ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hf_norm : ‖f‖ = 1)
    {p₀ : ℝ} (hp₀1 : 1 < p₀) (hp₀2 : p₀ < 2)
    (hfp₀ : MemLp (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p₀) volume)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖(f : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ^ 2))
      volume)
    (hFf_ent : Integrable
      (fun ξ => Real.negMulLog
        (‖((𝓕 f : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2))
      volume) :
    (n : ℝ) * Real.log (Real.exp 1 / 2) ≤
      diffEntropy volume (fun x => ‖(f : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ^ 2) +
        diffEntropy volume
          (fun ξ => ‖((𝓕 f : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) := by
  simpa only [finrank_euclideanSpace_fin] using
    diffEntropy_add_fourier_ge_of_memLp hf_norm hp₀1 hp₀2 hfp₀ hf_ent hFf_ent

/-- One-dimensional Białynicki-Birula–Mycielski entropic uncertainty inequality on `ℝ`. -/
theorem diffEntropy_add_fourier_real_ge_of_memLp
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf_norm : ‖f‖ = 1)
    {p₀ : ℝ} (hp₀1 : 1 < p₀) (hp₀2 : p₀ < 2)
    (hfp₀ : MemLp (f : ℝ → ℂ) (ENNReal.ofReal p₀) volume)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖(f : ℝ → ℂ) x‖ ^ 2)) volume)
    (hFf_ent : Integrable (fun ξ => Real.negMulLog (‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2))
      volume) :
    Real.log (Real.exp 1 / 2) ≤
      diffEntropy volume (fun x => ‖(f : ℝ → ℂ) x‖ ^ 2) +
        diffEntropy volume (fun ξ => ‖((𝓕 f : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2) := by
  simpa only [Module.finrank_self, Nat.cast_one, one_mul] using
    diffEntropy_add_fourier_ge_of_memLp hf_norm hp₀1 hp₀2 hfp₀ hf_ent hFf_ent

/-- Compatibility between the `L²` Fourier transform of an `L¹ ∩ L²` function and the pointwise
Bochner Fourier integral `𝓕 f`. -/
theorem fourier_toLp_ae_eq_fourierIntegral {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) =ᵐ[volume] 𝓕 f := by
  have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  let f1 : Lp ℂ 1 (volume : Measure V) := (memLp_one_iff_integrable.2 hf1).toLp f
  let f2 : Lp ℂ 2 (volume : Measure V) := hf2.toLp f
  have h2_mem : MemLp f (ENNReal.ofReal 2) volume := by
    simpa only [ENNReal.ofReal_ofNat] using hf2
  let f2' : Lp ℂ (ENNReal.ofReal 2) (volume : Measure V) := h2_mem.toLp f
  have h_ae1 : (f1 : V → ℂ) =ᵐ[volume] (f2' : V → ℂ) :=
    (memLp_one_iff_integrable.2 hf1).coeFn_toLp.trans h2_mem.coeFn_toLp.symm
  have h_ae2 : (f2 : V → ℂ) =ᵐ[volume] (f2' : V → ℂ) :=
    hf2.coeFn_toLp.trans h2_mem.coeFn_toLp.symm
  have hB1 := becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_one V le_rfl
    Real.HolderConjugate.two_two f1 f2' h_ae1
  have hB2 := becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_two V le_rfl
    Real.HolderConjugate.two_two f2 f2' h_ae2
  exact (hB2.symm.trans hB1).trans (.of_forall <|
    congrFun (Real.fourierTransform_toLp (memLp_one_iff_integrable.2 hf1)))

/-- Compatibility between the `L²` inverse Fourier transform of an `L¹ ∩ L²` function and the
pointwise Bochner integral `𝓕⁻ f`. -/
theorem fourierInv_toLp_ae_eq_fourierIntegralInv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((𝓕⁻ (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  let R : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.neg ℝ
  have h := fourier_fourier_eq_compNeg (𝓕⁻ (hf2.toLp f) : Lp ℂ 2 volume)
  rw [FourierTransform.fourier_fourierInv_eq] at h
  have key : 𝓕 f =ᵐ[volume] fun x => ((𝓕⁻ (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) (R x) :=
    (fourier_toLp_ae_eq_fourierIntegral hf1 hf2).symm.trans
      (h ▸ Lp.coeFn_compMeasurePreserving _ R.measurePreserving)
  filter_upwards [R.measurePreserving.quasiMeasurePreserving.ae key] with x hx
  simpa [R, Real.fourierInv_eq_fourier_neg] using hx.symm

/-- Pointwise `L¹ ∩ L²` Białynicki-Birula–Mycielski inequality for the Fourier integral `𝓕 f`. -/
theorem diffEntropy_add_fourierIntegral_ge {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℂ} (hf1 : Integrable f volume) (hf_norm : eLpNorm f 2 volume = 1)
    (hf_ent : Integrable (fun x => Real.negMulLog (‖f x‖ ^ 2)) volume)
    (hFf_ent : Integrable (fun ξ => Real.negMulLog (‖𝓕 f ξ‖ ^ 2)) volume) :
    (Module.finrank ℝ V : ℝ) * Real.log (Real.exp 1 / 2) ≤
      diffEntropy volume (fun x => ‖f x‖ ^ 2) + diffEntropy volume (fun ξ => ‖𝓕 f ξ‖ ^ 2) := by
  have hf2 : MemLp f 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hf_norm ▸ ENNReal.one_lt_top)
  have h1_mem : MemLp f (ENNReal.ofReal 1) volume := by
    rw [ENNReal.ofReal_one]; exact memLp_one_iff_integrable.2 hf1
  have hfp₀ : MemLp ((hf2.toLp f : Lp ℂ 2 volume) : V → ℂ) (ENNReal.ofReal (3 / 2 : ℝ))
      volume := by
    refine (memLp_of_memLp_le_of_le (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
      h1_mem (by simpa only [ENNReal.ofReal_ofNat] using hf2)).ae_eq hf2.coeFn_toLp.symm
  have hf2_norm : ‖hf2.toLp f‖ = 1 := by
    rw [Lp.norm_toLp f hf2, hf_norm, ENNReal.toReal_one]
  have h_ae_f := hf2.coeFn_toLp
  have h_ae_Ff := fourier_toLp_ae_eq_fourierIntegral hf1 hf2
  have hf_ent' : Integrable (fun x => Real.negMulLog (‖(hf2.toLp f : V → ℂ) x‖ ^ 2))
      volume := hf_ent.congr (h_ae_f.mono fun _ hx => by simp only [hx])
  have hFf_ent' : Integrable
      (fun ξ => Real.negMulLog (‖((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) ξ‖ ^ 2))
      volume := hFf_ent.congr (h_ae_Ff.mono fun _ hx => by simp only [hx])
  have h_ineq := diffEntropy_add_fourier_ge_of_memLp hf2_norm (by norm_num) (by norm_num) hfp₀
    hf_ent' hFf_ent'
  have h_d1 : diffEntropy volume (fun x => ‖(hf2.toLp f : V → ℂ) x‖ ^ 2) =
      diffEntropy volume (fun x => ‖f x‖ ^ 2) :=
    diffEntropy_congr_ae (h_ae_f.mono fun _ hx => by simp only [hx])
  have h_d2 : diffEntropy volume (fun ξ => ‖((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : V → ℂ) ξ‖ ^ 2) =
      diffEntropy volume (fun ξ => ‖𝓕 f ξ‖ ^ 2) :=
    diffEntropy_congr_ae (h_ae_Ff.mono fun _ hx => by simp only [hx])
  rw [h_d1, h_d2] at h_ineq
  exact h_ineq

/-- Białynicki-Birula–Mycielski entropic uncertainty inequality for `L²`-normalized Schwartz
functions `ψ : 𝓢(V, ℂ)`. Shannon entropy integrability holds automatically. -/
theorem diffEntropy_add_fourier_schwartz_ge {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {ψ : 𝓢(V, ℂ)} (hψ_norm : eLpNorm (ψ : V → ℂ) 2 volume = 1) :
    (Module.finrank ℝ V : ℝ) * Real.log (Real.exp 1 / 2) ≤
      diffEntropy volume (fun x => ‖ψ x‖ ^ 2) + diffEntropy volume (fun ξ => ‖𝓕 ψ ξ‖ ^ 2) := by
  have hψ1 : Integrable (ψ : V → ℂ) volume := ψ.integrable
  have hψ4 : MemLp (ψ : V → ℂ) 4 volume := ψ.memLp 4 (by norm_num) volume
  have hFψ1 : Integrable (fun ξ => 𝓕 ψ ξ) volume := (𝓕 ψ).integrable
  have hFψ4 : MemLp (fun ξ => 𝓕 ψ ξ) 4 volume := (𝓕 ψ).memLp 4 (by norm_num) volume
  have hψ_ent := integrable_negMulLog_norm_sq_of_memLp_one_four hψ1 hψ4
  have hFψ_ent := integrable_negMulLog_norm_sq_of_memLp_one_four hFψ1 hFψ4
  have h_eq : (fun ξ => ‖𝓕 (ψ : V → ℂ) ξ‖ ^ 2) = fun ξ => ‖𝓕 ψ ξ‖ ^ 2 := by
    ext ξ; rw [SchwartzMap.fourier_coe]
  rw [← h_eq]
  exact diffEntropy_add_fourierIntegral_ge hψ1 hψ_norm hψ_ent
    (hFψ_ent.congr (Eventually.of_forall fun ξ => by simp only [SchwartzMap.fourier_coe]))

end EntropicUncertainty

section GaussianSaturation

private noncomputable def centeredGaussian (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : V) : ℂ :=
  Complex.ofReal ((2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 4)) *
    Complex.exp (-↑Real.pi * ↑‖v‖ ^ 2)

private lemma norm_centeredGaussian_rpow (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : V) (p : ℝ) :
    ‖centeredGaussian V v‖ ^ p =
      (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) * p / 4) * Real.exp (-(Real.pi * p) * ‖v‖ ^ 2) := by
  rw [centeredGaussian, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity),
    show (-↑Real.pi * (↑‖v‖ : ℂ) ^ 2) = ↑(-Real.pi * ‖v‖ ^ 2) by push_cast; ring,
    Complex.norm_exp_ofReal, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    ← Real.rpow_mul (by positivity), ← Real.exp_mul]
  congr 2 <;> ring

private lemma memLp_centeredGaussian (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p : ℝ} (hp : 0 < p) :
    MemLp (centeredGaussian V) (ENNReal.ofReal p) volume := by
  have h_cont : Continuous (centeredGaussian V) := by
    unfold centeredGaussian
    fun_prop
  refine (integrable_norm_rpow_iff h_cont.aestronglyMeasurable
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top).1 ?_
  have h_eq : (fun v : V => ‖centeredGaussian V v‖ ^ (ENNReal.ofReal p).toReal) =
      fun v : V => (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) * p / 4) *
        ‖Complex.exp (-((Real.pi * p : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
          (0 : ℂ) * (inner ℝ (0 : V) v : ℂ))‖ := by
    ext v
    rw [ENNReal.toReal_ofReal hp.le, norm_centeredGaussian_rpow,
      show -((Real.pi * p : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 + (0 : ℂ) * (inner ℝ (0 : V) v : ℂ) =
        ↑(-(Real.pi * p) * ‖v‖ ^ 2) by push_cast; ring,
      Complex.norm_exp_ofReal]
  rw [h_eq]
  exact (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V)
    (show 0 < ((Real.pi * p : ℝ) : ℂ).re by simpa using mul_pos Real.pi_pos hp) 0 0).norm.const_mul
    _

private lemma integral_centeredGaussian_rpow {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p : ℝ} (hp : 0 < p) :
    ∫ v : V, ‖centeredGaussian V v‖ ^ p =
      (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) * p / 4) *
        p ^ (-((Module.finrank ℝ V : ℝ) / 2)) := by
  simp_rw [norm_centeredGaussian_rpow]
  rw [integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) (mul_pos Real.pi_pos hp),
    div_mul_cancel_left₀ Real.pi_pos.ne', Real.inv_rpow hp.le, ← Real.rpow_neg hp.le]

private lemma eLpNorm_centeredGaussian_two (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    eLpNorm (centeredGaussian V) 2 volume = 1 := by
  have h2 : MemLp (centeredGaussian V) 2 volume := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_centeredGaussian V (p := 2) (by norm_num)
  rw [h2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    integral_centeredGaussian_rpow (by norm_num), ← Real.rpow_add (by norm_num),
    show (Module.finrank ℝ V : ℝ) * 2 / 4 + -((Module.finrank ℝ V : ℝ) / 2) = 0 by ring]
  simp

private lemma fourier_centeredGaussian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (w : V) :
    𝓕 (centeredGaussian V) w = centeredGaussian V w := by
  let c : ℂ := Complex.ofReal ((2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 4))
  have h_mul : 𝓕 (centeredGaussian V) w =
      c * 𝓕 (fun v : V => Complex.exp (-↑Real.pi * ↑‖v‖ ^ 2)) w := by
    rw [Real.fourier_eq, Real.fourier_eq, ← smul_eq_mul, ← integral_smul]
    congr 1
    ext v
    dsimp only [centeredGaussian]
    rw [← smul_eq_mul (a := c), smul_comm]
  rw [h_mul, fourier_gaussian_innerProductSpace (show 0 < (Real.pi : ℂ).re from Real.pi_pos) w,
    div_self (Complex.ofReal_ne_zero.2 Real.pi_pos.ne'), Complex.one_cpow, one_mul]
  congr 2
  field_simp [Real.pi_pos.ne']

private lemma hasDerivAt_centeredGaussian_norm_integral (n : ℕ) :
    HasDerivAt (fun p : ℝ => (2 : ℝ) ^ ((n : ℝ) * p / 4) * p ^ (-((n : ℝ) / 2)))
      (-(1 / 2) * (((n : ℝ) / 2) * Real.log (Real.exp 1 / 2))) 2 := by
  have h1 : HasDerivAt (fun p : ℝ => Real.log 2 * ((n : ℝ) * p / 4))
      (Real.log 2 * ((n : ℝ) / 4)) 2 := by
    simpa using (((hasDerivAt_id (2 : ℝ)).const_mul (n : ℝ)).div_const 4).const_mul (Real.log 2)
  have h2 : HasDerivAt (fun p : ℝ => ((n : ℝ) / 2) * Real.log p)
      (((n : ℝ) / 2) * (2 : ℝ)⁻¹) 2 :=
    (Real.hasDerivAt_log (by norm_num)).const_mul ((n : ℝ) / 2)
  have hexp : HasDerivAt (fun p : ℝ => Real.exp (Real.log 2 * ((n : ℝ) * p / 4) -
      ((n : ℝ) / 2) * Real.log p)) (-(1 / 2) * (((n : ℝ) / 2) * Real.log (Real.exp 1 / 2))) 2 := by
    convert (h1.fun_sub h2).exp using 1
    rw [show Real.log 2 * ((n : ℝ) * 2 / 4) - ((n : ℝ) / 2) * Real.log 2 = 0 by ring,
      Real.exp_zero, one_mul, Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
    ring
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with p hp
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hp, ← Real.exp_add]
  congr 1
  ring

private lemma integrable_centeredGaussian (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    Integrable (centeredGaussian V) volume :=
  memLp_one_iff_integrable.1 <| by
    simpa only [ENNReal.ofReal_one] using memLp_centeredGaussian V zero_lt_one

private lemma integrable_negMulLog_centeredGaussian (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    Integrable (fun v : V => Real.negMulLog (‖centeredGaussian V v‖ ^ 2)) volume :=
  integrable_negMulLog_norm_sq_of_memLp_one_four (integrable_centeredGaussian V) <| by
    simpa only [ENNReal.ofReal_ofNat] using memLp_centeredGaussian V (p := 4) (by norm_num)

private lemma diffEntropy_centeredGaussian (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    diffEntropy volume (fun v => ‖centeredGaussian V v‖ ^ 2) =
      ((Module.finrank ℝ V : ℝ) / 2) * Real.log (Real.exp 1 / 2) := by
  have h2 : MemLp (centeredGaussian V) 2 volume := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_centeredGaussian V (p := 2) (by norm_num)
  have hd_int := hasDerivWithinAt_integral_norm_rpow_two_left
    (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num) h2
    (memLp_centeredGaussian V (p := 3 / 2) (by norm_num)) (integrable_negMulLog_centeredGaussian V)
  have hd_F : HasDerivWithinAt (fun p : ℝ => ∫ v : V, ‖centeredGaussian V v‖ ^ p)
      (-(1 / 2) * (((Module.finrank ℝ V : ℝ) / 2) * Real.log (Real.exp 1 / 2))) (Set.Iio 2) 2 :=
    (hasDerivAt_centeredGaussian_norm_integral (Module.finrank ℝ V)).hasDerivWithinAt
      |>.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 2))
        fun _ hp => integral_centeredGaussian_rpow hp.1)
        (integral_centeredGaussian_rpow (by norm_num))
  linarith [(hd_int.derivWithin (uniqueDiffWithinAt_Iio 2)).symm.trans
    (hd_F.derivWithin (uniqueDiffWithinAt_Iio 2))]

/-- Sharpness witness (`n`-dimensional): the centered Gaussian `centeredGaussian V` satisfies all
four hypotheses of `diffEntropy_add_fourierIntegral_ge` and attains equality in the
Białynicki-Birula–Mycielski inequality. -/
private lemma centeredGaussian_saturation (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    Integrable (centeredGaussian V) volume ∧
      eLpNorm (centeredGaussian V) 2 volume = 1 ∧
      Integrable (fun x : V => Real.negMulLog (‖centeredGaussian V x‖ ^ 2)) volume ∧
      Integrable (fun ξ : V => Real.negMulLog (‖𝓕 (centeredGaussian V) ξ‖ ^ 2)) volume ∧
      diffEntropy volume (fun x : V => ‖centeredGaussian V x‖ ^ 2) +
          diffEntropy volume (fun ξ : V => ‖𝓕 (centeredGaussian V) ξ‖ ^ 2) =
        (Module.finrank ℝ V : ℝ) * Real.log (Real.exp 1 / 2) := by
  have h1 := integrable_centeredGaussian V
  have h2 := eLpNorm_centeredGaussian_two V
  have h3 := integrable_negMulLog_centeredGaussian V
  have h4 : Integrable (fun ξ : V => Real.negMulLog (‖𝓕 (centeredGaussian V) ξ‖ ^ 2)) volume := by
    simpa only [fourier_centeredGaussian] using h3
  refine ⟨h1, h2, h3, h4, (le_antisymm ?_ (diffEntropy_add_fourierIntegral_ge h1 h2 h3 h4))⟩
  simp only [fourier_centeredGaussian, diffEntropy_centeredGaussian]
  linarith

/-- Sharpness witness (1D): on `ℝ`, `centeredGaussian ℝ` satisfies all four hypotheses of
`diffEntropy_add_fourierIntegral_ge` and attains equality `Real.log (Real.exp 1 / 2)`. -/
example :
    Integrable (centeredGaussian ℝ) volume ∧
      eLpNorm (centeredGaussian ℝ) 2 volume = 1 ∧
      Integrable (fun x : ℝ => Real.negMulLog (‖centeredGaussian ℝ x‖ ^ 2)) volume ∧
      Integrable (fun ξ : ℝ => Real.negMulLog (‖𝓕 (centeredGaussian ℝ) ξ‖ ^ 2)) volume ∧
      diffEntropy volume (fun x : ℝ => ‖centeredGaussian ℝ x‖ ^ 2) +
          diffEntropy volume (fun ξ : ℝ => ‖𝓕 (centeredGaussian ℝ) ξ‖ ^ 2) =
        Real.log (Real.exp 1 / 2) := by
  simpa only [Module.finrank_self, Nat.cast_one, one_mul] using centeredGaussian_saturation ℝ

end GaussianSaturation

end

end Cslib.ForMathlib.Analysis.Fourier
