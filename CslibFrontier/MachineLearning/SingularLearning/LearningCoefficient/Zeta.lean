/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Integrability
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.ComplexMGF

/-!
# The first pole of the zeta integral on a fixed ball

## Main results

For a measurable loss bounded above almost everywhere on a ball of finite volume,
`analyticAt_integral_cpow` gives analyticity of the integral of the complex power on
`-l < z.re` for any positive lower bound `l` on the volume exponent of that ball.
Finiteness of `negPowerIntegral K w r t` for `t > 0` forces `K > 0` almost everywhere.

If the moment diverges at `l`, even agreement on the real line just to the right of
`-l` rules out continuity there (`not_continuousAt_of_negPowerIntegral_eq_top`).
Thus a function that agrees with the integral to the right of `-l` and is meromorphic at
`-l` has a pole there, and it is analytic on the half-plane to the right
(`zeta_rightmost_of_negPowerIntegral_eq_top`). This is a statement about one ball.
Its exponent can differ from the local learning coefficient at the center.
-/

public section

open MeasureTheory Metric Finset Set Filter
open scoped Topology ENNReal
namespace Cslib.MachineLearning
variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
  {K : E → ℝ} {w : E} {r l : ℝ} {F : ℂ → ℂ}

private theorem finite_moment (hvol : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r)))
    (he : (l : EReal) ≤ volumeExponent K w r) {t : ℝ} (ht : 0 < t) (htl : t < l) :
    (∀ᵐ x ∂volume.restrict (ball w r), 0 < K x) ∧
    IntegrableOn (fun x => K x ^ (-t)) (ball w r) ∧
    ENNReal.ofReal (∫ x in ball w r, K x ^ (-t)) = negPowerIntegral K w r t := by
  have hfin := negPowerIntegral_ne_top_of_lt_volumeExponent (K := K) hvol ht.le
    ((EReal.coe_lt_coe_iff.mpr htl).trans_le he)
  rw [negPowerIntegral_eq] at hfin ⊢
  have hp : ∀ᵐ x ∂volume.restrict (ball w r), 0 < K x := by
    filter_upwards [ae_lt_top' (hK.ennreal_ofReal.pow_const (-t)) hfin] with x hx
    by_contra! hn
    simp [ENNReal.ofReal_eq_zero.mpr hn, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ht)] at hx
  have hnn : 0 ≤ᵐ[volume.restrict (ball w r)] fun x => K x ^ (-t) :=
    hp.mono fun x hx => Real.rpow_nonneg hx.le _
  have heq := lintegral_congr_ae (hp.mono fun x hx =>
    ENNReal.ofReal_rpow_of_pos (p := -t) hx)
  rw [heq] at hfin ⊢
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (hK.pow_const (-t)).aestronglyMeasurable hnn).mp hfin
  exact ⟨hp, hi, ofReal_integral_eq_lintegral_ofReal hi hnn⟩

/-- Divergence at the endpoint prevents continuity even if agreement with the integral
is required only along the real axis immediately to the right of the endpoint. -/
theorem not_continuousAt_of_negPowerIntegral_eq_top
    (hvol : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hl : 0 < l) (he : (l : EReal) ≤ volumeExponent K w r)
    (hd : negPowerIntegral K w r l = ⊤)
    (hag : ∀ᶠ t : ℝ in 𝓝[<] l,
      F (-(t : ℂ)) = ∫ x in ball w r, (K x : ℂ) ^ (-(t : ℂ))) :
    ¬ ContinuousAt F (-(l : ℂ)) := by
  intro hc
  have hp := (finite_moment hvol hK he (half_pos hl) (half_lt_self hl)).1
  have ht : Tendsto (fun t : ℝ => -(t : ℂ)) (𝓝[<] l) (𝓝 (-(l : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.neg).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (negPowerIntegral K w r) (𝓝[<] l)
      (𝓝 (ENNReal.ofReal (F (-(l : ℂ))).re)) := by
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp (hc.tendsto.comp ht))).congr'
    filter_upwards [hag, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl), self_mem_nhdsWithin]
      with t h ht0 htl
    have eq : F (-(t : ℂ)) = ↑(∫ x in ball w r, K x ^ (-t)) := by
      rw [h, ← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [hp] with x hx
      rw [Complex.ofReal_cpow hx.le, Complex.ofReal_neg]
    simpa only [Function.comp_apply, eq, Complex.ofReal_re] using
      (finite_moment hvol hK he ht0 htl).2.2
  have hle : negPowerIntegral K w r l ≤ liminf (fun s => negPowerIntegral K w r s) (𝓝[<] l) := by
    simp only [negPowerIntegral_eq]
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le'
      (u := 𝓝[<] l) fun t : ℝ => hK.ennreal_ofReal.pow_const (-t))
    filter_upwards [hp] with x hx
    simp only [ENNReal.ofReal_rpow_of_pos hx]
    exact (Tendsto.liminf_eq (((ENNReal.continuous_ofReal.comp
      ((Real.continuous_const_rpow hx.ne').comp continuous_neg)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds)).ge
  rw [hd, hlim.liminf_eq] at hle
  exact ENNReal.ofReal_ne_top (top_unique hle)

/-- The integral of the complex power of an essentially bounded loss is analytic
on the half-plane to the right of the negative of a positive lower bound on the
volume exponent of the ball. -/
theorem analyticAt_integral_cpow
    (hvol : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (ball w r), K x ≤ M)
    (hl : 0 < l) (he : (l : EReal) ≤ volumeExponent K w r) :
    ∀ z : ℂ, -l < z.re →
      AnalyticAt ℂ (fun y : ℂ => ∫ x in ball w r, (K x : ℂ) ^ y) z := by
  intro z hz
  let μ := volume.restrict (ball w r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hvol
  let X := Real.log ∘ K
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hl (neg_lt.mp hz))
  obtain ⟨hp, hi, -⟩ := finite_moment hvol hK he (lt_of_le_of_lt (le_max_left _ _) ht) ht'
  have ht0 : -t < z.re := neg_lt.mp (lt_of_le_of_lt (le_max_right _ _) ht)
  have hneg : Integrable (fun x => Real.exp (-t * X x)) μ := by
    apply hi.integrable.congr
    filter_upwards [hp] with x hx
    rw [Real.rpow_def_of_pos hx, mul_comm]
    rfl
  obtain ⟨B, hb⟩ := hb
  let a := max 0 (z.re + 1)
  have ha : z.re < a := lt_max_of_lt_right (by linarith)
  have hpos : Integrable (fun x => Real.exp (a * X x)) μ := by
    have hm : AEMeasurable X μ := hK.log
    apply (integrable_const (Real.exp (a * Real.log B))).mono'
      (hm.const_mul a).exp.aestronglyMeasurable
    filter_upwards [hp, hb] with x hx hx'
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log hx hx')
      (le_max_left _ _))
  have hmgf : (fun y : ℂ => ∫ x in ball w r, (K x : ℂ) ^ y) =
      ProbabilityTheory.complexMGF X μ := by
    funext y
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le, mul_comm]
    rfl
  rw [hmgf]
  apply ProbabilityTheory.analyticAt_complexMGF
  apply mem_interior_iff_mem_nhds.mpr
  exact mem_of_superset (Ioo_mem_nhds ht0 ha) fun _ hy =>
    ProbabilityTheory.integrable_exp_mul_of_le_of_le hneg hpos hy.1.le hy.2.le

/-- If the endpoint moment diverges, a continuation meromorphic at the endpoint
has a pole there and is analytic to its right. Meromorphy is assumed only at the endpoint. -/
theorem zeta_rightmost_of_negPowerIntegral_eq_top
    (hvol : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (ball w r), K x ≤ M)
    (hl : 0 < l) (he : (l : EReal) ≤ volumeExponent K w r)
    (hd : negPowerIntegral K w r l = ⊤)
    (hm : MeromorphicAt F (-(l : ℂ)))
    (hag : ∀ z : ℂ, -l < z.re → F z = ∫ x in ball w r, (K x : ℂ) ^ z) :
    meromorphicOrderAt F (-(l : ℂ)) < 0 ∧
      ∀ z : ℂ, -l < z.re → AnalyticAt ℂ F z := by
  constructor
  · by_contra! hn
    obtain ⟨g, hg, hfg⟩ := hm.meromorphicOrderAt_nonneg_iff.mp hn
    apply not_continuousAt_of_negPowerIntegral_eq_top hvol hK hl he hd _ hg.continuousAt
    have ht : Tendsto (fun t : ℝ => -(t : ℂ)) (𝓝[<] l) (𝓝[≠] (-(l : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact Complex.continuous_ofReal.continuousAt.tendsto.neg.mono_left nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < l)
      simpa using ht.ne
    filter_upwards [ht.eventually hfg, self_mem_nhdsWithin] with t ht (htl : t < l)
    exact ht.symm.trans (hag _ (by simpa using htl))
  · intro z hz
    have hloc := analyticAt_integral_cpow hvol hK hb hl he z hz
    apply hloc.congr
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds hz)] with y hy
    exact (hag y hy).symm

end Cslib.MachineLearning
