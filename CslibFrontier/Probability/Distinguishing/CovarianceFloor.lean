/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Group.Convolution
import CslibFrontier.Probability.Distinguishing.IndependentNoise

/-!
# A Gaussian vector with covariance at least `σ² I` contains a white Gaussian floor

Let `X` be a Gaussian vector of `ℝ^ι` with mean `μ` and covariance matrix `K`. If `K - v I` is
positive semidefinite for some `v ≥ 0`, then `X` has the law of `μ + W + Y`, where `W` has
independent centered coordinates of variance `v` and `Y` is an independent centered Gaussian
vector with covariance `K - v I` (`Cslib.Probability.multivariateGaussian_eq_map_pi_conv`,
`Cslib.Probability.map_ofLp_multivariateGaussian_eq_pi_conv`). The characteristic functions
agree because the covariances add.

So noise that is Gaussian but correlated from sample to sample (white noise shaped by a filter,
for instance) is a white Gaussian floor of variance `v` plus further independent noise, and every
bound proved for a white floor with arbitrary extra independent noise holds with `v` alone. For
`N` independent traces of `d` samples whose noise is Gaussian with covariance `K_j` in trace `j`,
with every `K_j - σ² I` positive semidefinite, every test has advantage at most
`√(N a² / (4 σ²))` when the mean traces differ by at most `a` per trace in Euclidean norm
(`Cslib.Probability.abs_measureReal_pi_multivariateGaussian_sub_le`): the bound of
`Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le` for white noise of variance `σ²`.
The condition says that the smallest eigenvalue of each `K_j` is at least `σ²`. It can be
certified through any rational `K₀` with `K_j - K₀` and `K₀ - σ² I` both positive semidefinite.

## Main results

* `Cslib.Probability.multivariateGaussian_eq_map_pi_conv`,
  `Cslib.Probability.map_ofLp_multivariateGaussian_eq_pi_conv`: the decomposition into a white
  floor and an independent Gaussian.
* `Cslib.Probability.abs_measureReal_pi_multivariateGaussian_sub_le`: the advantage bound for
  correlated Gaussian noise with covariance at least `σ² I`.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal NNReal

/-- **A product of convolutions is the convolution of the products.** For laws `μ i`, `ν i` on
an additive monoid `M`, adding independent `X_i ~ μ i` and `Y_i ~ ν i` coordinatewise gives the
same law on `ι → M` as adding `X ~ Measure.pi μ` and `Y ~ Measure.pi ν`. -/
private theorem pi_conv {ι M : Type*} [Fintype ι] [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : ι → Measure M) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    [∀ i, SigmaFinite (μ i ∗ ν i)] :
    Measure.pi (fun i => μ i ∗ ν i) = Measure.pi μ ∗ Measure.pi ν := by
  have e := measurePreserving_arrowProdEquivProdArrow M M ι μ ν
  have : ∀ i, SigmaFinite (((μ i).prod (ν i)).map fun x => x.1 + x.2) := fun i =>
    inferInstanceAs (SigmaFinite (μ i ∗ ν i))
  change Measure.pi (fun i => ((μ i).prod (ν i)).map fun x => x.1 + x.2) =
    ((Measure.pi μ).prod (Measure.pi ν)).map fun x => x.1 + x.2
  rw [← e.map_eq, Measure.map_map (by fun_prop) e.measurable,
    ← Measure.pi_map_pi (fun i => (measurable_add (M := M)).aemeasurable)]
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A white Gaussian floor splits off.** If `K - v I` is positive semidefinite, the Gaussian
law with mean `μ` and covariance `K` is the law of independent coordinates `𝓝(μ i, v)` plus an
independent centered Gaussian with covariance `K - v I`. -/
theorem multivariateGaussian_eq_map_pi_conv (μ : EuclideanSpace ℝ ι) {K : Matrix ι ι ℝ}
    (v : ℝ≥0) (hK : (K - (v : ℝ) • 1).PosSemidef) :
    multivariateGaussian μ K =
      (Measure.pi fun i => gaussianReal (μ i) v).map (toLp 2) ∗
        multivariateGaussian 0 (K - (v : ℝ) • 1) := by
  have hK' : K.PosSemidef := by
    simpa using hK.add (PosSemidef.one.smul v.coe_nonneg)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_conv, charFun_multivariateGaussian hK', charFun_multivariateGaussian hK, charFun_pi]
  simp_rw [charFun_gaussianReal, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
    Complex.ofReal_mul, mul_comm, Finset.mul_sum, dotProduct, Finset.sum_div, sq,
    Finset.sum_sub_distrib, inner_zero_right, Complex.ofReal_zero, mul_zero, sub_mulVec,
    smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    zero_sub]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **A white Gaussian floor splits off, on `ι → ℝ`.** The form of
`multivariateGaussian_eq_map_pi_conv` on the coordinates: if `K - v I` is positive semidefinite,
the Gaussian law with mean `μ` and covariance `K` is `Measure.pi (fun i => 𝓝(μ i, v))` convolved
with the centered Gaussian of covariance `K - v I`. -/
theorem map_ofLp_multivariateGaussian_eq_pi_conv (μ : EuclideanSpace ℝ ι) {K : Matrix ι ι ℝ}
    (v : ℝ≥0) (hK : (K - (v : ℝ) • 1).PosSemidef) :
    (multivariateGaussian μ K).map ofLp =
      Measure.pi (fun i => gaussianReal (μ i) v) ∗
        (multivariateGaussian 0 (K - (v : ℝ) • 1)).map ofLp := by
  have h := Measure.map_conv_continuousLinearMap
    (μ := (Measure.pi fun i => gaussianReal (μ i) v).map (toLp 2))
    (ν := multivariateGaussian 0 (K - (v : ℝ) • 1)) (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap
  have h2 : ((Measure.pi fun i => gaussianReal (μ i) v).map (toLp 2)).map ofLp =
      Measure.pi fun i => gaussianReal (μ i) v := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  rw [multivariateGaussian_eq_map_pi_conv μ v hK]
  conv_rhs => rw [← h2]
  exact h

variable {N d : ℕ} {s₀ s₁ : Fin N → Fin d → ℝ} {a σsq : ℝ}
  {K : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Set (Fin N → Fin d → ℝ)}

/-- **Correlated Gaussian noise with covariance at least `σ² I`.** Let `N` traces of `d` samples
be the signal `s_b j` plus Gaussian noise with covariance matrix `K j` in trace `j`, independent
across traces, where `K j - σsq I` is positive semidefinite and `0 < σsq` (the noise may be
correlated between the samples of a trace). If the signals differ by at most `a` per trace in
Euclidean norm, every test has advantage at most `√(N a² / (4 σsq))`. -/
theorem abs_measureReal_pi_multivariateGaussian_sub_le (hσ : 0 < σsq)
    (hK : ∀ j, (K j - σsq • 1).PosSemidef) (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2) :
    |(Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) (K j)).map ofLp).real A -
        (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) (K j)).map ofLp).real A| ≤
      √(N * a ^ 2 / (4 * σsq)) := by
  set v : ℝ≥0 := σsq.toNNReal
  have hv : (v : ℝ) = σsq := Real.coe_toNNReal _ hσ.le
  have hK' : ∀ j, (K j - (v : ℝ) • 1).PosSemidef := by simpa [hv] using hK
  let ρ := Measure.pi fun j => (multivariateGaussian 0 (K j - (v : ℝ) • 1)).map ofLp
  have hlaw : ∀ s : Fin N → Fin d → ℝ,
      (Measure.pi fun j => (multivariateGaussian (toLp 2 (s j)) (K j)).map ofLp) =
        (Measure.pi fun j => Measure.pi fun k => gaussianReal (s j k) v) ∗ ρ := fun s => by
    simp_rw [map_ofLp_multivariateGaussian_eq_pi_conv _ v (hK' _)]
    exact pi_conv _ _
  rw [hlaw, hlaw]
  exact abs_measureReal_pi_gaussianReal_conv_sub_le ρ hσ hv.ge hs

end Cslib.Probability
