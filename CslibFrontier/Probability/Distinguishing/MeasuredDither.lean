/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Distinguishing.MeasuredFloor
public import CslibFrontier.Probability.Divergence.FisherHellinger
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiConv
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity
import CslibFrontier.Foundations.MeasureTheory.Group.QuotientDensity
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.Distinguishing.CovarianceFloor
import CslibFrontier.Probability.Distinguishing.IndependentNoise
import CslibFrontier.Probability.Divergence.FisherMixture
import Mathlib.Probability.ProductMeasure

/-!
# A measured noise floor with a declared dither

The attack traces of a board are a signal plus Gaussian noise plus an injected dither: in trace
`j`, `x_j = s_b j + G_j + D_j`, where `G_j` is Gaussian with covariance `K'_j` and the `d`
coordinates of `D_j` are drawn independently from a finite dither law (`Cslib.Probability.ditherLaw`
with levels `D t` and probabilities `w t`), everything independent of the secret `b`. Before the
attack the board's noise floor is measured with the dither switched off: `m` noise-only records,
Gaussian with covariance `K` (the test of `Probability/Distinguishing/MeasuredFloor`), and the
traces are released only if the floor test at level `v` accepts.

* `Cslib.Probability.abs_measureReal_pi_conv_ditherLaw_sub_le`: if every `K'_j - v I` is positive
  semidefinite and the dithered floor `f = ∑ t, w t φ(· - D t)` of variance `v` has Fisher
  information at most `J`, every test on the `N` traces has advantage at most `√(N a² J) / 2`.
  The Gaussian noise is a white floor of variance `v` plus independent noise
  (`Cslib.Probability.map_ofLp_multivariateGaussian_eq_pi_conv`, regrouped by
  `Cslib.ForMathlib.MeasureTheory.Measure.pi_conv`); the floor plus the dither has density `f`
  in each coordinate (`Cslib.Probability.gaussianReal_conv_ditherLaw`), and the rest of the
  noise never helps (`Cslib.Probability.abs_measureReal_conv_sub_le`). The `N d` coordinates are
  flattened through `MeasurableEquiv.curry`, and the bound is the trace bound for a dithered
  floor of `Probability/Divergence/FisherMixture`.
* `Cslib.Probability.abs_measureReal_floorAccept_prod_conv_ditherLaw_sub_le`: with the measured
  floor, every event of the released record has advantage at most
  `max (√(N a² J) / 2) (√(q e^{1-q})^m)`.

Two hypotheses carry the measurement. The test windows have the dither off, so the test sees only
the Gaussian part `K`; and the Gaussian part is stationary between the test and the attack
(`K'_j ⪰ K`). The Fisher information `J` is that of the declared dither on a floor of exactly the
test level `v`: a kernel-checked `J` comes from
`Cslib.Probability.DitherFisherCert.fisherInformation_le`, whose weights meet the hypotheses on
`w` by `DitherFisherCert.weight_nonneg` and `DitherFisherCert.sum_weight`. A larger floor is
covered because the excess is part of the independent noise.

## Main definitions

* `Cslib.Probability.ditherLaw`: the law of a finite dither.

## Main results

* `Cslib.Probability.ditherLaw_apply`, `Cslib.Probability.isProbabilityMeasure_ditherLaw`: the
  dither law on a set, and its total mass.
* `Cslib.Probability.gaussianReal_conv_ditherLaw`: a Gaussian plus an independent dither has the
  dithered density.
* `Cslib.Probability.abs_measureReal_pi_conv_ditherLaw_sub_le`: the advantage bound with a
  covariance floor and a dither.
* `Cslib.Probability.abs_measureReal_floorAccept_prod_conv_ditherLaw_sub_le`: the measured version.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Matrix WithLp Set
open scoped ENNReal NNReal

variable {T : Type*} [Fintype T]

/-- The **law of a finite dither**: the level `D t` with probability `w t`. -/
noncomputable def ditherLaw (w D : T → ℝ) : Measure ℝ :=
  ∑ t, ENNReal.ofReal (w t) • Measure.dirac (D t)

variable {w D : T → ℝ}

/-- The dither law gives a set the total weight of the levels in it. -/
theorem ditherLaw_apply (s : Set ℝ) :
    ditherLaw w D s = ∑ t, ENNReal.ofReal (w t) * s.indicator 1 (D t) := by
  simp [ditherLaw, Measure.dirac_apply]

/-- The dither law has finite total mass `∑ t, w t⁺`. -/
instance : IsFiniteMeasure (ditherLaw w D) :=
  ⟨by simp [ditherLaw_apply, ENNReal.sum_lt_top]⟩

/-- The dither law is a probability measure when the weights are nonnegative and sum to `1`. -/
theorem isProbabilityMeasure_ditherLaw (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) :
    IsProbabilityMeasure (ditherLaw w D) := by
  refine ⟨?_⟩
  simp only [ditherLaw_apply, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hw t, hw1, ENNReal.ofReal_one]

/-- **A Gaussian plus an independent dither has the dithered density**: `𝓝(m, v) ∗ ditherLaw w D`
has the density `x ↦ ∑ t, w t φ(x - m - D t)`. Convolving the dither law with the Gaussian density
averages its translates (`MeasureTheory.conv_withDensity_eq_withDensity_lintegral`). -/
theorem gaussianReal_conv_ditherLaw (hw : ∀ t, 0 ≤ w t) {v : ℝ≥0} (hv : v ≠ 0) (m : ℝ) :
    gaussianReal m v ∗ ditherLaw w D = volume.withDensity fun x =>
      ENNReal.ofReal (∑ t, w t * gaussianPDFReal (D t) v (x - m)) := by
  rw [Measure.conv_comm, gaussianReal_of_var_ne_zero _ hv,
    conv_withDensity_eq_withDensity_lintegral (measurable_gaussianPDF _ _)]
  congr 1
  funext x
  rw [ditherLaw, lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg fun t _ =>
    mul_nonneg (hw t) (gaussianPDFReal_nonneg _ _ _)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, gaussianPDF,
    ENNReal.ofReal_mul (hw t), gaussianPDFReal_def, gaussianPDFReal_def]
  ring_nf

/-- The law of `N` traces of `d` dithered samples, flattened to `N d` coordinates, is a product of
densities. -/
private theorem pi_pi_conv_ditherLaw_eq (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) {v : ℝ≥0}
    (hv : v ≠ 0) {N d : ℕ} (s : Fin N → Fin d → ℝ) :
    (Measure.pi fun j => Measure.pi fun k => gaussianReal (s j k) v ∗ ditherLaw w D) =
      (volume.withDensity fun x : Fin N × Fin d → ℝ => ENNReal.ofReal
        (∏ p, ∑ t, w t * gaussianPDFReal (D t) v (x p - s p.1 p.2))).map
        (MeasurableEquiv.curry _ _ ℝ) := by
  have := isProbabilityMeasure_ditherLaw (D := D) hw hw1
  have h1 := Measure.infinitePi_map_curry fun j k => gaussianReal (s j k) v ∗ ditherLaw w D
  simp only [Measure.infinitePi_eq_pi] at h1
  rw [← h1]
  congr 1
  have hd (p : Fin N × Fin d) := gaussianReal_conv_ditherLaw (D := D) hw hv (s p.1 p.2)
  have hsf (p : Fin N × Fin d) : SigmaFinite (volume.withDensity fun x => ENNReal.ofReal
      (∑ t, w t * gaussianPDFReal (D t) v (x - s p.1 p.2))) := by
    rw [← hd]; infer_instance
  rw [show (fun p : Fin N × Fin d => gaussianReal (s p.1 p.2) v ∗ ditherLaw w D) = _ from
    funext hd, Measure.pi_withDensity fun p => by fun_prop, ← volume_pi]
  congr 1
  funext x
  rw [ENNReal.ofReal_prod_of_nonneg fun p _ => Finset.sum_nonneg fun t _ =>
    mul_nonneg (hw t) (gaussianPDFReal_nonneg _ _ _)]

/-- **A covariance floor plus a declared dither.** Let `N` traces of `d` samples be the signal
`s_b j` plus Gaussian noise with covariance `K j` plus a dither drawn independently for each sample
from `ditherLaw w D`, all independent. If every `K j - v I` is positive semidefinite, the dithered
floor `f = ∑ t, w t φ(· - D t)` of variance `v` has Fisher information at most `J`, and the signals
differ by at most `a` per trace in Euclidean norm, every test has advantage at most
`√(N a² J) / 2`. -/
theorem abs_measureReal_pi_conv_ditherLaw_sub_le (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    {v : ℝ≥0} (hv : v ≠ 0) {J : ℝ}
    (hJ : fisherInformation (fun x => ∑ t, w t * gaussianPDFReal (D t) v x) ≤ J) {N d : ℕ}
    {K : Fin N → Matrix (Fin d) (Fin d) ℝ} (hK : ∀ j, (K j - (v : ℝ) • 1).PosSemidef)
    {s₀ s₁ : Fin N → Fin d → ℝ} {a : ℝ} (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2)
    (A : Set (Fin N → Fin d → ℝ)) :
    |(Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) (K j)).map ofLp ∗
          Measure.pi fun _ : Fin d => ditherLaw w D).real A -
        (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) (K j)).map ofLp ∗
          Measure.pi fun _ : Fin d => ditherLaw w D).real A| ≤
      √(N * a ^ 2 * J) / 2 := by
  have := isProbabilityMeasure_ditherLaw (D := D) hw hw1
  have hρ (j : Fin N) : IsProbabilityMeasure
      ((multivariateGaussian 0 (K j - (v : ℝ) • 1)).map ofLp) :=
    inferInstance
  set ρ := Measure.pi fun j => (multivariateGaussian 0 (K j - (v : ℝ) • 1)).map ofLp
  have hlaw (s : Fin N → Fin d → ℝ) :
      (Measure.pi fun j => (multivariateGaussian (toLp 2 (s j)) (K j)).map ofLp ∗
          Measure.pi fun _ : Fin d => ditherLaw w D) =
        (Measure.pi fun j => Measure.pi fun k => gaussianReal (s j k) v ∗ ditherLaw w D) ∗ ρ := by
    have hj (j : Fin N) : (multivariateGaussian (toLp 2 (s j)) (K j)).map ofLp ∗
        Measure.pi (fun _ : Fin d => ditherLaw w D) =
        (Measure.pi fun k => gaussianReal (s j k) v ∗ ditherLaw w D) ∗
          (multivariateGaussian 0 (K j - (v : ℝ) • 1)).map ofLp := by
      rw [map_ofLp_multivariateGaussian_eq_pi_conv _ v (hK j), Measure.conv_assoc,
        Measure.conv_comm (multivariateGaussian 0 _ |>.map ofLp), ← Measure.conv_assoc,
        ← ForMathlib.MeasureTheory.Measure.pi_conv]
    simp_rw [hj]
    exact ForMathlib.MeasureTheory.Measure.pi_conv _ _
  rw [hlaw, hlaw]
  refine abs_measureReal_conv_sub_le ρ (fun B hB => ?_) A
  -- Flatten the `N d` coordinates and apply the trace bound for the dithered floor.
  have hc := (MeasurableEquiv.curry (Fin N) (Fin d) ℝ).measurable
  rw [pi_pi_conv_ditherLaw_eq hw hw1 hv, pi_pi_conv_ditherLaw_eq hw hw1 hv,
    map_measureReal_apply hc hB, map_measureReal_apply hc hB]
  have key := abs_measureReal_withDensity_prod_sum_gaussianPDFReal_sub_le_of_le hw hw1 hv hJ
    (fun p => s₀ p.1 p.2) (fun p => s₁ p.1 p.2) (hc hB)
  beta_reduce at key
  refine key.trans ?_
  have hJ0 : 0 ≤ J := (fisherInformation_nonneg _).trans hJ
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) zero_le_two
  calc J * ∑ p : Fin N × Fin d, (s₀ p.1 p.2 - s₁ p.1 p.2) ^ 2 ≤ J * ∑ _j : Fin N, a ^ 2 := by
        rw [Fintype.sum_prod_type]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hs j) hJ0
    _ = N * a ^ 2 * J := by simp; ring

/-- **A measured floor with a declared dither.** Before the attack, `m` noise-only records of the
board are taken with the dither switched off: Gaussian with mean `0` and covariance `K`,
independent of the secret and of the attack traces. The `N` attack traces are released only if
the floor test with margin `q ≥ 1` at level `v` accepts. The attack traces are `s_b j` plus
Gaussian noise with covariance `K' j ⪰ K` (stationarity) plus a dither drawn independently for
each sample from `ditherLaw w D`, all independent, and the signals differ by at most `a` per trace.
If the dithered floor `f = ∑ t, w t φ(· - D t)` of variance `v` has Fisher information at most `J`,
every event of the released record has advantage at most
`max (√(N a² J) / 2) (√(q e^{1-q})^m)`. -/
theorem abs_measureReal_floorAccept_prod_conv_ditherLaw_sub_le {m N d : ℕ}
    {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef) {K' : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (hstat : ∀ j, (K' j - K).PosSemidef) (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) {v : ℝ≥0}
    (hv : v ≠ 0) {J : ℝ}
    (hJ : fisherInformation (fun x => ∑ t, w t * gaussianPDFReal (D t) v x) ≤ J) {q a : ℝ}
    (hq : 1 ≤ q) {s₀ s₁ : Fin N → Fin d → ℝ} (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2)
    (B : Set ((Fin m → Fin d → ℝ) × (Fin N → Fin d → ℝ))) :
    |((Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) (K' j)).map ofLp ∗
            Measure.pi fun _ : Fin d => ditherLaw w D)).real (B ∩ floorAccept q v ×ˢ univ) -
        ((Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) (K' j)).map ofLp ∗
            Measure.pi fun _ : Fin d => ditherLaw w D)).real (B ∩ floorAccept q v ×ˢ univ)| ≤
      max (√(N * a ^ 2 * J) / 2) (√(q * Real.exp (1 - q)) ^ m) := by
  have := isProbabilityMeasure_ditherLaw (D := D) hw hw1
  have hG (s : Fin d → ℝ) (j : Fin N) :
      IsProbabilityMeasure ((multivariateGaussian (toLp 2 s) (K' j)).map ofLp) :=
    inferInstance
  exact abs_measureReal_floorAccept_prod_sub_le_of_posSemidef hK hq _ _
    (fun hgood A _ => abs_measureReal_pi_conv_ditherLaw_sub_le hw hw1 hv hJ
      (fun j => by simpa using (hstat j).add hgood) hs A) B

/-!
## Examples

A two-level dither `{0, 1}` with probability `1/2` each, on the board of the
`Probability/Distinguishing/MeasuredFloor` example with white noise (`K = I`, two samples per
trace): the floor test runs at level `v = 1` with margin `q = 3` on `4` noise-only records, and
`25` attack traces have means differing by at most `1/10`. The convexity bound gives `J ≤ 1 = 1/v`
for the dithered floor, so every event of the released record has advantage at most `1/4`, as
without the dither. A certificate of `Cslib.Probability.DitherFisherCert` with `J < 1/v` plugs into
the same hypothesis `hJ` and gives the smaller bound.
-/

/-- The two-level dither puts weight `1/2` on `{0}`. -/
private example : ditherLaw (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] {0} = 1 / 2 := by
  rw [ditherLaw_apply]
  simp [Fin.sum_univ_two]

/-- The two-level dither on the unit floor, measured at `q = 3` with `4` records, gates `25`
attack traces: advantage at most `1/4`. -/
private example {s₀ s₁ : Fin 25 → Fin 2 → ℝ} (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ (1 / 10) ^ 2)
    (B : Set ((Fin 4 → Fin 2 → ℝ) × (Fin 25 → Fin 2 → ℝ))) :
    |((Measure.pi fun _ : Fin 4 => (multivariateGaussian 0 1).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) 1).map ofLp ∗
            Measure.pi fun _ : Fin 2 => ditherLaw (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1])).real
            (B ∩ floorAccept 3 ((1 : ℝ≥0) : ℝ) ×ˢ univ) -
        ((Measure.pi fun _ : Fin 4 => (multivariateGaussian 0 1).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) 1).map ofLp ∗
            Measure.pi fun _ : Fin 2 => ditherLaw (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1])).real
            (B ∩ floorAccept 3 ((1 : ℝ≥0) : ℝ) ×ˢ univ)| ≤ 1 / 4 := by
  -- Convexity of the Fisher information over the mixture: `J ≤ ∑ t, 1/2 · 1 = 1`.
  have hJ : fisherInformation (fun x => ∑ t : Fin 2,
      (1 / 2 : ℝ) * gaussianPDFReal ((![0, 1] : Fin 2 → ℝ) t) 1 x) ≤ 1 := by
    refine (fisherInformation_sum_le (w := fun _ => (1 / 2 : ℝ))
      (f := fun t => gaussianPDFReal ((![0, 1] : Fin 2 → ℝ) t) 1) (fun _ => by norm_num)
      (fun _ x => gaussianPDFReal_nonneg _ _ x)
      (fun _ => (contDiff_gaussianPDFReal (n := 1) _ _).differentiable one_ne_zero)
      fun _ => integrable_deriv_sqrt_gaussianPDFReal_sq _ one_ne_zero).trans (le_of_eq ?_)
    simp only [fisherInformation_gaussianPDFReal _ one_ne_zero]
    norm_num
  -- `3 e⁻² ≤ 1/2`, from `e ≥ 1 + 1 + 1/2`.
  have he : 3 * Real.exp (1 - 3) ≤ 1 / 2 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (x := 1) zero_le_one
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [show (1 : ℝ) - 3 = -2 by norm_num, Real.exp_neg, h2, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    nlinarith
  refine (abs_measureReal_floorAccept_prod_conv_ditherLaw_sub_le PosSemidef.one
    (fun _ => by rw [sub_self]; exact .zero) (fun _ => by norm_num) (by norm_num) one_ne_zero hJ
    (by norm_num) hs B).trans (max_le ?_ ?_)
  · rw [show ((25 : ℕ) : ℝ) * (1 / 10) ^ 2 * 1 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · have h0 : 0 ≤ 3 * Real.exp (1 - 3) := by positivity
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt h0]
    calc (3 * Real.exp (1 - 3)) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ h0 he 2
      _ = 1 / 4 := by norm_num

end Cslib.Probability
