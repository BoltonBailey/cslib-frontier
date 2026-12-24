/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.PiDensity
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity
import CslibFrontier.Probability.Distinguishing
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.Divergence.Mixture
import CslibFrontier.Foundations.Probability.Gaussian.Observation
import CslibFrontier.Foundations.Probability.Gaussian.PiLinear
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Gaussian traces under a random shift

A trace is a vector of `d` samples. Under hypothesis `b`, a random shift `τ` is drawn from a
declared law `π` on a finite set `T`, independently of `b`; the trace is then the mean vector
`m_b τ` plus Gaussian noise of variance `v`, independent across samples. For a random delay,
`m_b τ` is the signal `s_b` delayed by `τ` samples, for instance the cyclic delay
`m_b τ k = s_b (k - τ)` on `Fin d`, which agrees with a plain delay when the signal is quiet near
the end of the window. The law of one trace is the mixture
`Cslib.Probability.gaussianMixture π m_b v = ∑ τ, π {τ} • 𝓝(m_b τ, v • 1)`. Traces are
independent, with a fresh shift each, so the law of `N` traces is a product of mixtures.

This file proves two kinds of statements about this model, which answer different questions.

**Every test: a divergence comparison and a common advantage bound.** The Kullback–Leibler
divergence is jointly convex (`Cslib.Probability.klDiv_comp_le_lintegral`), so the divergence
between the two mixtures is at most the `π`-average of the divergences between the shifted
Gaussians (`Cslib.Probability.klDiv_gaussianMixture_le`). For a cyclic delay this average is the
divergence `∑ k, (s₀ k - s₁ k)² / (2 v)` of aligned traces, so the divergence between the
mixtures is at most the divergence between aligned traces
(`Cslib.Probability.klDiv_gaussianMixture_cyclic_le`); this compares the actual divergences.
Through Pinsker's inequality, the advantage bound and the trace-count lower bound of
`Probability/Distinguishing` then hold for shifted traces with the same numbers as for aligned
traces (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le` and
`Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianMixture_sub`). These hold
for every measurable test on the whole record, including tests that realign the traces or
integrate over time windows. They are one numerical upper bound for both settings, and a common
upper bound does not order the actual advantages: they do not compare the advantage of any test
on shifted traces with its advantage on aligned traces. Whether, and by how much, the divergence
between the mixtures falls below the aligned divergence is not proved here.

**Fixed linear statistics: signal-to-noise ceilings.** Suppose the attacker reduces each trace to
a fixed linear statistic `⟨w, X⟩ = ∑ k, w k * X k`, for example a single sample `X k`. Suppose the
mean vectors differ in one sample, by `Δ` at position `pos τ` under shift `τ`, with `pos`
injective, and every shift has probability at most `p` (`p = 1 / m` for `m` equally likely
shifts). The noise contributes `v ∑ k, w k²` to the variance of the statistic under every shift,
as for aligned traces (`ProbabilityTheory.variance_dotProduct_pi_gaussianReal`), and the variance
under the mixture is that plus the variance of the mean over the shifts
(`Cslib.Probability.variance_gaussianMixture_linear`), so at least that
(`Cslib.Probability.mul_sum_sq_le_variance_gaussianMixture`). The mean of the statistic, however,
is averaged over the shifts:
* its difference between the hypotheses is at most `|Δ| · W · p · c`, where `|w k| ≤ W` and `c`
  counts the shifts that move the leaking sample into the support of `w`
  (`Cslib.Probability.abs_integral_gaussianMixture_linear_sub_le`);
* hence for a single sample (`c ≤ 1`, `W = 1`), `v · (mean difference)² ≤ p² Δ² · variance`
  (`Cslib.Probability.mul_sq_integral_gaussianMixture_eval_sub_le`): for `v > 0` the
  signal-to-noise ratio `(mean difference)² / variance` is at most `p² Δ² / v`, that is `p²`
  times the ratio `Δ² / v` of the aligned test at the leaking sample. This is a ceiling, not an
  equality: at a sample outside the image of `pos` the mean difference is `0`, and at a
  reachable sample the shift can add variance beyond `v`;
* for an arbitrary fixed weighting `w`, which may integrate over the window of possible
  positions, `v · (mean difference)² ≤ p Δ² · variance` (by Jensen's inequality for the square,
  `Cslib.Probability.mul_sq_integral_gaussianMixture_linear_sub_le`): for `v > 0` and a statistic
  of positive variance (for `v > 0`, any `w ≠ 0`) the signal-to-noise ratio is at most
  `p Δ² / v`. The zero weighting is allowed; it has no ratio, and the inequality, which has no
  denominator, holds for it as `0 ≤ 0`. The test file checks an instance that attains the
  ceiling (eight equally likely cyclic shifts and the all-ones weighting); no general attainment
  is claimed.

As a heuristic, difference-of-means and correlation attacks on such a statistic need a number of
traces roughly proportional to the inverse of its signal-to-noise ratio. Under that heuristic,
with `m` equally likely shifts, the ceilings put the estimated trace count of a single-sample
attack at least `m²` times, and of a windowed one at least `m` times, that of the aligned
single-sample test; these estimates are not theorems here. This is the classical effect of
misalignment on differential power analysis [MangardOswaldPopp2007] (§8.1.1, Eq. (8.1), p. 202,
and Eq. (8.2), p. 203): the correlation for the correct key hypothesis is the aligned correlation
times the largest point probability of the operation's position (here `p`) and times the
square root of the ratio of the variances of the power consumption without and with the
misalignment. When that variance ratio is close to one, which the book says is usual in practice,
`16` shuffled positions cost `16² = 256` times more traces (p. 203).

**The gap.** The second kind of statement covers fixed linear statistics only and bounds a
signal-to-noise ratio, which governs the trace count of those attacks only heuristically; it is
not a lower bound against every test. The only bound here valid for every test, adaptive or
realigning, is the first, and its numbers are those for aligned traces: the shift is not shown
to give the defender any gain against every test.

## Main definitions

* `Cslib.Probability.gaussianMixture`: the law of one shifted trace.
* `Cslib.Probability.mixDensity`: the Lebesgue density of a finite Gaussian mixture.

## Main results

* `Cslib.Probability.gaussianMixture_eq_withDensity`,
  `Cslib.Probability.pi_gaussianMixture_eq_withDensity`: explicit Lebesgue densities for one and
  `N` independent mixture traces, each with its own mixing law.
* `Cslib.Probability.klDiv_gaussianMixture_le`: joint convexity for shifted Gaussian traces;
  `Cslib.Probability.klDiv_gaussianMixture_cyclic_le`: under a cyclic delay the divergence is at
  most that of aligned traces.
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le`,
  `Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianMixture_sub`: the
  advantage bound and trace-count lower bound for every test, with the numbers of aligned traces.
* `Cslib.Probability.integral_gaussianMixture_linear`,
  `Cslib.Probability.variance_gaussianMixture_linear`,
  `Cslib.Probability.mul_sum_sq_le_variance_gaussianMixture`: mean and variance of a linear
  statistic.
* `Cslib.Probability.abs_integral_gaussianMixture_linear_sub_le`: the mean difference of a fixed
  linear statistic when the leak sits in one shifted sample.
* `Cslib.Probability.mul_sq_integral_gaussianMixture_eval_sub_le`,
  `Cslib.Probability.mul_sq_integral_gaussianMixture_linear_sub_le`: signal-to-noise ceilings for
  fixed single-sample and fixed linear statistics.

## References

* [S. Mangard, E. Oswald, T. Popp, *Power Analysis Attacks: Revealing the Secrets of Smart
  Cards*][MangardOswaldPopp2007], §8.1.1, Eq. (8.1), p. 202, and Eq. (8.2), p. 203: the effect
  of misalignment on correlation DPA. These are the book's estimates for that attack, not lower
  bounds against every test.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

variable {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] {d : ℕ}

omit [Fintype T] in
private theorem gaussianObservation_map_apply [Countable T] (m : T → Fin d → ℝ) (v : ℝ≥0) (τ : T) :
    (gaussianObservation (fun τ => WithLp.toLp 2 (m τ)) √v).map WithLp.ofLp τ =
      Measure.pi fun k => gaussianReal (m τ k) v := by
  rw [Kernel.map_apply _ (by fun_prop), gaussianObservation_toLp_map_ofLp,
    Real.sq_sqrt v.coe_nonneg, Real.toNNReal_coe]

omit [Fintype T] in
private instance [Countable T] (m : T → Fin d → ℝ) (v : ℝ≥0) : IsMarkovKernel
    ((gaussianObservation (fun τ => WithLp.toLp 2 (m τ)) √v).map WithLp.ofLp) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- **Law of a randomly shifted Gaussian trace.** The shift `τ` has law `π`, and given `τ` the
trace is `m τ` plus independent Gaussian noise of variance `v` in each of its `d` samples. -/
noncomputable def gaussianMixture (π : Measure T) (m : T → Fin d → ℝ) (v : ℝ≥0) :
    Measure (Fin d → ℝ) :=
  (gaussianObservation (fun τ => WithLp.toLp 2 (m τ)) √v).map WithLp.ofLp ∘ₘ π

instance (π : Measure T) [IsProbabilityMeasure π] (m : T → Fin d → ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianMixture π m v) := by
  unfold gaussianMixture
  infer_instance

instance (π : Measure T) [IsFiniteMeasure π] (m : T → Fin d → ℝ) (v : ℝ≥0) :
    IsFiniteMeasure (gaussianMixture π m v) := by
  unfold gaussianMixture
  infer_instance

/-- The shifted-trace law is the finite mixture `∑ τ, π {τ} • 𝓝(m τ, v • 1)`. -/
theorem gaussianMixture_eq_sum (π : Measure T) (m : T → Fin d → ℝ) (v : ℝ≥0) :
    gaussianMixture π m v = ∑ τ, π {τ} • Measure.pi fun k => gaussianReal (m τ k) v := by
  rw [gaussianMixture, Measure.comp_eq_sum_of_countable, Measure.sum_fintype]
  simp only [gaussianObservation_map_apply]

/-! ### Mixture densities -/

/-- **The density of a finite Gaussian mixture**: centre `L w` with weight `p w`, independent
noise of variance `v` in each coordinate. -/
@[expose] noncomputable def mixDensity {W ι : Type*} [Fintype W] [Fintype ι] (p : W → ℝ)
    (L : W → ι → ℝ) (v : ℝ≥0) (y : ι → ℝ) : ℝ :=
  ∑ w, p w * gaussProd (L w) v y

/-- A mixture density with nonnegative weights is nonnegative. -/
theorem mixDensity_nonneg {W ι : Type*} [Fintype W] [Fintype ι] {p : W → ℝ}
    (hp : ∀ w, 0 ≤ p w) (L : W → ι → ℝ) (v : ℝ≥0) (y : ι → ℝ) :
    0 ≤ mixDensity p L v y :=
  Finset.sum_nonneg fun w _ => mul_nonneg (hp w) (gaussProd_nonneg _ _ _)

/-- A mixture density is measurable. -/
@[fun_prop]
theorem measurable_mixDensity {W ι : Type*} [Fintype W] [Fintype ι] (p : W → ℝ)
    (L : W → ι → ℝ) (v : ℝ≥0) : Measurable (mixDensity p L v) :=
  Finset.measurable_sum _ fun _ _ => (measurable_gaussProd _ _).const_mul _

/-- A mixture density is integrable. -/
theorem integrable_mixDensity {W ι : Type*} [Fintype W] [Fintype ι] (p : W → ℝ)
    (L : W → ι → ℝ) (v : ℝ≥0) : Integrable (mixDensity p L v) :=
  integrable_finsetSum _ fun _ _ => (integrable_gaussProd _ _).const_mul _

/-- A mixture density with weights of total mass `1` integrates to `1` when `v ≠ 0`. -/
theorem integral_mixDensity {W ι : Type*} [Fintype W] [Fintype ι] {p : W → ℝ}
    (hp1 : ∑ w, p w = 1) (L : W → ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ y, mixDensity p L v y = 1 := by
  simp only [mixDensity]
  rw [integral_finsetSum _ fun _ _ => (integrable_gaussProd _ _).const_mul _]
  simp only [integral_const_mul, integral_gaussProd _ hv, mul_one, hp1]

/-- A finite Gaussian mixture has the Lebesgue density `mixDensity`, weighted by the point
masses. -/
theorem gaussianMixture_eq_withDensity (π : Measure T) [IsFiniteMeasure π] (m : T → Fin d → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianMixture π m v =
      volume.withDensity fun x => ENNReal.ofReal (mixDensity (fun τ => π.real {τ}) m v x) := by
  rw [gaussianMixture_eq_sum]
  ext A hA
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, pi_gaussianReal_eq_withDensity _ hv,
    withDensity_apply _ hA, smul_eq_mul]
  have hm (τ : T) := (measurable_gaussProd (m τ) v).ennreal_ofReal
  rw [Finset.sum_congr rfl fun τ _ => (lintegral_const_mul _ (hm τ)).symm,
    ← lintegral_finsetSum _ fun τ _ => (hm τ).const_mul _]
  refine lintegral_congr fun x => ?_
  rw [mixDensity, ENNReal.ofReal_sum_of_nonneg fun τ _ => mul_nonneg measureReal_nonneg
    (gaussProd_nonneg _ _ _)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (measure_ne_top _ _)]

/-- The law of `N` independent Gaussian mixture traces, trace `j` with its own mixing law `π j`,
has the product density. -/
theorem pi_gaussianMixture_eq_withDensity {N : ℕ} (π : Fin N → Measure T)
    [∀ j, IsFiniteMeasure (π j)] (m : Fin N → T → Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun j => gaussianMixture (π j) (m j) v) =
      volume.withDensity fun y =>
        ENNReal.ofReal (∏ j, mixDensity (fun τ => (π j).real {τ}) (m j) v (y j)) := by
  have : ∀ j, SigmaFinite (volume.withDensity fun x =>
      ENNReal.ofReal (mixDensity (fun τ => (π j).real {τ}) (m j) v x)) := fun j => by
    rw [← gaussianMixture_eq_withDensity _ _ hv]
    infer_instance
  simp only [gaussianMixture_eq_withDensity _ _ hv]
  rw [Measure.pi_withDensity fun j => (measurable_mixDensity _ _ _).ennreal_ofReal, ← volume_pi]
  congr 1
  funext y
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ =>
    mixDensity_nonneg (fun _ => measureReal_nonneg) _ _ _]

/-! ### Every test: joint convexity -/

/-- **Joint convexity for shifted Gaussian traces.** The divergence between the two shifted-trace
laws is at most the `π`-average of the divergences `∑ k, (m₀ τ k - m₁ τ k)² / (2 v)` between the
Gaussians for each shift. -/
theorem klDiv_gaussianMixture_le (π : Measure T) [IsProbabilityMeasure π]
    (m₀ m₁ : T → Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (gaussianMixture π m₀ v) (gaussianMixture π m₁ v) ≤
      ∑ τ, π {τ} * ENNReal.ofReal (∑ k, (m₀ τ k - m₁ τ k) ^ 2 / (2 * v)) := by
  refine (klDiv_comp_le_lintegral π _ _).trans_eq ?_
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [gaussianObservation_map_apply, gaussianObservation_map_apply,
    klDiv_pi_gaussianReal _ _ hv, mul_comm]

/-- If the mean vectors differ by at most `√a` in Euclidean norm under every shift, the
divergence between the shifted-trace laws is at most `a / (2 v)`. -/
private theorem klDiv_gaussianMixture_le_of_forall (π : Measure T) [IsProbabilityMeasure π]
    {m₀ m₁ : T → Fin d → ℝ} {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ}
    (hs : ∀ τ, ∑ k, (m₀ τ k - m₁ τ k) ^ 2 ≤ a) :
    klDiv (gaussianMixture π m₀ v) (gaussianMixture π m₁ v) ≤ ENNReal.ofReal (a / (2 * v)) := by
  refine (klDiv_gaussianMixture_le π m₀ m₁ hv).trans ?_
  calc ∑ τ, π {τ} * ENNReal.ofReal (∑ k, (m₀ τ k - m₁ τ k) ^ 2 / (2 * v))
      ≤ ∑ τ, π {τ} * ENNReal.ofReal (a / (2 * v)) := by
        gcongr with τ
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (hs τ) (by positivity)
    _ = ENNReal.ofReal (a / (2 * v)) := by
        rw [← Finset.sum_mul, sum_measure_singleton, Finset.coe_univ, measure_univ, one_mul]

/-- **A random cyclic delay never increases the divergence.** If the trace under shift `τ` is the
signal delayed cyclically by `τ` samples, the divergence between the shifted-trace laws is at
most `∑ k, (s₀ k - s₁ k)² / (2 v)`, the divergence between aligned traces
(`Cslib.Probability.klDiv_pi_gaussianReal`). -/
theorem klDiv_gaussianMixture_cyclic_le [NeZero d] (π : Measure (Fin d)) [IsProbabilityMeasure π]
    (s₀ s₁ : Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (gaussianMixture π (fun τ k => s₀ (k - τ)) v)
        (gaussianMixture π (fun τ k => s₁ (k - τ)) v) ≤
      ENNReal.ofReal (∑ k, (s₀ k - s₁ k) ^ 2 / (2 * v)) := by
  rw [← Finset.sum_div]
  exact klDiv_gaussianMixture_le_of_forall π hv fun τ =>
    ((Equiv.subRight τ).sum_comp fun k => (s₀ k - s₁ k) ^ 2).le

variable {N : ℕ}

/-- **Advantage bound for shifted traces.** Let `N` independent traces each be drawn from a
shifted-trace law, with a fresh shift of law `π` per trace and Gaussian noise of variance
`v ≥ σsq > 0`. If under every shift the mean vectors of trace `j` differ by at most `|a|` in
Euclidean norm, every measurable test on the record has advantage at most `√(N a² / (4 σsq))`.
It holds against every test, including realigning ones. The number is that of the bound for
aligned traces (`Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le`); a common upper bound
does not order the actual advantages on shifted and on aligned traces. -/
theorem abs_measureReal_pi_gaussianMixture_sub_le (π : Measure T) [IsProbabilityMeasure π]
    {m₀ m₁ : Fin N → T → Fin d → ℝ} {a σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hs : ∀ j τ, ∑ k, (m₀ j τ k - m₁ j τ k) ^ 2 ≤ a ^ 2) {A : Set (Fin N → Fin d → ℝ)}
    (hA : MeasurableSet A) :
    |(Measure.pi fun j => gaussianMixture π (m₀ j) v).real A -
        (Measure.pi fun j => gaussianMixture π (m₁ j) v).real A| ≤
      √(N * a ^ 2 / (4 * σsq)) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp only [NNReal.coe_zero] at hv
    linarith
  have hK (j : Fin N) : klDiv (gaussianMixture π (m₀ j) v) (gaussianMixture π (m₁ j) v) ≤
      ENNReal.ofReal (a ^ 2 / (2 * σsq)) :=
    (klDiv_gaussianMixture_le_of_forall π hv0 (hs j)).trans <| ENNReal.ofReal_le_ofReal <|
      div_le_div_of_nonneg_left (sq_nonneg a) (by linarith) (by linarith)
  convert abs_measureReal_pi_sub_le_of_klDiv_le hK hA using 2
  ring

/-- **Trace-count lower bound for shifted traces.** In the setting of
`abs_measureReal_pi_gaussianMixture_sub_le`, a test with advantage at least `δ ≥ 0` needs
`4 δ² σsq ≤ N a²`, valid against every test. The count is the one for aligned traces; as a
common lower bound it does not compare the traces actually needed in the two settings. -/
theorem four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianMixture_sub (π : Measure T)
    [IsProbabilityMeasure π] {m₀ m₁ : Fin N → T → Fin d → ℝ} {a σsq : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v) (hs : ∀ j τ, ∑ k, (m₀ j τ k - m₁ j τ k) ^ 2 ≤ a ^ 2)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hadv : δ ≤ |(Measure.pi fun j => gaussianMixture π (m₀ j) v).real A -
      (Measure.pi fun j => gaussianMixture π (m₁ j) v).real A|) :
    4 * δ ^ 2 * σsq ≤ N * a ^ 2 := by
  have h := (Real.le_sqrt hδ (div_nonneg (by positivity) (by linarith))).mp
    (hadv.trans (abs_measureReal_pi_gaussianMixture_sub_le π hσ hv hs hA))
  rw [le_div_iff₀ (by linarith)] at h
  linarith

/-! ### Fixed linear statistics -/

/-- Integrals against the shifted-trace law are `π`-averages of integrals for each shift. -/
private theorem integral_gaussianMixture {π : Measure T} [IsProbabilityMeasure π]
    {m : T → Fin d → ℝ} {v : ℝ≥0} {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ τ, Integrable f (Measure.pi fun k => gaussianReal (m τ k) v)) :
    ∫ x, f x ∂gaussianMixture π m v =
      ∑ τ, π.real {τ} * ∫ x, f x ∂(Measure.pi fun k => gaussianReal (m τ k) v) := by
  rw [gaussianMixture_eq_sum, integral_finsetSum_measure fun τ _ =>
    (hf τ).smul_measure (measure_ne_top π _)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_smul_measure, smul_eq_mul, measureReal_def]

private theorem integrable_gaussianMixture {π : Measure T} {m : T → Fin d → ℝ} {v : ℝ≥0}
    [IsFiniteMeasure π] {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ τ, Integrable f (Measure.pi fun k => gaussianReal (m τ k) v)) :
    Integrable f (gaussianMixture π m v) := by
  rw [gaussianMixture_eq_sum, integrable_finsetSum_measure]
  exact fun τ _ => (hf τ).smul_measure (measure_ne_top π _)

/-- **Mean of a linear statistic of a shifted trace**: the `π`-average of its means for each
shift, `∑ τ, π {τ} ⟨w, m τ⟩`. -/
theorem integral_gaussianMixture_linear (π : Measure T) [IsProbabilityMeasure π]
    (m : T → Fin d → ℝ) (v : ℝ≥0) (w : Fin d → ℝ) :
    ∫ x, ∑ k, w k * x k ∂gaussianMixture π m v = ∑ τ, π.real {τ} * ∑ k, w k * m τ k := by
  rw [integral_gaussianMixture (f := fun x => ∑ k, w k * x k) fun τ =>
    integrable_dotProduct_pi_gaussianReal (m τ) (fun _ => v) w]
  exact Finset.sum_congr rfl fun τ _ =>
    congrArg (π.real {τ} * ·) (integral_dotProduct_pi_gaussianReal (m τ) (fun _ => v) w)

/-- **Variance of a linear statistic of a shifted trace**: the noise variance `v ∑ k, w k²` of
every fixed shift plus the variance `∑ τ, π {τ} ⟨w, m τ⟩² - (∑ τ, π {τ} ⟨w, m τ⟩)²` of its
mean over the shifts. -/
theorem variance_gaussianMixture_linear (π : Measure T) [IsProbabilityMeasure π]
    (m : T → Fin d → ℝ) (v : ℝ≥0) (w : Fin d → ℝ) :
    Var[fun x => ∑ k, w k * x k; gaussianMixture π m v] = v * ∑ k, w k ^ 2 +
      (∑ τ, π.real {τ} * (∑ k, w k * m τ k) ^ 2 - (∑ τ, π.real {τ} * ∑ k, w k * m τ k) ^ 2) := by
  set f : (Fin d → ℝ) → ℝ := fun x => ∑ k, w k * x k
  have hL2 (τ : T) : MemLp f 2 (Measure.pi fun k => gaussianReal (m τ k) v) :=
    memLp_dotProduct_pi_gaussianReal (m τ) (fun _ => v) w (by simp)
  have hsq (τ : T) : Integrable (f ^ 2) (Measure.pi fun k => gaussianReal (m τ k) v) :=
    (hL2 τ).integrable_sq
  have h2 (τ : T) : ∫ x, (f ^ 2) x ∂(Measure.pi fun k => gaussianReal (m τ k) v) =
      v * ∑ k, w k ^ 2 + (∑ k, w k * m τ k) ^ 2 := by
    have := variance_eq_sub (hL2 τ)
    have hvar : Var[f; Measure.pi fun k => gaussianReal (m τ k) v] = v * ∑ k, w k ^ 2 :=
      (variance_dotProduct_pi_gaussianReal (m τ) (fun _ => v) w).trans (by
        rw [← Finset.sum_mul, mul_comm])
    have hmean : ∫ x, f x ∂(Measure.pi fun k => gaussianReal (m τ k) v) = ∑ k, w k * m τ k :=
      integral_dotProduct_pi_gaussianReal (m τ) (fun _ => v) w
    rw [hvar, hmean] at this
    linarith
  have hmix : MemLp f 2 (gaussianMixture π m v) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (integrable_gaussianMixture hsq)
  have h1 : ∑ τ, π.real {τ} = 1 := by simp
  rw [variance_eq_sub hmix, integral_gaussianMixture hsq, integral_gaussianMixture_linear]
  simp only [h2, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
  ring

/-- **The shift only adds variance.** Under the shifted-trace law, the variance of a linear
statistic is at least `v ∑ k, w k²`, its variance under every fixed shift. -/
theorem mul_sum_sq_le_variance_gaussianMixture (π : Measure T) [IsProbabilityMeasure π]
    (m : T → Fin d → ℝ) (v : ℝ≥0) (w : Fin d → ℝ) :
    v * ∑ k, w k ^ 2 ≤ Var[fun x => ∑ k, w k * x k; gaussianMixture π m v] := by
  rw [variance_gaussianMixture_linear]
  linarith [Real.pow_arith_mean_le_arith_mean_pow_of_even Finset.univ (fun τ => π.real {τ})
    (fun τ => ∑ k, w k * m τ k) (fun _ _ => measureReal_nonneg) (by simp) even_two]

omit [Fintype T] [MeasurableSingletonClass T] in
private theorem nonneg_of_forall_measureReal_le (π : Measure T) [IsProbabilityMeasure π] {p : ℝ}
    (hπ : ∀ τ, π.real {τ} ≤ p) : 0 ≤ p :=
  have := nonempty_of_isProbabilityMeasure π
  measureReal_nonneg.trans (hπ (Classical.arbitrary T))

variable {π : Measure T} [IsProbabilityMeasure π] {m₀ m₁ : T → Fin d → ℝ} {pos : T → Fin d}
  {Δ : ℝ}

/-- Mean difference of a linear statistic when the mean vectors differ by `Δ` in the single
sample `pos τ` under shift `τ`. -/
private theorem integral_gaussianMixture_linear_sub
    (hm : ∀ τ k, m₀ τ k - m₁ τ k = if k = pos τ then Δ else 0) (v : ℝ≥0) (w : Fin d → ℝ) :
    ∫ x, ∑ k, w k * x k ∂gaussianMixture π m₀ v - ∫ x, ∑ k, w k * x k ∂gaussianMixture π m₁ v =
      Δ * ∑ τ, π.real {τ} * w (pos τ) := by
  rw [integral_gaussianMixture_linear, integral_gaussianMixture_linear]
  calc _ = ∑ τ, π.real {τ} * ∑ k, w k * (m₀ τ k - m₁ τ k) := by sum_ring
    _ = _ := by
      sum_ring [hm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Mean difference of a fixed linear statistic under a random shift.** If the mean vectors
differ by `Δ` in the single sample `pos τ` under shift `τ`, every shift has probability at most
`p`, and `|w k| ≤ W`, then the means of `⟨w, X⟩` under the two hypotheses differ by at most
`|Δ| · W · p · c`, where `c` is the number of shifts that move the leaking sample into the
support of `w`. -/
theorem abs_integral_gaussianMixture_linear_sub_le
    (hm : ∀ τ k, m₀ τ k - m₁ τ k = if k = pos τ then Δ else 0) {p : ℝ}
    (hπ : ∀ τ, π.real {τ} ≤ p) (v : ℝ≥0) {w : Fin d → ℝ} {W : ℝ} (hw : ∀ k, |w k| ≤ W) :
    |∫ x, ∑ k, w k * x k ∂gaussianMixture π m₀ v -
        ∫ x, ∑ k, w k * x k ∂gaussianMixture π m₁ v| ≤
      |Δ| * W * p * (Finset.univ.filter fun τ => w (pos τ) ≠ 0).card := by
  rw [integral_gaussianMixture_linear_sub hm, abs_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg Δ)
  rw [← Finset.sum_filter_ne_zero]
  calc |∑ τ ∈ Finset.univ.filter fun τ => π.real {τ} * w (pos τ) ≠ 0, π.real {τ} * w (pos τ)|
      ≤ ∑ τ ∈ Finset.univ.filter fun τ => w (pos τ) ≠ 0, |π.real {τ} * w (pos τ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun τ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact
            fun h h' => h (by rw [h', mul_zero])) fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ τ ∈ Finset.univ.filter fun τ => w (pos τ) ≠ 0, W * p := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [abs_mul, abs_of_nonneg measureReal_nonneg, mul_comm]
        exact mul_le_mul (hw _) (hπ τ) measureReal_nonneg ((abs_nonneg _).trans (hw (pos τ)))
    _ = W * (p * _) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc]

/-- **Signal-to-noise ceiling of a single-sample statistic under a random shift.** If the mean
vectors differ by `Δ` in the single sample `pos τ` under shift `τ`, with `pos` injective, and
every shift has probability at most `p`, then for every sample `k`,
`v · (mean difference of X k)² ≤ p² Δ² · Var[X k]` under either hypothesis's law (stated for the
second; swap the hypotheses for the first). For `v > 0` the ratio
`(mean difference)² / variance` is thus at most `p²` times the ratio `Δ² / v` of the aligned test
at the leaking sample. This is a ceiling: at a sample `k` outside the image of `pos` the mean
difference is `0`, and the variation of the mean over the shifts can add variance beyond `v`.
Under the heuristic that difference-of-means and correlation attacks need traces in inverse
proportion to this ratio, with `m` equally likely shifts such an attack on one sample needs at
least `m²` times the traces of the aligned test at the leaking sample; that estimate is not proved
here. This concerns fixed single-sample statistics only; against every test the shift is not
shown to give any gain: the bound valid for every test
(`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le`) has the numbers of aligned traces.
-/
theorem mul_sq_integral_gaussianMixture_eval_sub_le
    (hm : ∀ τ k, m₀ τ k - m₁ τ k = if k = pos τ then Δ else 0) (hpos : pos.Injective) {p : ℝ}
    (hπ : ∀ τ, π.real {τ} ≤ p) (v : ℝ≥0) (k : Fin d) :
    v * (∫ x, x k ∂gaussianMixture π m₀ v - ∫ x, x k ∂gaussianMixture π m₁ v) ^ 2 ≤
      p ^ 2 * Δ ^ 2 * Var[fun x => x k; gaussianMixture π m₁ v] := by
  have hstat : (fun x : Fin d → ℝ => x k) = fun x => ∑ j, Pi.single k 1 j * x j := by
    funext x
    simp [Pi.single_apply]
  have hvar := mul_sum_sq_le_variance_gaussianMixture π m₁ v (Pi.single k 1)
  have hw1 : ∑ j, (Pi.single k 1 : Fin d → ℝ) j ^ 2 = 1 := by
    rw [Fintype.sum_eq_single k fun j hj => by rw [Pi.single_eq_of_ne hj]; ring]
    simp
  rw [← hstat, hw1, mul_one] at hvar
  have hw : ∀ j, |(Pi.single k 1 : Fin d → ℝ) j| ≤ 1 := fun j => by
    by_cases h : j = k <;> simp [h]
  have hc :
      ((Finset.univ.filter fun τ => (Pi.single k 1 : Fin d → ℝ) (pos τ) ≠ 0).card : ℝ) ≤ 1 := by
    have h1 : (Finset.univ.filter fun τ => (Pi.single k 1 : Fin d → ℝ) (pos τ) ≠ 0).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb => hpos <| by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.single_apply, ne_eq,
          ite_eq_right_iff, one_ne_zero, imp_false, not_not] at ha hb
        rw [ha, hb]
    exact_mod_cast h1
  have hp0 : 0 ≤ p := nonneg_of_forall_measureReal_le π hπ
  have hmean := abs_integral_gaussianMixture_linear_sub_le hm hπ v hw
  rw [← hstat] at hmean
  have hd := hmean.trans <| mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (abs_nonneg Δ) zero_le_one) hp0) hc
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs, mul_one, mul_pow, sq_abs] at hsq
  calc (v : ℝ) * (∫ x, x k ∂gaussianMixture π m₀ v - ∫ x, x k ∂gaussianMixture π m₁ v) ^ 2
      ≤ v * (Δ ^ 2 * p ^ 2) := by gcongr
    _ ≤ p ^ 2 * Δ ^ 2 * Var[fun x => x k; gaussianMixture π m₁ v] := by
        rw [mul_comm (v : ℝ), mul_comm (Δ ^ 2)]
        gcongr

/-- **Signal-to-noise ceiling of any fixed linear statistic under a random shift.** In the
setting of `mul_sq_integral_gaussianMixture_eval_sub_le`, for every fixed weighting `w`,
`v · (mean difference of ⟨w, X⟩)² ≤ p Δ² · Var[⟨w, X⟩]`. For `v > 0` and a statistic of positive
variance (for `v > 0`, any `w ≠ 0`) this reads as a signal-to-noise ratio of at most `p Δ² / v`;
the zero weighting is allowed, and the inequality, which has no denominator, covers it. A
weighting may integrate over all the
positions the leak can occupy, which is why the factor is `p` rather than the `p²` of a single
sample; the test file checks an instance with eight equally likely cyclic shifts where the
all-ones weighting attains it. Under the inverse signal-to-noise heuristic, with `m` equally
likely shifts, the estimated trace count of difference-of-means attacks on a fixed linear
statistic is at least `m` times that of the aligned single-sample test. -/
theorem mul_sq_integral_gaussianMixture_linear_sub_le
    (hm : ∀ τ k, m₀ τ k - m₁ τ k = if k = pos τ then Δ else 0) (hpos : pos.Injective) {p : ℝ}
    (hπ : ∀ τ, π.real {τ} ≤ p) (v : ℝ≥0) (w : Fin d → ℝ) :
    v * (∫ x, ∑ k, w k * x k ∂gaussianMixture π m₀ v -
        ∫ x, ∑ k, w k * x k ∂gaussianMixture π m₁ v) ^ 2 ≤
      p * Δ ^ 2 * Var[fun x => ∑ k, w k * x k; gaussianMixture π m₁ v] := by
  rw [integral_gaussianMixture_linear_sub hm]
  have hvar := mul_sum_sq_le_variance_gaussianMixture π m₁ v w
  have hJ := Real.pow_arith_mean_le_arith_mean_pow_of_even Finset.univ (fun τ => π.real {τ})
    (fun τ => w (pos τ)) (fun _ _ => measureReal_nonneg) (by simp) even_two
  have hinj : ∑ τ, w (pos τ) ^ 2 ≤ ∑ k, w k ^ 2 := by
    rw [← Finset.sum_image (f := fun k => w k ^ 2) (s := Finset.univ) fun a _ b _ h => hpos h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _
  have hp : ∑ τ, π.real {τ} * w (pos τ) ^ 2 ≤ p * ∑ k, w k ^ 2 :=
    calc ∑ τ, π.real {τ} * w (pos τ) ^ 2 ≤ ∑ τ, p * w (pos τ) ^ 2 :=
          Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_right (hπ τ) (sq_nonneg _)
      _ ≤ p * ∑ k, w k ^ 2 := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hinj (nonneg_of_forall_measureReal_le π hπ)
  have hv0 : (0 : ℝ) ≤ v := v.val_nonneg
  calc (v : ℝ) * (Δ * ∑ τ, π.real {τ} * w (pos τ)) ^ 2
      = Δ ^ 2 * (v * (∑ τ, π.real {τ} * w (pos τ)) ^ 2) := by ring
    _ ≤ Δ ^ 2 * (v * (p * ∑ k, w k ^ 2)) := by gcongr; exact hJ.trans hp
    _ = p * Δ ^ 2 * (v * ∑ k, w k ^ 2) := by ring
    _ ≤ p * Δ ^ 2 * Var[fun x => ∑ k, w k * x k; gaussianMixture π m₁ v] := by
        have := nonneg_of_forall_measureReal_le π hπ
        gcongr

end Cslib.Probability
