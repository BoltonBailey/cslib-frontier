/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.Algebra.BigOperators.OneSubProd
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Probability.Divergence.HellingerDensity
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fisher information bounds the Hellinger distance of a shift

Let `f` be a probability density on `ℝ` whose square root is locally absolutely continuous, and
put `J = 4 ∫ ((√f)′)²` (`Cslib.Probability.fisherInformation`). Where `f > 0` is differentiable,
`(√f)′ = f′ / (2 √f)`, so `J = ∫ f′² / f`, the Fisher information of the location family
`f (· - θ)` and the quantity `J (μ)` of [Tsybakov2009], Theorem 2.13 (iii), p. 121.

* **The Hellinger shift bound**
  (`Cslib.Probability.integral_sqrt_sub_sqrt_comp_sub_sq_le`):
  `∫ (√f(x) - √f(x - d))² dx ≤ d² J / 4`. This is the condition
  `∫ (√p(y) - √p(y + t))² dy ≤ p* t²` of [Tsybakov2009], Exercise 2.7 (1), pp. 134–135, with
  `p* = J / 4`. The proof writes `√f(x) - √f(x - d) = ∫ u in 0..d, (√f)′ (x - u)` (Mathlib's
  fundamental theorem of calculus for absolutely continuous functions), applies the
  Cauchy–Schwarz inequality on `[0, d]` and integrates over `x` with Fubini's theorem
  (`Cslib.Probability.integral_sub_comp_sub_sq_le`, for any locally absolutely continuous `s` with
  `s′ ∈ L²`). The derivation is ours; [Tsybakov2009] states the condition, not this way of
  meeting it.
* **The affinity of two shifts**
  (`Cslib.Probability.one_sub_sq_mul_fisherInformation_le_integral_sqrt_mul_sqrt`):
  `∫ √f(x - m₀) √f(x - m₁) dx ≥ 1 - (m₀ - m₁)² J / 8`, since the squared Hellinger distance in
  the convention of [Tsybakov2009] (Definition 2.3, p. 83) is `H² = 2 (1 - ∫ √f √g)`
  (property (iii), p. 83).
* **The trace bound** (`Cslib.Probability.abs_measureReal_withDensity_prod_sub_le`): for
  independent samples `xᵢ = mᵢ + zᵢ` with noise densities `fᵢ` of Fisher information `Jᵢ`, every
  measurable test `A` distinguishes the mean vectors `m₀` and `m₁` with advantage at most
  `√(∑ Jᵢ (m₀ᵢ - m₁ᵢ)²) / 2`. The affinities multiply over the samples
  (`Cslib.Probability.integral_sqrt_prod_mul_sqrt_prod`, [Tsybakov2009] property (iv), p. 83),
  `1 - ∏ Bᵢ ≤ ∑ (1 - Bᵢ)` for `Bᵢ ∈ [0, 1]`, and Le Cam's inequality
  (`Cslib.Probability.abs_measureReal_withDensity_sub_le`, [Tsybakov2009] Lemma 2.3, p. 86)
  gives `|P A - Q A| ≤ √(1 - B²) ≤ √(2 (1 - B))`.
* **The Gaussian check** (`Cslib.Probability.fisherInformation_gaussianPDFReal`): the Gaussian
  density of variance `v` has `J = 1 / v`. With `N` samples each shifted by at most `a`, the
  trace bound is then `√(N a² / (4 v))`, the bound of
  `Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le` for one sample per trace
  (`Probability/Distinguishing`, obtained there from the Kullback–Leibler divergence and
  Pinsker's inequality); `CslibFrontierTests/Probability/FisherHellinger` checks this.

No bound in terms of the variance alone is possible: noise taking the values `±M` has variance
`M²`, yet most shifts of it are perfectly distinguishable. Finite Fisher information excludes such
noise, which has no density. A certified upper bound on `J` for a concrete dither law convolved
with a Gaussian floor (which needs certified quadrature) is left for later.

## Main results

* `Cslib.Probability.integral_sub_comp_sub_sq_le`: `∫ (s x - s (x - d))² ≤ d² ∫ s′²`.
* `Cslib.Probability.fisherInformation`: `J = 4 ∫ ((√f)′)²`.
* `Cslib.Probability.integral_sqrt_sub_sqrt_comp_sub_sq_le`: the Hellinger shift bound.
* `Cslib.Probability.one_sub_sq_mul_fisherInformation_le_integral_sqrt_mul_sqrt`: the affinity.
* `Cslib.Probability.abs_measureReal_withDensity_prod_sub_le`: the trace bound.
* `Cslib.Probability.fisherInformation_gaussianPDFReal`,
  `Cslib.Probability.absolutelyContinuousOnInterval_sqrt_gaussianPDFReal`,
  `Cslib.Probability.integrable_deriv_sqrt_gaussianPDFReal_sq`: the Gaussian case.

## References

* [A. B. Tsybakov, *Introduction to Nonparametric Estimation*][Tsybakov2009]: §2.4, Definition
  2.3 and properties (iii)–(iv), p. 83, and Lemma 2.3, p. 86; §2.7, Theorem 2.13 (iii), p. 121;
  §2.9, Exercise 2.7 (1), pp. 134–135.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {s : ℝ → ℝ}

/-- The fundamental theorem of calculus along a shift:
`s x - s (x - d) = ∫ u in 0..d, s′ (x - u)`. -/
private theorem sub_comp_sub_eq_integral (hac : ∀ a b, AbsolutelyContinuousOnInterval s a b)
    (x d : ℝ) : s x - s (x - d) = ∫ u in (0 : ℝ)..d, deriv s (x - u) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t => deriv s t) x, sub_zero,
    (hac (x - d) x).integral_deriv_eq_sub]

/-- Pointwise Cauchy–Schwarz: `(s x - s (x - d))² ≤ d ∫_{(0, d]} s′ (x - u)² du` for `d ≥ 0`. -/
private theorem sq_sub_comp_sub_le (hac : ∀ a b, AbsolutelyContinuousOnInterval s a b)
    (hJ : Integrable fun x => deriv s x ^ 2) {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    (s x - s (x - d)) ^ 2 ≤ d * ∫ u in Set.Ioc 0 d, deriv s (x - u) ^ 2 := by
  rw [sub_comp_sub_eq_integral hac, intervalIntegral.integral_of_le hd]
  have h1 : IntegrableOn (fun u => deriv s (x - u)) (Set.Ioc 0 d) := by
    have := ((hac (x - d) x).intervalIntegrable_deriv).comp_sub_left x
    rw [sub_self, sub_sub_cancel] at this
    exact this.symm.1
  have hcs := sq_integral_mul_le (P := volume.restrict (Set.Ioc 0 d)) (f := fun _ => (1 : ℝ))
    (g := fun u => deriv s (x - u)) (by simp)
    (hJ.comp_sub_left x).integrableOn (by simp only [one_mul]; exact h1)
  simpa [Real.volume_real_Ioc_of_le hd] using hcs

/-- Fubini: `∫ x, ∫ u in (0, d], s′ (x - u)² = d ∫ s′²`, with the inner integral integrable. -/
private theorem integral_integral_comp_sub_sq (hJ : Integrable fun x => deriv s x ^ 2) {d : ℝ}
    (hd : 0 ≤ d) :
    Integrable (fun x => ∫ u in Set.Ioc 0 d, deriv s (x - u) ^ 2) ∧
      ∫ x, ∫ u in Set.Ioc 0 d, deriv s (x - u) ^ 2 = d * ∫ x, deriv s x ^ 2 := by
  have hm : AEStronglyMeasurable (Function.uncurry fun x u => deriv s (x - u) ^ 2)
      (volume.prod (volume.restrict (Set.Ioc 0 d))) :=
    (((measurable_deriv s).comp (measurable_fst.sub measurable_snd)).pow_const
      2).aestronglyMeasurable
  have hF : Integrable (Function.uncurry fun x u => deriv s (x - u) ^ 2)
      (volume.prod (volume.restrict (Set.Ioc 0 d))) := by
    refine (integrable_prod_iff' hm).2 ⟨ae_of_all _ fun u => hJ.comp_sub_right u, ?_⟩
    simp only [Function.uncurry_apply_pair, norm_pow, Real.norm_eq_abs, sq_abs,
      integral_sub_right_eq_self (fun x => deriv s x ^ 2)]
    exact integrable_const _
  refine ⟨hF.integral_prod_left, ?_⟩
  rw [integral_integral_swap hF]
  simp [integral_sub_right_eq_self (fun x => deriv s x ^ 2), Real.volume_real_Ioc_of_le hd]

/-- **The shift bound in `L²`.** If `s` is absolutely continuous on every interval and `s′ ∈ L²`,
then `∫ (s x - s (x - d))² ≤ d² ∫ s′²`. -/
theorem integral_sub_comp_sub_sq_le (hac : ∀ a b, AbsolutelyContinuousOnInterval s a b)
    (hJ : Integrable fun x => deriv s x ^ 2) (d : ℝ) :
    ∫ x, (s x - s (x - d)) ^ 2 ≤ d ^ 2 * ∫ x, deriv s x ^ 2 := by
  wlog hd : 0 ≤ d generalizing d
  · have h := this (-d) (by linarith)
    rw [neg_sq, ← integral_sub_right_eq_self (fun x => (s x - s (x - -d)) ^ 2) d] at h
    have e (x : ℝ) : (s (x - d) - s (x - d - -d)) ^ 2 = (s x - s (x - d)) ^ 2 := by
      rw [sub_neg_eq_add, sub_add_cancel]; ring
    simpa only [e] using h
  obtain ⟨hI, hEq⟩ := integral_integral_comp_sub_sq hJ hd
  calc ∫ x, (s x - s (x - d)) ^ 2
      ≤ ∫ x, d * ∫ u in Set.Ioc 0 d, deriv s (x - u) ^ 2 :=
        integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hI.const_mul d)
          (ae_of_all _ (sq_sub_comp_sub_le hac hJ hd))
    _ = d ^ 2 * ∫ x, deriv s x ^ 2 := by rw [integral_const_mul, hEq]; ring

/-- The **Fisher information** of a density `f` on `ℝ`, as `J = 4 ∫ ((√f)′)²`. Where `f > 0` is
differentiable this integrand is `f′² / f` ([Tsybakov2009], Theorem 2.13 (iii), p. 121, writes
`J (μ) = ∫ μ′² / μ`). The theorems below assume `√f` locally absolutely continuous and
`((√f)′)²` integrable. -/
noncomputable def fisherInformation (f : ℝ → ℝ) : ℝ :=
  4 * ∫ x, deriv (fun y => √(f y)) x ^ 2

/-- The defining equation of `Cslib.Probability.fisherInformation`, for clients that compute or
bound it for a particular density. -/
theorem fisherInformation_def (f : ℝ → ℝ) :
    fisherInformation f = 4 * ∫ x, deriv (fun y => √(f y)) x ^ 2 := by
  unfold fisherInformation; rfl

/-- The Fisher information is nonnegative. -/
theorem fisherInformation_nonneg (f : ℝ → ℝ) : 0 ≤ fisherInformation f := by
  rw [fisherInformation_def]
  exact mul_nonneg (by norm_num) (integral_nonneg fun x => sq_nonneg _)

/-- **The Hellinger shift bound.** If `√f` is absolutely continuous on every interval and
`((√f)′)²` is integrable, then `∫ (√f(x) - √f(x - d))² ≤ d² J / 4` ([Tsybakov2009],
Exercise 2.7 (1), pp. 134–135, has this condition with `p* = J / 4`). -/
theorem integral_sqrt_sub_sqrt_comp_sub_sq_le {f : ℝ → ℝ}
    (hac : ∀ a b, AbsolutelyContinuousOnInterval (fun x => √(f x)) a b)
    (hJ : Integrable fun x => deriv (fun y => √(f y)) x ^ 2) (d : ℝ) :
    ∫ x, (√(f x) - √(f (x - d))) ^ 2 ≤ d ^ 2 * fisherInformation f / 4 := by
  have := integral_sub_comp_sub_sq_le hac hJ d
  rw [fisherInformation_def]
  linarith

/-- **The Hellinger affinity of two shifts.** For a probability density `f` as in
`Cslib.Probability.integral_sqrt_sub_sqrt_comp_sub_sq_le`,
`∫ √f(x - m₀) √f(x - m₁) ≥ 1 - (m₀ - m₁)² J / 8`. -/
theorem one_sub_sq_mul_fisherInformation_le_integral_sqrt_mul_sqrt {f : ℝ → ℝ} (hf0 : 0 ≤ f)
    (hf : Integrable f) (hf1 : ∫ x, f x = 1)
    (hac : ∀ a b, AbsolutelyContinuousOnInterval (fun x => √(f x)) a b)
    (hJ : Integrable fun x => deriv (fun y => √(f y)) x ^ 2) (m₀ m₁ : ℝ) :
    1 - (m₀ - m₁) ^ 2 * fisherInformation f / 8 ≤ ∫ x, √(f (x - m₀)) * √(f (x - m₁)) := by
  set c := m₁ - m₀
  have e : ∫ x, √(f (x - m₀)) * √(f (x - m₁)) = ∫ y, √(f y) * √(f (y - c)) := by
    rw [← integral_add_right_eq_self _ m₀]
    congr 1; ext y; congr 3 <;> ring
  have hg : Integrable fun y => f (y - c) := hf.comp_sub_right c
  have hB := integrable_sqrt_mul_sqrt hf0 (fun y => hf0 (y - c)) hf hg
  have hx (y : ℝ) : (√(f y) - √(f (y - c))) ^ 2 =
      f y + f (y - c) - 2 * (√(f y) * √(f (y - c))) := by
    nlinarith [Real.sq_sqrt (hf0 y), Real.sq_sqrt (hf0 (y - c))]
  have hs := integral_sqrt_sub_sqrt_comp_sub_sq_le hac hJ c
  simp only [hx] at hs
  have e2 : ∫ y, (f y + f (y - c) - 2 * (√(f y) * √(f (y - c)))) =
      1 + 1 - 2 * ∫ y, √(f y) * √(f (y - c)) := by
    rw [integral_sub (f := fun y => f y + f (y - c)) (hf.add hg) (hB.const_mul 2),
      integral_add hf hg, integral_const_mul,
      integral_sub_right_eq_self (fun y => f y) c, hf1]
  rw [e2] at hs
  rw [e]
  have : c ^ 2 = (m₀ - m₁) ^ 2 := by ring
  rw [this] at hs
  linarith

/-- The affinity `∫ √f √g` of two probability densities is at most `1`. -/
private theorem integral_sqrt_mul_sqrt_le_one {f g : ℝ → ℝ} (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hf : Integrable f) (hg : Integrable g) (hf1 : ∫ x, f x = 1) (hg1 : ∫ x, g x = 1) :
    ∫ x, √(f x) * √(g x) ≤ 1 := by
  calc ∫ x, √(f x) * √(g x) ≤ ∫ x, (f x + g x) / 2 :=
        integral_mono (integrable_sqrt_mul_sqrt hf0 hg0 hf hg) ((hf.add hg).div_const 2)
          fun x => by
            rw [← Real.sqrt_mul (hf0 x)]
            exact Real.sqrt_mul_le_add_div_two (hf0 x) (hg0 x)
    _ = 1 := by rw [integral_div, integral_add hf hg, hf1, hg1]; norm_num

/-- **Trace bound from Fisher information.** Samples `xᵢ = mᵢ + zᵢ` (`i : ι`, finite) with
independent noise `zᵢ` of density `fᵢ`, where each `√fᵢ` is absolutely continuous on every interval
and `((√fᵢ)′)²` is integrable. Every measurable test `A` distinguishes the mean vectors `m₀` and
`m₁` with advantage at most `√(∑ Jᵢ (m₀ᵢ - m₁ᵢ)²) / 2`, where `Jᵢ` is the Fisher information
of `fᵢ`. -/
theorem abs_measureReal_withDensity_prod_sub_le {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf : ∀ i, Integrable (f i)) (hf1 : ∀ i, ∫ x, f i x = 1)
    (hac : ∀ i a b, AbsolutelyContinuousOnInterval (fun x => √(f i x)) a b)
    (hJ : ∀ i, Integrable fun x => deriv (fun y => √(f i y)) x ^ 2) (m₀ m₁ : ι → ℝ)
    {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    |(volume.withDensity fun x => ENNReal.ofReal (∏ i, f i (x i - m₀ i))).real A -
        (volume.withDensity fun x => ENNReal.ofReal (∏ i, f i (x i - m₁ i))).real A| ≤
      √(∑ i, fisherInformation (f i) * (m₀ i - m₁ i) ^ 2) / 2 := by
  have hi (m : ι → ℝ) (i : ι) : Integrable fun x => f i (x - m i) := (hf i).comp_sub_right _
  have hi1 (m : ι → ℝ) (i : ι) : ∫ x, f i (x - m i) = 1 := by
    rw [integral_sub_right_eq_self (fun x => f i x), hf1]
  have hP0 (m : ι → ℝ) : 0 ≤ fun x : ι → ℝ => ∏ i, f i (x i - m i) :=
    fun x => Finset.prod_nonneg fun i _ => hf0 i _
  have hP (m : ι → ℝ) : Integrable fun x : ι → ℝ => ∏ i, f i (x i - m i) := by
    rw [volume_pi]; exact Integrable.fintype_prod (f := fun i x => f i (x - m i)) (hi m)
  have hP1 (m : ι → ℝ) : ∫ x : ι → ℝ, ∏ i, f i (x i - m i) = 1 := by
    rw [integral_fintype_prod_volume_eq_prod (f := fun i x => f i (x - m i))]
    simp [hi1]
  have hB : ∫ x : ι → ℝ, √(∏ i, f i (x i - m₀ i)) * √(∏ i, f i (x i - m₁ i)) =
      ∏ i, ∫ x, √(f i (x - m₀ i)) * √(f i (x - m₁ i)) := by
    rw [volume_pi]
    exact integral_sqrt_prod_mul_sqrt_prod (f := fun i x => f i (x - m₀ i))
      (g := fun i x => f i (x - m₁ i)) (fun i _ => hf0 i _) (fun i _ => hf0 i _)
  have h := abs_measureReal_withDensity_sub_le (hP0 m₀) (hP0 m₁) (hP m₀) (hP m₁) (hP1 m₀)
    (hP1 m₁) hA
  rw [hB] at h
  set b := fun i => ∫ x, √(f i (x - m₀ i)) * √(f i (x - m₁ i))
  have hb0 (i : ι) : 0 ≤ b i :=
    integral_nonneg fun x => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hb1 (i : ι) : b i ≤ 1 := integral_sqrt_mul_sqrt_le_one (fun x => hf0 i (x - m₀ i))
    (fun x => hf0 i (x - m₁ i)) (hi m₀ i) (hi m₁ i) (hi1 m₀ i) (hi1 m₁ i)
  have hsum := Finset.univ.one_sub_prod_le_sum_one_sub (fun i _ => hb0 i) fun i _ => hb1 i
  have hlo (i : ι) : 1 - b i ≤ fisherInformation (f i) * (m₀ i - m₁ i) ^ 2 / 8 := by
    have := one_sub_sq_mul_fisherInformation_le_integral_sqrt_mul_sqrt (hf0 i) (hf i) (hf1 i)
      (hac i) (hJ i) (m₀ i) (m₁ i)
    simp only [b]; linarith
  have hsum' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlo i
  have hp0 : 0 ≤ ∏ i, b i := Finset.prod_nonneg fun i _ => hb0 i
  have hp1 : ∏ i, b i ≤ 1 := Finset.prod_le_one₀ (fun i _ => hb0 i) fun i _ => hb1 i
  refine h.trans ?_
  rw [show √(∑ i, fisherInformation (f i) * (m₀ i - m₁ i) ^ 2) / 2 =
      √((∑ i, fisherInformation (f i) * (m₀ i - m₁ i) ^ 2) / 4) by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_le_sqrt ?_
  rw [← Finset.sum_div] at hsum'
  nlinarith

/-- The square root of a Gaussian density in closed form. -/
private theorem sqrt_gaussianPDFReal (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    √(gaussianPDFReal m v x) =
      √((√(2 * Real.pi * v))⁻¹) * Real.exp (-(x - m) ^ 2 / (4 * v)) := by
  rw [gaussianPDFReal, Real.sqrt_mul (by positivity), ← Real.exp_half]
  congr 2
  ring

/-- The derivative of the square root of a Gaussian density, squared. -/
private theorem deriv_sqrt_gaussianPDFReal_sq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    deriv (fun y => √(gaussianPDFReal m v y)) x ^ 2 =
      gaussianPDFReal m v x * (x - m) ^ 2 / (4 * (v : ℝ) ^ 2) := by
  have hv' : (0 : ℝ) < v := by positivity
  simp only [sqrt_gaussianPDFReal]
  have hd : HasDerivAt (fun y => √((√(2 * Real.pi * v))⁻¹) * Real.exp (-(y - m) ^ 2 / (4 * v)))
      (√((√(2 * Real.pi * v))⁻¹) * (Real.exp (-(x - m) ^ 2 / (4 * v)) *
        (-(2 * (x - m)) / (4 * v)))) x := by
    refine HasDerivAt.const_mul _ (HasDerivAt.exp ?_)
    simpa using (((hasDerivAt_id x).sub_const m).pow 2).neg.div_const (4 * (v : ℝ))
  rw [hd.deriv, gaussianPDFReal, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    ← Real.exp_natCast_mul]
  field_simp
  ring_nf

/-- The square root of a Gaussian density is absolutely continuous on every interval. -/
theorem absolutelyContinuousOnInterval_sqrt_gaussianPDFReal (m : ℝ) (v : ℝ≥0) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => √(gaussianPDFReal m v x)) a b := by
  simp only [sqrt_gaussianPDFReal]
  exact ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)

/-- `∫ (x - m)² φ = v` for the Gaussian density `φ` of mean `m` and variance `v ≠ 0`. -/
theorem integral_gaussianPDFReal_mul_sq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, gaussianPDFReal m v x * (x - m) ^ 2 = v := by
  have h := variance_fun_id_gaussianReal (μ := m) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
    integral_gaussianReal_eq_integral_smul hv] at h
  simpa using h

/-- The square of the derivative of the square root of a Gaussian density is integrable. -/
theorem integrable_deriv_sqrt_gaussianPDFReal_sq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable fun x => deriv (fun y => √(gaussianPDFReal m v y)) x ^ 2 := by
  simp only [deriv_sqrt_gaussianPDFReal_sq m hv]
  refine (Integrable.of_integral_ne_zero ?_).div_const _
  rw [integral_gaussianPDFReal_mul_sq m hv]
  exact_mod_cast hv

/-- **The Gaussian case:** the Gaussian density of variance `v ≠ 0` has Fisher information
`1 / v`. -/
theorem fisherInformation_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    fisherInformation (gaussianPDFReal m v) = (v : ℝ)⁻¹ := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [fisherInformation_def]
  simp only [deriv_sqrt_gaussianPDFReal_sq m hv, integral_div,
    integral_gaussianPDFReal_mul_sq m hv]
  field_simp

end Cslib.Probability
