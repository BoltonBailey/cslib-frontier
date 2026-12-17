/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Divergence.FisherHellinger
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A dither never raises Fisher information above the Gaussian floor's

Let a dither `D t`, with `t` drawn from a finite law `μ`, be added to Gaussian noise of variance
`v`, independent of the dither. The sum has the density `f x = ∑ t, μ {t} φ(x - D t)`, where `φ`
is the centred Gaussian density of variance `v`. This file proves that `f` satisfies the
hypotheses of the Fisher-information trace bound of `Probability/Divergence/FisherHellinger` and
that its Fisher information is at most `1 / v`, that of the Gaussian noise alone. So a bound on
the advantage through the Fisher information of `f` is never weaker than the one for the Gaussian
noise alone.

* **Convexity over finite mixtures** (`Cslib.Probability.fisherInformation_sum_le`): for
  nonnegative differentiable densities `f t` and weights `w t ≥ 0`,
  `J (∑ w t · f t) ≤ ∑ w t · J (f t)`. Pointwise, `(√f)′² = f′² / (4 f)`, and the Cauchy–Schwarz
  inequality gives `(∑ w t · (f t)′)² ≤ (∑ w t · f t) (∑ w t · (f t)′² / f t)`; then integrate.
  Where some `f t` vanishes it has a minimum, so its derivative vanishes too, and where the
  mixture vanishes so does the derivative of its square root.
* **The Gaussian mixture** (`Cslib.Probability.fisherInformation_sum_gaussianPDFReal_le`):
  each Gaussian term has `J = 1 / v` (`Cslib.Probability.fisherInformation_gaussianPDFReal`) and
  the weights sum to `1`, so `J (f) ≤ 1 / v`. The square root of `f` is `C¹`, since `f` is smooth
  and either positive or identically `0`, hence absolutely continuous on every interval
  (`Cslib.Probability.absolutelyContinuousOnInterval_sqrt_sum_gaussianPDFReal`).
* **The trace bound**
  (`Cslib.Probability.abs_measureReal_withDensity_prod_sum_gaussianPDFReal_sub_le`): with the
  dither drawn independently for each of `N` samples and means differing by at most `|a|` per
  sample, every measurable test has advantage at most `√(N a² / (4 v))`, the bound of
  `Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le` for Gaussian noise alone.

**Sources.** For `X` with a density, [Blachman1965], p. 269, states `J (X_f) ≤ 1 / f`, where
`X_f` is `X` plus independent Gaussian noise of variance `f`; his Cauchy–Schwarz step (Eq. (9))
uses the density of `X` only as a weight. The discrete case proved here is ours, by the same
Cauchy–Schwarz route. Stam's convolution inequality ([Stam1959], Eq. (2.9), p. 105, with the
`1 / J` form in footnote 4) gives the general fact that adding independent noise does not
increase Fisher information, but it assumes densities that are positive everywhere (condition
(i), p. 102), so it does not cover a discrete dither law.

## Main results

* `Cslib.Probability.integrable_deriv_sqrt_sum_sq`, `Cslib.Probability.fisherInformation_sum_le`:
  convexity of the Fisher information over finite mixtures.
* `Cslib.Probability.absolutelyContinuousOnInterval_sqrt_sum_gaussianPDFReal`,
  `Cslib.Probability.integrable_deriv_sqrt_sum_gaussianPDFReal_sq`,
  `Cslib.Probability.fisherInformation_sum_gaussianPDFReal_le`: the dithered Gaussian floor.
* `Cslib.Probability.abs_measureReal_withDensity_prod_sum_gaussianPDFReal_sub_le`: the trace bound.

## References

* [A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and
  Shannon*][Stam1959], Information and Control 2 (2), 1959, pp. 101–112,
  doi:10.1016/S0019-9958(59)90348-1: Eq. (2.9) and footnote 4, p. 105.
* [N. Blachman, *The convolution inequality for entropy powers*][Blachman1965], IEEE Trans.
  Inform. Theory 11 (2), 1965, pp. 267–271, doi:10.1109/TIT.1965.1053768: p. 269, Eq. (9).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {T : Type*} [Fintype T] {w : T → ℝ} {f : T → ℝ → ℝ}

/-- A nonnegative function has a local minimum wherever it vanishes. -/
private theorem isLocalMin_of_nonneg {g : ℝ → ℝ} {x : ℝ} (hg : ∀ y, 0 ≤ g y) (hx : g x = 0) :
    IsLocalMin g x :=
  Filter.Eventually.of_forall fun y => by rw [hx]; exact hg y

/-- `(√g)′² = g′² / (4 g)` for a nonnegative `g` differentiable at `x`. Where `g x = 0` both sides
are `0`: `g` and `√g` have a minimum there, and `g′² / 0 = 0`. -/
theorem deriv_sqrt_sq {g : ℝ → ℝ} {x : ℝ} (hd : DifferentiableAt ℝ g x)
    (hg : ∀ y, 0 ≤ g y) : deriv (fun y => √(g y)) x ^ 2 = deriv g x ^ 2 / (4 * g x) := by
  rcases (hg x).eq_or_lt with hx | hx
  · rw [(isLocalMin_of_nonneg hg hx.symm).deriv_eq_zero,
      (isLocalMin_of_nonneg (fun y => Real.sqrt_nonneg (g y))
        (by rw [← hx, Real.sqrt_zero])).deriv_eq_zero, ← hx]
    simp
  · rw [(hd.hasDerivAt.sqrt hx.ne').deriv, div_pow, mul_pow, Real.sq_sqrt hx.le]
    ring

/-- **Pointwise convexity:** `(√(∑ w t · f t))′² ≤ ∑ w t · (√(f t))′²`, by the Cauchy–Schwarz
inequality. -/
private theorem deriv_sqrt_sum_sq_le (hw : ∀ t, 0 ≤ w t) (hf : ∀ t x, 0 ≤ f t x)
    (hd : ∀ t, Differentiable ℝ (f t)) (x : ℝ) :
    deriv (fun y => √(∑ t, w t * f t y)) x ^ 2 ≤
      ∑ t, w t * deriv (fun y => √(f t y)) x ^ 2 := by
  have hF : HasDerivAt (fun y => ∑ t, w t * f t y) (∑ t, w t * deriv (f t) x) x :=
    HasDerivAt.fun_sum fun t _ => ((hd t x).hasDerivAt).const_mul (w t)
  have hF0 (y : ℝ) : 0 ≤ ∑ t, w t * f t y :=
    Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (hf t y)
  rw [deriv_sqrt_sq hF.differentiableAt hF0, hF.deriv]
  simp only [deriv_sqrt_sq (hd _ x) (hf _)]
  have hg0 : 0 ≤ ∑ t, w t * (deriv (f t) x ^ 2 / f t x) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (div_nonneg (sq_nonneg _) (hf t x))
  have hcs : (∑ t, w t * deriv (f t) x) ^ 2 ≤
      (∑ t, w t * (deriv (f t) x ^ 2 / f t x)) * ∑ t, w t * f t x :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun t _ => mul_nonneg (hw t) (div_nonneg (sq_nonneg _) (hf t x)))
      (fun t _ => mul_nonneg (hw t) (hf t x)) fun t _ => le_of_eq <| by
        rcases (hf t x).eq_or_lt with h | h
        · rw [(isLocalMin_of_nonneg (hf t) h.symm).deriv_eq_zero, ← h]
          simp
        · have := h.ne'
          field_simp
  have e : ∑ t, w t * (deriv (f t) x ^ 2 / (4 * f t x)) =
      (∑ t, w t * (deriv (f t) x ^ 2 / f t x)) / 4 := by sum_ring
  rw [e]
  rcases (hF0 x).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, div_zero]
    positivity
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith

/-- The square of the derivative of `√(∑ w t · f t)` is integrable when each `((√(f t))′)²` is. -/
theorem integrable_deriv_sqrt_sum_sq (hw : ∀ t, 0 ≤ w t) (hf : ∀ t x, 0 ≤ f t x)
    (hd : ∀ t, Differentiable ℝ (f t))
    (hJ : ∀ t, Integrable fun x => deriv (fun y => √(f t y)) x ^ 2) :
    Integrable fun x => deriv (fun y => √(∑ t, w t * f t y)) x ^ 2 :=
  (integrable_finsetSum _ fun t _ => (hJ t).const_mul (w t)).mono'
    ((measurable_deriv _).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact deriv_sqrt_sum_sq_le hw hf hd x)

/-- **Convexity of the Fisher information over finite mixtures.** For nonnegative differentiable
`f t` with `((√(f t))′)²` integrable and weights `w t ≥ 0`,
`J (∑ w t · f t) ≤ ∑ w t · J (f t)`. -/
theorem fisherInformation_sum_le (hw : ∀ t, 0 ≤ w t) (hf : ∀ t x, 0 ≤ f t x)
    (hd : ∀ t, Differentiable ℝ (f t))
    (hJ : ∀ t, Integrable fun x => deriv (fun y => √(f t y)) x ^ 2) :
    fisherInformation (fun x => ∑ t, w t * f t x) ≤ ∑ t, w t * fisherInformation (f t) := by
  have hI := integral_mono (integrable_deriv_sqrt_sum_sq hw hf hd hJ)
    (integrable_finsetSum _ fun t _ => (hJ t).const_mul (w t))
    (deriv_sqrt_sum_sq_le hw hf hd)
  rw [integral_finsetSum _ fun t _ => (hJ t).const_mul (w t)] at hI
  simp only [fisherInformation_def, integral_const_mul] at hI ⊢
  calc 4 * ∫ x, deriv (fun y => √(∑ t, w t * f t y)) x ^ 2
      ≤ 4 * ∑ t, w t * ∫ x, deriv (fun y => √(f t y)) x ^ 2 := by linarith
    _ = ∑ t, w t * (4 * ∫ x, deriv (fun y => √(f t y)) x ^ 2) := by sum_ring

/-! ### The dithered Gaussian floor -/

variable [MeasurableSpace T] (μ : Measure T) (D : T → ℝ) {v : ℝ≥0}

/-- The square root of the dithered density `∑ t, μ {t} φ(· - D t)` is absolutely continuous on
every interval. -/
theorem absolutelyContinuousOnInterval_sqrt_sum_gaussianPDFReal (hv : v ≠ 0) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => √(∑ t, μ.real {t} * gaussianPDFReal (D t) v x))
      a b := by
  refine ContDiffOn.absolutelyContinuousOnInterval (ContDiff.contDiffOn ?_)
  by_cases h : ∃ t, 0 < μ.real {t}
  · obtain ⟨t, ht⟩ := h
    refine ContDiff.sqrt (by fun_prop) fun x => (Finset.sum_pos'
      (fun t _ => mul_nonneg measureReal_nonneg (gaussianPDFReal_nonneg _ _ _))
      ⟨t, Finset.mem_univ t, mul_pos ht (gaussianPDFReal_pos _ _ _ hv)⟩).ne'
  · push Not at h
    simpa [fun t => le_antisymm (h t) measureReal_nonneg] using contDiff_const

/-- The square of the derivative of the square root of the dithered density is integrable. -/
theorem integrable_deriv_sqrt_sum_gaussianPDFReal_sq (hv : v ≠ 0) :
    Integrable fun x =>
      deriv (fun y => √(∑ t, μ.real {t} * gaussianPDFReal (D t) v y)) x ^ 2 :=
  integrable_deriv_sqrt_sum_sq (w := fun t => μ.real {t}) (f := fun t => gaussianPDFReal (D t) v)
    (fun _ => measureReal_nonneg) (fun _ x => gaussianPDFReal_nonneg _ _ x)
    (fun _ => (contDiff_gaussianPDFReal (n := 1) _ _).differentiable one_ne_zero)
    fun _ => integrable_deriv_sqrt_gaussianPDFReal_sq _ hv

/-- **Never worse than the floor.** A finite dither law `μ` with offsets `D` added to Gaussian
noise of variance `v ≠ 0` gives a noise density of Fisher information at most `1 / v`. -/
theorem fisherInformation_sum_gaussianPDFReal_le [IsProbabilityMeasure μ]
    [MeasurableSingletonClass T] (hv : v ≠ 0) :
    fisherInformation (fun x => ∑ t, μ.real {t} * gaussianPDFReal (D t) v x) ≤ (v : ℝ)⁻¹ := by
  refine (fisherInformation_sum_le (w := fun t => μ.real {t})
    (f := fun t => gaussianPDFReal (D t) v) (fun _ => measureReal_nonneg)
    (fun _ x => gaussianPDFReal_nonneg _ _ x)
    (fun _ => (contDiff_gaussianPDFReal (n := 1) _ _).differentiable one_ne_zero)
    fun _ => integrable_deriv_sqrt_gaussianPDFReal_sq _ hv).trans (le_of_eq ?_)
  simp [fisherInformation_gaussianPDFReal _ hv, ← Finset.sum_mul, sum_measureReal_singleton]

/-- **The trace bound for the dithered floor.** `N` samples `xᵢ = mᵢ + D tᵢ + zᵢ`, with the
dither indices `tᵢ` drawn independently from `μ` and Gaussian noise `zᵢ` of variance `v ≠ 0`, all
independent. If the means differ by at most `|a|` in every sample, every measurable test has
advantage at most `√(N a² / (4 v))`, the bound for the Gaussian noise alone. -/
theorem abs_measureReal_withDensity_prod_sum_gaussianPDFReal_sub_le [IsProbabilityMeasure μ]
    [MeasurableSingletonClass T]
    {N : ℕ} (hv : v ≠ 0) {m₀ m₁ : Fin N → ℝ} {a : ℝ} (hs : ∀ i, (m₀ i - m₁ i) ^ 2 ≤ a ^ 2)
    {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    |(volume.withDensity fun x => ENNReal.ofReal
          (∏ i, ∑ t, μ.real {t} * gaussianPDFReal (D t) v (x i - m₀ i))).real A -
        (volume.withDensity fun x => ENNReal.ofReal
          (∏ i, ∑ t, μ.real {t} * gaussianPDFReal (D t) v (x i - m₁ i))).real A| ≤
      √(N * a ^ 2 / (4 * v)) := by
  set g := fun x => ∑ t, μ.real {t} * gaussianPDFReal (D t) v x
  have hg0 : 0 ≤ g := fun x => Finset.sum_nonneg fun t _ =>
    mul_nonneg measureReal_nonneg (gaussianPDFReal_nonneg _ _ _)
  have hgi : Integrable g :=
    integrable_finsetSum _ fun t _ => (integrable_gaussianPDFReal _ _).const_mul _
  have hg1 : ∫ x, g x = 1 := by
    simp [g, integral_finsetSum _ fun t _ => (integrable_gaussianPDFReal (D t) v).const_mul _,
      integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, sum_measureReal_singleton]
  have h := abs_measureReal_withDensity_prod_sub_le (f := fun _ => g) (fun _ => hg0)
    (fun _ => hgi) (fun _ => hg1)
    (fun _ => absolutelyContinuousOnInterval_sqrt_sum_gaussianPDFReal μ D hv)
    (fun _ => integrable_deriv_sqrt_sum_gaussianPDFReal_sq μ D hv) m₀ m₁ hA
  refine h.trans ?_
  have hv' : (0 : ℝ) < v := by positivity
  have hJ := fisherInformation_sum_gaussianPDFReal_le μ D hv
  have hterm (i : Fin N) : fisherInformation g * (m₀ i - m₁ i) ^ 2 ≤ a ^ 2 / v := by
    rw [div_eq_inv_mul]
    exact mul_le_mul hJ (hs i) (sq_nonneg _) (inv_nonneg.2 hv'.le)
  calc √(∑ i, fisherInformation g * (m₀ i - m₁ i) ^ 2) / 2
      ≤ √(N * (a ^ 2 / v)) / 2 := by
        gcongr
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    _ = √(N * a ^ 2 / (4 * v)) := by
      rw [show (N : ℝ) * a ^ 2 / (4 * v) = N * (a ^ 2 / v) / 2 ^ 2 by ring,
        Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]

end Cslib.Probability
