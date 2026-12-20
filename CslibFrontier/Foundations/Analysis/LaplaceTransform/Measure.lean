/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, with `Mathlib/Analysis/LaplaceTransform.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Laplace transform of a measure

For a measure `μ` on `ℝ` and `f : ℝ → E` with values in a complex normed space, the
**Laplace transform** of the measure `f · μ` is
`laplace μ f s = ∫ t in Ici 0, exp (-s t) • f t ∂μ` for `s : ℂ`
(`Cslib.ForMathlib.MeasureTheory.Measure.laplace`).
It converges at `s` (`Cslib.ForMathlib.MeasureTheory.Measure.LaplaceConvergent`) when the integrand
is integrable on `[0, ∞)`, i.e. absolutely; elsewhere it is `0`. The transform of `μ` itself is
`laplace μ 1`, and it converges at `s` iff the measure `exp (-σ t) · μ` on `[0, ∞)`, `σ = re s`, is
finite (`laplaceConvergent_one_iff`).

The closed half-line `[0, ∞)` matters: an atom of `μ` at `0` is counted, so the Dirac measure
`δ₀` has transform `1` (`laplace_dirac_zero`), and `δ_a` has transform `exp (-a s)` for `a ≥ 0`
(`laplace_dirac`). The function transform `Cslib.ForMathlib.LaplaceTransform.laplace f` of
`CslibFrontier.Foundations.Analysis.LaplaceTransform.Basic` is the case `μ = volume`
(`Cslib.ForMathlib.MeasureTheory.Measure.laplace_volume` there), which integrates over `(0, ∞)`;
for Lebesgue measure the endpoint is a null set.

## Why a measure with a density

The transform takes a positive measure `μ` and a density `f`, rather than a complex or vector
measure. Every complex measure is `f · |μ|` for its total variation `|μ|` and a density of norm
`1`, so nothing is lost; signed impulses `c δ_a` are `(dirac a).laplace (fun _ => c)`, and the
impulse response `D δ₀ + C exp (t A) B dt` of an LTI system is a matrix-valued density with
respect to `δ₀ + volume`. Mathlib has integration against vector measures
(`Mathlib/MeasureTheory/VectorMeasure/Integral.lean`, through a real bilinear pairing) and the
vector measure of a function of bounded variation on all of `ℝ`
(`BoundedVariationOn.vectorMeasure`), but not yet the dominated differentiation and Fubini
theorems that the holomorphy and convolution rules need; with a density, those come from the
Bochner integral.

## Stieltjes functions and Widder's integral

Widder transforms a function `α` of bounded variation on every `[0, R]` by the Laplace–Stieltjes
integral `∫₀^∞ e^{-st} dα(t) = lim_{R → ∞} ∫₀^R e^{-st} dα(t)`, each cutoff a Riemann–Stieltjes
integral over `[0, R]`. Take `α` nondecreasing with `α(0) = 0`, set `F t = 0` for `t < 0` and
`F t = α(t+)` for `t ≥ 0`, a `StieltjesFunction`. Then `F.measure {0} = α(0+)`
(`StieltjesFunction.measure_singleton`) and `F.measure (Ioc a b) = α(b+) - α(a+)`
(`StieltjesFunction.measure_Ioc`), so `F.measure (Icc 0 R) = α(R+)`: the closed interval counts
the jump `α(0+) - α(0)` at `0` and the whole jump at `R`.

The finite cutoffs differ at a jump of `α` at `R`. For the integrand `1`, Widder's
Riemann–Stieltjes sums over `[0, R]` telescope to `α(R) - α(0) = α(R)`, which counts the jump at
`0` but only the part `α(R) - α(R-)` of the jump at `R`: a unit jump at `R = 1` with the normalized
value `α(1) = 1/2` gives `1/2`, while `F.measure (Icc 0 1)` counts the whole atom. In general
`∫₀^R e^{-st} dα(t)` and `∫ t in Icc 0 R, exp (-s t) ∂F.measure` agree whenever `α` is continuous
at `R`. Those `R` are all but countably many, so when both limits as `R → ∞` exist they are equal.
The Lean theorem `LaplaceConvergent.tendsto_setIntegral_Icc` is the convergence of the
closed-interval measure cutoffs to `F.measure.laplace 1 s` under absolute convergence, and
`laplaceConvergent_of_setIntegral_Icc_norm_le` is the converse direction.
Conditional convergence is not treated here.

## Main definitions

* `Cslib.ForMathlib.MeasureTheory.Measure.LaplaceConvergent μ f s`: `exp (-s t) • f t` is
  integrable on `[0, ∞)`.
* `Cslib.ForMathlib.MeasureTheory.Measure.laplace μ f s = ∫ t in Ici 0, exp (-s t) • f t ∂μ`.

## Main results

* `Cslib.ForMathlib.LaplaceTransform.norm_cexp_neg_mul`: `‖exp (-s t)‖ = exp (-re s · t)`.
* `Cslib.ForMathlib.MeasureTheory.Measure.laplaceConvergent_one_iff`: convergence of the transform
  of `μ` as finiteness of `exp (-σ t) · μ`.
* `Cslib.ForMathlib.MeasureTheory.Measure.LaplaceConvergent.of_re_le`: convergence on the
  half-plane `re s' ≥ re s`.
* `Cslib.ForMathlib.MeasureTheory.Measure.laplace_add`, `laplace_sub`, `laplace_const_smul`,
  `laplace_sum`: linearity in the density; `laplace_apply`: coordinatewise computation in a finite
  product; `laplace_add_measure`, `laplace_smul_measure`: linearity in the measure.
* `Cslib.ForMathlib.MeasureTheory.Measure.laplace_dirac`, `laplace_dirac_zero`:
  `δ_a ↦ exp (-a s) • f a` for `a ≥ 0`, `δ₀ ↦ f 0`.
* `Cslib.ForMathlib.MeasureTheory.Measure.laplace_withDensity`: the transform of `g · μ` for a
  density `g ≥ 0`.
* `Cslib.ForMathlib.MeasureTheory.Measure.LaplaceConvergent.tendsto_setIntegral_Icc`,
  `Cslib.ForMathlib.MeasureTheory.Measure.laplaceConvergent_of_setIntegral_Icc_norm_le`:
  convergence of the closed-interval cutoffs `∫ t in Icc 0 R` as `R → ∞`, under absolute
  convergence.
* `Cslib.ForMathlib.MeasureTheory.Measure.hasDerivAt_laplace`, `differentiableOn_laplace`: if the
  transform converges at `s₀`, it is holomorphic on `re s > re s₀` with derivative
  `-laplace μ (t • f)`.

## References

* [Widder1941], Chapter I, §8, Definition 8, p. 13: `α` of bounded variation on `[a, b]` is
  normalized if `α(a) = 0` and `α(x) = (α(x+) + α(x-))/2` for `a < x < b`.
* [Widder1941], Chapter II, §1, p. 35: the integral `∫₀^∞ e^{-st} dα(t)` is
  `lim_{R → ∞} ∫₀^R e^{-st} dα(t)` for `α` of bounded variation on every `[0, R]`.
* [Widder1941], Chapter II, §6, pp. 59–61: for `∫₀^∞ e^{-st} dα(t)` the uniqueness argument uses
  the normalization of Definition 8 on every `[0, R]`, so `α(0) = 0` (Theorem 6.1, p. 60, and the
  footnote to Theorem 6.2, p. 61). For the integral `∫_{0+}^∞ e^{-st} dα(t)`, p. 60 instead calls
  `α` normalized if `α(0+) = 0` and `α(t) = (α(t+) + α(t-))/2` for `t > 0`; that integral starts at
  `0+` and drops any jump at `0`, whereas the transform here on `Ici 0` counts the atom at `0`.
  Theorem 6.3, p. 63, is uniqueness of normalized determining functions.
* [Widder1941], Chapter II, §3, Theorem 3.1, p. 46: absolute convergence at `s₀` gives absolute
  convergence for `re s ≥ re s₀` (`LaplaceConvergent.of_re_le`).
* [Widder1941], Chapter II, §5, Theorem 5a, p. 57: the transform is analytic in its half-plane of
  convergence, with derivative `∫₀^∞ e^{-st} (-t) dα(t)` (`hasDerivAt_laplace`). Widder's
  half-plane is that of (possibly conditional) convergence; here it is that of absolute
  convergence, and the proof is by dominated differentiation.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Cslib.ForMathlib.LaplaceTransform

/-- The modulus of the Laplace kernel: `‖exp (-s t)‖ = exp (-re s · t)` for real `t`. -/
theorem norm_cexp_neg_mul (s : ℂ) (t : ℝ) :
    ‖Complex.exp (-s * t)‖ = Real.exp (-s.re * t) := by
  rw [Complex.norm_exp]
  simp

end Cslib.ForMathlib.LaplaceTransform

namespace Cslib.ForMathlib.MeasureTheory.Measure

open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Cslib.ForMathlib.LaplaceTransform (norm_cexp_neg_mul)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {μ ν : Measure ℝ} {f g : ℝ → E}
  {s : ℂ}

/-- The Laplace transform of the measure `f · μ` **converges** at `s : ℂ`: the integrand
`t ↦ exp (-s t) • f t` is `μ`-integrable on `[0, ∞)`. -/
@[expose] def LaplaceConvergent (μ : Measure ℝ) (f : ℝ → E) (s : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ => Complex.exp (-s * t) • f t) (Ici 0) μ

/-- The **Laplace transform** `∫ t in Ici 0, exp (-s t) • f t ∂μ` of the measure `f · μ`. It is
`0` where the integral does not converge
(`Cslib.ForMathlib.MeasureTheory.Measure.LaplaceConvergent`). The transform of `μ` itself is
`laplace μ 1`. -/
@[expose] def laplace (μ : Measure ℝ) (f : ℝ → E) (s : ℂ) : E :=
  ∫ t in Ici 0, Complex.exp (-s * t) • f t ∂μ

/-- **Convergence of the transform of a measure.** The transform of `μ` converges at `s` iff the
measure `exp (-σ t) · μ` on `[0, ∞)` is finite, where `σ = re s`. -/
theorem laplaceConvergent_one_iff :
    LaplaceConvergent μ (1 : ℝ → ℂ) s ↔ IsFiniteMeasure
      ((μ.restrict (Ici 0)).withDensity fun t => ENNReal.ofReal (Real.exp (-s.re * t))) := by
  have hm : AEStronglyMeasurable (fun t : ℝ => Complex.exp (-s * t) • (1 : ℝ → ℂ) t)
      (μ.restrict (Ici 0)) :=
    Continuous.aestronglyMeasurable (by simp only [Pi.one_apply]; fun_prop)
  rw [isFiniteMeasure_iff, withDensity_apply _ MeasurableSet.univ, restrict_univ,
    LaplaceConvergent, IntegrableOn, Integrable, and_iff_right hm, HasFiniteIntegral]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, ← ofReal_norm, norm_cexp_neg_mul]

/-- The density is a.e.-strongly measurable on `[0, ∞)` where the transform converges. -/
theorem LaplaceConvergent.aestronglyMeasurable (hf : LaplaceConvergent μ f s) :
    AEStronglyMeasurable f (μ.restrict (Ici 0)) := by
  have h := (Continuous.aestronglyMeasurable (μ := μ.restrict (Ici (0 : ℝ)))
    (f := fun t : ℝ => Complex.exp (s * t)) (by fun_prop)).smul hf.1
  refine h.congr (ae_of_all _ fun t => ?_)
  change Complex.exp (s * t) • Complex.exp (-s * t) • f t = f t
  rw [smul_smul, ← Complex.exp_add, show s * t + -s * t = 0 by ring, Complex.exp_zero, one_smul]

/-- **Convergence on a half-plane.** If the transform of `f · μ` converges at `s`, it converges at
every `s'` with `re s ≤ re s'`. -/
theorem LaplaceConvergent.of_re_le (hf : LaplaceConvergent μ f s) {s' : ℂ} (h : s.re ≤ s'.re) :
    LaplaceConvergent μ f s' := by
  refine Integrable.mono' hf.norm ((Continuous.aestronglyMeasurable (by fun_prop)).smul
    hf.aestronglyMeasurable) ((ae_restrict_iff' measurableSet_Ici).2 <|
      ae_of_all _ fun t (ht : 0 ≤ t) => ?_)
  rw [norm_smul, norm_smul, norm_cexp_neg_mul, norm_cexp_neg_mul]
  gcongr

/-! ### Linearity -/

/-- Convergence is preserved by sums of densities. -/
theorem LaplaceConvergent.add (hf : LaplaceConvergent μ f s) (hg : LaplaceConvergent μ g s) :
    LaplaceConvergent μ (fun t => f t + g t) s := by
  simp only [LaplaceConvergent, smul_add] at *
  exact hf.add hg

/-- Convergence is preserved by differences of densities. -/
theorem LaplaceConvergent.sub (hf : LaplaceConvergent μ f s) (hg : LaplaceConvergent μ g s) :
    LaplaceConvergent μ (fun t => f t - g t) s := by
  simp only [LaplaceConvergent, smul_sub] at *
  exact hf.sub hg

/-- Convergence is preserved by scalar multiples of the density. -/
theorem LaplaceConvergent.const_smul (hf : LaplaceConvergent μ f s) (c : ℂ) :
    LaplaceConvergent μ (fun t => c • f t) s := by
  simp only [LaplaceConvergent] at *
  simp_rw [smul_comm _ c]
  exact hf.smul c

/-- **Linearity in the density**: the transform of a sum. -/
theorem laplace_add (hf : LaplaceConvergent μ f s) (hg : LaplaceConvergent μ g s) :
    laplace μ (fun t => f t + g t) s = laplace μ f s + laplace μ g s := by
  unfold laplace
  simp_rw [smul_add]
  exact integral_add hf hg

/-- **Linearity in the density**: the transform of a difference. -/
theorem laplace_sub (hf : LaplaceConvergent μ f s) (hg : LaplaceConvergent μ g s) :
    laplace μ (fun t => f t - g t) s = laplace μ f s - laplace μ g s := by
  unfold laplace
  simp_rw [smul_sub]
  exact integral_sub hf hg

/-- **Linearity in the density**: the transform of a scalar multiple. -/
theorem laplace_const_smul (μ : Measure ℝ) (f : ℝ → E) (s c : ℂ) :
    laplace μ (fun t => c • f t) s = c • laplace μ f s := by
  simp_rw [laplace, smul_comm _ c]
  exact integral_smul c _

/-- Convergence is preserved by finite sums of densities. -/
theorem LaplaceConvergent.sum {ι : Type*} {f : ι → ℝ → E} {u : Finset ι}
    (hf : ∀ i ∈ u, LaplaceConvergent μ (f i) s) :
    LaplaceConvergent μ (fun t => ∑ i ∈ u, f i t) s := by
  unfold LaplaceConvergent at *
  simp_rw [Finset.smul_sum]
  exact integrable_finsetSum u hf

/-- **Linearity in the density**: the transform of a finite sum. -/
theorem laplace_sum {ι : Type*} {f : ι → ℝ → E} {u : Finset ι}
    (hf : ∀ i ∈ u, LaplaceConvergent μ (f i) s) :
    laplace μ (fun t => ∑ i ∈ u, f i t) s = ∑ i ∈ u, laplace μ (f i) s := by
  unfold laplace
  simp_rw [Finset.smul_sum]
  exact integral_finsetSum u hf

/-- Coordinates of a convergent transform with values in a finite product converge. -/
theorem LaplaceConvergent.apply {ι : Type*} [Fintype ι] {f : ℝ → ι → E}
    (hf : LaplaceConvergent μ f s) (i : ι) : LaplaceConvergent μ (fun t => f t i) s := by
  have h := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => E) i).integrable_comp hf
  simp only [map_smul, ContinuousLinearMap.proj_apply] at h
  exact h

/-- A convergent transform with values in a finite product is computed coordinatewise. -/
theorem laplace_apply {ι : Type*} [Fintype ι] [CompleteSpace E] {f : ℝ → ι → E}
    (hf : LaplaceConvergent μ f s) (i : ι) : laplace μ f s i = laplace μ (fun t => f t i) s := by
  have h := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => E) i).integral_comp_comm hf
  simp only [map_smul, ContinuousLinearMap.proj_apply] at h
  exact h.symm

/-- Convergence for a sum of measures is convergence for both. -/
theorem laplaceConvergent_add_measure_iff :
    LaplaceConvergent (μ + ν) f s ↔ LaplaceConvergent μ f s ∧ LaplaceConvergent ν f s :=
  integrableOn_add_measure

/-- **Linearity in the measure**: the transform of `f · (μ + ν)` is the sum of the transforms. -/
theorem laplace_add_measure (hμ : LaplaceConvergent μ f s) (hν : LaplaceConvergent ν f s) :
    laplace (μ + ν) f s = laplace μ f s + laplace ν f s := by
  unfold laplace
  rw [restrict_add]
  exact integral_add_measure hμ hν

/-- **Linearity in the measure**: the transform of `f · (c • μ)` for `c : ℝ≥0∞`. -/
theorem laplace_smul_measure (μ : Measure ℝ) (f : ℝ → E) (s : ℂ) (c : ℝ≥0∞) :
    laplace (c • μ) f s = c.toReal • laplace μ f s := by
  unfold laplace
  rw [restrict_smul]
  exact integral_smul_measure _ c

/-! ### Dirac measures -/

/-- The transform of a Dirac measure converges everywhere. -/
theorem laplaceConvergent_dirac (a : ℝ) (f : ℝ → E) (s : ℂ) :
    LaplaceConvergent (dirac a) f s :=
  (integrable_dirac (by simp)).integrableOn

/-- **The transform of a shifted impulse**: `(f · δ_a)` has transform `exp (-a s) • f a` for
`a ≥ 0`. -/
theorem laplace_dirac [CompleteSpace E] {a : ℝ} (ha : 0 ≤ a) (f : ℝ → E) (s : ℂ) :
    laplace (dirac a) f s = Complex.exp (-s * a) • f a := by
  rw [laplace, setIntegral_dirac, ite_eq_left_iff.2 fun h => absurd (mem_Ici.2 ha) h]

/-- **The transform of an impulse at `0`**: `(f · δ₀)` has transform `f 0`; in particular
`δ₀` has transform `1`. -/
theorem laplace_dirac_zero [CompleteSpace E] (f : ℝ → E) (s : ℂ) :
    laplace (dirac 0) f s = f 0 := by
  rw [laplace_dirac le_rfl]
  simp

/-! ### Densities -/

/-- **The transform of `g · μ`** for a measurable density `g ≥ 0`: it is the transform of
`f · μ` with `f` multiplied by `g`. -/
theorem laplace_withDensity {g : ℝ → ℝ≥0} (hg : Measurable g) (f : ℝ → E) (s : ℂ) :
    laplace (μ.withDensity fun t => g t) f s = laplace μ (fun t => (g t : ℝ) • f t) s := by
  unfold laplace
  rw [setIntegral_withDensity_eq_setIntegral_smul hg _ measurableSet_Ici]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [NNReal.smul_def, smul_comm]

/-- Convergence of the transform of `g · μ` for a measurable density `g ≥ 0`. -/
theorem laplaceConvergent_withDensity_iff {g : ℝ → ℝ≥0} (hg : Measurable g) :
    LaplaceConvergent (μ.withDensity fun t => g t) f s ↔
      LaplaceConvergent μ (fun t => (g t : ℝ) • f t) s := by
  unfold LaplaceConvergent IntegrableOn
  rw [restrict_withDensity measurableSet_Ici, integrable_withDensity_iff_integrable_smul hg]
  refine integrable_congr (ae_of_all _ fun t => ?_)
  simp only [NNReal.smul_def]
  rw [smul_comm]

/-! ### Closed-interval cutoffs -/

/-- **The closed-interval cutoffs converge.** Where the transform of `f · μ` converges, it is the
limit as `R → ∞` of `∫ t in Icc 0 R, exp (-s t) • f t ∂μ`; each cutoff counts any atom of `μ` at
`R`. -/
theorem LaplaceConvergent.tendsto_setIntegral_Icc (hf : LaplaceConvergent μ f s) :
    Tendsto (fun R : ℝ => ∫ t in Icc 0 R, Complex.exp (-s * t) • f t ∂μ) atTop
      (𝓝 (laplace μ f s)) := by
  have hU : (⋃ R : ℝ, Icc (0 : ℝ) R) = Ici 0 := iUnion_Icc_right 0
  have h := tendsto_setIntegral_of_monotone (μ := μ)
    (f := fun t : ℝ => Complex.exp (-s * t) • f t) (fun R => measurableSet_Icc)
    (fun _ _ h => Icc_subset_Icc_right h) (by rw [hU]; exact hf)
  rw [hU] at h
  exact h

/-- **Bounded closed-interval cutoffs give convergence.** If `f` is
integrable on every `[0, R]` and `∫ t in Icc 0 R, ‖exp (-s t) • f t‖ ∂μ ≤ C` for every `R`,
the transform of `f · μ` converges at `s`. -/
theorem laplaceConvergent_of_setIntegral_Icc_norm_le {C : ℝ}
    (hf : ∀ R : ℝ, IntegrableOn (fun t : ℝ => Complex.exp (-s * t) • f t) (Icc 0 R) μ)
    (hC : ∀ R : ℝ, ∫ t in Icc 0 R, ‖Complex.exp (-s * t) • f t‖ ∂μ ≤ C) :
    LaplaceConvergent μ f s := by
  have hcov : AECover (μ.restrict (Ici 0)) atTop fun R : ℝ => Icc 0 R :=
    (aecover_Ici_of_Ico (d := id) tendsto_id).superset (fun _ => Ico_subset_Icc_self)
      fun _ => measurableSet_Icc
  have e : ∀ R : ℝ, (μ.restrict (Ici 0)).restrict (Icc 0 R) = μ.restrict (Icc 0 R) := fun R => by
    rw [restrict_restrict measurableSet_Icc, inter_eq_left.2 Icc_subset_Ici_self]
  refine hcov.integrable_of_integral_norm_bounded C (fun R => ?_) (Eventually.of_forall fun R => ?_)
  · rw [IntegrableOn, e]
    exact hf R
  · rw [e]
    exact hC R

/-! ### Holomorphy -/

/-- `t ≤ exp (ε t) / ε` for `ε > 0`. -/
private theorem le_exp_mul_div {ε : ℝ} (hε : 0 < ε) (t : ℝ) : t ≤ Real.exp (ε * t) / ε := by
  rw [le_div_iff₀ hε]
  linarith [Real.add_one_le_exp (ε * t)]

/-- `t exp (-re s t) ≤ exp (-re s₀ t) / ε` for `t ≥ 0` and `re s₀ + ε ≤ re s`. -/
private theorem mul_exp_le {s₀ s : ℂ} {ε : ℝ} (hε : 0 < ε) (h : s₀.re + ε ≤ s.re) {t : ℝ}
    (ht : 0 ≤ t) : t * Real.exp (-s.re * t) ≤ Real.exp (-s₀.re * t) / ε := by
  calc t * Real.exp (-s.re * t) ≤ Real.exp (ε * t) / ε * Real.exp (-(s₀.re + ε) * t) :=
        mul_le_mul (le_exp_mul_div hε t) (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
          (by positivity)
    _ = Real.exp (-s₀.re * t) / ε := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        ring_nf

/-- **Convergence of the transform of `t • f · μ`.** If the transform of `f · μ` converges at
`s₀`, the transform of `fun t => (t : ℂ) • f t` converges at every `s` with `re s₀ < re s`. -/
theorem LaplaceConvergent.ofReal_smul {s₀ : ℂ} (hf : LaplaceConvergent μ f s₀)
    (hs : s₀.re < s.re) : LaplaceConvergent μ (fun t => (t : ℂ) • f t) s := by
  refine Integrable.mono' (hf.norm.div_const (s.re - s₀.re))
    ((Continuous.aestronglyMeasurable (by fun_prop)).smul
      ((Continuous.aestronglyMeasurable (by fun_prop)).smul hf.aestronglyMeasurable))
    ((ae_restrict_iff' measurableSet_Ici).2 <| ae_of_all _ fun t (ht : 0 ≤ t) => ?_)
  rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht, norm_smul,
    norm_cexp_neg_mul, norm_cexp_neg_mul]
  have h := mul_exp_le (s₀ := s₀) (s := s) (ε := s.re - s₀.re) (by linarith) (by linarith) ht
  calc Real.exp (-s.re * t) * (t * ‖f t‖) = t * Real.exp (-s.re * t) * ‖f t‖ := by ring
    _ ≤ Real.exp (-s₀.re * t) / (s.re - s₀.re) * ‖f t‖ := by gcongr
    _ = Real.exp (-s₀.re * t) * ‖f t‖ / (s.re - s₀.re) := by ring

/-- **The transform of a measure is holomorphic on its half-plane of convergence**, with
derivative `-laplace μ (t • f)`. If the transform of `f · μ` converges at `s₀`, then at every
`s` with `re s₀ < re s` it has complex derivative `-laplace μ (fun t => (t : ℂ) • f t) s`; that
transform converges there (`LaplaceConvergent.ofReal_smul`). -/
theorem hasDerivAt_laplace {s₀ : ℂ} (hf : LaplaceConvergent μ f s₀) (hs : s₀.re < s.re) :
    HasDerivAt (laplace μ f) (-laplace μ (fun t => (t : ℂ) • f t) s) s := by
  set ε := (s.re - s₀.re) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  have hball : ∀ z ∈ Metric.ball s ε, s₀.re + ε ≤ z.re := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := (Complex.abs_re_le_norm (z - s)).trans_lt hz
    rw [Complex.sub_re, abs_lt] at h1
    rw [hε_def] at h1 ⊢
    linarith [h1.1]
  set F : ℂ → ℝ → E := fun z t => Complex.exp (-z * t) • f t
  set F' : ℂ → ℝ → E := fun z t => (-(t : ℂ) * Complex.exp (-z * t)) • f t
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (F z) (μ.restrict (Ici 0)) := fun z =>
    (Continuous.aestronglyMeasurable (by fun_prop)).smul hf.aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict (Ici 0))
    (F := F) (F' := F') (x₀ := s) (bound := fun t => ‖F s₀ t‖ / ε) (Metric.ball_mem_nhds s hε)
    (Eventually.of_forall hmeas) (hf.of_re_le hs.le)
    ((Continuous.aestronglyMeasurable (by fun_prop)).smul hf.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ici).2 <| ae_of_all _ fun t (ht : 0 ≤ t) z hz => ?_)
    (hf.norm.div_const ε) (ae_of_all _ fun t z _ => ?_)
  · have e : -laplace μ (fun t => (t : ℂ) • f t) s = ∫ t in Ici 0, F' s t ∂μ := by
      rw [laplace, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [F', smul_smul, neg_mul, neg_smul]
      ring_nf
    rw [e]
    exact h.2
  · simp only [F, F', norm_smul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht, norm_cexp_neg_mul]
    have h := mul_exp_le hε (hball z hz) ht
    calc t * Real.exp (-z.re * t) * ‖f t‖ ≤ Real.exp (-s₀.re * t) / ε * ‖f t‖ := by gcongr
      _ = Real.exp (-s₀.re * t) * ‖f t‖ / ε := by ring
  · have hd : HasDerivAt (fun w : ℂ => Complex.exp (-w * t)) (-(t : ℂ) * Complex.exp (-z * t)) z :=
      by simpa [mul_comm] using ((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp
    exact hd.smul_const (f t)

/-- **The transform of a measure is holomorphic on its half-plane of convergence.** If the
transform of `f · μ` converges at `s₀`, it is complex differentiable on `re s > re s₀`. -/
theorem differentiableOn_laplace {s₀ : ℂ} (hf : LaplaceConvergent μ f s₀) :
    DifferentiableOn ℂ (laplace μ f) {s | s₀.re < s.re} := fun _ hs =>
  (hasDerivAt_laplace hf hs).differentiableAt.differentiableWithinAt

end Cslib.ForMathlib.MeasureTheory.Measure

end
