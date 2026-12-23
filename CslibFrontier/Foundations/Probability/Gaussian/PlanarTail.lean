/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file in `Mathlib/Probability/Distributions/Gaussian/`)

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import CslibFrontier.Foundations.Probability.Gaussian.Polar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tails of planar Gaussian vectors

A centered Gaussian vector `Z` of the complex plane has a covariance with two principal axes. If
the variance of every projection `⟪u, Z⟫` onto a unit vector `u` is at most `Λ`, then
`P(|Z| > t) ≤ exp (-t² / (2 Λ))` for `t ≥ 0` (`measure_lt_norm_le_of_variance_inner_le`): in the
principal frame the two coordinates are independent centered Gaussians of variances at most `Λ`,
and the squared radius is at most `Λ` times a sum of two squared standard Gaussians, whose tail is
`exp (-s / 2)` (`measureReal_prod_gaussianReal_disk`). For a circularly-symmetric vector
(independent real and imaginary parts of variance `v / 2`, so that `E |Z|² = v`) every projection
has variance `v / 2`, and the bound is `exp (-t² / v)`. A non-circular vector, such as a real
Gaussian of variance `v` seen in the plane, has `Λ = v`.

A linear combination `∑ bᵢ Zᵢ` of independent centered Gaussian vectors with projected variances
at most `Λᵢ` is again a centered Gaussian vector, with projected variances at most
`∑ |bᵢ|² Λᵢ`, so (`measure_lt_norm_sum_mul_le`)

  `P(|∑ bᵢ Zᵢ| > t) ≤ exp (-t² / (2 ∑ |bᵢ|² Λᵢ))`.

This is the tail of the total error of a measurement whose error is, to first order, a linear
combination of independent noises: one Gaussian for the total, instead of a union bound over
per-term coverage events.

## Main results

All in `Cslib.ForMathlib.ProbabilityTheory`:

* `measure_lt_norm_le_of_variance_inner_le`: the tail of a centered planar Gaussian from a bound on
  its projected variances.
* `measure_lt_norm_sum_mul_le`: the tail of a linear combination of independent centered planar
  Gaussians.

The proofs do not follow a source.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open Complex (I)
open scoped ENNReal NNReal RealInnerProductSpace ComplexConjugate

namespace Cslib.ForMathlib.ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Two independent coordinates -/

/-- Two independent centered Gaussians of variances `a, b ≤ Λ` have
`P(x² + y² > t²) ≤ exp (-t² / (2 Λ))`. -/
private theorem prod_gaussianReal_lt_sq_add_sq_le {a b : ℝ≥0} {Λ t : ℝ} (ha : (a : ℝ) ≤ Λ)
    (hb : (b : ℝ) ≤ Λ) :
    ((gaussianReal 0 a).prod (gaussianReal 0 b)) {p : ℝ × ℝ | t ^ 2 < p.1 ^ 2 + p.2 ^ 2} ≤
      ENNReal.ofReal (exp (-t ^ 2 / (2 * Λ))) := by
  rcases (a.coe_nonneg.trans ha).eq_or_lt with hΛ | hΛ
  · rw [← hΛ, mul_zero, div_zero, exp_zero, ENNReal.ofReal_one]
    exact prob_le_one
  have hA : MeasurableSet {p : ℝ × ℝ | t ^ 2 < p.1 ^ 2 + p.2 ^ 2} :=
    measurableSet_lt measurable_const (by fun_prop)
  -- the tail of the standard pair beyond `t / √Λ`, the complement of a disk
  have htail : ((gaussianReal 0 1).prod (gaussianReal 0 1))
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ √(t ^ 2 / Λ) ^ 2}ᶜ =
        ENNReal.ofReal (exp (-t ^ 2 / (2 * Λ))) := by
    rw [← ofReal_measureReal,
      probReal_compl_eq_one_sub (measurableSet_le (by fun_prop) (by fun_prop)),
      measureReal_prod_gaussianReal_disk (sqrt_nonneg _), sub_sub_cancel, sq_sqrt (by positivity)]
    congr 2
    ring
  rw [← htail, ← gaussianReal_map_sqrt_mul a, ← gaussianReal_map_sqrt_mul b,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_apply (by fun_prop) hA]
  refine measure_mono fun p hp => ?_
  simp only [mem_preimage, Prod.map, mem_ofPred_eq] at hp
  rw [mem_compl_iff, mem_ofPred_eq, not_le, sq_sqrt (by positivity), div_lt_iff₀ hΛ]
  rw [mul_pow, mul_pow, sq_sqrt a.coe_nonneg, sq_sqrt b.coe_nonneg] at hp
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-! ### Planar Gaussian measures -/

/-- The projection onto `I u` of `z` is the imaginary part of `z conj u`, and the projection onto
`u` is its real part; for a unit `u`, `|z|² = ⟪u, z⟫² + ⟪I u, z⟫²`. -/
private theorem sq_norm_eq_inner_sq_add {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    ‖z‖ ^ 2 = ⟪u, z⟫ ^ 2 + ⟪I * u, z⟫ ^ 2 := by
  have h1 : ⟪u, z⟫ = (z * conj u).re := Complex.inner u z
  have h2 : ⟪I * u, z⟫ = (z * conj u).im := by
    rw [Complex.inner]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have h3 : ‖z‖ ^ 2 = ‖z * conj u‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, hu, mul_one]
  rw [h1, h2, h3, Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- **Principal frame.** Some rotation of the plane decorrelates the two coordinates: the covariance
between the projections onto `e^{iθ}` and `i e^{iθ}` changes sign between `θ = 0` and
`θ = π / 2`. -/
private theorem exists_covarianceBilin_I_mul_eq_zero (μ : Measure ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ covarianceBilin μ u (I * u) = 0 := by
  set g : ℝ → ℝ := fun θ =>
    covarianceBilin μ (Complex.exp (θ * I)) (I * Complex.exp (θ * I)) with hgdef
  have hgc : ContinuousOn g (Icc 0 (π / 2)) := by
    have h1 : Continuous fun θ : ℝ => Complex.exp ((θ : ℂ) * I) := by fun_prop
    exact ((covarianceBilin μ).continuous₂.comp₂ h1 (continuous_const.mul h1)).continuousOn
  have hg0 : g (π / 2) = -g 0 := by
    simp only [hgdef, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Complex.I_mul_I]
    rw [covarianceBilin_comm]
    simp
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ Icc 0 (π / 2), g θ = 0 := by
    rcases le_total 0 (g 0) with h | h
    · exact intermediate_value_Icc' (by positivity) hgc ⟨by linarith, h⟩
    · exact intermediate_value_Icc (by positivity) hgc ⟨h, by linarith⟩
  exact ⟨_, Complex.norm_exp_ofReal_mul_I θ, hθ⟩

/-- **Tail of a planar Gaussian from its projected variances.** If `Z` is a centered Gaussian random
vector of `ℂ` and every projection `⟪u, Z⟫` onto a unit vector has variance at most `Λ`, then
`P(|Z| > t) ≤ exp (-t² / (2 Λ))` for `t ≥ 0`. When `Λ = 0`, `Z` is almost surely `0`, but the bound
is then `exp (x / 0) = 1` and says nothing. -/
theorem measure_lt_norm_le_of_variance_inner_le {Z : Ω → ℂ} (hZ : HasGaussianLaw Z P)
    (hmean : P[Z] = 0) {Λ : ℝ} (hΛ : ∀ u : ℂ, ‖u‖ = 1 → Var[fun ω => ⟪u, Z ω⟫; P] ≤ Λ)
    {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t < ‖Z ω‖} ≤ ENNReal.ofReal (exp (-t ^ 2 / (2 * Λ))) := by
  have := hZ.isGaussian_map
  have := hZ.isProbabilityMeasure
  obtain ⟨u, hu, h0⟩ := exists_covarianceBilin_I_mul_eq_zero (P.map Z)
  have hv : ‖I * u‖ = 1 := by rw [norm_mul, Complex.norm_I, one_mul, hu]
  -- the projections onto `u` and `I u` are jointly Gaussian, uncorrelated, hence independent
  have hind : IndepFun (fun ω => ⟪u, Z ω⟫) (fun ω => ⟪I * u, Z ω⟫) P := by
    refine (hZ.map_fun ((innerSL ℝ u).prod
      (innerSL ℝ (I * u)))).indepFun_of_covariance_eq_zero ?_
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map (by fun_prop) (by fun_prop) hZ.aemeasurable] at h0
    exact h0
  have hproj (w : ℂ) : HasGaussianLaw (fun ω => ⟪w, Z ω⟫) P := hZ.map_fun (innerSL ℝ w)
  have hlaw (w : ℂ) :
      P.map (fun ω => ⟪w, Z ω⟫) = gaussianReal 0 (Var[fun ω => ⟪w, Z ω⟫; P]).toNNReal := by
    rw [(hproj w).map_eq_gaussianReal, integral_inner hZ.integrable, hmean, inner_zero_right]
  have hvar (w : ℂ) (hw : ‖w‖ = 1) : ((Var[fun ω => ⟪w, Z ω⟫; P]).toNNReal : ℝ) ≤ Λ :=
    (Real.coe_toNNReal _ (variance_nonneg _ _)).trans_le (hΛ w hw)
  have hset : {ω | t < ‖Z ω‖} =
      (fun ω => (⟪u, Z ω⟫, ⟪I * u, Z ω⟫)) ⁻¹' {p : ℝ × ℝ | t ^ 2 < p.1 ^ 2 + p.2 ^ 2} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage]
    rw [← sq_norm_eq_inner_sq_add hu, sq_lt_sq₀ ht (norm_nonneg _)]
  have hpair := (indepFun_iff_map_prod_eq_prod_map_map (hproj u).aemeasurable
    (hproj (I * u)).aemeasurable).1 hind
  rw [hset, ← Measure.map_apply_of_aemeasurable
    ((hproj u).aemeasurable.prodMk (hproj (I * u)).aemeasurable)
    (measurableSet_lt measurable_const (by fun_prop)), hpair, hlaw, hlaw]
  exact prod_gaussianReal_lt_sq_add_sq_le (hvar u hu) (hvar _ hv)

/-! ### Linear combinations of independent planar Gaussians -/

/-- `⟪u, b z⟫ = ⟪conj b u, z⟫`. -/
private theorem inner_mul_right_eq (u b z : ℂ) : ⟪u, b * z⟫ = ⟪conj b * u, z⟫ := by
  simp only [Complex.inner, map_mul, Complex.conj_conj, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.mul_im]
  ring

/-- Projected variances scale: if every unit projection of `Z` has variance at most `Λ`, every
unit projection of `b Z` has variance at most `|b|² Λ`. -/
private theorem variance_inner_mul_le {Z : Ω → ℂ} {Λ : ℝ}
    (hΛ : ∀ u : ℂ, ‖u‖ = 1 → Var[fun ω => ⟪u, Z ω⟫; P] ≤ Λ) (b : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    Var[fun ω => ⟪u, b * Z ω⟫; P] ≤ ‖b‖ ^ 2 * Λ := by
  simp_rw [inner_mul_right_eq]
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [map_zero, zero_mul, inner_zero_left, norm_zero]
    rw [show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, variance_zero]
    simp
  have hn : (0 : ℝ) < ‖b‖ := norm_pos_iff.2 hb
  set w : ℂ := (‖b‖⁻¹ : ℂ) * (conj b * u)
  have hw : ‖w‖ = 1 := by
    rw [norm_mul, norm_mul, Complex.norm_conj, hu, mul_one, norm_inv, Complex.norm_real,
      norm_norm, inv_mul_cancel₀ hn.ne']
  have he : (fun ω => ⟪conj b * u, Z ω⟫) = fun ω => ‖b‖ * ⟪w, Z ω⟫ := by
    funext ω
    rw [show conj b * u = ((‖b‖ : ℝ) : ℂ) * w by
      simp only [w, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_mul]]
    simp only [Complex.inner, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im]
    ring
  rw [he, variance_const_mul]
  exact mul_le_mul_of_nonneg_left (hΛ w hw) (sq_nonneg _)

/-- **Tail of a linear combination of independent planar Gaussians.** Let `Zᵢ` be independent
centered Gaussian random vectors of `ℂ` such that every projection of `Zᵢ` onto a unit vector
has variance at most `Λᵢ`. Then for every `b` and `t ≥ 0`,
`P(|∑ bᵢ Zᵢ| > t) ≤ exp (-t² / (2 ∑ |bᵢ|² Λᵢ))`. When `∑ |bᵢ|² Λᵢ = 0` the sum is almost surely
`0`, but the bound is then `exp (x / 0) = 1` and says nothing. -/
theorem measure_lt_norm_sum_mul_le {ι : Type*} [Fintype ι] {Z : ι → Ω → ℂ}
    (hind : iIndepFun Z P) (hZ : ∀ i, HasGaussianLaw (Z i) P) (hmean : ∀ i, P[Z i] = 0)
    {Λ : ι → ℝ} (hΛ : ∀ i (u : ℂ), ‖u‖ = 1 → Var[fun ω => ⟪u, Z i ω⟫; P] ≤ Λ i) (b : ι → ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t < ‖∑ i, b i * Z i ω‖} ≤
      ENNReal.ofReal (exp (-t ^ 2 / (2 * ∑ i, ‖b i‖ ^ 2 * Λ i))) := by
  set S : Ω → ℂ := fun ω => ∑ i, b i * Z i ω with hS
  have hbZ (i : ι) : HasGaussianLaw (fun ω => b i * Z i ω) P := by
    simpa using (hZ i).map_fun ((b i • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
  have hSG : HasGaussianLaw S P := iIndepFun.hasGaussianLaw_fun_sum hbZ
    (hind.comp (fun i z => b i * z) fun _ => by fun_prop)
  have hmeanS : P[S] = 0 := by
    rw [hS, integral_finsetSum _ fun i _ => (hbZ i).integrable]
    simp [integral_const_mul, hmean]
  -- every unit projection of `S` is a sum of independent projections of the `Zᵢ`
  refine measure_lt_norm_le_of_variance_inner_le hSG hmeanS (fun u hu => ?_) ht
  have hsum : (fun ω => ⟪u, S ω⟫) = ∑ i, fun ω => ⟪u, b i * Z i ω⟫ := by
    funext ω
    simp only [hS, Finset.sum_apply]
    exact inner_sum _ _ _
  have hL2 (i : ι) : MemLp (fun ω => ⟪u, b i * Z i ω⟫) 2 P := by
    simpa using ((hbZ i).map_fun (innerSL ℝ u)).memLp_two
  have hpair : Set.Pairwise (↑(Finset.univ : Finset ι))
      fun i j => (fun ω => ⟪u, b i * Z i ω⟫) ⟂ᵢ[P] (fun ω => ⟪u, b j * Z j ω⟫) :=
    fun i _ j _ hij => (hind.indepFun hij).comp (φ := fun z => ⟪u, b i * z⟫)
      (ψ := fun z => ⟪u, b j * z⟫) (by fun_prop) (by fun_prop)
  rw [hsum, IndepFun.variance_sum (fun i _ => hL2 i) hpair]
  exact Finset.sum_le_sum fun i _ => variance_inner_mul_le (hΛ i) (b i) hu

/-! ### Circular planar Gaussians -/

/-- **Circularly-symmetric Gaussians.** If the real and imaginary parts of `Z` are independent
centered Gaussians of variance `v / 2` (so `E |Z|² = v`), then `Z` is a centered Gaussian vector
and its projection onto every unit vector has variance `v / 2`. -/
private theorem circular_gaussian_spec {Z : Ω → ℂ} {v : ℝ≥0}
    (hind : IndepFun (fun ω => (Z ω).re) (fun ω => (Z ω).im) P)
    (hre : HasLaw (fun ω => (Z ω).re) (gaussianReal 0 (v / 2)) P)
    (him : HasLaw (fun ω => (Z ω).im) (gaussianReal 0 (v / 2)) P) :
    HasGaussianLaw Z P ∧ P[Z] = 0 ∧
      ∀ u : ℂ, ‖u‖ = 1 → Var[fun ω => ⟪u, Z ω⟫; P] = v / 2 := by
  have hpair : HasGaussianLaw (fun ω => ((Z ω).re, (Z ω).im)) P :=
    hind.hasGaussianLaw hre.hasGaussianLaw him.hasGaussianLaw
  have hZ : HasGaussianLaw Z P := by
    convert hpair.map_fun Complex.equivRealProdCLM.symm.toContinuousLinearMap using 1
    funext ω
    apply Complex.ext <;> simp
  have hre0 : P[fun ω => (Z ω).re] = 0 := by
    rw [← integral_map (f := fun x : ℝ => x) hre.aemeasurable aestronglyMeasurable_id,
      hre.map_eq, integral_id_gaussianReal]
  have him0 : P[fun ω => (Z ω).im] = 0 := by
    rw [← integral_map (f := fun x : ℝ => x) him.aemeasurable aestronglyMeasurable_id,
      him.map_eq, integral_id_gaussianReal]
  refine ⟨hZ, ?_, fun u hu => ?_⟩
  · apply Complex.ext
    · have h := integral_re hZ.integrable
      simp only [RCLike.re_to_complex] at h
      rw [Complex.zero_re, ← h]
      exact hre0
    · have h := integral_im hZ.integrable
      simp only [RCLike.im_to_complex] at h
      rw [Complex.zero_im, ← h]
      exact him0
  · have hvre : Var[fun ω => (Z ω).re; P] = v / 2 := by
      rw [hre.variance_eq, variance_id_gaussianReal]
      simp
    have hvim : Var[fun ω => (Z ω).im; P] = v / 2 := by
      rw [him.variance_eq, variance_id_gaussianReal]
      simp
    have he : (fun ω => ⟪u, Z ω⟫) =
        (fun ω => u.re * (Z ω).re) + fun ω => u.im * (Z ω).im := by
      funext ω
      simp [Complex.inner, Complex.mul_re]
      ring
    have h2 (c : ℝ) (X : Ω → ℝ) (hX : HasLaw X (gaussianReal 0 (v / 2)) P) :
        MemLp (fun ω => c * X ω) 2 P := hX.hasGaussianLaw.memLp_two.const_mul c
    rw [he, IndepFun.variance_add (h2 _ _ hre) (h2 _ _ him)
      (hind.comp (φ := (u.re * ·)) (ψ := (u.im * ·)) (by fun_prop) (by fun_prop)),
      variance_const_mul, variance_const_mul, hvre, hvim, ← add_mul]
    have : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [this, hu, one_pow, one_mul]

/-! ### Client

Synthetic values, not taken from a measurement. -/

/-- Three independent circular complex Gaussians with `E |Zᵢ|² = 1`: their combination
`Z₀ + 2 Z₁ - i Z₂` has projected variance `(1 + 4 + 1) / 2 = 3`, so it exceeds `3` in modulus with
probability at most `exp (-3/2)` (a union bound over the three terms at the same total radius would
not give a probability below `1`). -/
private example [IsProbabilityMeasure P] {Z : Fin 3 → Ω → ℂ} (hind : iIndepFun Z P)
    (hc : ∀ i, IndepFun (fun ω => (Z i ω).re) (fun ω => (Z i ω).im) P ∧
      HasLaw (fun ω => (Z i ω).re) (gaussianReal 0 (1 / 2)) P ∧
      HasLaw (fun ω => (Z i ω).im) (gaussianReal 0 (1 / 2)) P) :
    P {ω | 3 < ‖∑ i, ![1, 2, -I] i * Z i ω‖} ≤ ENNReal.ofReal (exp (-(3 / 2))) := by
  have h (i : Fin 3) := circular_gaussian_spec (v := 1) (hc i).1
    (by simpa using (hc i).2.1) (by simpa using (hc i).2.2)
  refine (measure_lt_norm_sum_mul_le hind (fun i => (h i).1) (fun i => (h i).2.1)
    (Λ := fun _ => 1 / 2) (fun i u hu => ((h i).2.2 u hu).le.trans (by norm_num)) _
    (by norm_num)).trans (le_of_eq ?_)
  simp [Fin.sum_univ_three]
  norm_num

end Cslib.ForMathlib.ProbabilityTheory
