/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice

import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Foundations.Probability.Gaussian.Int
import CslibFrontier.Foundations.Probability.Gaussian.MassBounds
import CslibFrontier.Foundations.Probability.Gaussian.MomentsDiscrete
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Sublattice Stein identity and Gaussian mixtures on cosets

For a discrete `ℤ`-submodule `N` of a finite-dimensional real inner product space `E` (not
necessarily full-rank), this module develops the Gaussian conditioning, sharp `ρ_{√2 / s}` moment
bounds, approximate multivariate Stein identity, and affine-subspace anti-concentration of
[AnthropicLattices2026P02], Section 5 (pp. 29–31), extending the one-dimensional continuous Stein
identity of `CslibFrontier.Foundations.Probability.Gaussian.Stein` to mixtures of discrete
Gaussians on cosets of an arbitrary sublattice.

All statements are formulated at general positive width `s > 0` (the paper fixes `s = 1` by
scaling) and express the dual of `N` inside its real span `W = span ℝ N` as
`W.restrictScalars ℤ ⊓ LinearMap.BilinForm.dualSubmodule (innerₗ E) N`.

## Main definitions

* `Cslib.ForMathlib.ZLattice.cosetGaussian`: the discrete Gaussian `D_{N + c, s}` on a coset
  `N + c` as a `PMF E`.
* `Cslib.ForMathlib.ZLattice.IsCosetGaussianMixture`: a measure on `E` whose density with respect
  to an `N`-translation-invariant measure is `gaussianWeight s` ([AnthropicLattices2026P02],
  Definition 5.1, p. 29).

## Main results

* `Cslib.ForMathlib.ZLattice.IsCosetGaussianMixture.mono`,
  `Cslib.ForMathlib.ZLattice.IsCosetGaussianMixture.withDensity`,
  `Cslib.ForMathlib.ZLattice.isCosetGaussianMixture_of_addHaar`,
  `Cslib.ForMathlib.ZLattice.isCosetGaussianMixture_cosetGaussian`: closure of coset-Gaussian
  mixtures under sublattices, `N`-invariant densities, Haar-measure Gaussians on subgroups
  containing `N`, and single cosets ([AnthropicLattices2026P02], §5, p. 29).
* `Cslib.ForMathlib.ZLattice.IsCosetGaussianMixture.lintegral_mul_eq`,
  `Cslib.ForMathlib.ZLattice.IsCosetGaussianMixture.measureReal_le`,
  `Cslib.ForMathlib.ZLattice.IsCosetGaussianMixture.integral_eq`: conditioning a coset-Gaussian
  mixture on the coset `x + N` ([AnthropicLattices2026P02], Lemma 5.2, p. 29).
* `Cslib.ForMathlib.ZLattice.abs_integral_inner_cosetGaussian_le`,
  `Cslib.ForMathlib.ZLattice.norm_integral_cosetGaussian_le`,
  `Cslib.ForMathlib.ZLattice.sum_abs_integral_inner_sq_cosetGaussian_sub_le`,
  `Cslib.ForMathlib.ZLattice.abs_integral_inner_mul_inner_cosetGaussian_sub_le`: sharp
  `ρ_{√2 / s}(N* \ {0}) ≤ ε` mean (`≤ 0.7 ε s`), orthonormal-sum / trace-norm (`≤ 0.5 ε s²`), and
  bilinear second-moment (`≤ 0.5 ε s² ‖p‖ ‖q‖`) bounds on `D_{N + c, s}`
  ([AnthropicLattices2026P02], Lemma 5.3(a)–(b), pp. 29–30).
* `Cslib.ForMathlib.ZLattice.cosetGaussian_mem_affineSubspace_le`,
  `Cslib.ForMathlib.ZLattice.cosetGaussian_mem_affineSubspace_le_of_le`: affine-subspace
  anti-concentration `≤ (1 + ε) / (√2 (1 - ε))` (and `≤ 0.72` for `ε ≤ 0.009`) on proper affine
  subspaces of `span ℝ N` ([AnthropicLattices2026P02], Lemma 5.3(c), p. 30).
* `Cslib.ForMathlib.ZLattice.IsCosetGaussianMixture.abs_integral_inner_mul_inner_sub_le`:
  approximate multivariate Stein identity on coset-Gaussian mixtures ([AnthropicLattices2026P02],
  Lemma 5.5, pp. 30–31).
* `Cslib.ForMathlib.ZLattice.IsCosetGaussianMixture.measureReal_preimage_le`,
  `Cslib.ForMathlib.ZLattice.IsCosetGaussianMixture.measureReal_preimage_le_of_le`,
  `Cslib.ForMathlib.ZLattice.IsCosetGaussianMixture.measureReal_linearMap_apply_mem_le`: subspace
  avoidance for linear maps and linear-map spaces ([AnthropicLattices2026P02], Lemma 5.6, p. 31).

## References

* [Anthropic, *Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and
  GapSVP*][AnthropicLattices2026P02], Section 5, printed pp. 29–31 (Definition 5.1, Lemmas 5.2,
  5.3, 5.5, and 5.6; Corollary 5.4 and Lemma 5.7 are left to follow-up layers).
* [MicciancioRegev2007], Lemmas 4.2 and 5.7; [Regev2009], Lemma 3.15.
-/

public section

noncomputable section

open MeasureTheory Module ProbabilityTheory Submodule ZLattice
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Cslib.ForMathlib.ZLattice

/-! ### 1. Coset discrete Gaussians and coset-Gaussian mixtures (Definition 5.1 & Lemma 5.2) -/

section CosetAndMixture

variable {E : Type*} [NormedAddCommGroup E]

/-- The discrete Gaussian `D_{N + c, s}` on the coset `N + c` at width `s > 0`, as a `PMF` on the
ambient space `E` ([AnthropicLattices2026P02], Section 5, p. 29). -/
@[expose] def cosetGaussian [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Submodule ℤ E) [DiscreteTopology N] (s : ℝ) (hs : 0 < s) (c : E) : PMF E :=
  (discreteGaussian N s hs (-c)).map fun z : N ↦ (z : E) + c

/-- Translating the representative `c` by a lattice vector `a ∈ N` leaves `cosetGaussian`
unchanged. -/
theorem cosetGaussian_add_mem [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Submodule ℤ E) [DiscreteTopology N] (s : ℝ) (hs : 0 < s) (c : E) {a : E} (ha : a ∈ N) :
    cosetGaussian N s hs (c + a) = cosetGaussian N s hs c := by
  let a' : N := ⟨a, ha⟩
  have hneg : -(c + a) = -c + ((-a' : N) : E) := by
    simp only [a', Submodule.coe_neg]
    abel
  rw [cosetGaussian, hneg, ← map_add_discreteGaussian N s hs (-c) (-a'), PMF.map_comp]
  congr 1
  ext z
  simp [a', add_assoc]

private theorem discreteGaussian_neg_eq_starProjection
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Submodule ℤ E) [DiscreteTopology N] (s : ℝ) (hs : 0 < s) (c : E) :
    discreteGaussian N s hs (-c) =
      discreteGaussian N s hs (-((Submodule.span ℝ (N : Set E)).starProjection c)) := by
  set W := Submodule.span ℝ (N : Set E)
  set cPar := W.starProjection c
  set cPerp := Wᗮ.starProjection c
  have hwt (z : N) : gaussianWeight s ((z : E) - (-c)) =
      gaussianWeight s ((z : E) - (-cPar)) * gaussianWeight s cPerp := by
    have horth : ⟪(z : E) + cPar, cPerp⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (W.add_mem (Submodule.subset_span z.property) (W.starProjection_apply_mem c))
        (Wᗮ.starProjection_apply_mem c)
    have hsq : ‖(z : E) + c‖ ^ 2 = ‖(z : E) + cPar‖ ^ 2 + ‖cPerp‖ ^ 2 := by
      rw [← W.starProjection_add_starProjection_orthogonal c, ← add_assoc, norm_add_sq_real,
        horth, mul_zero, add_zero]
    simp only [sub_neg_eq_add, gaussianWeight, ← Real.exp_add, hsq]
    congr 1
    ring
  have hmass : gaussianMass N s (-c) = gaussianMass N s (-cPar) * gaussianWeight s cPerp := by
    rw [gaussianMass, gaussianMass, ← tsum_mul_right]
    exact tsum_congr hwt
  ext z
  rw [discreteGaussian_apply, discreteGaussian_apply, hwt, hmass,
    ENNReal.ofReal_mul (gaussianWeight_pos _ _).le,
    ENNReal.ofReal_mul (gaussianMass_pos N s hs (-cPar)).le,
    ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.mpr (gaussianWeight_pos _ _)).ne'
      ENNReal.ofReal_ne_top]

/-- Shifting `cosetGaussian` at the projected center by the orthogonal component recovers
`cosetGaussian` at `c` ([AnthropicLattices2026P02], Section 5, p. 29). -/
theorem cosetGaussian_eq_map_orthogonalProjection
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Submodule ℤ E) [DiscreteTopology N] (s : ℝ) (hs : 0 < s) (c : E) :
    cosetGaussian N s hs c =
      (cosetGaussian N s hs ((Submodule.span ℝ (N : Set E)).starProjection c)).map
        (· + (Submodule.span ℝ (N : Set E))ᗮ.starProjection c) := by
  rw [cosetGaussian, cosetGaussian, PMF.map_comp, discreteGaussian_neg_eq_starProjection]
  congr 1
  ext z
  simp only [Function.comp_apply, add_assoc, Submodule.starProjection_add_starProjection_orthogonal]

/-- A measure `ν` on `E` is a **mixture of discrete Gaussians of width `s` on cosets of `N`**
([AnthropicLattices2026P02], Definition 5.1, p. 29, generalized from `s = 1` to `s > 0`): `ν` has
density `gaussianWeight s` with respect to an `N`-translation-invariant measure `m`. -/
@[expose] def IsCosetGaussianMixture [MeasurableSpace E]
    (N : Submodule ℤ E) (s : ℝ) (ν : Measure E) : Prop :=
  ∃ m : Measure E, (∀ y ∈ N, m.map (· + y) = m) ∧
    ν = m.withDensity fun x ↦ ENNReal.ofReal (gaussianWeight s x)

/-- Monotonicity in the sublattice: a coset-Gaussian mixture along `N` is also a coset-Gaussian
mixture along every sublattice `N' ≤ N` ([AnthropicLattices2026P02], after Def. 5.1, p. 29). -/
theorem IsCosetGaussianMixture.mono [MeasurableSpace E] {N N' : Submodule ℤ E} {s : ℝ}
    {ν : Measure E} (h : IsCosetGaussianMixture N s ν) (hle : N' ≤ N) :
    IsCosetGaussianMixture N' s ν :=
  have ⟨m, hm, hν⟩ := h
  ⟨m, fun y hy ↦ hm y (hle hy), hν⟩

private theorem lintegral_add_right_of_map_eq [MeasurableSpace E] [BorelSpace E]
    {m : Measure E} {y : E} (hm : m.map (· + y) = m)
    (f : E → ℝ≥0∞) : ∫⁻ x, f (x + y) ∂m = ∫⁻ x, f x ∂m :=
  (lintegral_map_equiv f (MeasurableEquiv.addRight y)).symm.trans (congrArg (lintegral · f) hm)

attribute [local fun_prop] continuous_gaussianWeight continuous_gaussianMass

/-- Reweighting by a measurable `N`-invariant density preserves coset-Gaussian mixtures
([AnthropicLattices2026P02], after Def. 5.1, p. 29). -/
theorem IsCosetGaussianMixture.withDensity [MeasurableSpace E] [BorelSpace E]
    {N : Submodule ℤ E} {s : ℝ} {ν : Measure E}
    (h : IsCosetGaussianMixture N s ν) {Φ : E → ℝ≥0∞} (hΦ : Measurable Φ)
    (hinv : ∀ y ∈ N, ∀ x, Φ (x + y) = Φ x) :
    IsCosetGaussianMixture N s (ν.withDensity Φ) := by
  obtain ⟨m, hm, rfl⟩ := h
  refine ⟨m.withDensity Φ, fun y hy ↦ Measure.ext_of_lintegral _ fun f hf ↦ ?_, ?_⟩
  · rw [lintegral_map hf (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ hΦ hf]
    change ∫⁻ x, (f ∘ (· + y)) x ∂m.withDensity Φ = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hΦ (by fun_prop)]
    change ∫⁻ x, Φ x * f (x + y) ∂m = ∫⁻ x, Φ x * f x ∂m
    rw [← lintegral_add_right_of_map_eq (hm y hy) (fun x ↦ Φ x * f x)]
    exact lintegral_congr fun x ↦ by rw [hinv y hy x]
  · rw [← withDensity_mul _ (by fun_prop) hΦ, ← withDensity_mul _ hΦ (by fun_prop), mul_comm]

/-- A Gaussian measure on any subgroup `G` containing `N`, defined by density `gaussianWeight s`
against a right-translation-invariant measure on `G` (in particular, any additive Haar measure),
is a coset-Gaussian mixture along `N` ([AnthropicLattices2026P02], after Def. 5.1, p. 29). -/
theorem isCosetGaussianMixture_of_addHaar [MeasurableSpace E] [BorelSpace E]
    {G : AddSubgroup E} {N : Submodule ℤ E} (hle : N.toAddSubgroup ≤ G) {s : ℝ}
    {m : Measure G} [m.IsAddRightInvariant] :
    IsCosetGaussianMixture N s
      ((m.map Subtype.val).withDensity fun x ↦ ENNReal.ofReal (gaussianWeight s x)) := by
  refine ⟨m.map Subtype.val, fun y hy ↦ ?_, rfl⟩
  conv_rhs => rw [← map_add_right_eq_self m ⟨y, hle hy⟩]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Every single-coset discrete Gaussian `cosetGaussian N s hs c` is a coset-Gaussian mixture
along `N`. -/
theorem isCosetGaussianMixture_cosetGaussian [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (N : Submodule ℤ E) [DiscreteTopology N] (s : ℝ) (hs : 0 < s) (c : E) :
    IsCosetGaussianMixture N s (cosetGaussian N s hs c).toMeasure := by
  have _ : Countable N := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  refine ⟨(ENNReal.ofReal (gaussianMass N s (-c)))⁻¹ • Measure.sum fun y : N ↦ .dirac ((y : E) + c),
    fun z hz ↦ Measure.ext_of_lintegral _ fun f hf ↦ ?_,
    Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  · rw [lintegral_map hf (by fun_prop)]
    simp only [lintegral_smul_measure, lintegral_sum_measure, lintegral_dirac]
    rw [← (Equiv.addRight (⟨z, hz⟩ : N)).tsum_eq fun y : N ↦ f ((y : E) + c)]
    simp [add_right_comm]
  · rw [cosetGaussian, ← PMF.toMeasure_map _ _ (by fun_prop), lintegral_map hf (by fun_prop),
      lintegral_countable', lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
    simp only [lintegral_smul_measure, lintegral_sum_measure, lintegral_dirac, smul_eq_mul,
      ← ENNReal.tsum_mul_left, Pi.mul_apply,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), discreteGaussian_apply,
      sub_neg_eq_add, div_eq_mul_inv]
    exact tsum_congr fun y ↦ by ring

section Lemma52

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem lintegral_cosetGaussian (N : Submodule ℤ E) [DiscreteTopology N]
    (s : ℝ) (hs : 0 < s) (c : E) {φ : E → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ z ∂(cosetGaussian N s hs c).toMeasure =
      ∑' y : N, ENNReal.ofReal (gaussianWeight s ((y : E) + c)) *
        (ENNReal.ofReal (gaussianMass N s (-c)))⁻¹ * φ ((y : E) + c) := by
  have _ : Countable N := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  rw [cosetGaussian, ← PMF.toMeasure_map _ _ (by fun_prop), lintegral_map hφ (by fun_prop),
    lintegral_countable']
  exact tsum_congr fun y ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), discreteGaussian_apply,
      sub_neg_eq_add, div_eq_mul_inv, mul_comm]

@[local fun_prop]
private theorem measurable_lintegral_cosetGaussian (N : Submodule ℤ E) [DiscreteTopology N]
    (s : ℝ) (hs : 0 < s) {φ : E → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable fun x : E ↦ ∫⁻ z, φ z ∂(cosetGaussian N s hs x).toMeasure := by
  have _ : Countable N := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  simp_rw [lintegral_cosetGaussian N s hs _ hφ]
  exact Measurable.tsum fun y ↦ by fun_prop

/-- Conditioning a coset-Gaussian mixture on the coset ([AnthropicLattices2026P02], Lemma 5.2,
p. 29): for any measurable `φ, ψ : E → ℝ≥0∞` with `ψ` invariant under `N`, integrating `φ * ψ`
against `ν` equals integrating the coset-Gaussian average of `φ` times `ψ` against `ν`. -/
theorem IsCosetGaussianMixture.lintegral_mul_eq
    {N : Submodule ℤ E} [DiscreteTopology N] {s : ℝ} (hs : 0 < s) {ν : Measure E}
    (h : IsCosetGaussianMixture N s ν) {φ ψ : E → ℝ≥0∞}
    (hφ : Measurable φ) (hψ : Measurable ψ) (hinv : ∀ y ∈ N, ∀ x, ψ (x + y) = ψ x) :
    ∫⁻ x, φ x * ψ x ∂ν =
      ∫⁻ x, (∫⁻ z, φ z ∂(cosetGaussian N s hs x).toMeasure) * ψ x ∂ν := by
  obtain ⟨m, hm, rfl⟩ := h
  have _ : Countable N := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let G (y : N) (x : E) : ℝ≥0∞ :=
    ENNReal.ofReal (gaussianWeight s (-(y : E) + x)) *
      ((ENNReal.ofReal (gaussianMass N s (-x)))⁻¹ *
        (ENNReal.ofReal (gaussianWeight s x) * (φ x * ψ x)))
  rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
  symm
  calc
    _ = ∫⁻ x, ∑' y : N, G y (x + (y : E)) ∂m := lintegral_congr fun x ↦ by
          have hmass (y : N) : gaussianMass N s (-(x + (y : E))) = gaussianMass N s (-x) := by
            simpa only [neg_add, ← Submodule.coe_neg] using gaussianMass_add N s (-x) (-y)
          simp only [Pi.mul_apply, lintegral_cosetGaussian N s hs x hφ, G, hmass,
            fun y : N ↦ hinv (y : E) y.property x, ← ENNReal.tsum_mul_right,
            ← ENNReal.tsum_mul_left, neg_add_cancel_comm_assoc]
          exact tsum_congr fun y ↦ by
            rw [add_comm x (y : E)]
            ring
    _ = ∫⁻ x, ∑' y : N, G y x ∂m := by
          rw [lintegral_tsum fun y : N ↦ by fun_prop, lintegral_tsum fun y ↦ by fun_prop]
          exact tsum_congr fun y ↦ lintegral_add_right_of_map_eq (hm (y : E) y.property) (G y)
    _ = _ := lintegral_congr fun x ↦ by
          have hsum : ∑' y : N, ENNReal.ofReal (gaussianWeight s (-(y : E) + x)) =
              ENNReal.ofReal (gaussianMass N s (-x)) := by
            rw [gaussianMass, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (gaussianWeight_pos _ _).le)
              (summable_gaussianWeight N s hs (-x)),
              ← (Equiv.neg N).tsum_eq fun y : N ↦
                ENNReal.ofReal (gaussianWeight s ((y : E) - (-x)))]
            exact tsum_congr fun y ↦ by simp [sub_neg_eq_add]
          have hcancel : ENNReal.ofReal (gaussianMass N s (-x)) *
              (ENNReal.ofReal (gaussianMass N s (-x)))⁻¹ = 1 :=
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (gaussianMass_pos N s hs (-x))).ne'
              ENNReal.ofReal_ne_top
          simp only [G, ENNReal.tsum_mul_right, hsum, Pi.mul_apply]
          rw [← mul_assoc, hcancel, one_mul]

/-- Lemma 5.2 for an event: a uniform upper bound on every coset transfers to the mixture
([AnthropicLattices2026P02], Section 5, p. 29). -/
theorem IsCosetGaussianMixture.measureReal_le
    {N : Submodule ℤ E} [DiscreteTopology N] {s : ℝ} (hs : 0 < s) {ν : Measure E}
    [IsFiniteMeasure ν] (h : IsCosetGaussianMixture N s ν) {A : Set E}
    (hA : MeasurableSet A) {r : ℝ}
    (hr : ∀ x, (cosetGaussian N s hs x).toMeasure.real A ≤ r) :
    ν.real A ≤ r * ν.real Set.univ := by
  have hr0 : 0 ≤ r := measureReal_nonneg.trans (hr 0)
  have heq := h.lintegral_mul_eq hs (φ := A.indicator 1) (ψ := 1)
    (by fun_prop) (by fun_prop) fun _ _ _ ↦ rfl
  simp only [Pi.one_apply, mul_one, lintegral_indicator_one hA] at heq
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hr0 measureReal_nonneg) ?_
  rw [Measure.real, ENNReal.ofReal_mul hr0, ENNReal.ofReal_toReal (measure_ne_top ν _), heq,
    ← lintegral_const]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ A)]
  exact ENNReal.ofReal_le_ofReal (hr x)

/-- Lemma 5.2 for signed integrable functions via positive and negative parts
([AnthropicLattices2026P02], Section 5, p. 29). -/
theorem IsCosetGaussianMixture.integral_eq
    {N : Submodule ℤ E} [DiscreteTopology N] {s : ℝ} (hs : 0 < s) {ν : Measure E}
    (h : IsCosetGaussianMixture N s ν) {f : E → ℝ} (hm : Measurable f)
    (hf : Integrable f ν) :
    ∫ x, f x ∂ν = ∫ x, (∫ z, f z ∂(cosetGaussian N s hs x).toMeasure) ∂ν := by
  have hpart {g : E → ℝ} (hgm : Measurable g) (hg : Integrable g ν) :
      Integrable (fun x ↦ (∫⁻ z, ENNReal.ofReal (g z)
        ∂(cosetGaussian N s hs x).toMeasure).toReal) ν ∧
      (∀ᵐ x ∂ν, ∫⁻ z, ENNReal.ofReal (g z) ∂(cosetGaussian N s hs x).toMeasure < ⊤) ∧
      (∫⁻ x, ENNReal.ofReal (g x) ∂ν).toReal =
        ∫ x, (∫⁻ z, ENNReal.ofReal (g z) ∂(cosetGaussian N s hs x).toMeasure).toReal ∂ν := by
    have he := h.lintegral_mul_eq hs (by fun_prop : Measurable fun x ↦ ENNReal.ofReal (g x))
      (ψ := 1) (by fun_prop) fun _ _ _ ↦ rfl
    simp only [Pi.one_apply, mul_one] at he
    have hmeas : AEMeasurable (fun x ↦ ∫⁻ z, ENNReal.ofReal (g z)
        ∂(cosetGaussian N s hs x).toMeasure) ν :=
      (measurable_lintegral_cosetGaussian N s hs (by fun_prop)).aemeasurable
    have hfin := (he ▸ hg.lintegral_lt_top).ne
    have hae := ae_lt_top' hmeas hfin
    exact ⟨integrable_toReal_of_lintegral_ne_top hmeas hfin, hae,
      by rw [he, integral_toReal hmeas hae]⟩
  obtain ⟨i₁, ae₁, e₁⟩ := hpart hm hf
  obtain ⟨i₂, ae₂, e₂⟩ := hpart hm.neg hf.neg
  have hcongr : ∀ᵐ x ∂ν,
      (∫⁻ z, ENNReal.ofReal (f z) ∂(cosetGaussian N s hs x).toMeasure).toReal -
        (∫⁻ z, ENNReal.ofReal (-f z) ∂(cosetGaussian N s hs x).toMeasure).toReal =
      ∫ z, f z ∂(cosetGaussian N s hs x).toMeasure := by
    filter_upwards [ae₁, ae₂] with x h1 h2
    refine (integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      ⟨hm.aestronglyMeasurable, ?_⟩).symm
    refine (lintegral_mono fun z ↦ ?_).trans_lt
      ((lintegral_add_left (by fun_prop) _).trans_lt (ENNReal.add_lt_top.mpr ⟨h1, h2⟩))
    rcases le_total 0 (f z) with h0 | h0
    · exact (Real.eNorm_eq_ofReal h0).trans_le le_self_add
    · exact (eNorm_neg (f z) ▸ Real.eNorm_eq_ofReal (neg_nonneg.mpr h0)).trans_le le_add_self
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  exact (congrArg₂ (· - ·) e₁ e₂).trans ((integral_sub i₁ i₂).symm.trans (integral_congr_ae hcongr))

end Lemma52

end CosetAndMixture

/-! ### 2. Sharp `ρ_{√2 / s}` moment bounds on cosets (Lemma 5.3(a)–(b)) -/

section SharpMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem gaussianWeight_one_div_mul_exp_half_pi_sq {s : ℝ} (hs : 0 < s) (x : E) :
    Real.exp (Real.pi * (s * ‖x‖) ^ 2 / 2) * gaussianWeight (1 / s) x =
      gaussianWeight (Real.sqrt 2 / s) x := by
  rw [gaussianWeight, gaussianWeight, ← Real.exp_add]
  congr 1
  rw [div_pow, div_pow, Real.sq_sqrt two_pos.le, one_pow, mul_pow]
  field_simp [hs.ne']
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem s_mul_norm_mul_gaussianWeight_le {s : ℝ} (hs : 0 < s) (x : E) :
    s * ‖x‖ * gaussianWeight (1 / s) x ≤ 0.35 * gaussianWeight (Real.sqrt 2 / s) x := by
  set t := s * ‖x‖
  have hsq : t ^ 2 ≤ (0.35 * Real.exp (Real.pi * t ^ 2 / 2)) ^ 2 := by
    conv_rhs => rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    rw [show Real.pi * t ^ 2 / 2 + Real.pi * t ^ 2 / 2 = 1 + (Real.pi * t ^ 2 - 1) by ring,
      Real.exp_add]
    nlinarith [Real.exp_one_gt_d9, Real.exp_pos (Real.pi * t ^ 2 - 1),
      Real.add_one_le_exp (Real.pi * t ^ 2 - 1), Real.pi_gt_d2, sq_nonneg t]
  rw [← gaussianWeight_one_div_mul_exp_half_pi_sq hs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [show 0 ≤ t by positivity, Real.exp_pos (Real.pi * t ^ 2 / 2)])
    (gaussianWeight_pos _ _).le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem s_mul_norm_sq_mul_gaussianWeight_le {s : ℝ} (hs : 0 < s) (x : E) :
    (s * ‖x‖) ^ 2 * gaussianWeight (1 / s) x ≤ 0.24 * gaussianWeight (Real.sqrt 2 / s) x := by
  set t := s * ‖x‖
  have hquad : t ^ 2 ≤ 0.24 * Real.exp (Real.pi * t ^ 2 / 2) := by
    rw [show Real.pi * t ^ 2 / 2 = 1 + (Real.pi * t ^ 2 / 2 - 1) by ring, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9, Real.exp_pos (Real.pi * t ^ 2 / 2 - 1),
      Real.add_one_le_exp (Real.pi * t ^ 2 / 2 - 1), Real.pi_gt_d2, sq_nonneg t]
  rw [← gaussianWeight_one_div_mul_exp_half_pi_sq hs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hquad (gaussianWeight_pos _ _).le

private theorem dualMass_one_div_le_sqrt_two_div
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {s : ℝ} (hs : 0 < s) :
    gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 - 1 ≤
      gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (Real.sqrt 2 / s) 0 - 1 := by
  have _ := discreteTopology_dualSubmodule L
  exact sub_le_sub_right (gaussianMass_le_of_le _ (one_div_pos.mpr hs)
    (div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (by norm_num)) hs.le) 0) 1

private theorem scale_factor_le_two [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s ε : ℝ} (hs : 0 < s) (c : E)
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
      (Real.sqrt 2 / s) 0 - 1 ≤ ε) (hε : ε ≤ 1 / 2) :
    s ^ finrank ℝ E / covolume L / gaussianMass L s c ≤ 2 := by
  have hlo := (gaussianMass_mem_Icc_of_dual_mass_le L s hs ε
    ((dualMass_one_div_le_sqrt_two_div L hs).trans hdual) c).1
  have hpos : 0 < s ^ finrank ℝ E / covolume L := div_pos (pow_pos hs _) (covolume_pos L volume)
  rw [div_le_iff₀ (gaussianMass_pos L s hs c)]
  nlinarith

private theorem abs_tsum_dual_sqrt_two_le
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s ε C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
      (Real.sqrt 2 / s) 0 - 1 ≤ ε)
    (g : LinearMap.BilinForm.dualSubmodule (innerₗ E) L → ℝ) (hg0 : g 0 = 0)
    (hbound : ∀ w, ‖g w‖ ≤ C * gaussianWeight (Real.sqrt 2 / s) (w : E)) :
    |∑' w, g w| ≤ C * ε := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have _ : DiscreteTopology D := discreteTopology_dualSubmodule L
  have hdom : Summable fun w : D ↦ C * gaussianWeight (Real.sqrt 2 / s) (w : E) := by
    simpa only [sub_zero] using
      (summable_gaussianWeight D (Real.sqrt 2 / s) (by positivity) 0).mul_left C
  have hg : Summable g := Summable.of_norm_bounded hdom hbound
  rw [← tsum_subtype_eq_of_support_subset (s := {w : D | w ≠ 0}) (fun _ hw h ↦ hw (h ▸ hg0)),
    ← Real.norm_eq_abs]
  calc ‖∑' w : ↥{w : D | w ≠ 0}, g w‖
      ≤ ∑' w : ↥{w : D | w ≠ 0}, C * gaussianWeight (Real.sqrt 2 / s) (w : E) :=
        (norm_tsum_le_tsum_norm (hg.norm.subtype _)).trans
          (Summable.tsum_le_tsum (fun w ↦ hbound w) (hg.norm.subtype _) (hdom.subtype _))
    _ = C * (gaussianMass D (Real.sqrt 2 / s) 0 - 1) := by
        rw [tsum_mul_left, gaussianMass_zero_sub_one_eq_tsum D (Real.sqrt 2 / s) (by positivity)]
    _ ≤ C * ε := by gcongr

private theorem summable_dual_inner_sq (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : 0 < s) (u : E) :
    Summable fun w : LinearMap.BilinForm.dualSubmodule (innerₗ E) L ↦
      s ^ 4 * ⟪u, (w : E)⟫ ^ 2 * gaussianWeight (1 / s) (w : E) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have _ : DiscreteTopology D := discreteTopology_dualSubmodule L
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (gaussianWeight_pos _ _).le)
    (fun w ↦ ?_) <| by
      simpa only [sub_zero] using (summable_gaussianWeight D (Real.sqrt 2 / s) (by positivity)
        0).mul_left (0.24 * s ^ 2 * ‖u‖ ^ 2)
  have hi : ⟪u, (w : E)⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖(w : E)‖ ^ 2 := by
    simpa only [sq, real_inner_self_eq_norm_sq] using real_inner_mul_inner_self_le u (w : E)
  have h2 := s_mul_norm_sq_mul_gaussianWeight_le hs (w : E)
  rw [mul_pow] at h2
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (pow_nonneg hs.le 4))
    (gaussianWeight_pos (1 / s) (w : E)).le,
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ s ^ 2 * ‖u‖ ^ 2)]

/-! #### Restriction of an arbitrary discrete sublattice to its real span -/

omit [FiniteDimensional ℝ E] in
private instance instDiscreteTopologyRestrictToSpan (N : Submodule ℤ E) [DiscreteTopology N] :
    DiscreteTopology (restrictToSpan N) :=
  discreteTopology_restrictToSpan N

omit [FiniteDimensional ℝ E] in
private instance instIsZLatticeRestrictToSpan (N : Submodule ℤ E) [DiscreteTopology N] :
    IsZLattice ℝ (restrictToSpan N) :=
  isZLattice_restrictToSpan N

omit [FiniteDimensional ℝ E] in
private theorem gaussianMass_dual_restrictToSpan (N : Submodule ℤ E) (r : ℝ) :
    gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ (Submodule.span ℝ (N : Set E)))
        (restrictToSpan N)) r 0 =
      gaussianMass ((Submodule.span ℝ (N : Set E)).restrictScalars ℤ ⊓
        LinearMap.BilinForm.dualSubmodule (innerₗ E) N) r 0 := by
  set W := Submodule.span ℝ (N : Set E)
  let e : ↥(LinearMap.BilinForm.dualSubmodule (innerₗ W) (restrictToSpan N)) ≃
      ↥(W.restrictScalars ℤ ⊓ LinearMap.BilinForm.dualSubmodule (innerₗ E) N) :=
    { toFun := fun w ↦ ⟨(w.val : E), w.val.property, fun x hx ↦
        w.property ⟨x, Submodule.subset_span hx⟩ hx⟩
      invFun := fun w ↦ ⟨⟨(w : E), w.property.1⟩, fun x hx ↦ w.property.2 (x : E) hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  unfold gaussianMass
  rw [← e.tsum_eq]
  exact tsum_congr fun _ ↦ rfl

private theorem cosetGaussian_restrictToSpan (N : Submodule ℤ E) [DiscreteTopology N]
    {s : ℝ} (hs : 0 < s) {c : E} (hc : c ∈ Submodule.span ℝ (N : Set E)) :
    cosetGaussian N s hs c =
      (cosetGaussian (restrictToSpan N) s hs ⟨c, hc⟩).map
        (Submodule.span ℝ (N : Set E)).subtype := by
  let e := restrictToSpanHomeomorph N
  have hmass : gaussianMass (restrictToSpan N) s (-⟨c, hc⟩) = gaussianMass N s (-c) := by
    unfold gaussianMass
    rw [← e.toEquiv.tsum_eq]
    rfl
  have hdg : discreteGaussian N s hs (-c) =
      (discreteGaussian (restrictToSpan N) s hs (-⟨c, hc⟩)).map e := by
    classical
    ext z
    rw [PMF.map_apply]
    simp_rw [← e.symm_apply_eq]
    rw [tsum_ite_eq', discreteGaussian_apply, discreteGaussian_apply, hmass]
    rfl
  change (discreteGaussian N s hs (-c)).map _ =
    ((discreteGaussian (restrictToSpan N) s hs (-⟨c, hc⟩)).map _).map _
  rw [hdg, PMF.map_comp, PMF.map_comp]
  rfl

private theorem memLp_id_cosetGaussian [MeasurableSpace E] [BorelSpace E]
    (N : Submodule ℤ E) [DiscreteTopology N] {s : ℝ} (hs : 0 < s) (c : E) :
    MemLp (fun x : E ↦ x) 2 (cosetGaussian N s hs c).toMeasure := by
  rw [cosetGaussian, ← PMF.toMeasure_map _ _ (by fun_prop)]
  refine (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr ?_
  convert memLp_sub_discreteGaussian N s hs (-c) using 1
  ext z
  simp [sub_neg_eq_add]

private theorem inner_subspace_eq_proj (W : Submodule ℝ E) (p : E) (x : W) :
    ⟪p, (x : E)⟫ = ⟪x, W.orthogonalProjectionOnto p⟫ :=
  real_inner_comm p (x : E) ▸ (W.inner_orthogonalProjectionOnto_eq_of_mem_left x p).symm

private theorem integral_cosetGaussian_restrictToSpan [MeasurableSpace E] [BorelSpace E]
    (N : Submodule ℤ E) [DiscreteTopology N] {s : ℝ} (hs : 0 < s)
    {c : E} (hc : c ∈ Submodule.span ℝ (N : Set E)) {f : E → ℝ} (hf : Continuous f)
    (hint : Integrable f (cosetGaussian N s hs c).toMeasure) :
    ∫ x, f x ∂(cosetGaussian N s hs c).toMeasure =
      ∑' z : restrictToSpan N,
        (discreteGaussian (restrictToSpan N) s hs (-⟨c, hc⟩) z).toReal *
          f (((z : Submodule.span ℝ (N : Set E)) - (-⟨c, hc⟩) :
            Submodule.span ℝ (N : Set E)) : E) := by
  let W := Submodule.span ℝ (N : Set E)
  let _ : MeasurableSpace W := borel W
  have _ : BorelSpace W := ⟨rfl⟩
  rw [cosetGaussian_restrictToSpan N hs hc, cosetGaussian, PMF.map_comp,
    ← PMF.toMeasure_map _ _ (by fun_prop)] at hint ⊢
  rw [integral_map (by fun_prop) (by fun_prop),
    PMF.integral_eq_tsum _ (fun z ↦ f _)
      ((integrable_map_measure (by fun_prop) (by fun_prop)).mp hint)]
  exact tsum_congr fun z ↦ by
    simp only [Function.comp_apply, Submodule.subtype_apply, smul_eq_mul, sub_neg_eq_add]

/-- First directional moment of a coset discrete Gaussian ([AnthropicLattices2026P02],
Lemma 5.3(a), p. 29): for any discrete `ℤ`-submodule `N`, `c ∈ span ℝ N`, and
`ρ_{√2 / s}(N* \ {0}) ≤ ε ≤ 1 / 2`, `|E_{x ∼ D_{N + c, s}}[⟪p, x⟫]| ≤ 0.7 ε s ‖p‖`. -/
theorem abs_integral_inner_cosetGaussian_le [MeasurableSpace E] [BorelSpace E]
    (N : Submodule ℤ E) [DiscreteTopology N] {s ε : ℝ} (hs : 0 < s)
    {c : E} (hc : c ∈ Submodule.span ℝ (N : Set E))
    (hdual : gaussianMass ((Submodule.span ℝ (N : Set E)).restrictScalars ℤ ⊓
      LinearMap.BilinForm.dualSubmodule (innerₗ E) N) (Real.sqrt 2 / s) 0 - 1 ≤ ε)
    (hε : ε ≤ 1 / 2) (p : E) :
    |∫ x, ⟪p, x⟫ ∂(cosetGaussian N s hs c).toMeasure| ≤ 0.7 * ε * s * ‖p‖ := by
  set W := Submodule.span ℝ (N : Set E)
  let _ : MeasurableSpace W := borel W
  have _ : BorelSpace W := ⟨rfl⟩
  rw [← gaussianMass_dual_restrictToSpan N (Real.sqrt 2 / s)] at hdual
  let pW : W := W.orthogonalProjectionOnto p
  rw [integral_cosetGaussian_restrictToSpan N hs hc (by fun_prop)
      (((memLp_id_cosetGaussian N hs c).const_inner p).integrable one_le_two)]
  simp_rw [inner_subspace_eq_proj W p]
  have := covolume_pos (restrictToSpan N) volume
  have := gaussianMass_pos (restrictToSpan N) s hs (-⟨c, hc⟩)
  change |∑' z : restrictToSpan N,
      (discreteGaussian (restrictToSpan N) s hs (-⟨c, hc⟩) z).toReal *
        ⟪(z : W) - (-⟨c, hc⟩), pW⟫| ≤ _
  rw [tsum_discreteGaussian_mul_inner_sub_eq_dual (restrictToSpan N) s hs (-⟨c, hc⟩) pW,
    abs_mul, abs_of_nonneg (by positivity)]
  have hsum := abs_tsum_dual_sqrt_two_le (restrictToSpan N) hs (by positivity : 0 ≤ 0.35 * s * ‖p‖)
    hdual (fun w ↦ -(s ^ 2 * ⟪pW, (w : W)⟫ * gaussianWeight (1 / s) (w : W) *
      Real.sin (2 * Real.pi * ⟪-⟨c, hc⟩, (w : W)⟫))) (by simp) fun w ↦ by
    have hgw := (gaussianWeight_pos (1 / s) (w : W)).le
    have hi : |⟪pW, (w : W)⟫| ≤ ‖p‖ * ‖(w : W)‖ :=
      (abs_real_inner_le_norm pW (w : W)).trans
        (mul_le_mul_of_nonneg_right (W.norm_orthogonalProjectionOnto_apply_le p) (norm_nonneg _))
    have hsin := Real.abs_sin_le_one (2 * Real.pi * ⟪-⟨c, hc⟩, (w : W)⟫)
    have hsw := s_mul_norm_mul_gaussianWeight_le hs (w : W)
    simp only [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_nonneg hgw]
    calc s ^ 2 * |⟪pW, (w : W)⟫| * gaussianWeight (1 / s) (w : W) *
            |Real.sin (2 * Real.pi * ⟪-⟨c, hc⟩, (w : W)⟫)|
        ≤ s ^ 2 * (‖p‖ * ‖(w : W)‖) * gaussianWeight (1 / s) (w : W) * 1 := by gcongr
      _ = s * ‖p‖ * (s * ‖(w : W)‖ * gaussianWeight (1 / s) (w : W)) := by ring
      _ ≤ s * ‖p‖ * (0.35 * gaussianWeight (Real.sqrt 2 / s) (w : W)) := by gcongr
      _ = 0.35 * s * ‖p‖ * gaussianWeight (Real.sqrt 2 / s) (w : W) := by ring
  have hscale := scale_factor_le_two (restrictToSpan N) hs (-⟨c, hc⟩) hdual hε
  exact (mul_le_mul hscale hsum (abs_nonneg _) zero_le_two).trans_eq (by ring)

/-- Mean vector bound of a coset discrete Gaussian ([AnthropicLattices2026P02], Lemma 5.3(a),
p. 29): under `ρ_{√2 / s}(N* \ {0}) ≤ ε ≤ 1 / 2` and `c ∈ span ℝ N`,
`‖E_{x ∼ D_{N + c, s}}[x]‖ ≤ 0.7 ε s`. -/
theorem norm_integral_cosetGaussian_le [MeasurableSpace E] [BorelSpace E]
    (N : Submodule ℤ E) [DiscreteTopology N] {s ε : ℝ} (hs : 0 < s)
    {c : E} (hc : c ∈ Submodule.span ℝ (N : Set E))
    (hdual : gaussianMass ((Submodule.span ℝ (N : Set E)).restrictScalars ℤ ⊓
      LinearMap.BilinForm.dualSubmodule (innerₗ E) N) (Real.sqrt 2 / s) 0 - 1 ≤ ε)
    (hε : ε ≤ 1 / 2) :
    ‖∫ x, x ∂(cosetGaussian N s hs c).toMeasure‖ ≤ 0.7 * ε * s := by
  set m := ∫ x, x ∂(cosetGaussian N s hs c).toMeasure
  have hle : ‖m‖ ^ 2 ≤ 0.7 * ε * s * ‖m‖ := by
    rw [← real_inner_self_eq_norm_sq,
      show ⟪m, m⟫ = ∫ x, ⟪m, x⟫ ∂(cosetGaussian N s hs c).toMeasure from
        ((innerSL ℝ m).integral_comp_comm
          ((memLp_id_cosetGaussian N hs c).integrable one_le_two)).symm]
    exact (le_abs_self _).trans (abs_integral_inner_cosetGaussian_le N hs hc hdual hε m)
  rcases (norm_nonneg m).eq_or_lt with h0 | h0
  · rw [← h0]
    have _ := discreteTopology_dualSubmodule (restrictToSpan N)
    rw [← gaussianMass_dual_restrictToSpan N (Real.sqrt 2 / s)] at hdual
    have hnn := (gaussianMass_zero_sub_one_nonneg _ _ (by positivity)).trans hdual
    positivity
  · nlinarith

/-- Orthonormal-sum (trace-norm) second-moment bound ([AnthropicLattices2026P02],
Lemma 5.3(b), p. 30): for any discrete `ℤ`-submodule `N`, `c ∈ span ℝ N`,
`ρ_{√2 / s}(N* \ {0}) ≤ ε ≤ 1 / 2`, and any finite orthonormal family `v : ι → E`,
`∑ i, |E[⟪v i, x⟫²] - ⟪v i, P_W(v i)⟫ s² / (2π)| ≤ 0.5 ε s²`. -/
theorem sum_abs_integral_inner_sq_cosetGaussian_sub_le [MeasurableSpace E] [BorelSpace E]
    (N : Submodule ℤ E) [DiscreteTopology N] {s ε : ℝ} (hs : 0 < s)
    {c : E} (hc : c ∈ Submodule.span ℝ (N : Set E))
    (hdual : gaussianMass ((Submodule.span ℝ (N : Set E)).restrictScalars ℤ ⊓
      LinearMap.BilinForm.dualSubmodule (innerₗ E) N) (Real.sqrt 2 / s) 0 - 1 ≤ ε)
    (hε : ε ≤ 1 / 2) {ι : Type*} [Fintype ι] {v : ι → E} (hv : Orthonormal ℝ v) :
    ∑ i, |∫ x, ⟪v i, x⟫ ^ 2 ∂(cosetGaussian N s hs c).toMeasure -
        ⟪v i, (Submodule.span ℝ (N : Set E)).starProjection (v i)⟫ * s ^ 2 / (2 * Real.pi)| ≤
      0.5 * ε * s ^ 2 := by
  set W := Submodule.span ℝ (N : Set E)
  let u : ι → W := fun i ↦ W.orthogonalProjectionOnto (v i)
  let _ : MeasurableSpace W := borel W
  have _ : BorelSpace W := ⟨rfl⟩
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ W) (restrictToSpan N)
  have _ : DiscreteTopology D := discreteTopology_dualSubmodule (restrictToSpan N)
  rw [← gaussianMass_dual_restrictToSpan N (Real.sqrt 2 / s)] at hdual
  have hnorm_u (i : ι) : ‖u i‖ ^ 2 = ⟪v i, W.starProjection (v i)⟫ :=
    (real_inner_self_eq_norm_sq (u i)).symm.trans (inner_subspace_eq_proj W (v i) (u i)).symm
  have hsum_i (i : ι) := summable_dual_inner_sq (restrictToSpan N) hs (u i)
  let F : D → ℝ := fun w ↦ ∑ i : ι, s ^ 4 * ⟪u i, (w : W)⟫ ^ 2 * gaussianWeight (1 / s) (w : W)
  have hscale := scale_factor_le_two (restrictToSpan N) hs (-⟨c, hc⟩) hdual hε
  have := covolume_pos (restrictToSpan N) volume
  have := gaussianMass_pos (restrictToSpan N) s hs (-⟨c, hc⟩)
  have hstep1 : ∑ i, |∫ x, ⟪v i, x⟫ ^ 2 ∂(cosetGaussian N s hs c).toMeasure -
        ⟪v i, W.starProjection (v i)⟫ * s ^ 2 / (2 * Real.pi)| ≤ 2 * ∑' w : D, F w := by
    rw [Summable.tsum_finsetSum fun i _ ↦ hsum_i i, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_cosetGaussian_restrictToSpan N hs hc (by fun_prop)
        ((memLp_id_cosetGaussian N hs c).const_inner (v i)).integrable_sq]
    simp_rw [inner_subspace_eq_proj W (v i)]
    rw [← hnorm_u i, tsum_discreteGaussian_mul_inner_sub_sq_sub_eq_dual (restrictToSpan N)
        s hs (-⟨c, hc⟩) (u i), abs_mul, abs_of_nonneg (by positivity), ← Real.norm_eq_abs]
    have hpt (w : D) : ‖-(s ^ 4 * ⟪u i, (w : W)⟫ ^ 2 * gaussianWeight (1 / s) (w : W) *
          Real.cos (2 * Real.pi * ⟪-⟨c, hc⟩, (w : W)⟫))‖ ≤
        s ^ 4 * ⟪u i, (w : W)⟫ ^ 2 * gaussianWeight (1 / s) (w : W) := by
      have hnn : 0 ≤ s ^ 4 * ⟪u i, (w : W)⟫ ^ 2 * gaussianWeight (1 / s) (w : W) :=
        mul_nonneg (by positivity) (gaussianWeight_pos _ _).le
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
    have hgi := (Summable.of_norm_bounded (hsum_i i) hpt).norm
    have := (norm_tsum_le_tsum_norm hgi).trans (Summable.tsum_le_tsum hpt hgi (hsum_i i))
    gcongr
  have hstep2 : |∑' w : D, F w| ≤ (0.24 * s ^ 2) * ε :=
    abs_tsum_dual_sqrt_two_le (restrictToSpan N) hs (by positivity) hdual F (by simp [F]) fun w ↦ by
      have hnn : 0 ≤ F w := Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by positivity) (gaussianWeight_pos _ _).le
      rw [Real.norm_of_nonneg hnn]
      have hbessel : ∑ i : ι, ⟪u i, (w : W)⟫ ^ 2 ≤ ‖(w : W)‖ ^ 2 := by
        simpa only [fun i ↦ (real_inner_comm (w : W) (u i)).trans
          (inner_subspace_eq_proj W (v i) (w : W)).symm, Real.norm_eq_abs, sq_abs, norm_coe]
          using hv.sum_inner_products_le (s := Finset.univ) ((w : W) : E)
      dsimp only [F]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have h2 := s_mul_norm_sq_mul_gaussianWeight_le hs (w : W)
      rw [mul_pow] at h2
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbessel (pow_nonneg hs.le 4))
        (gaussianWeight_pos (1 / s) (w : W)).le,
        mul_le_mul_of_nonneg_left h2 (sq_nonneg s)]
  have hε0 : 0 ≤ ε := (gaussianMass_zero_sub_one_nonneg D _ (by positivity)).trans hdual
  nlinarith [le_abs_self (∑' w : D, F w), sq_nonneg s]

/-- Bilinear second-moment bound of a coset discrete Gaussian ([AnthropicLattices2026P02],
Lemma 5.3(b), p. 30): for any discrete `ℤ`-submodule `N`, `c ∈ span ℝ N`,
`ρ_{√2 / s}(N* \ {0}) ≤ ε ≤ 1 / 2`, and arbitrary `p, q : E`,
`|E_{x ∼ D_{N + c, s}}[⟪p, x⟫ ⟪q, x⟫] - ⟪p, P_W q⟫ s² / (2π)| ≤ 0.5 ε s² ‖p‖ ‖q‖`. -/
theorem abs_integral_inner_mul_inner_cosetGaussian_sub_le [MeasurableSpace E] [BorelSpace E]
    (N : Submodule ℤ E) [DiscreteTopology N] {s ε : ℝ} (hs : 0 < s)
    {c : E} (hc : c ∈ Submodule.span ℝ (N : Set E))
    (hdual : gaussianMass ((Submodule.span ℝ (N : Set E)).restrictScalars ℤ ⊓
      LinearMap.BilinForm.dualSubmodule (innerₗ E) N) (Real.sqrt 2 / s) 0 - 1 ≤ ε)
    (hε : ε ≤ 1 / 2) (p q : E) :
    |∫ x, ⟪p, x⟫ * ⟪q, x⟫ ∂(cosetGaussian N s hs c).toMeasure -
        ⟪p, (Submodule.span ℝ (N : Set E)).starProjection q⟫ * s ^ 2 / (2 * Real.pi)| ≤
      0.5 * ε * s ^ 2 * (‖p‖ * ‖q‖) := by
  set W := Submodule.span ℝ (N : Set E)
  set μ := (cosetGaussian N s hs c).toMeasure
  have hdiag (u : E) : |∫ x, ⟪u, x⟫ ^ 2 ∂μ - ⟪u, W.starProjection u⟫ * s ^ 2 / (2 * Real.pi)| ≤
      0.5 * ε * s ^ 2 * ‖u‖ ^ 2 := by
    by_cases hu : u = 0
    · simp [hu]
    have h1 := sum_abs_integral_inner_sq_cosetGaussian_sub_le N hs hc hdual hε
      (v := fun _ : Unit ↦ ‖u‖⁻¹ • u)
      ⟨fun _ ↦ norm_smul_inv_norm hu, fun a b h ↦ (h (Subsingleton.elim a b)).elim⟩
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, inner_smul_left,
      map_smul, inner_smul_right, RCLike.conj_to_real, mul_pow, integral_const_mul] at h1
    rw [show (‖u‖⁻¹) ^ 2 * ∫ x, ⟪u, x⟫ ^ 2 ∂μ - ‖u‖⁻¹ * (‖u‖⁻¹ * ⟪u, W.starProjection u⟫) * s ^ 2 /
          (2 * Real.pi) = (‖u‖ ^ 2)⁻¹ * (∫ x, ⟪u, x⟫ ^ 2 ∂μ -
          ⟪u, W.starProjection u⟫ * s ^ 2 / (2 * Real.pi)) by ring,
      abs_mul, abs_of_nonneg (by positivity),
      inv_mul_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))] at h1
    linarith
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  set p' := ‖q‖ • p
  set q' := ‖p‖ • q
  have hproj : ⟪p' + q', W.starProjection (p' + q')⟫ - ⟪p' - q', W.starProjection (p' - q')⟫ =
      4 * (‖p‖ * ‖q‖) * ⟪p, W.starProjection q⟫ := by
    simp only [p', q', map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm (W.starProjection p) q, Submodule.inner_starProjection_left_eq_right]
    ring
  have hint : ∫ x, ⟪p' + q', x⟫ ^ 2 ∂μ - ∫ x, ⟪p' - q', x⟫ ^ 2 ∂μ =
      4 * (‖p‖ * ‖q‖) * ∫ x, ⟪p, x⟫ * ⟪q, x⟫ ∂μ := by
    rw [← integral_sub ((memLp_id_cosetGaussian N hs c).const_inner _).integrable_sq
        ((memLp_id_cosetGaussian N hs c).const_inner _).integrable_sq,
      integral_congr_ae (ae_of_all _ fun x ↦ show ⟪p' + q', x⟫ ^ 2 - ⟪p' - q', x⟫ ^ 2 =
        4 * (‖p‖ * ‖q‖) * (⟪p, x⟫ * ⟪q, x⟫) by
          simp only [p', q', inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
          ring),
      integral_const_mul]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 * (‖p‖ * ‖q‖))
  conv_lhs =>
    rw [← abs_of_nonneg (by positivity : 0 ≤ 4 * (‖p‖ * ‖q‖)), ← abs_mul,
      show 4 * (‖p‖ * ‖q‖) * (∫ x, ⟪p, x⟫ * ⟪q, x⟫ ∂μ -
          ⟪p, W.starProjection q⟫ * s ^ 2 / (2 * Real.pi)) =
        (∫ x, ⟪p' + q', x⟫ ^ 2 ∂μ -
            ⟪p' + q', W.starProjection (p' + q')⟫ * s ^ 2 / (2 * Real.pi)) -
        (∫ x, ⟪p' - q', x⟫ ^ 2 ∂μ -
            ⟪p' - q', W.starProjection (p' - q')⟫ * s ^ 2 / (2 * Real.pi)) by
          rw [sub_sub_sub_comm, hint, ← sub_div, ← sub_mul, hproj]
          ring]
  refine (abs_sub _ _).trans <| (add_le_add (hdiag (p' + q')) (hdiag (p' - q'))).trans_eq ?_
  rw [← mul_add, parallelogram_law_with_norm ℝ p' q']
  simp only [p', q', norm_smul, Real.norm_eq_abs, abs_norm]
  ring

end SharpMoments

/-! ### 3. Affine-subspace anti-concentration (Lemma 5.3(c)) -/

section AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem rankOne_comp_id {p : E} (hp : ‖p‖ = 1) {a b : ℝ} (hab : a + b + a * b = 0) :
    (LinearMap.id + a • (innerₗ E p).smulRight p).comp
      (LinearMap.id + b • (innerₗ E p).smulRight p) = LinearMap.id := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, innerₗ_apply_apply, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hp, one_pow, mul_one, smul_smul]
  rw [add_assoc, ← add_smul, show b * ⟪p, x⟫ + a * (⟪p, x⟫ + b * ⟪p, x⟫) = (a + b + a * b) * ⟪p, x⟫
    by ring, hab, zero_mul, zero_smul, add_zero]

private def rankOneStretch (p : E) (hp : ‖p‖ = 1) : E ≃L[ℝ] E :=
  (LinearEquiv.ofLinearMap
    (LinearMap.id + (Real.sqrt 2 - 1) • (innerₗ E p).smulRight p)
    (LinearMap.id + ((Real.sqrt 2)⁻¹ - 1) • (innerₗ E p).smulRight p)
    (rankOne_comp_id hp (by
      have ha : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp
      ring))
    (rankOne_comp_id hp (by
      have ha : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp
      ring))).toContinuousLinearEquiv

private theorem rankOneStretch_apply (p : E) (hp : ‖p‖ = 1) (x : E) :
    rankOneStretch p hp x = x + ((Real.sqrt 2 - 1) * ⟪p, x⟫) • p := by
  simp [rankOneStretch, smul_smul]

private theorem rankOneStretch_norm_sq (p : E) (hp : ‖p‖ = 1) (x : E) :
    ‖rankOneStretch p hp x‖ ^ 2 = ‖x‖ ^ 2 + ⟪x, p⟫ ^ 2 := by
  rw [rankOneStretch_apply, norm_add_sq_real, inner_smul_right, norm_smul, hp, mul_one,
    Real.norm_eq_abs, sq_abs, real_inner_comm p x]
  nlinarith [Real.sq_sqrt two_pos.le]

private theorem rankOneStretch_inner (p : E) (hp : ‖p‖ = 1) (x y : E) :
    ⟪rankOneStretch p hp x, y⟫ = ⟪x, rankOneStretch p hp y⟫ := by
  rw [rankOneStretch_apply, rankOneStretch_apply, inner_add_left, inner_smul_left,
    inner_add_right, inner_smul_right, RCLike.conj_to_real, real_inner_comm x p]
  ring

private theorem gaussianWeight_le_rankOneStretch_sub {p : E} (hp : ‖p‖ = 1) {s : ℝ} {y : E}
    {t₀ : ℝ} (hy : ⟪y, p⟫ = t₀) :
    gaussianWeight s y ≤ gaussianWeight s (rankOneStretch p hp (y - (t₀ / 2) • p)) := by
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr Real.pi_pos.le)) (sq_nonneg s))
  rw [rankOneStretch_norm_sq, norm_sub_sq_real, inner_smul_right, norm_smul, hp, mul_one,
    Real.norm_eq_abs, sq_abs, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hp, hy]
  nlinarith

private theorem gaussianWeight_le_rankOneStretch_dual {p : E} (hp : ‖p‖ = 1) {s : ℝ} (hs : 0 < s)
    (y : E) :
    gaussianWeight (1 / s) y ≤ gaussianWeight (Real.sqrt 2 / s) (rankOneStretch p hp y) := by
  have hcs : ⟪y, p⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa only [sq, real_inner_self_eq_norm_sq, hp, mul_one] using real_inner_mul_inner_self_le y p
  refine Real.exp_le_exp.mpr ?_
  rw [rankOneStretch_norm_sq, div_pow, div_pow, one_pow, Real.sq_sqrt two_pos.le,
    div_div_eq_mul_div, div_div_eq_mul_div, div_one]
  nlinarith [mul_pos Real.pi_pos (sq_pos_of_pos hs)]

private theorem det_rankOne_stretch {p : E} (hp : ‖p‖ = 1) :
    LinearMap.det (rankOneStretch p hp).toLinearMap = Real.sqrt 2 := by
  classical
  obtain ⟨u, b, hpu, hb⟩ := Orthonormal.exists_orthonormalBasis_extension (𝕜 := ℝ) (v := {p})
    ⟨fun ⟨_, (hx : _ = p)⟩ ↦ hx.symm ▸ hp, fun ⟨_, (hx : _ = p)⟩ ⟨_, (hy : _ = p)⟩ h ↦
      absurd (Subtype.ext (hx.trans hy.symm)) h⟩
  rw [← LinearMap.det_toMatrix b.toBasis, show LinearMap.toMatrix b.toBasis b.toBasis _ =
      Matrix.diagonal (fun j : u ↦ if j = ⟨p, hpu rfl⟩ then Real.sqrt 2 else 1) by
    ext i j
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b.coe_toBasis]
    conv_lhs => change ⟪b i, rankOneStretch p hp (b j)⟫
    conv_lhs => rw [rankOneStretch_apply, inner_add_right, inner_smul_right,
      ← (show b ⟨p, hpu rfl⟩ = p from congrFun hb _)]
    simp only [Matrix.diagonal_apply, orthonormal_iff_ite.mp b.orthonormal]
    split_ifs <;> simp_all]
  simp [Matrix.det_diagonal]

private theorem covolume_comap_symm [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (S : E ≃L[ℝ] E) :
    covolume (ZLattice.comap ℝ L S.symm.toLinearMap) =
      |LinearMap.det S.toLinearMap| * covolume L := by
  let bL := Free.chooseBasis ℤ L
  rw [covolume_eq_measure_fundamentalDomain L volume (isAddFundamentalDomain bL volume),
    covolume_eq_measure_fundamentalDomain _ volume
      (isAddFundamentalDomain (bL.ofZLatticeComap ℝ L S.symm.toLinearEquiv) volume),
    Module.Basis.ofZLatticeBasis_comap, ← ZSpan.map_fundamentalDomain]
  simp only [Measure.real, S.symm_symm, S.coe_toLinearEquiv,
    Measure.addHaar_image_continuousLinearEquiv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

private theorem cosetGaussian_mem_hyperplane_le [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s ε : ℝ} (hs : 0 < s) (c p : E) (hp : ‖p‖ = 1) (t₀ : ℝ)
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
      (Real.sqrt 2 / s) 0 - 1 ≤ ε) (hε : ε < 1) :
    (cosetGaussian L s hs c).toMeasure.real {y : E | ⟪y, p⟫ = t₀} ≤
      (1 + ε) / (Real.sqrt 2 * (1 - ε)) := by
  classical
  have ha : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let S : E ≃L[ℝ] E := rankOneStretch p hp
  let L' : Submodule ℤ E := ZLattice.comap ℝ L S.symm.toLinearMap
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  let D' := LinearMap.BilinForm.dualSubmodule (innerₗ E) L'
  have _ : DiscreteTopology D := discreteTopology_dualSubmodule L
  have _ : DiscreteTopology D' := discreteTopology_dualSubmodule L'
  have hdual' : gaussianMass D' (1 / s) 0 - 1 ≤ ε :=
    (sub_le_sub_right (Summable.tsum_le_tsum_of_inj
      (fun y : D' ↦ (⟨S (y : E), fun v hv ↦ by
        simpa only [innerₗ_apply_apply, S, rankOneStretch_inner p hp] using
          y.property (S v) (show S.symm (S v) ∈ L by rwa [S.symm_apply_apply])⟩ : D))
      (fun _ _ h ↦ Subtype.ext (S.injective (congrArg Subtype.val h)))
      (fun _ _ ↦ (gaussianWeight_pos _ _).le)
      (fun y ↦ by simpa only [sub_zero] using gaussianWeight_le_rankOneStretch_dual hp hs (y : E))
      (summable_gaussianWeight D' (1 / s) (one_div_pos.mpr hs) 0)
      (summable_gaussianWeight D (Real.sqrt 2 / s) (by positivity) 0)) 1).trans hdual
  have hnum : (cosetGaussian L s hs c).toMeasure.real {y : E | ⟪y, p⟫ = t₀} ≤
      gaussianMass L' s (-(S (c - (t₀ / 2) • p))) / gaussianMass L s (-c) := by
    let A : Set L := (fun z : L ↦ (z : E) + c) ⁻¹' {y : E | ⟪y, p⟫ = t₀}
    have hH : MeasurableSet {y : E | ⟪y, p⟫ = t₀} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    have hsumL : Summable fun z : A ↦ gaussianWeight s ((z.val : E) + c) :=
      ((summable_gaussianWeight L s hs (-c)).subtype (· ∈ A)).congr fun _ ↦ by
        simp only [Function.comp_apply, sub_neg_eq_add]
    have hle : (∑' z : A, gaussianWeight s ((z.val : E) + c)) ≤
        gaussianMass L' s (-(S (c - (t₀ / 2) • p))) :=
      Summable.tsum_le_tsum_of_inj
        (fun z ↦ (⟨S (z.val : E), show S.symm (S (z.val : E)) ∈ L from
          (S.symm_apply_apply (z.val : E)).symm ▸ z.val.property⟩ : L'))
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (S.injective (congrArg (fun x : L' ↦ (x : E)) h))))
        (fun _ _ ↦ (gaussianWeight_pos _ _).le) (fun z ↦ by
          simpa only [sub_neg_eq_add, ← map_add, ← add_sub_assoc] using
            gaussianWeight_le_rankOneStretch_sub hp (s := s) z.property)
        hsumL (summable_gaussianWeight L' s hs _)
    refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (gaussianMass_pos L' s hs _).le
      (gaussianMass_pos L s hs (-c)).le) ?_
    rw [cosetGaussian, ← PMF.toMeasure_map _ _ (by fun_prop), Measure.map_apply (by fun_prop) hH,
      PMF.toMeasure_apply_eq_tsum, ← tsum_subtype A,
      ENNReal.ofReal_div_of_pos (gaussianMass_pos L s hs (-c)), ENNReal.div_eq_inv_mul]
    simp_rw [discreteGaussian_apply, sub_neg_eq_add, ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (gaussianWeight_pos _ _).le) hsumL]
    gcongr
  have hhi := (gaussianMass_mem_Icc_of_dual_mass_le L' s hs ε hdual' (-(S (c - (t₀ / 2) • p)))).2
  rw [covolume_comap_symm L S, det_rankOne_stretch hp, abs_of_pos ha] at hhi
  have hlo := (gaussianMass_mem_Icc_of_dual_mass_le L s hs ε
    ((dualMass_one_div_le_sqrt_two_div L hs).trans hdual) (-c)).1
  have hcv := covolume_pos L volume
  have h1p : 0 ≤ 1 + ε := by
    linarith [(gaussianMass_zero_sub_one_nonneg D _ (by positivity)).trans hdual]
  have h1m : 0 < 1 - ε := sub_pos.mpr hε
  refine hnum.trans <| (div_le_div₀ (by positivity) hhi (by positivity) hlo).trans_eq ?_
  field_simp [hs.ne', hcv.ne']

/-- Affine-subspace anti-concentration ([AnthropicLattices2026P02], Lemma 5.3(c), p. 30,
general `ε < 1` form): for any discrete `ℤ`-submodule `N`, `c ∈ span ℝ N`, proper affine subspace
`X < (span ℝ N).toAffineSubspace`, and `ρ_{√2 / s}(N* \ {0}) ≤ ε < 1`,
`Pr_{x ∼ D_{N + c, s}}[x ∈ X] ≤ (1 + ε) / (√2 (1 - ε))`. -/
theorem cosetGaussian_mem_affineSubspace_le [MeasurableSpace E] [BorelSpace E]
    (N : Submodule ℤ E) [DiscreteTopology N] {s ε : ℝ} (hs : 0 < s)
    {c : E} (hc : c ∈ Submodule.span ℝ (N : Set E))
    (hdual : gaussianMass ((Submodule.span ℝ (N : Set E)).restrictScalars ℤ ⊓
      LinearMap.BilinForm.dualSubmodule (innerₗ E) N) (Real.sqrt 2 / s) 0 - 1 ≤ ε)
    (hε : ε < 1) {X : AffineSubspace ℝ E}
    (hX : X < (Submodule.span ℝ (N : Set E)).toAffineSubspace) :
    (cosetGaussian N s hs c).toMeasure.real (X : Set E) ≤ (1 + ε) / (Real.sqrt 2 * (1 - ε)) := by
  set W := Submodule.span ℝ (N : Set E)
  let _ : MeasurableSpace W := borel W
  have _ : BorelSpace W := ⟨rfl⟩
  have _ := discreteTopology_dualSubmodule (restrictToSpan N)
  rw [← gaussianMass_dual_restrictToSpan N (Real.sqrt 2 / s)] at hdual
  have hnn : 0 ≤ ε := (gaussianMass_zero_sub_one_nonneg _ _ (by positivity)).trans hdual
  rcases X.eq_bot_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [AffineSubspace.bot_coe, measureReal_empty]
    have : 0 ≤ 1 - ε := sub_nonneg.mpr hε.le
    positivity
  have hdir : X.direction < W := by
    simpa only [Submodule.toAffineSubspace_direction] using
      AffineSubspace.direction_lt_of_nonempty hX ⟨x₀, hx₀⟩
  let DW : Submodule ℝ W := X.direction.comap W.subtype
  have hDW_ne : DW ≠ ⊤ :=
    fun htop ↦ hdir.not_ge fun y hy ↦ (htop ▸ Submodule.mem_top : ⟨y, hy⟩ ∈ DW)
  obtain ⟨w, hw_orth, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp hDW_ne)
  let p : W := ‖w‖⁻¹ • w
  let H : Set W := {y : W | ⟪y, p⟫ = ⟪(⟨x₀, hX.le hx₀⟩ : W), p⟫}
  have hsub : W.subtype ⁻¹' (X : Set E) ⊆ H := fun y hy ↦ by
    have horth : ⟪y - ⟨x₀, hX.le hx₀⟩, w⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (X.vsub_mem_direction hy hx₀) hw_orth
    change ⟪y, p⟫ = ⟪(⟨x₀, hX.le hx₀⟩ : W), p⟫
    rw [← sub_eq_zero, ← inner_sub_left, inner_smul_right, horth, mul_zero]
  have hle : (cosetGaussian N s hs c).toMeasure.real (X : Set E) ≤
      (cosetGaussian (restrictToSpan N) s hs ⟨c, hc⟩).toMeasure.real H := by
    rw [cosetGaussian_restrictToSpan N hs hc, ← PMF.toMeasure_map W.subtype _ (by fun_prop),
      Measure.real, Measure.map_apply (by fun_prop) X.isClosed_of_finiteDimensional.measurableSet]
    exact ENNReal.toReal_mono (measure_ne_top _ H) (measure_mono hsub)
  exact hle.trans (cosetGaussian_mem_hyperplane_le (restrictToSpan N) hs ⟨c, hc⟩ p
    (norm_smul_inv_norm hw_ne) _ hdual hε)

private theorem hyperplane_ratio_le_of_le :
    (1 + (0.009 : ℝ)) / (Real.sqrt 2 * (1 - 0.009)) ≤ 0.72 := by
  have hroot : (1.4142 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Affine-subspace anti-concentration at threshold `0.009` ([AnthropicLattices2026P02],
Lemma 5.3(c), p. 30): under `ρ_{√2 / s}(N* \ {0}) ≤ 0.009`, every proper affine subspace of
`span ℝ N` has `D_{N + c, s}`-probability at most `0.72`. -/
theorem cosetGaussian_mem_affineSubspace_le_of_le [MeasurableSpace E] [BorelSpace E]
    (N : Submodule ℤ E) [DiscreteTopology N] {s : ℝ} (hs : 0 < s)
    {c : E} (hc : c ∈ Submodule.span ℝ (N : Set E))
    (hdual : gaussianMass ((Submodule.span ℝ (N : Set E)).restrictScalars ℤ ⊓
      LinearMap.BilinForm.dualSubmodule (innerₗ E) N) (Real.sqrt 2 / s) 0 - 1 ≤ 0.009)
    {X : AffineSubspace ℝ E}
    (hX : X < (Submodule.span ℝ (N : Set E)).toAffineSubspace) :
    (cosetGaussian N s hs c).toMeasure.real (X : Set E) ≤ 0.72 :=
  (cosetGaussian_mem_affineSubspace_le N hs hc hdual (by norm_num) hX).trans
    hyperplane_ratio_le_of_le

end AffineSubspace

/-! ### 4. Multivariate approximate Stein identity and subspace avoidance (Lemmas 5.5 & 5.6) -/

section SteinAndAvoidance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Multivariate approximate Stein identity on coset-Gaussian mixtures
([AnthropicLattices2026P02], Lemma 5.5, pp. 30–31, stated at general width `s > 0` and arbitrary
vectors `p ∈ span ℝ N`, `p' : E`; setting `s = 1`, `‖p‖ = 1`, `‖p'‖ = 1` gives the printed bound
`ε * ∫ g, (1 + |⟪p', g_⊥ + c⟫|) ∂ν`). -/
theorem IsCosetGaussianMixture.abs_integral_inner_mul_inner_sub_le
    [MeasurableSpace E] [BorelSpace E]
    {N : Submodule ℤ E} [DiscreteTopology N] {s : ℝ} (hs : 0 < s)
    {ν : Measure E} [IsFiniteMeasure ν] (h : IsCosetGaussianMixture N s ν)
    (hmom : Integrable (fun x ↦ ‖x‖ ^ 2) ν) {ε : ℝ}
    (hdual : gaussianMass ((Submodule.span ℝ (N : Set E)).restrictScalars ℤ ⊓
      LinearMap.BilinForm.dualSubmodule (innerₗ E) N) (Real.sqrt 2 / s) 0 - 1 ≤ ε)
    (hε : ε ≤ 1 / 2) {p p' : E} (hp : p ∈ Submodule.span ℝ (N : Set E)) (c : E) :
    |∫ g, (⟪p, g⟫ * ⟪p', g + c⟫ - ⟪p, p'⟫ * s ^ 2 / (2 * Real.pi)) ∂ν| ≤
      ε * s * ‖p‖ *
        ∫ g, (s * ‖p'‖ + |⟪p', (Submodule.span ℝ (N : Set E))ᗮ.starProjection g + c⟫|) ∂ν := by
  set W := Submodule.span ℝ (N : Set E)
  have hnn : 0 ≤ ε := by
    have _ := discreteTopology_dualSubmodule (restrictToSpan N)
    rw [← gaussianMass_dual_restrictToSpan N (Real.sqrt 2 / s)] at hdual
    exact (gaussianMass_zero_sub_one_nonneg _ _ (by positivity)).trans hdual
  have hsq : MemLp (fun x : E ↦ x) 2 ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hmom
  have hint_fn : Integrable (fun y ↦ ⟪p, y⟫ * ⟪p', y + c⟫ - ⟪p, p'⟫ * s ^ 2 / (2 * Real.pi)) ν :=
    ((hsq.const_inner p).integrable_mul
      ((hsq.add (memLp_const c)).const_inner p')).sub (integrable_const _)
  have hi₂ : Integrable (fun g ↦ s * ‖p'‖ + |⟪p', Wᗮ.starProjection g + c⟫|) ν :=
    (integrable_const _).add
      ((((Wᗮ.starProjection.comp_memLp' hsq).add (memLp_const c)).const_inner p').integrable
        one_le_two).abs
  rw [h.integral_eq hs (by fun_prop) hint_fn, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi₂.const_mul (ε * s * ‖p‖)) (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  set gPar := W.starProjection g
  set gPerp := Wᗮ.starProjection g
  have hlp := memLp_id_cosetGaussian N hs gPar
  rw [cosetGaussian_eq_map_orthogonalProjection N s hs g,
    ← PMF.toMeasure_map (· + gPerp) _ (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  have hp_orth : ⟪p, gPerp⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hp (Wᗮ.starProjection_apply_mem g)
  have hp_proj : ⟪p, W.starProjection p'⟫ = ⟪p, p'⟫ := by
    rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hp]
  have hsplit (x : E) : ⟪p, x + gPerp⟫ * ⟪p', x + gPerp + c⟫ - ⟪p, p'⟫ * s ^ 2 / (2 * Real.pi) =
      (⟪p, x⟫ * ⟪p', x⟫ - ⟪p, W.starProjection p'⟫ * s ^ 2 / (2 * Real.pi)) +
        ⟪p', gPerp + c⟫ * ⟪p, x⟫ := by
    rw [inner_add_right, hp_orth, add_zero, add_assoc x gPerp c, inner_add_right, hp_proj]
    ring
  simp_rw [hsplit]
  have hint_prod : Integrable (fun x : E ↦ ⟪p, x⟫ * ⟪p', x⟫)
      (cosetGaussian N s hs gPar).toMeasure :=
    (hlp.const_inner (𝕜 := ℝ) p).integrable_mul (hlp.const_inner (𝕜 := ℝ) p')
  rw [show cosetGaussian N s hs ((Submodule.span ℝ (N : Set E)).starProjection g) =
        cosetGaussian N s hs gPar from rfl,
    integral_add (by exact hint_prod.sub (integrable_const _))
      (((hlp.const_inner (𝕜 := ℝ) p).integrable one_le_two).const_mul _),
    integral_sub hint_prod (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
    one_mul, integral_const_mul]
  have hb1 := abs_integral_inner_mul_inner_cosetGaussian_sub_le N hs
    (W.starProjection_apply_mem g) hdual hε p p'
  have hb2 := abs_integral_inner_cosetGaussian_le N hs (W.starProjection_apply_mem g) hdual hε p
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left hb2 (abs_nonneg ⟪p', gPerp + c⟫),
    show 0 ≤ ε * s * ‖p‖ * (s * ‖p'‖) by positivity,
    show 0 ≤ ε * s * ‖p‖ * |⟪p', gPerp + c⟫| by positivity]

/-- Subspace avoidance for a linear map ([AnthropicLattices2026P02], Lemma 5.6, p. 31, general
`ε < 1` form): if `ν` is a coset-Gaussian mixture along `N`, `ρ_{√2 / s}(N* \ {0}) ≤ ε < 1`,
and `¬ (span ℝ N).map T ≤ S`, then
`ν.real {X | T (X + c) ∈ S} ≤ (1 + ε) / (√2 (1 - ε)) * ν.real Set.univ`. -/
theorem IsCosetGaussianMixture.measureReal_preimage_le
    {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [AddCommGroup V] [Module ℝ V]
    {N : Submodule ℤ F} [DiscreteTopology N] {s : ℝ} (hs : 0 < s)
    {ν : Measure F} [IsFiniteMeasure ν] (h : IsCosetGaussianMixture N s ν) {ε : ℝ}
    (hdual : gaussianMass ((Submodule.span ℝ (N : Set F)).restrictScalars ℤ ⊓
      LinearMap.BilinForm.dualSubmodule (innerₗ F) N) (Real.sqrt 2 / s) 0 - 1 ≤ ε)
    (hε : ε < 1) (c : F) {T : F →ₗ[ℝ] V} {S : Submodule ℝ V}
    (hS : ¬ (Submodule.span ℝ (N : Set F)).map T ≤ S) :
    ν.real {X | T (X + c) ∈ S} ≤ (1 + ε) / (Real.sqrt 2 * (1 - ε)) * ν.real Set.univ := by
  set U := Submodule.span ℝ (N : Set F)
  have hmeas : MeasurableSet {X : F | T (X + c) ∈ S} :=
    (S.comap T).isClosed_of_finiteDimensional.measurableSet.preimage (by fun_prop)
  refine h.measureReal_le hs hmeas fun X ↦ ?_
  set d := Uᗮ.starProjection X + c
  let 𝒳 : AffineSubspace ℝ F := U.toAffineSubspace ⊓
    S.toAffineSubspace.comap (T.toAffineMap.comp (AffineEquiv.constVAdd ℝ F d).toAffineMap)
  have hmem {x : F} : x ∈ 𝒳 ↔ x ∈ U ∧ T (d + x) ∈ S := Iff.rfl
  have hproper : 𝒳 < U.toAffineSubspace := by
    refine inf_le_left.lt_of_ne fun hEq ↦ hS ?_
    rintro _ ⟨x, hx, rfl⟩
    have himg (y : F) (hy : y ∈ U) : T (d + y) ∈ S := (hmem.mp (hEq.ge hy)).2
    simpa [map_add] using S.sub_mem (himg x hx) (himg 0 (zero_mem U))
  rw [cosetGaussian_eq_map_orthogonalProjection N s hs X,
    ← PMF.toMeasure_map _ _ (by fun_prop), Measure.real, Measure.map_apply (by fun_prop) hmeas]
  have hsupp : (cosetGaussian N s hs (U.starProjection X)).toMeasure (U : Set F)ᶜ = 0 := by
    rw [cosetGaussian, ← PMF.toMeasure_map _ _ (by fun_prop),
      Measure.map_apply (by fun_prop) U.isClosed_of_finiteDimensional.measurableSet.compl,
      show (fun z : N ↦ (z : F) + U.starProjection X) ⁻¹' (U : Set F)ᶜ = ∅ from
        Set.eq_empty_of_forall_notMem fun z ↦
          not_not.mpr (U.add_mem (Submodule.subset_span z.property) (U.starProjection_apply_mem X)),
      measure_empty]
  have hle : (cosetGaussian N s hs (U.starProjection X)).toMeasure
        ((fun x : F ↦ x + Uᗮ.starProjection X) ⁻¹' {Y | T (Y + c) ∈ S}) ≤
      (cosetGaussian N s hs (U.starProjection X)).toMeasure (𝒳 : Set F) := by
    refine measure_mono_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hsupp] with x hxU hxS
    exact hmem.mpr ⟨not_not.mp hxU, by
      rwa [show Uᗮ.starProjection X + c + x = x + Uᗮ.starProjection X + c by abel]⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans
    (cosetGaussian_mem_affineSubspace_le N hs (U.starProjection_apply_mem X) hdual hε hproper)

/-- Subspace avoidance at threshold `0.009` ([AnthropicLattices2026P02], Lemma 5.6, p. 31):
under `ρ_{√2 / s}(N* \ {0}) ≤ 0.009`, `ν.real {X | T (X + c) ∈ S} ≤ 0.72 * ν.real Set.univ`. -/
theorem IsCosetGaussianMixture.measureReal_preimage_le_of_le
    {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [AddCommGroup V] [Module ℝ V]
    {N : Submodule ℤ F} [DiscreteTopology N] {s : ℝ} (hs : 0 < s)
    {ν : Measure F} [IsFiniteMeasure ν] (h : IsCosetGaussianMixture N s ν)
    (hdual : gaussianMass ((Submodule.span ℝ (N : Set F)).restrictScalars ℤ ⊓
      LinearMap.BilinForm.dualSubmodule (innerₗ F) N) (Real.sqrt 2 / s) 0 - 1 ≤ 0.009)
    (c : F) {T : F →ₗ[ℝ] V} {S : Submodule ℝ V}
    (hS : ¬ (Submodule.span ℝ (N : Set F)).map T ≤ S) :
    ν.real {X | T (X + c) ∈ S} ≤ 0.72 * ν.real Set.univ :=
  (h.measureReal_preimage_le hs hdual (by norm_num) c hS).trans
    (mul_le_mul_of_nonneg_right hyperplane_ratio_le_of_le measureReal_nonneg)

end SteinAndAvoidance

/-- Subspace avoidance for linear maps `X ∈ V ⊗ E` evaluated at `ζ ≠ 0`
([AnthropicLattices2026P02], Lemma 5.6, p. 31, general `ε < 1` form): if `φ : F ≃ₗ[ℝ] (E →ₗ[ℝ] V)`
identifies `F` with linear maps `E → V`, `span ℝ N` contains all maps valued in `W`,
`ρ_{√2 / s}(N* \ {0}) ≤ ε < 1`, `ζ ≠ 0`, and `¬W ≤ S`, then
`ν.real {X | φ (X + c) ζ ∈ S} ≤ (1 + ε) / (√2 (1 - ε)) * ν.real Set.univ`. -/
theorem IsCosetGaussianMixture.measureReal_linearMap_apply_mem_le
    {E F V : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [AddCommGroup V] [Module ℝ V]
    (φ : F ≃ₗ[ℝ] (E →ₗ[ℝ] V)) {N : Submodule ℤ F} [DiscreteTopology N] {s ε : ℝ} (hs : 0 < s)
    {ν : Measure F} [IsFiniteMeasure ν] (h : IsCosetGaussianMixture N s ν)
    {W S : Submodule ℝ V} (hW : ∀ Y, (∀ x, φ Y x ∈ W) → Y ∈ Submodule.span ℝ (N : Set F))
    (hdual : gaussianMass ((Submodule.span ℝ (N : Set F)).restrictScalars ℤ ⊓
      LinearMap.BilinForm.dualSubmodule (innerₗ F) N) (Real.sqrt 2 / s) 0 - 1 ≤ ε)
    (hε : ε < 1) (c : F) {ζ : E} (hζ : ζ ≠ 0) (hS : ¬W ≤ S) :
    ν.real {X | φ (X + c) ζ ∈ S} ≤ (1 + ε) / (Real.sqrt 2 * (1 - ε)) * ν.real Set.univ := by
  refine h.measureReal_preimage_le hs hdual hε c (T := φ.toLinearMap.flip ζ)
    fun hle ↦ hS fun w hw ↦ ?_
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℝ hζ
  let Y := φ.symm (ℓ.smulRight w)
  have hval (x : E) : φ Y x = ℓ x • w := by
    simp only [Y, LinearEquiv.apply_symm_apply, LinearMap.smulRight_apply]
  exact hle ⟨Y, hW Y fun x ↦ hval x ▸ W.smul_mem _ hw, (hval ζ).trans (by rw [hℓ, one_smul])⟩

/-! ### 5. Concrete lower-rank non-vacuity witness on `ℝ²` -/

section Examples

private theorem axisSublattice_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let N : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ {e₀}
    Submodule.span ℝ (N : Set (EuclideanSpace ℝ (Fin 2))) = Submodule.span ℝ {e₀} ∧
      Nonempty (DiscreteTopology N) ∧
      gaussianMass ((Submodule.span ℝ (N : Set (EuclideanSpace ℝ (Fin 2)))).restrictScalars ℤ ⊓
        LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 2))) N)
        (Real.sqrt 2 / 3) 0 - 1 ≤ 0.009 := by
  intro e₀ N
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hN (x : EuclideanSpace ℝ (Fin 2)) : x ∈ N ↔ ∃ k : ℤ, (k : ℝ) • e₀ = x := by
    simp [N, Submodule.mem_span_singleton, Int.cast_smul_eq_zsmul]
  have hspan : Submodule.span ℝ (N : Set (EuclideanSpace ℝ (Fin 2))) = Submodule.span ℝ {e₀} :=
    Submodule.span_span_of_tower ℤ ℝ _
  have hcoord (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Submodule.span ℝ {e₀}) : x 0 • e₀ = x := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [e₀]
  have hinj {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Submodule.span ℝ {e₀})
      (hy : y ∈ Submodule.span ℝ {e₀}) (h : x 0 = y 0) : x = y := by
    rw [← hcoord x hx, ← hcoord y hy, h]
  have hdisc : DiscreteTopology N :=
    DiscreteTopology.of_continuous_injective
      (f := fun z : N ↦ (⟨(z : EuclideanSpace ℝ (Fin 2)) 0, (mem_intLatticeReal_iff _).mpr <| by
        obtain ⟨k, hk⟩ := (hN z).mp z.property
        exact ⟨k, by simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hk⟩⟩ :
          intLatticeReal))
      (by fun_prop)
      fun x y h ↦ Subtype.ext (hinj (hspan ▸ Submodule.subset_span x.property)
        (hspan ▸ Submodule.subset_span y.property) (congrArg Subtype.val h))
  refine ⟨hspan, ⟨hdisc⟩, ?_⟩
  let D1 := (Submodule.span ℝ (N : Set (EuclideanSpace ℝ (Fin 2)))).restrictScalars ℤ ⊓
    LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 2))) N
  let D0 := LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) intLatticeReal
  have _ : DiscreteTopology D0 := discreteTopology_dualSubmodule intLatticeReal
  let g : D1 → D0 := fun w ↦ ⟨(w : EuclideanSpace ℝ (Fin 2)) 0, fun y hy ↦ by
    obtain ⟨k, rfl⟩ := (mem_intLatticeReal_iff y).mp hy
    have hw := w.property.2 ((k : ℝ) • e₀) ((hN _).mpr ⟨k, rfl⟩)
    rw [← hcoord w (hspan ▸ w.property.1)] at hw
    simpa [innerₗ_apply_apply, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, he₀] using hw⟩
  have hg_inj : Function.Injective g := fun x y h ↦ Subtype.ext (hinj (hspan ▸ x.property.1)
    (hspan ▸ y.property.1) (congrArg Subtype.val h))
  have hg_norm (w : D1) : ‖(w : EuclideanSpace ℝ (Fin 2))‖ = ‖(g w : ℝ)‖ := by
    rw [← hcoord w (hspan ▸ w.property.1), norm_smul, he₀, mul_one]
  have hgw (w : D1) : gaussianWeight (Real.sqrt 2 / 3) ((w : EuclideanSpace ℝ (Fin 2)) - 0) =
      gaussianWeight (1 / (3 / Real.sqrt 2)) ((g w : ℝ) - 0) := by
    simp only [sub_zero, gaussianWeight, hg_norm w, one_div_div]
  refine (sub_le_sub_right (Summable.tsum_le_tsum_of_inj g hg_inj
      (fun _ _ ↦ (gaussianWeight_pos _ _).le) (fun w ↦ (hgw w).le)
      (((summable_gaussianWeight D0 (1 / (3 / Real.sqrt 2)) (by positivity) 0).comp_injective
        hg_inj).congr fun w ↦ (hgw w).symm)
      (summable_gaussianWeight D0 _ (by positivity) 0)) 1).trans <|
    gaussianMass_dual_sub_one_le_of_gap intLatticeReal (3 / Real.sqrt 2) (by positivity)
      1 one_pos (fun _ hw ↦ one_le_norm_of_mem_dualSubmodule_intLatticeReal hw) 0.009
      (by norm_num) ?_
  have hexp : Real.exp (-3 * Real.pi * (3 / Real.sqrt 2) ^ 2 * 1 ^ 2 / 4) ≤ (2 ^ 9 : ℝ)⁻¹ :=
    ((Real.exp_le_exp (y := -9)).mpr (by
      rw [div_pow, Real.sq_sqrt two_pos.le]
      linarith [Real.pi_gt_three])).trans <| by
      rw [Real.exp_neg, show (9 : ℝ) = ((9 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) 9)
  rw [Module.finrank_self, pow_one]
  linarith

private example :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let N : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ {e₀}
    ∃ (_ : DiscreteTopology N),
      let ν := (cosetGaussian N 3 (by norm_num) e₁).toMeasure
      IsCosetGaussianMixture N 3 ν ∧
      |∫ g, (⟪e₀, g⟫ * ⟪e₀ + e₁, g⟫ - ⟪e₀, e₀ + e₁⟫ * (3 : ℝ) ^ 2 / (2 * Real.pi)) ∂ν| ≤
        0.009 * 3 * ‖e₀‖ *
          ∫ g, (3 * ‖e₀ + e₁‖ +
            |⟪e₀ + e₁, (Submodule.span ℝ (N : Set (EuclideanSpace ℝ (Fin 2))))ᗮ.starProjection g +
              0⟫|) ∂ν := by
  intro e₀ e₁ N
  obtain ⟨_, ⟨hdisc⟩, hmass⟩ := axisSublattice_witness
  have hmix := isCosetGaussianMixture_cosetGaussian N 3 (by norm_num) e₁
  have hmom := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
    (memLp_id_cosetGaussian N (by norm_num : (0 : ℝ) < 3) e₁)
  exact ⟨hdisc, hmix, by
    simpa only [add_zero] using hmix.abs_integral_inner_mul_inner_sub_le (by norm_num) hmom hmass
      (by norm_num) (Submodule.subset_span (Submodule.subset_span rfl)) (p' := e₀ + e₁) 0⟩

private example :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let N : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ {e₀}
    ∃ (_ : DiscreteTopology N),
      let ν := (cosetGaussian N 3 (by norm_num) e₁).toMeasure
      ν.real {X : EuclideanSpace ℝ (Fin 2) |
          LinearMap.id (R := ℝ) (X + 0) ∈ Submodule.span ℝ ({e₁} : Set _)} ≤
        0.72 * ν.real Set.univ := by
  intro e₀ e₁ N
  obtain ⟨hspan, ⟨hdisc⟩, hmass⟩ := axisSublattice_witness
  refine ⟨hdisc, (isCosetGaussianMixture_cosetGaussian N 3 (by norm_num)
    e₁).measureReal_preimage_le_of_le (by norm_num) hmass 0 (T := LinearMap.id) fun hle ↦ ?_⟩
  rw [Submodule.map_id, hspan] at hle
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hle (Submodule.subset_span rfl))
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hr
  simp [e₁] at h0

end Examples

end Cslib.ForMathlib.ZLattice
