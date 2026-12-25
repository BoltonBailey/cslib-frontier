/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.CoefficientFiber
public import CslibFrontier.Foundations.Probability.Gaussian.Int
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Distributions.Gaussian.Real

import CslibFrontier.Foundations.MeasureTheory.Function.Round
import CslibFrontier.Foundations.MeasureTheory.Group.UnitAddCircle
import CslibFrontier.Foundations.MeasureTheory.Measure.ProdMap
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Mixture
import CslibFrontier.Foundations.Probability.Gaussian.InnerProductTail
import CslibFrontier.Foundations.Probability.Gaussian.MassBounds
import CslibFrontier.Foundations.Probability.Gaussian.Periodization
import CslibFrontier.Foundations.Probability.Gaussian.Projection
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# LWE sample generation from lattice discrete Gaussians

This module provides exact distributional intermediate steps toward #2767 and #1213, after
[Regev2009], Lemma 3.11 and §4: modulo-`q` residue uniformity of basis coordinates of
`D_{L, r, c}`, single-sample continuous torus LWE closeness (`ZLattice.tvDist_regevSample_le`,
after [Regev2009], Lemma 3.11), the exact nearest-integer rounding bridge from `UnitAddCircle`
to `ZMod q` (`ZLattice.closeTo_regevSampleRounded`, after [Regev2009], §4), and `m`-sample
tensorization (`ZLattice.closeTo_regevSampleRounded_pi`).

The theorems here formalize exact distributional bounds for samples drawn from the idealized
discrete Gaussian `D_{L, r}` and continuous scalar Gaussian noise `N(0, α'² / (2π))`. No
discrete-Gaussian sampling algorithm, finite-precision arithmetic, or quantum reduction for #1213
is formalized or claimed here.

## Main definitions

* `ProbabilityTheory.torusGaussian`: the continuous torus Gaussian `Ψ_α` on `UnitAddCircle`,
  defined as the canonical mod-one pushforward of `gaussianReal 0 (α² / (2π))`.
* `ProbabilityTheory.roundMod`, `ProbabilityTheory.roundUnitAddCircle`: nearest-integer rounding
  from `ℝ` and `UnitAddCircle` to `ZMod q`.
* `ProbabilityTheory.roundedGaussian`: the discretized Gaussian `Ψ̄_{q, α}` on `ZMod q`.
* `ProbabilityTheory.torusLWEMeasure`, `ProbabilityTheory.discreteLWESample`: ideal single-sample
  continuous (torus) and rounded (`ZMod q`) LWE distributions.
* `ZLattice.dualSecret`: the modulo-`q` secret vector induced by a dual lattice vector `x₀ ∈ L*`
  and a `ℤ`-basis `b` of `L`.
* `ZLattice.regevSampleMeasure`, `ZLattice.regevSampleRounded`: the single-sample joint
  continuous and rounded distributions produced from `D_{L, r}` and scalar Gaussian noise.

## Main results

* `ZLattice.closeTo_map_coefficientMod_discreteGaussian_uniform`,
  `Cslib.ForMathlib.ZLattice.closeTo_map_intCast_discreteGaussianInt_uniform`, and
  `ZLattice.tvDist_map_coefficientMod_discreteGaussian_le`: above `q * η_ε(L)`, the residue vector
  `coefficientMod L b q v` of `v ~ D_{L, r, c}` (and in 1-D the cast residue
  `(Int.cast : ℤ → ZMod q)` of `discreteGaussianInt`) is within half-L¹ distance
  `ε / (2 * (1 - ε))` (full-L¹ `tvDist ≤ ε / (1 - ε)`) of uniform on `ι → ZMod q` (respectively
  `ZMod q`).
* `ProbabilityTheory.torusGaussian_prod_add`: convolution of two continuous torus Gaussians adds
  their squared width parameters.
* `ProbabilityTheory.roundMod_add_div` and `ProbabilityTheory.roundUnitAddCircle_div_add`:
  exact rounding shift identities on `ℝ` and `UnitAddCircle`.
* `ProbabilityTheory.roundedGaussian_toMeasure_eq_map_torusGaussian`,
  `ProbabilityTheory.map_roundUnitAddCircle_volume`, `ProbabilityTheory.discreteLWESample_apply`,
  `ProbabilityTheory.pmfProd_map_shift_eq_sum`, and
  `ProbabilityTheory.map_roundUnitAddCircle_torusLWEMeasure`: rounding `torusGaussian`, uniform
  `volume`, and `torusLWEMeasure` recovers `roundedGaussian`, uniform `ZMod q`, and
  `discreteLWESample` exactly, and shifted PMF-product measures expand as finite mixtures.
* `ProbabilityTheory.roundedGaussian_eq_toPMF_map_floor`: `roundedGaussian q α` is the integer
  nearest to a continuous Gaussian of width `α q`, modulo `q` (the rounded Gaussian errors of
  [AnthropicLattices2026P04], Definition 1.1(c)).
* `ProbabilityTheory.roundedGaussian_pi_toMeasure_eq_map`: `m` independent rounded Gaussians are
  the coordinatewise rounding of `m` independent continuous Gaussians of width `α q`.
* `ZLattice.div_inner_dualSubmodule_coe_unitAddCircle`: for `v ∈ L` and `x₀ ∈ L*`, `⟪v, x₀⟫ / q`
  modulo `1` depends only on `coefficientMod L b q v` and `dualSecret L b q x₀`.
* `ZLattice.tvDist_regevSample_le` and `ZLattice.tvDist_regevSample_le_of_mul_norm_le`: exact
  distributional intermediate step (after [Regev2009], Lemma 3.11) bounding the continuous torus
  full-L¹ distance on `(ι → ZMod q) × UnitAddCircle` by `6 * ε`.
* `ZLattice.closeTo_regevSampleRounded` and `ZLattice.closeTo_regevSampleRounded_pi`: exact
  distributional intermediate step (after [Regev2009], §4) bounding the rounded `ZMod q`
  single-sample half-L¹ distance (`CloseTo`) by `3 * ε`, and `m`-sample tensorization via
  `Cslib.Probability.PMF.pi`.
* `Cslib.ForMathlib.ZLattice.regevSampleRounded_eq_bind`: bind-form decomposition of
  `ZLattice.regevSampleRounded` over `discreteGaussian L r hr 0`.
* `Cslib.ForMathlib.ProbabilityTheory.gaussianReal_iUnion_unitIco_le`,
  `Cslib.ForMathlib.ZLattice.closeTo_discreteGaussianInt_floor_gaussianReal`, and
  `Cslib.ForMathlib.ZLattice.closeTo_map_roundMod_discreteGaussianInt`: elementary 1-D periodic
  unit-interval Gaussian tail bound (`1 / Δ + 3 / s` for `0 < Δ`), continuous-to-discrete floor
  discretization (`1 / s`), and shifted `roundMod` discretization (`1 / 2 ^ k + 4 / s`).
* `Cslib.ForMathlib.ProbabilityTheory.roundedGaussian_tail_le`,
  `Cslib.ForMathlib.ProbabilityTheory.roundedGaussian_apply_le`,
  `Cslib.ForMathlib.ProbabilityTheory.uniformMatrix_mulVec_add_val_le`,
  `Cslib.ForMathlib.ProbabilityTheory.discreteLWESample_pi_dotProduct_add_val_le`, and
  `Cslib.ForMathlib.ProbabilityTheory.discreteLWESample_wrongSecret_prob_le`: symmetric
  interval-tail and point-mass bounds for `roundedGaussian q β`, uniform-matrix linear-image
  interval bounds modulo prime `q`, and `n`-D / 1-D LWE wrong-secret agreement probability bounds.

## References

* [Regev2009], Lemma 3.11 (continuous torus closeness) and §4 (nearest-integer rounding to
  `ZMod q`). Statistical distance uses the full-L¹ convention (`tvDist`, range `[0, 2]`), while
  `CloseTo` uses the half-L¹ convention (`dist = tvDist / 2`).
* [MicciancioRegev2007], Definition 3.1, p. 10 of the December 27, 2005 author's copy, for
  `ZLattice.smoothingParameter`.
* [AnthropicLattices2026P04], Definition 1.1(c), p. 2, for the rounded Gaussian error law.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module Cslib.Probability
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Cslib.Probability.PMF

/-! ### Part 1: Residue uniformity of `coefficientMod` -/

namespace ZLattice

section ResidueUniformity

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
  [DecidableEq ι] [DiscreteTopology L] [IsZLattice ℝ L] in
private theorem dist_uniformOfFintype_le_of_mem_Icc {α : Type*} [Fintype α] [Nonempty α]
    (μ : PMF α) (m : α → ℝ) (Z M ε : ℝ)
    (hZ : 0 < Z) (hM : 0 < M) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hμ : ∀ a, (μ a).toReal = m a / Z)
    (hm : ∀ a, m a ∈ Set.Icc (M * (1 - ε)) (M * (1 + ε))) :
    dist μ (PMF.uniformOfFintype α) ≤ ε / (2 * (1 - ε)) := by
  let N : ℝ := (Fintype.card α : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_m : ∑ a : α, m a = Z := by
    have h1 := μ.tsum_coe
    rw [tsum_fintype] at h1
    ennreal_to_real at h1
    exact (div_eq_one_iff_eq hZ.ne').mp (by simpa only [hμ, ← Finset.sum_div] using h1)
  let mean : ℝ := Z / N
  have hZ_lb : N * (M * (1 - ε)) ≤ Z := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_m] using
      Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ (hm a).1
  have h0 : ∑ a : α, (m a - mean) = 0 := by
    simp [Finset.sum_sub_distrib, hsum_m, mean, N, mul_div_cancel₀ _ hN.ne']
  have hvar : ∑ a : α, (m a - mean) ^ 2 ≤ N * (M * ε) ^ 2 := by
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
      show (m a - mean) ^ 2 + 2 * (mean - M) * (m a - mean) ≤ (M * ε) ^ 2 by
        nlinarith [(hm a).1, (hm a).2, sq_nonneg (mean - M)]
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
  have habs : ∑ a : α, |m a - mean| ≤ N * M * ε := by
    have hcs : (∑ a : α, |m a - mean|) ^ 2 ≤ N * ∑ a : α, (m a - mean) ^ 2 := by
      simpa only [Finset.card_univ, sq_abs] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a : α ↦ |m a - mean|)
    nlinarith [mul_le_mul_of_nonneg_left hvar hN.le,
      show 0 ≤ ∑ a : α, |m a - mean| by positivity, show 0 ≤ N * M * ε by positivity]
  have hterm (a : α) : |(μ a).toReal - (PMF.uniformOfFintype α a).toReal| = |m a - mean| / Z := by
    rw [hμ a, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      show m a / Z - (Fintype.card α : ℝ)⁻¹ = (m a - mean) / Z by
        dsimp only [mean, N]
        field_simp [hZ.ne', hN.ne'],
      abs_div, abs_of_pos hZ]
  rw [Cslib.Probability.PMF.dist_eq]
  simp_rw [hterm]
  rw [← Finset.sum_div, div_div, div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [mul_pos hN hM]

/-- Exact distributional intermediate step toward #2767 and #1213 (after [Regev2009], Claim 3.8
and Lemma 3.11): above `q * η_ε(L)`, the residue vector of basis coordinates modulo `q` of
`D_{L, r, c}` is within half-L¹ statistical distance `ε / (2 * (1 - ε))` of uniform on
`ι → ZMod q`. -/
theorem closeTo_map_coefficientMod_discreteGaussian_uniform
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q] (r : ℝ) (hr : 0 < r) (c : E)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : (q : ℝ) * smoothingParameter L ε ≤ r) :
    CloseTo ((discreteGaussian L r hr c).map (coefficientMod L b q))
      (PMF.uniformOfFintype (ι → ZMod q))
      (ENNReal.ofReal (ε / (2 * (1 - ε)))) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have _ : DiscreteTopology ↥((q : ℝ) • L) := discreteTopology_smul L (q : ℝ)
  have _ : IsZLattice ℝ ((q : ℝ) • L) := isZLattice_smul L hqpos.ne'
  have hη_smul : smoothingParameter ((q : ℝ) • L) ε ≤ r := by
    rwa [smoothingParameter_smul L hqpos.ne' hε0, abs_of_pos hqpos]
  refine closeTo_of_dist_le_ofReal (dist_uniformOfFintype_le_of_mem_Icc
    ((discreteGaussian L r hr c).map (coefficientMod L b q))
    (fun a ↦ gaussianMass ((q : ℝ) • L) r (c - coefficientLift L b q a))
    (gaussianMass L r c) (r ^ finrank ℝ E / covolume ((q : ℝ) • L)) ε
    (gaussianMass_pos L r hr c) (div_pos (pow_pos hr _) (covolume_pos ((q : ℝ) • L) volume))
    hε0.le hε1
    (fun a ↦ by
      have hm1 := (gaussianMass_pos ((q : ℝ) • L) r hr (c - coefficientLift L b q a)).le
      have hm2 := (gaussianMass_pos L r hr c).le
      rw [map_coefficientMod_discreteGaussian_apply]
      ennreal_to_real)
    (fun a ↦ gaussianMass_mem_Icc_of_smoothingParameter_le ((q : ℝ) • L) r hr ε hε0 hη_smul _))

/-- Full-L¹ form of `closeTo_map_coefficientMod_discreteGaussian_uniform`: above `q * η_ε(L)`,
the residue marginal has full-L¹ total variation distance at most `ε / (1 - ε)` from uniform. -/
theorem tvDist_map_coefficientMod_discreteGaussian_le
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q] (r : ℝ) (hr : 0 < r) (c : E)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : (q : ℝ) * smoothingParameter L ε ≤ r) :
    tvDist (((discreteGaussian L r hr c).map (coefficientMod L b q)).toMeasure)
      (PMF.uniformOfFintype (ι → ZMod q)).toMeasure ≤ ε / (1 - ε) := by
  have h := (closeTo_ofReal_iff_tvDist_le (div_nonneg hε0.le (by linarith))).mp
    (closeTo_map_coefficientMod_discreteGaussian_uniform L b q r hr c ε hε0 hε1 hη)
  rwa [show 2 * (ε / (2 * (1 - ε))) = ε / (1 - ε) by field_simp] at h

end ResidueUniformity

end ZLattice

namespace Cslib.ForMathlib.ZLattice

open _root_.ZLattice

private noncomputable def intLatticeRealBasis : Module.Basis Unit ℤ ↥intLatticeReal :=
  Module.Basis.ofEquivFun
    { toFun := fun v _ => intLatticeRealEquiv.symm v
      invFun := fun f => intLatticeRealEquiv (f ())
      left_inv := intLatticeRealEquiv.apply_symm_apply
      right_inv := fun f => funext fun u =>
        (Subsingleton.elim u ()).symm ▸ intLatticeRealEquiv.symm_apply_apply (f ())
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_zsmul _ _ _ }

/-- One-dimensional specialization of `ZLattice.closeTo_map_coefficientMod_discreteGaussian_uniform`
to `discreteGaussianInt`: above `q * η_ε(ℤ)`, reducing a 1-D integer discrete Gaussian modulo `q`
is within half-L¹ statistical distance `ε / (2 * (1 - ε))` of uniform on `ZMod q`. -/
theorem closeTo_map_intCast_discreteGaussianInt_uniform
    (q : ℕ) [NeZero q] (s : ℝ) (hs : 0 < s) (c : ℝ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : (q : ℝ) * smoothingParameter intLatticeReal ε ≤ s) :
    CloseTo ((discreteGaussianInt s hs c).map (Int.cast : ℤ → ZMod q))
      (PMF.uniformOfFintype (ZMod q))
      (ENNReal.ofReal (ε / (2 * (1 - ε)))) := by
  have hclose := (closeTo_map_coefficientMod_discreteGaussian_uniform
    intLatticeReal intLatticeRealBasis q s hs c ε hε0 hε1 hη).map
    (Equiv.funUnique Unit (ZMod q))
  have hunif : (PMF.uniformOfFintype (Unit → ZMod q)).map (Equiv.funUnique Unit (ZMod q)) =
      PMF.uniformOfFintype (ZMod q) := by
    rw [← PMF.map_id (PMF.uniformOfFintype (ZMod q))]
    relabel_uniform (Equiv.funUnique Unit (ZMod q))
  rw [PMF.map_comp, hunif] at hclose
  have hmap : (discreteGaussian intLatticeReal s hs c).map
      (Equiv.funUnique Unit (ZMod q) ∘ coefficientMod intLatticeReal intLatticeRealBasis q) =
      (discreteGaussianInt s hs c).map (Int.cast : ℤ → ZMod q) := by
    rw [discreteGaussianInt_eq_map, PMF.map_comp]
    rfl
  rwa [hmap] at hclose

end Cslib.ForMathlib.ZLattice

/-! ### Part 2: Continuous torus Gaussian `Ψ_α` and rounded discrete Gaussian `Ψ̄_{q, α}` -/

namespace ProbabilityTheory

/-- The continuous torus Gaussian `Ψ_α` on `UnitAddCircle = ℝ ⧸ ℤ`, defined as the mod-one
pushforward of the centered real Gaussian of width `α` (variance `α² / (2π)`), after
[Regev2009], §2. -/
@[expose] def torusGaussian (α : ℝ) : Measure UnitAddCircle :=
  (gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).map (fun x : ℝ ↦ (x : UnitAddCircle))

instance isProbabilityMeasure_torusGaussian (α : ℝ) :
    IsProbabilityMeasure (torusGaussian α) := by
  unfold torusGaussian
  infer_instance

/-- Convolution of two continuous torus Gaussians adds their squared width parameters: pushing
`(torusGaussian σ₁).prod (torusGaussian σ₂)` forward by addition gives
`torusGaussian √(σ₁² + σ₂²)`. -/
theorem torusGaussian_prod_add (σ₁ σ₂ : ℝ) :
    ((torusGaussian σ₁).prod (torusGaussian σ₂)).map
      (fun p : UnitAddCircle × UnitAddCircle ↦ p.1 + p.2) =
      torusGaussian (Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2)) := by
  let v₁ : ℝ≥0 := (σ₁ ^ 2 / (2 * Real.pi)).toNNReal
  let v₂ : ℝ≥0 := (σ₂ ^ 2 / (2 * Real.pi)).toNNReal
  have hv : v₁ + v₂ = ((Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2)) ^ 2 / (2 * Real.pi)).toNNReal := by
    apply NNReal.coe_injective
    rw [Real.sq_sqrt (by positivity), NNReal.coe_add, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    ring
  rw [torusGaussian, torusGaussian, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),
    show (fun p : UnitAddCircle × UnitAddCircle ↦ p.1 + p.2) ∘
        Prod.map (QuotientAddGroup.mk : ℝ → UnitAddCircle) QuotientAddGroup.mk =
        QuotientAddGroup.mk ∘ fun p : ℝ × ℝ ↦ p.1 + p.2 from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [torusGaussian, Measure.conv, zero_add, hv] using
    congrArg (Measure.map (QuotientAddGroup.mk : ℝ → UnitAddCircle))
      (gaussianReal_conv_gaussianReal (m₁ := 0) (v₁ := v₁) (m₂ := 0) (v₂ := v₂))

/-- Nearest-integer rounding of `q * x` reduced modulo `q`. -/
@[expose] def roundMod (q : ℕ) (x : ℝ) : ZMod q :=
  (round ((q : ℝ) * x) : ZMod q)

/-- Shifting `x` by an integer preserves `roundMod q x`. -/
@[simp] theorem roundMod_add_intCast (q : ℕ) (x : ℝ) (k : ℤ) :
    roundMod q (x + k) = roundMod q x := by
  unfold roundMod
  have hmul : (q : ℝ) * (x + k) = (q : ℝ) * x + (((q : ℤ) * k : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hmul, round_add_intCast]
  simp

/-- Exact rounding shift identity on `ℝ` for multiples of `1 / q`. -/
theorem roundMod_add_div (q : ℕ) [NeZero q] (k : ℤ) (e : ℝ) :
    roundMod q ((k : ℝ) / q + e) = (k : ZMod q) + roundMod q e := by
  rw [roundMod, roundMod, mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q)),
    round_intCast_add, Int.cast_add]

/-- `roundMod q` is measurable from `ℝ` to `ZMod q`. -/
@[fun_prop]
theorem measurable_roundMod (q : ℕ) : Measurable (roundMod q) := by
  unfold roundMod
  fun_prop

/-- Nearest-integer rounding from `UnitAddCircle = ℝ ⧸ ℤ` to `ZMod q`, descending from
`roundMod q` via integer shift invariance. -/
def roundUnitAddCircle (q : ℕ) (u : UnitAddCircle) : ZMod q :=
  Quotient.liftOn' u (roundMod q) fun x y h ↦ by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp h)
    have hy : y = x + (k : ℝ) := by
      have hk' : (k : ℝ) = -x + y := by simpa only [zsmul_eq_mul, mul_one] using hk
      linarith
    rw [hy, roundMod_add_intCast]

/-- On canonical quotient representatives, `roundUnitAddCircle` agrees with `roundMod`. -/
@[simp] theorem roundUnitAddCircle_coe (q : ℕ) (x : ℝ) :
    roundUnitAddCircle q (x : UnitAddCircle) = roundMod q x := by
  unfold roundUnitAddCircle
  rfl

/-- Intrinsic exact rounding shift identity on `UnitAddCircle` for multiples of `1 / q`. -/
theorem roundUnitAddCircle_div_add (q : ℕ) [NeZero q] (k : ℤ) (u : UnitAddCircle) :
    roundUnitAddCircle q ((((k : ℝ) / q : ℝ) : UnitAddCircle) + u) =
      (k : ZMod q) + roundUnitAddCircle q u := by
  induction u using QuotientAddGroup.induction_on with
  | H e =>
    simpa only [← QuotientAddGroup.mk_add, roundUnitAddCircle_coe] using roundMod_add_div q k e

/-- `roundUnitAddCircle q` is measurable from `UnitAddCircle` to `ZMod q`. -/
@[fun_prop]
theorem measurable_roundUnitAddCircle (q : ℕ) : Measurable (roundUnitAddCircle q) := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hfun : roundUnitAddCircle q =
      fun u ↦ roundMod q (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0 u : ℝ) :=
    funext fun u ↦ congrArg (roundUnitAddCircle q)
      ((AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).symm_apply_apply u).symm
  rw [hfun]
  fun_prop

/-- The discretized torus Gaussian `Ψ̄_{q, α}` on `ZMod q` (after [Regev2009], §4), obtained by
pushing forward `gaussianReal 0 (α² / (2π))` by `roundMod q`. -/
def roundedGaussian (q : ℕ) [NeZero q] (α : ℝ) : PMF (ZMod q) :=
  ((gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).map (roundMod q)).toPMF

/-- The measure induced by `roundedGaussian q α` is the `roundMod q` pushforward of
`gaussianReal 0 (α² / (2π))`. -/
theorem roundedGaussian_toMeasure (q : ℕ) [NeZero q] (α : ℝ) :
    (roundedGaussian q α).toMeasure =
      (gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).map (roundMod q) :=
  Measure.toPMF_toMeasure _

/-- Pushing forward `torusGaussian α` by `roundUnitAddCircle q` produces `roundedGaussian q α`. -/
theorem roundedGaussian_toMeasure_eq_map_torusGaussian (q : ℕ) [NeZero q] (α : ℝ) :
    (roundedGaussian q α).toMeasure =
      (torusGaussian α).map (roundUnitAddCircle q) := by
  rw [roundedGaussian_toMeasure, torusGaussian,
    Measure.map_map (measurable_roundUnitAddCircle q) AddCircle.measurable_mk']
  rfl

/-- Exact atom probabilities of `roundedGaussian q α`. -/
theorem roundedGaussian_apply (q : ℕ) [NeZero q] (α : ℝ) (y : ZMod q) :
    roundedGaussian q α y =
      gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal) (roundMod q ⁻¹' {y}) := by
  change ((gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).map (roundMod q)) {y} = _
  rw [Measure.map_apply (measurable_roundMod q) (measurableSet_singleton y)]

/-- `roundedGaussian q α` is the law, modulo `q`, of the integer `⌊x + 1/2⌋` nearest to a
continuous Gaussian `x` of width `α q`, that is, of variance `(α q)² / (2π)`: the rounded Gaussian
error law of decision LWE in [AnthropicLattices2026P04], Definition 1.1(c), p. 2 (`Ψ̄_α` of
[Regev2009], Section 2). -/
theorem roundedGaussian_eq_toPMF_map_floor (q : ℕ) [NeZero q] (α : ℝ) :
    roundedGaussian q α =
      ((gaussianReal 0 (((α * q) ^ 2 / (2 * Real.pi)).toNNReal)).map
        fun x : ℝ => ((⌊x + 1 / 2⌋ : ℤ) : ZMod q)).toPMF := by
  have hround : roundMod q = (fun x : ℝ => ((⌊x + 1 / 2⌋ : ℤ) : ZMod q)) ∘ ((q : ℝ) * ·) :=
    funext fun x => by simp only [roundMod, round_eq, Function.comp_apply]
  have hvar : NNReal.mk ((q : ℝ) ^ 2) (sq_nonneg _) * (α ^ 2 / (2 * Real.pi)).toNNReal =
      ((α * q) ^ 2 / (2 * Real.pi)).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    ring
  apply PMF.toMeasure_injective
  rw [roundedGaussian_toMeasure, Measure.toPMF_toMeasure, hround,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, mul_zero, hvar]

/-- The product of `m` independent rounded Gaussians `roundedGaussian q α` is the coordinatewise
nearest-integer pushforward, modulo `q`, of `m` independent continuous Gaussians of width `α q`. -/
theorem roundedGaussian_pi_toMeasure_eq_map (m q : ℕ) [NeZero q] (α : ℝ) :
    (PMF.pi fun _ : Fin m => roundedGaussian q α).toMeasure =
      (Measure.pi fun _ : Fin m => gaussianReal 0 (((α * q) ^ 2 / (2 * Real.pi)).toNNReal)).map
        fun y i => ((round (y i) : ℤ) : ZMod q) := by
  have hcoord : (roundedGaussian q α).toMeasure =
      (gaussianReal 0 (((α * q) ^ 2 / (2 * Real.pi)).toNNReal)).map
        fun x : ℝ => ((round x : ℤ) : ZMod q) := by
    rw [roundedGaussian_eq_toPMF_map_floor q α, Measure.toPMF_toMeasure]
    simp only [round_eq]
  rw [PMF.toMeasure_pi]
  simp only [hcoord]
  exact (Measure.pi_map_pi fun _ => by fun_prop).symm

/-- Rounding Haar probability measure (`volume`) on `UnitAddCircle` via `roundUnitAddCircle q`
gives the uniform measure on `ZMod q`. -/
theorem map_roundUnitAddCircle_volume (q : ℕ) [NeZero q] :
    (volume : Measure UnitAddCircle).map (roundUnitAddCircle q) =
      (PMF.uniformOfFintype (ZMod q)).toMeasure := by
  have _ := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  have hmeas := measurable_roundUnitAddCircle q
  have hconst (y : ZMod q) :
      (volume : Measure UnitAddCircle) (roundUnitAddCircle q ⁻¹' {y}) =
      (volume : Measure UnitAddCircle) (roundUnitAddCircle q ⁻¹' {0}) := by
    rw [← (measurePreserving_add_left (volume : Measure UnitAddCircle)
      ((((y.val : ℤ) : ℝ) / q : ℝ) : UnitAddCircle)).measure_preimage
        (hmeas (measurableSet_singleton y)).nullMeasurableSet]
    congr 1
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [roundUnitAddCircle_div_add]
    simp
  have hval : (volume : Measure UnitAddCircle) (roundUnitAddCircle q ⁻¹' {0}) = (q : ℝ≥0∞)⁻¹ := by
    have h1 := ((volume : Measure UnitAddCircle).map (roundUnitAddCircle q)).toPMF.tsum_coe
    rw [tsum_fintype] at h1
    rw [← one_div, ENNReal.eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne q))
      (ENNReal.natCast_ne_top q)]
    simpa only [Measure.toPMF_apply, Measure.map_apply hmeas (measurableSet_singleton _), hconst,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] using h1
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton y), hconst y, hval,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    PMF.uniformOfFintype_apply, ZMod.card]

private theorem toMeasure_bind_eq_sum {α β : Type*} [Fintype α] [MeasurableSpace β]
    (p : PMF α) (f : α → PMF β) :
    (p.bind f).toMeasure = ∑ a : α, (p a).toNNReal • (f a).toMeasure := by
  ext s hs
  rw [PMF.toMeasure_bind_apply p f s hs, ← Measure.sum_fintype, Measure.sum_apply _ hs]
  exact tsum_congr fun a ↦ by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal (p.apply_ne_top a)]

/-- Expand a shifted product measure `(p.toMeasure.prod φ).map (a, shift a + t)` as a finite
mixture over `a`. -/
theorem pmfProd_map_shift_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (φ : Measure UnitAddCircle) [SFinite φ]
    (shift : α → UnitAddCircle) :
    (p.toMeasure.prod φ).map (fun x ↦ (x.1, shift x.1 + x.2)) =
      ∑ a : α, (p a).toNNReal • φ.map (fun t ↦ (a, shift a + t)) := by
  have hmp : Measurable (fun x : α × UnitAddCircle ↦ (x.1, shift x.1 + x.2)) := by fun_prop
  conv_lhs => rw [← PMF.bind_pure p]
  rw [toMeasure_bind_eq_sum, ← Measure.sum_fintype, Measure.prod_sum_left, Measure.sum_fintype,
    Measure.map_finset_sum' hmp.aemeasurable]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [PMF.toMeasure_pure, Measure.prod_smul_left, Measure.map_smul _ hmp.aemeasurable,
    Measure.dirac_prod, Measure.map_map hmp (by fun_prop)]
  rfl

/-- Ideal single-sample continuous LWE measure on `(ι → ZMod q) × UnitAddCircle`: draw
`a ~ Uniform(ι → ZMod q)` and `t ~ torusGaussian β` independently, and output
`(a, (∑ i, (a i).val * (s i).val) / q + t)`. -/
@[expose] def torusLWEMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) [NeZero q]
    (s : ι → ZMod q) (β : ℝ) : Measure ((ι → ZMod q) × UnitAddCircle) :=
  ((PMF.uniformOfFintype (ι → ZMod q)).toMeasure.prod (torusGaussian β)).map
    fun p ↦ (p.1, ((((∑ i, (p.1 i).val * (s i).val : ℕ) : ℝ) / q : ℝ) : UnitAddCircle) + p.2)

instance isProbabilityMeasure_torusLWEMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) [NeZero q] (s : ι → ZMod q) (β : ℝ) :
    IsProbabilityMeasure (torusLWEMeasure q s β) := by
  unfold torusLWEMeasure
  infer_instance

/-- Ideal single-sample discrete `ZMod q` LWE distribution: draw `a ~ Uniform(ι → ZMod q)` and
`e ~ χ` independently, and output `(a, (∑ i, a i * s i) + e)`. -/
@[expose] def discreteLWESample {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) [NeZero q]
    (s : ι → ZMod q) (χ : PMF (ZMod q)) : PMF ((ι → ZMod q) × ZMod q) :=
  (PMF.uniformOfFintype (ι → ZMod q)).bind fun a ↦
    χ.map fun e ↦ (a, (∑ i, a i * s i) + e)

/-- Exact atom probabilities of `discreteLWESample`. -/
theorem discreteLWESample_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) [NeZero q]
    (s : ι → ZMod q) (χ : PMF (ZMod q)) (a : ι → ZMod q) (b : ZMod q) :
    discreteLWESample q s χ (a, b) =
      (Fintype.card (ι → ZMod q) : ℝ≥0∞)⁻¹ * χ (b - ∑ i, a i * s i) := by
  simp only [discreteLWESample, PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply,
    Prod.mk.injEq, ← sub_eq_iff_eq_add', and_comm (a := a = _), ite_and, tsum_ite_eq',
    mul_ite, mul_zero]

/-- Rounding the second coordinate of `torusLWEMeasure q s β` recovers
`discreteLWESample q s (roundedGaussian q β)` exactly. -/
theorem map_roundUnitAddCircle_torusLWEMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) [NeZero q] (s : ι → ZMod q) (β : ℝ) :
    (torusLWEMeasure q s β).map (Prod.map id (roundUnitAddCircle q)) =
      (discreteLWESample q s (roundedGaussian q β)).toMeasure := by
  have hdisc_eq : (discreteLWESample q s (roundedGaussian q β)).toMeasure =
      ((PMF.uniformOfFintype (ι → ZMod q)).toMeasure.prod (roundedGaussian q β).toMeasure).map
        (fun p ↦ (p.1, (∑ i, p.1 i * s i) + p.2)) := by
    rw [← Cslib.Probability.PMF.toMeasure_bind_pair, PMF.toMeasure_map _ _ (by fun_prop)]
    congr 1
    simp only [discreteLWESample, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [torusLWEMeasure, Measure.map_map (by fun_prop) (by fun_prop), hdisc_eq,
    roundedGaussian_toMeasure_eq_map_torusGaussian,
    Measure.map_map_prod_right _ _ (by fun_prop) (by fun_prop)]
  congr 1
  funext ⟨a, u⟩
  simp only [Function.comp_def, Prod.map_apply, id_eq]
  congr 1
  have hcast : (((∑ i, (a i).val * (s i).val : ℕ) : ℤ) : ZMod q) = ∑ i, a i * s i := by simp
  simpa only [Int.cast_natCast, hcast] using
    roundUnitAddCircle_div_add q ((∑ i, (a i).val * (s i).val : ℕ) : ℤ) u

-- Boundary and non-vacuity checks for Part 2 (half-integer tie wrap-around, torus shift
-- wrap-around, and exact matching vs mismatching atom probabilities of `discreteLWESample`).
private example : roundMod 7 ((6 : ℝ) / 7 + (1 : ℝ) / 14) = 0 := by
  rw [roundMod]
  have h : ((7 : ℕ) : ℝ) * ((6 : ℝ) / 7 + (1 : ℝ) / 14) = (13 : ℝ) / 2 := by norm_num
  rw [h, round_eq_div]
  have hf : ⌊(2 : ℝ) * ((13 : ℝ) / 2)⌋ = 13 := by norm_num
  rw [hf]
  decide

private example :
    roundUnitAddCircle 7
      ((((5 : ℤ) : ℝ) / ((7 : ℕ) : ℝ) : ℝ) +
        ((((4 : ℤ) : ℝ) / ((7 : ℕ) : ℝ) : ℝ) : UnitAddCircle)) = 2 := by
  rw [roundUnitAddCircle_div_add, roundUnitAddCircle_coe, roundMod]
  have h : ((7 : ℕ) : ℝ) * (((4 : ℤ) : ℝ) / ((7 : ℕ) : ℝ)) = ((4 : ℤ) : ℝ) := by norm_num
  rw [h, round_intCast]
  decide

private example :
    discreteLWESample (ι := Fin 2) 5 ![1, 2] (PMF.pure 1) (![3, 4], 2) = (25 : ℝ≥0∞)⁻¹ ∧
    discreteLWESample (ι := Fin 2) 5 ![1, 2] (PMF.pure 1) (![3, 4], 1) = 0 := by
  rw [discreteLWESample_apply, discreteLWESample_apply]
  have hcard : Fintype.card (Fin 2 → ZMod 5) = 25 := by decide
  have hdot : (∑ i : Fin 2, (![3, 4] : Fin 2 → ZMod 5) i * (![1, 2] : Fin 2 → ZMod 5) i) = 1 := by
    decide
  rw [hcard, hdot]
  constructor
  · have hsub : (2 : ZMod 5) - 1 = 1 := by decide
    rw [hsub, PMF.pure_apply_self, mul_one, Nat.cast_ofNat]
  · have hne : (1 : ZMod 5) - 1 ≠ 1 := by decide
    rw [PMF.pure_apply_of_ne _ _ hne, mul_zero]

end ProbabilityTheory

/-! ### Part 3: Continuous torus and rounded `ZMod q` sample closeness -/

namespace ZLattice

section RegevSampleCloseness

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Fintype ι]

/-- The modulo-`q` secret vector associated to a dual lattice point `x₀ ∈ L*` and a `ℤ`-basis `b`
of `L`: coordinate `i` is the integer inner product `⟪b i, x₀⟫` reduced modulo `q`. -/
@[expose] def dualSecret (L : Submodule ℤ E) (b : Module.Basis ι ℤ L) (q : ℕ)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) : ι → ZMod q :=
  fun i ↦ ((LinearMap.BilinForm.dualSubmodulePairing (innerₗ E) x₀ (b i) : ℤ) : ZMod q)

omit [FiniteDimensional ℝ E] [Fintype ι] in
/-- Coordinatewise evaluation of `dualSecret`. -/
@[simp] theorem dualSecret_apply (L : Submodule ℤ E) (b : Module.Basis ι ℤ L) (q : ℕ)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (i : ι) :
    dualSecret L b q x₀ i =
      ((LinearMap.BilinForm.dualSubmodulePairing (innerₗ E) x₀ (b i) : ℤ) : ZMod q) :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- For `v ∈ L` and `x₀ ∈ L*`, reducing `⟪v, x₀⟫ / q` modulo `1` depends only on the residue
vector `coefficientMod L b q v` and equals `(∑ i, (a i).val * (s i).val) / q (mod 1)`. -/
theorem div_inner_dualSubmodule_coe_unitAddCircle (L : Submodule ℤ E)
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (v : L) :
    ((⟪(v : E), (x₀ : E)⟫ / (q : ℝ) : ℝ) : UnitAddCircle) =
      ((((∑ i, (coefficientMod L b q v i).val * (dualSecret L b q x₀ i).val : ℕ) : ℝ) /
        (q : ℝ) : ℝ) : UnitAddCircle) := by
  let kv : ℤ := LinearMap.BilinForm.dualSubmodulePairing (innerₗ E) x₀ v
  have hkv_real : (kv : ℝ) = ⟪(v : E), (x₀ : E)⟫ := by
    simpa only [kv, eq_intCast, innerₗ_apply_apply, real_inner_comm] using
      LinearMap.BilinForm.dualSubmodulePairing_spec (innerₗ E) x₀ v
  have hkv_sum : kv = ∑ i : ι,
      b.equivFun v i * LinearMap.BilinForm.dualSubmodulePairing (innerₗ E) x₀ (b i) := by
    simpa only [kv, map_sum, LinearMap.map_smul, smul_eq_mul,
      LinearMap.BilinForm.dualSubmoduleToDual_apply_apply] using
      congrArg (LinearMap.BilinForm.dualSubmoduleToDual (innerₗ E) L x₀) (b.sum_equivFun v).symm
  let ka : ℕ := ∑ i : ι, (coefficientMod L b q v i).val * (dualSecret L b q x₀ i).val
  have hmod : ((kv - (ka : ℤ) : ℤ) : ZMod q) = 0 := by
    rw [Int.cast_sub, sub_eq_zero, hkv_sum]
    simp only [ka, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_sum, Nat.cast_mul,
      ZMod.natCast_zmod_val, coefficientMod, dualSecret, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (kv - (ka : ℤ)) q).mp hmod
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-m, ?_⟩
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [← hkv_real, show (kv : ℝ) = (ka : ℝ) + (q : ℝ) * (m : ℝ) by
    exact_mod_cast (by linarith : kv = (ka : ℤ) + (q : ℤ) * m), zsmul_eq_mul, mul_one]
  dsimp only [ka]
  field_simp
  push_cast
  ring

variable [MeasurableSpace E] [BorelSpace E]

/-- Single-sample joint continuous distribution (after [Regev2009], Lemma 3.11): draw
`v ~ D_{L, r}` (centered at `0`) and `e' ~ N(0, α'² / (2π))` independently, and output
`(coefficientMod L b q v, (⟪v, x⟫ / q + e' : UnitAddCircle))`. -/
@[expose] def regevSampleMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) (r α' : ℝ) (hr : 0 < r) (x : E) :
    Measure ((ι → ZMod q) × UnitAddCircle) :=
  ((discreteGaussian L r hr 0).toMeasure.prod
    (gaussianReal 0 ((α' ^ 2 / (2 * Real.pi)).toNNReal))).map
      fun p : L × ℝ ↦
        (coefficientMod L b q p.1, ((⟪(p.1 : E), x⟫ / (q : ℝ) + p.2 : ℝ) : UnitAddCircle))

local instance countable_of_discreteTopology (M : Submodule ℤ E) [DiscreteTopology M] :
    Countable M :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

instance isProbabilityMeasure_regevSampleMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) (r α' : ℝ) (hr : 0 < r) (x : E) :
    IsProbabilityMeasure (regevSampleMeasure L b q r α' hr x) := by
  unfold regevSampleMeasure
  infer_instance

/-- The rounded discrete single-sample LWE distribution on `(ι → ZMod q) × ZMod q` produced from
`D_{L, r}` by rounding the second coordinate of `regevSampleMeasure` via `roundUnitAddCircle q`. -/
def regevSampleRounded (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (r α' : ℝ) (hr : 0 < r) (x : E) : PMF ((ι → ZMod q) × ZMod q) :=
  ((regevSampleMeasure L b q r α' hr x).map (Prod.map id (roundUnitAddCircle q))).toPMF

omit [BorelSpace E] in
/-- The measure induced by `regevSampleRounded` is the rounded pushforward of
`regevSampleMeasure`. -/
theorem regevSampleRounded_toMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (r α' : ℝ) (hr : 0 < r) (x : E) :
    (regevSampleRounded L b q r α' hr x).toMeasure =
      (regevSampleMeasure L b q r α' hr x).map (Prod.map id (roundUnitAddCircle q)) :=
  Measure.toPMF_toMeasure _

/-- Direct real-rounding description of `regevSampleRounded`: draw `v ~ D_{L, r}` and
`e' ~ N(0, α'² / (2π))` independently and output
`(coefficientMod L b q v, roundMod q (⟪v, x⟫ / q + e'))`. -/
theorem regevSampleRounded_toMeasure_eq_map (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (r α' : ℝ) (hr : 0 < r) (x : E) :
    (regevSampleRounded L b q r α' hr x).toMeasure =
      ((discreteGaussian L r hr 0).toMeasure.prod
        (gaussianReal 0 ((α' ^ 2 / (2 * Real.pi)).toNNReal))).map
          fun p : L × ℝ ↦
            (coefficientMod L b q p.1, roundMod q (⟪(p.1 : E), x⟫ / (q : ℝ) + p.2)) := by
  rw [regevSampleRounded_toMeasure, regevSampleMeasure,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

local instance discreteTopology_natCast_smul (L : Submodule ℤ E) [DiscreteTopology L] (q : ℕ) :
    DiscreteTopology ↥((q : ℝ) • L) :=
  DiscreteTopology.of_subset inferInstance (Cslib.ForMathlib.ZLattice.natCast_smul_le L q)

/-- Conditional scalar-plus-noise distribution on `UnitAddCircle` given residue `a`. -/
private def condNoiseMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ)
    (r α' : ℝ) (hr : 0 < r) (e : E) (a : ι → ZMod q) : Measure UnitAddCircle :=
  (Measure.conv
    (((discreteGaussian ((q : ℝ) • L) r hr (-(coefficientLift L b q a : E))).toMeasure.map
      (fun w : ↥((q : ℝ) • L) ↦ (w : E) + (coefficientLift L b q a : E))).map
      (fun y : E ↦ ⟪(q : ℝ)⁻¹ • e, y⟫))
    (gaussianReal 0 ((α' ^ 2 / (2 * Real.pi)).toNNReal))).map (fun t : ℝ ↦ (t : UnitAddCircle))

omit [BorelSpace E] in
private local instance isProbabilityMeasure_condNoiseMeasure
    (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) (r α' : ℝ) (hr : 0 < r) (e : E)
    (a : ι → ZMod q) : IsProbabilityMeasure (condNoiseMeasure L b q r α' hr e a) := by
  unfold condNoiseMeasure
  infer_instance

variable [DecidableEq ι]

private theorem regevSampleMeasure_eq_sum_smul (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q] (r α' : ℝ) (hr : 0 < r)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (e : E) :
    regevSampleMeasure L b q r α' hr ((x₀ : E) + e) =
      ∑ a : ι → ZMod q,
        ((discreteGaussian L r hr 0).map (coefficientMod L b q) a).toNNReal •
          (condNoiseMeasure L b q r α' hr e a).map
            (fun t : UnitAddCircle ↦
              (a, ((((∑ i, (a i).val * (dualSecret L b q x₀ i).val : ℕ) : ℝ) /
                (q : ℝ) : ℝ) : UnitAddCircle) + t)) := by
  let γ := gaussianReal 0 ((α' ^ 2 / (2 * Real.pi)).toNNReal)
  let shift (a : ι → ZMod q) : UnitAddCircle :=
    ((((∑ i, (a i).val * (dualSecret L b q x₀ i).val : ℕ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)
  let Φ : ((ι → ZMod q) × L) × ℝ → (ι → ZMod q) × UnitAddCircle :=
    fun p ↦ (p.1.1, shift p.1.1 + ((⟪(q : ℝ)⁻¹ • e, (p.1.2 : E)⟫ + p.2 : ℝ) : UnitAddCircle))
  have hΦ : Measurable Φ := by fun_prop
  have hfac : regevSampleMeasure L b q r α' hr ((x₀ : E) + e) =
      (((discreteGaussian L r hr 0).map (fun v ↦ (coefficientMod L b q v, v))).toMeasure.prod
        γ).map Φ := by
    rw [regevSampleMeasure, ← PMF.toMeasure_map _ _ (by fun_prop),
      Measure.map_map_prod_left _ _ (by fun_prop) hΦ]
    refine congrArg (Measure.map · _) (funext fun ⟨v, t⟩ ↦ Prod.ext rfl ?_)
    rw [show ⟪(v : E), (x₀ : E) + e⟫ / (q : ℝ) + t =
        ⟪(v : E), (x₀ : E)⟫ / (q : ℝ) + (⟪(q : ℝ)⁻¹ • e, (v : E)⟫ + t) by
      rw [inner_add_right, add_div, add_assoc, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm e _, inv_mul_eq_div],
      QuotientAddGroup.mk_add, div_inner_dualSubmodule_coe_unitAddCircle L b q x₀ v]
  rw [hfac, map_coefficientMod_pair_discreteGaussian L b q r hr 0, toMeasure_bind_eq_sum,
    ← Measure.sum_fintype, Measure.prod_sum_left, Measure.sum_fintype,
    Measure.map_finset_sum' hΦ.aemeasurable]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.prod_smul_left, Measure.map_smul _ hΦ.aemeasurable]
  congr 1
  rw [zero_sub, ← PMF.toMeasure_map _ _ (by fun_prop),
    Measure.map_map_prod_left _ _ (by fun_prop) hΦ, condNoiseMeasure, Measure.conv,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map_prod_left _ _ (by fun_prop) (by fun_prop)]
  rfl

/-- Exact distributional intermediate step toward #2767 and #1213 (after [Regev2009], Lemma 3.11;
continuous torus form, without a discrete-Gaussian sampling algorithm or finite-precision
arithmetic): under `0 < ε` and `q * η_ε(L) ≤ 1 / √(1 / r² + (‖e‖ / (q * α'))²)`, the
single-sample joint distribution
`(coefficientMod L b q v, (⟪v, x₀ + e⟫ / q + e' : UnitAddCircle))` is within full-L¹ distance
`6 * ε` of `torusLWEMeasure q (dualSecret L b q x₀) √((r * ‖e‖ / q)² + α'²)`. -/
theorem tvDist_regevSample_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (r α' : ℝ) (hr : 0 < r) (hα' : 0 < α')
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (e : E)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : (q : ℝ) * smoothingParameter L ε ≤ 1 / Real.sqrt (1 / r ^ 2 + (‖e‖ / (q * α')) ^ 2)) :
    tvDist
      (regevSampleMeasure L b q r α' hr ((x₀ : E) + e))
      (torusLWEMeasure q (dualSecret L b q x₀) (Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2))) ≤
      6 * ε := by
  rcases le_or_gt (1 / 2) ε with hεhalf | hεhalf
  · refine tvDist_le_add.trans ?_
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
    linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have _ : IsZLattice ℝ ((q : ℝ) • L) := isZLattice_smul L hqpos.ne'
  let s := dualSecret L b q x₀
  let β := Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2)
  let p_marg := (discreteGaussian L r hr 0).map (coefficientMod L b q)
  let u_marg := PMF.uniformOfFintype (ι → ZMod q)
  let g (a : ι → ZMod q) : UnitAddCircle → (ι → ZMod q) × UnitAddCircle :=
    fun t ↦ (a, ((((∑ i, (a i).val * (s i).val : ℕ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) + t)
  have hnorm_z : ‖(q : ℝ)⁻¹ • e‖ = ‖e‖ / (q : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hqpos, inv_mul_eq_div]
  have hη_smul : smoothingParameter ((q : ℝ) • L) ε ≤
      1 / Real.sqrt (1 / r ^ 2 + (‖(q : ℝ)⁻¹ • e‖ / α') ^ 2) := by
    simpa only [smoothingParameter_smul L hqpos.ne' hε0, abs_of_pos hqpos, hnorm_z, div_div]
      using hη
  have hη_r : (q : ℝ) * smoothingParameter L ε ≤ r := by
    have hsqrt : 1 / r ≤ Real.sqrt (1 / r ^ 2 + (‖e‖ / (q * α')) ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_le_of_nonneg (by rw [div_pow, one_pow]) (sq_nonneg _))
    exact hη.trans (by simpa only [one_div_one_div] using
      one_div_le_one_div_of_le (one_div_pos.mpr hr) hsqrt)
  have hβ_sq : β ^ 2 = (r * ‖(q : ℝ)⁻¹ • e‖) ^ 2 + α' ^ 2 := by
    rw [Real.sq_sqrt (by positivity), hnorm_z, mul_div_assoc]
  have hcomp (a : ι → ZMod q) :
      tvDist ((condNoiseMeasure L b q r α' hr e a).map (g a)) ((torusGaussian β).map (g a)) ≤
        4 * ε :=
    (Cslib.ForMathlib.MeasureTheory.tvDist_map_le _ _ (by fun_prop)).trans (by
      simpa only [condNoiseMeasure, torusGaussian, hβ_sq] using
        tvDist_map_mod_one_conv_map_inner_discreteGaussian_le_of_smoothingParameter_le
          ((q : ℝ) • L) r α' hr hα' (coefficientLift L b q a : E) ((q : ℝ)⁻¹ • e)
          ε hε0 hεhalf hη_smul)
  change tvDist _ (torusLWEMeasure q s β) ≤ 6 * ε
  rw [regevSampleMeasure_eq_sum_smul L b q r α' hr x₀ e, torusLWEMeasure,
    pmfProd_map_shift_eq_sum (PMF.uniformOfFintype (ι → ZMod q)) (torusGaussian β)
      (fun a ↦ ((((∑ i, (a i).val * (s i).val : ℕ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle))]
  refine (tvDist_finsetSum_smul_le Finset.univ (fun a ↦ (p_marg a).toNNReal)
    (fun a ↦ (u_marg a).toNNReal) (fun a ↦ (condNoiseMeasure L b q r α' hr e a).map (g a))
    (fun a ↦ (torusGaussian β).map (g a))).trans ?_
  rw [Finset.sum_add_distrib]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one,
    ENNReal.coe_toNNReal_eq_toReal]
  have hpart1 : ∑ a : ι → ZMod q, (p_marg a).toReal *
      tvDist ((condNoiseMeasure L b q r α' hr e a).map (g a)) ((torusGaussian β).map (g a)) ≤
      4 * ε := by
    have h1 := p_marg.tsum_coe
    rw [tsum_fintype] at h1
    ennreal_to_real at h1
    exact (Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hcomp a) ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, h1, one_mul])
  have hdtv := Cslib.Probability.PMF.dist_eq_tvDist_toMeasure_div_two p_marg u_marg
  rw [Cslib.Probability.PMF.dist_eq] at hdtv
  have hfrac : ε / (1 - ε) ≤ 2 * ε := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  linarith [tvDist_map_coefficientMod_discreteGaussian_le L b q r hr 0 ε hε0 (by linarith) hη_r]

/-- Exact distributional corollary of `tvDist_regevSample_le` under the simplified smoothing
premises `√2 * q * η_ε(L) ≤ r` and `r * ‖e‖ ≤ q * α'` (including the boundary `α' = 0`, where
`r * ‖e‖ ≤ 0` forces `e = 0`). -/
theorem tvDist_regevSample_le_of_mul_norm_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (r α' : ℝ) (hr : 0 < r)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (e : E)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter L ε ≤ r)
    (hre : r * ‖e‖ ≤ (q : ℝ) * α') :
    tvDist
      (regevSampleMeasure L b q r α' hr ((x₀ : E) + e))
      (torusLWEMeasure q (dualSecret L b q x₀) (Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2))) ≤
      6 * ε := by
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  by_cases hα' : 0 < α'
  · have h0 : (q : ℝ) * smoothingParameter L ε ≤ r / Real.sqrt 2 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    refine tvDist_regevSample_le L b q r α' hr hα' x₀ e ε hε0 (h0.trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm, ← le_div_iff₀ hr,
      Real.sqrt_le_left (by positivity), div_pow (Real.sqrt 2), Real.sq_sqrt two_pos.le]
    have h1 : (‖e‖ / ((q : ℝ) * α')) ^ 2 ≤ (1 / r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ (mul_pos hq hα') hr).mpr (by linarith)) 2
    linarith [show (1 / r) ^ 2 = 1 / r ^ 2 by ring,
      show (2 : ℝ) / r ^ 2 = 1 / r ^ 2 + 1 / r ^ 2 by ring]
  · rcases le_or_gt (1 / 2) ε with hεhalf | hεhalf
    · refine tvDist_le_add.trans ?_
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
      linarith
    have hα'0 : α' = 0 := by nlinarith [mul_nonneg hr.le (norm_nonneg e)]
    subst hα'0
    have he0 : e = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg e])
    subst he0
    let ψ (a : ι → ZMod q) : (ι → ZMod q) × UnitAddCircle :=
      (a, ((((∑ i, (a i).val * (dualSecret L b q x₀ i).val : ℕ) : ℝ) / (q : ℝ) : ℝ) :
        UnitAddCircle))
    have h0var : ((0 : ℝ) ^ 2 / (2 * Real.pi)).toNNReal = 0 := by simp
    have hregev : regevSampleMeasure L b q r 0 hr ((x₀ : E) + 0) =
        ((discreteGaussian L r hr 0).map (coefficientMod L b q)).toMeasure.map ψ := by
      rw [regevSampleMeasure, h0var, gaussianReal_zero_var, Measure.prod_dirac,
        Measure.map_map (by fun_prop) (by fun_prop), ← PMF.toMeasure_map _ _ (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]
      refine congrArg (Measure.map · _) (funext fun v ↦ Prod.ext rfl ?_)
      simpa only [Function.comp_def, add_zero, ψ] using
        div_inner_dualSubmodule_coe_unitAddCircle L b q x₀ v
    have htorus : torusLWEMeasure q (dualSecret L b q x₀)
          (Real.sqrt ((r * ‖(0 : E)‖ / (q : ℝ)) ^ 2 + 0 ^ 2)) =
        (PMF.uniformOfFintype (ι → ZMod q)).toMeasure.map ψ := by
      rw [show Real.sqrt ((r * ‖(0 : E)‖ / (q : ℝ)) ^ 2 + 0 ^ 2) = 0 by simp, torusLWEMeasure,
        torusGaussian, h0var, gaussianReal_zero_var,
        Measure.map_dirac' (by fun_prop), Measure.prod_dirac,
        Measure.map_map (by fun_prop) (by fun_prop)]
      refine congrArg (Measure.map · _) (funext fun a ↦ Prod.ext rfl ?_)
      simp only [Function.comp_def, QuotientAddGroup.mk_zero, add_zero, ψ]
    rw [hregev, htorus]
    have hη_r : (q : ℝ) * smoothingParameter L ε ≤ r := by
      nlinarith [Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ 2 by norm_num),
        mul_nonneg hq.le (smoothingParameter_nonneg L ε)]
    have hfrac : ε / (1 - ε) ≤ 2 * ε := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    linarith [Cslib.ForMathlib.MeasureTheory.tvDist_map_le (f := ψ)
        ((discreteGaussian L r hr 0).map (coefficientMod L b q)).toMeasure
        (PMF.uniformOfFintype (ι → ZMod q)).toMeasure (by fun_prop),
      tvDist_map_coefficientMod_discreteGaussian_le L b q r hr 0 ε hε0 (by linarith) hη_r]

/-- Exact distributional intermediate step toward #2767 and #1213 (after [Regev2009], §4
nearest-integer rounding, without a discrete-Gaussian sampling algorithm or finite-precision
arithmetic): applying `roundUnitAddCircle q` to the second coordinate gives a
`PMF ((ι → ZMod q) × ZMod q)` within half-L¹ statistical distance `3 * ε` of
`discreteLWESample q (dualSecret L b q x₀) (roundedGaussian q √((r * ‖e‖ / q)² + α'²))`. -/
theorem closeTo_regevSampleRounded (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (r α' : ℝ) (hr : 0 < r) (hα' : 0 < α')
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (e : E)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : (q : ℝ) * smoothingParameter L ε ≤ 1 / Real.sqrt (1 / r ^ 2 + (‖e‖ / (q * α')) ^ 2)) :
    CloseTo
      (regevSampleRounded L b q r α' hr ((x₀ : E) + e))
      (discreteLWESample q (dualSecret L b q x₀)
        (roundedGaussian q (Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2))))
      (ENNReal.ofReal (3 * ε)) := by
  rw [closeTo_ofReal_iff_tvDist_le (by positivity), regevSampleRounded_toMeasure,
    ← map_roundUnitAddCircle_torusLWEMeasure]
  exact ((Cslib.ForMathlib.MeasureTheory.tvDist_map_le
    (f := Prod.map id (roundUnitAddCircle q)) _ _ (by fun_prop)).trans
    (tvDist_regevSample_le L b q r α' hr hα' x₀ e ε hε0 hη)).trans_eq (by ring)

/-- Exact distributional `m`-sample tensorization step toward #2767 and #1213: `m` independent
rounded samples from `regevSampleRounded` are within half-L¹ statistical distance `m * (3 * ε)` of
`m` independent ideal discrete `ZMod q` LWE samples. -/
theorem closeTo_regevSampleRounded_pi (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (r α' : ℝ) (hr : 0 < r) (hα' : 0 < α')
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (e : E)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : (q : ℝ) * smoothingParameter L ε ≤ 1 / Real.sqrt (1 / r ^ 2 + (‖e‖ / (q * α')) ^ 2))
    (m : ℕ) :
    CloseTo
      (Cslib.Probability.PMF.pi (fun _ : Fin m ↦
        regevSampleRounded L b q r α' hr ((x₀ : E) + e)))
      (Cslib.Probability.PMF.pi (fun _ : Fin m ↦
        discreteLWESample q (dualSecret L b q x₀)
          (roundedGaussian q (Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2)))))
      (ENNReal.ofReal ((m : ℝ) * (3 * ε))) := by
  refine closeTo_of_dist_le_ofReal <| (Cslib.Probability.PMF.dist_pi_le_sum _ _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := (closeTo_ofReal_iff_dist_le (by positivity)).mp
    (closeTo_regevSampleRounded L b q r α' hr hα' x₀ e ε hε0 hη)
  gcongr

end RegevSampleCloseness

end ZLattice

/-! ### Part 4: Interface lemmas and 1-D discrete-Gaussian discretization -/

namespace Cslib.ForMathlib

namespace ProbabilityTheory

open _root_.ProbabilityTheory

/-- Unfolding `ProbabilityTheory.roundedGaussian` to its underlying `Measure.toPMF` pushforward. -/
theorem roundedGaussian_eq_toPMF (q : ℕ) [NeZero q] (α : ℝ) :
    roundedGaussian q α =
      ((gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).map (roundMod q)).toPMF := by
  rfl

/-- Symmetric interval-tail bound for `ProbabilityTheory.roundedGaussian q β`: the event that a
sample lies strictly outside `[-rad, rad]` modulo `q` (encoded as `2 * rad < (e + rad).val`) has
probability at most `2 * Real.exp (-Real.pi * (rad : ℝ) ^ 2 / (β * (q : ℝ)) ^ 2)`. -/
theorem roundedGaussian_tail_le (q : ℕ) [NeZero q] (rad : ℕ) (β : ℝ) :
    ((roundedGaussian q β).toOuterMeasure
      {e : ZMod q | 2 * rad < (e + (rad : ZMod q)).val}).toReal ≤
      2 * Real.exp (-Real.pi * (rad : ℝ) ^ 2 / (β * (q : ℝ)) ^ 2) := by
  let E : Set (ZMod q) := {e | 2 * rad < (e + (rad : ZMod q)).val}
  by_cases hrad : 2 * rad < q
  · set v : NNReal := ((β * (q : ℝ)) ^ 2 / (2 * Real.pi)).toNNReal
    have hv_eq : (v : ℝ) = (β * (q : ℝ)) ^ 2 / (2 * Real.pi) := Real.coe_toNNReal _ (by positivity)
    let fl : ℝ → ZMod q := fun x => ((⌊x + 1 / 2⌋ : ℤ) : ZMod q)
    have hfl : Measurable fl :=
      (measurable_of_countable (Int.cast : ℤ → ZMod q)).comp
        ((Monotone.measurable fun _ _ h => Int.floor_mono h).comp
          (measurable_id.add measurable_const))
    have hmeas : ((roundedGaussian q β).toOuterMeasure E).toReal =
        (gaussianReal 0 v).real (fl ⁻¹' E) := by
      rw [measureReal_def,
        ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
        roundedGaussian_eq_toPMF_map_floor, Measure.toPMF_toMeasure,
        Measure.map_apply hfl MeasurableSet.of_discrete]
    have hsub : fl ⁻¹' E ⊆ {x : ℝ | (rad : ℝ) ≤ x} ∪ {x : ℝ | (rad : ℝ) ≤ -x} := by
      intro x hx
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hlo : -(rad : ℤ) ≤ ⌊x + 1 / 2⌋ := Int.le_floor.mpr (by push_cast; linarith)
      have hhi : ⌊x + 1 / 2⌋ < (rad : ℤ) + 1 := Int.floor_lt.mpr (by push_cast; linarith)
      have hcast : fl x + (rad : ZMod q) = (((⌊x + 1 / 2⌋ + (rad : ℤ)).toNat : ℕ) : ZMod q) := by
        have hz : ((⌊x + 1 / 2⌋ + (rad : ℤ)).toNat : ℤ) = ⌊x + 1 / 2⌋ + (rad : ℤ) :=
          Int.toNat_of_nonneg (by omega)
        simpa only [fl, Int.cast_natCast, Int.cast_add] using
          (congrArg (Int.cast (R := ZMod q)) hz).symm
      have hval : (fl x + (rad : ZMod q)).val ≤ 2 * rad := by
        rw [hcast, ZMod.val_natCast_of_lt (by omega)]
        omega
      exact (not_lt.mpr hval) hx
    have hsg := hasSubgaussianMGF_id_gaussianReal_zero v
    have hpos := hsg.measure_ge_le (ε := (rad : ℝ)) (Nat.cast_nonneg rad)
    have hneg := hsg.neg.measure_ge_le (ε := (rad : ℝ)) (Nat.cast_nonneg rad)
    have hexp : -(rad : ℝ) ^ 2 / (2 * (v : ℝ)) =
        -Real.pi * (rad : ℝ) ^ 2 / (β * (q : ℝ)) ^ 2 := by
      rw [hv_eq]
      by_cases hβ : β = 0
      · simp [hβ]
      · have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
        field_simp [hβ, hq0]
    rw [hmeas]
    refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans ?_
    refine (add_le_add hpos hneg).trans_eq ?_
    rw [← two_mul, hexp]
  · have hE : {e : ZMod q | 2 * rad < (e + (rad : ZMod q)).val} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun e he =>
        hrad ((he : 2 * rad < (e + (rad : ZMod q)).val).trans (ZMod.val_lt _))
    rw [hE, measure_empty, ENNReal.toReal_zero]
    positivity

open scoped _root_.Matrix in
/-- For any nonzero vector `d : Fin n → ZMod q` modulo prime `q`, shift `w`, and threshold `k`,
the probability that a uniformly random `m × n` matrix `A` satisfies
`((A *ᵥ d) i + w).val ≤ k` for every row `i : Fin m` is at most `(((k + 1 : ℕ) : ℝ) / q) ^ m`. -/
theorem uniformMatrix_mulVec_add_val_le {n m q : ℕ} [Fact q.Prime]
    {d : Fin n → ZMod q} (hd : d ≠ 0) (w : ZMod q) (k : ℕ) :
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).toOuterMeasure
        {A | ∀ i : Fin m, ((A *ᵥ d) i + w).val ≤ k} ≤
      ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) / (q : ℝ)) ^ m) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hd
  let φ := fun a : Fin n → ZMod q => Function.update a j₀ ((∑ j, a j * d j) + w)
  have hφ : Function.Bijective φ := Finite.injective_iff_bijective.mp fun a₁ a₂ h => by
    have hne (j : Fin n) (hj : j ≠ j₀) : a₁ j = a₂ j := by
      simpa [φ, Function.update_of_ne hj] using congrFun h j
    have h0 : (∑ j, a₁ j * d j) + w = (∑ j, a₂ j * d j) + w := by
      simpa [φ] using congrFun h j₀
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at h0
    have heq : ∑ j ∈ Finset.univ.erase j₀, a₁ j * d j =
        ∑ j ∈ Finset.univ.erase j₀, a₂ j * d j :=
      Finset.sum_congr rfl fun j hj => by rw [hne j (Finset.mem_erase.mp hj).1]
    have hsum : a₁ j₀ * d j₀ = a₂ j₀ * d j₀ := by linear_combination h0 - heq
    exact funext fun j => if hj : j = j₀ then hj ▸ mul_right_cancel₀ hj₀ hsum else hne j hj
  have hrow : (PMF.uniformOfFintype (Fin n → ZMod q)).map (fun a => (∑ j, a j * d j) + w) =
      PMF.uniformOfFintype (ZMod q) := by
    have h1 := (congrArg (PMF.map (· j₀))
      (PMF.uniformOfFintype_map_equiv (Equiv.ofBijective φ hφ))).trans
      (by rw [← PMF.pi_uniformOfFintype, PMF.pi_map_eval])
    simpa only [PMF.map_comp, Function.comp_def, Equiv.ofBijective_apply, φ,
      Function.update_self] using h1
  have hmat : (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).map
      (fun A i => (A *ᵥ d) i + w) = PMF.uniformOfFintype (Fin m → ZMod q) := by
    rw [← PMF.uniformOfFintype_map_equiv Matrix.of, PMF.map_comp, ← PMF.pi_uniformOfFintype]
    exact (PMF.pi_map (fun _ : Fin m => PMF.uniformOfFintype (Fin n → ZMod q))
      (fun _ a => (∑ j, a j * d j) + w)).symm.trans
      (by simpa only [hrow] using PMF.pi_uniformOfFintype (ι := Fin m) (α := fun _ => ZMod q))
  let S : Finset (ZMod q) := (Finset.range (k + 1)).image Nat.cast
  have hS : S.card ≤ k + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  refine le_trans (measure_mono (t := (fun A i => (A *ᵥ d) i + w) ⁻¹'
      (Fintype.piFinset fun _ : Fin m => S : Set (Fin m → ZMod q))) fun A hA =>
    Set.mem_preimage.mpr (Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_image.mpr
        ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (hA i)), ZMod.natCast_zmod_val _⟩))) ?_
  rw [← PMF.toOuterMeasure_map_apply, hmat, PMF.toOuterMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, ZMod.card]
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  rw [div_pow, ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv,
    ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_left hS m) zero_le

/-- For any `n`-dimensional LWE secret `s`, error distribution `χ`, nonzero direction
`d : Fin n → ZMod q` modulo prime `q`, shift `w`, and threshold `k`, the probability that all `m`
independent LWE samples simultaneously satisfy `((∑ j, (X i).1 j * d j) + w).val ≤ k` is at most
`(((k + 1 : ℕ) : ℝ) / q) ^ m`. -/
theorem discreteLWESample_pi_dotProduct_add_val_le {n q m : ℕ} [Fact q.Prime]
    (s : Fin n → ZMod q) (χ : PMF (ZMod q)) {d : Fin n → ZMod q} (hd : d ≠ 0)
    (w : ZMod q) (k : ℕ) :
    (PMF.pi fun _ : Fin m => discreteLWESample q s χ).toOuterMeasure
        {X | ∀ i : Fin m, ((∑ j, (X i).1 j * d j) + w).val ≤ k} ≤
      ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) / (q : ℝ)) ^ m) := by
  have h1 : (discreteLWESample q s χ).map Prod.fst = PMF.uniformOfFintype (Fin n → ZMod q) := by
    simp only [discreteLWESample, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact (congrArg _ (funext fun a => PMF.map_const χ a)).trans (PMF.bind_pure _)
  have hmat : (PMF.pi fun _ : Fin m => discreteLWESample q s χ).map
      (fun X => Matrix.of fun i => (X i).1) =
      PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q)) := by
    rw [show (fun X : Fin m → (Fin n → ZMod q) × ZMod q => Matrix.of fun i => (X i).1) =
        Matrix.of ∘ (fun X i => (X i).1) from rfl, ← PMF.map_comp, ← PMF.iid_eq_pi _ m,
      ← PMF.iid_map _ Prod.fst m, h1, PMF.iid_uniformOfFintype,
      PMF.uniformOfFintype_map_equiv Matrix.of]
  have h := uniformMatrix_mulVec_add_val_le (m := m) hd w k
  rw [← hmat, PMF.toOuterMeasure_map_apply] at h
  exact h

/-- For any `1`-D LWE secret `s`, error distribution `χ`, wrong guess `s' ≠ s 0` modulo prime `q`,
shift `w`, and threshold `k`, the probability that all `m` samples simultaneously satisfy
`((X i).1 0 * (s' - s 0) + w).val ≤ k` is at most `(((k + 1 : ℕ) : ℝ) / q) ^ m`. -/
theorem discreteLWESample_wrongSecret_prob_le {q m : ℕ} [Fact q.Prime]
    (s : Fin 1 → ZMod q) (χ : PMF (ZMod q)) {s' : ZMod q} (hne : s' ≠ s 0)
    (w : ZMod q) (k : ℕ) :
    (PMF.pi fun _ : Fin m => discreteLWESample q s χ).toOuterMeasure
        {X | ∀ i : Fin m, ((X i).1 0 * (s' - s 0) + w).val ≤ k} ≤
      ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) / (q : ℝ)) ^ m) := by
  simpa only [Fin.sum_univ_one] using
    discreteLWESample_pi_dotProduct_add_val_le s χ (d := fun _ : Fin 1 => s' - s 0)
      (fun h => hne (sub_eq_zero.mp (congrFun h 0))) w k

end ProbabilityTheory

namespace ZLattice

open _root_.ProbabilityTheory _root_.ZLattice

/-- Bind-form decomposition of `ZLattice.regevSampleRounded`: draw `v ~ D_{L, r}`, then sample the
shifted rounded Gaussian coordinate and pair it with `coefficientMod L b q v`. -/
theorem regevSampleRounded_eq_bind {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q] (r α' : ℝ) (hr : 0 < r) (x : E) :
    regevSampleRounded L b q r α' hr x =
      (discreteGaussian L r hr 0).bind fun v =>
        (((gaussianReal 0 ((α' ^ 2 / (2 * Real.pi)).toNNReal)).map
          fun e : ℝ => roundMod q (⟪(v : E), x⟫ / (q : ℝ) + e)).toPMF).map
          fun y => (coefficientMod L b q v, y) := by
  classical
  set Φ : L × ℝ → (ι → ZMod q) × ZMod q :=
    fun p => (coefficientMod L b q p.1, roundMod q (⟪(p.1 : E), x⟫ / (q : ℝ) + p.2))
  have _ : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have _ : DiscreteMeasurableSpace L := ⟨fun s => (isOpen_discrete s).measurableSet⟩
  have hΦ : Measurable Φ := by fun_prop
  ext p
  rw [← PMF.toMeasure_apply_singleton _ p (measurableSet_singleton p),
    regevSampleRounded_toMeasure_eq_map, Measure.map_apply hΦ (measurableSet_singleton p),
    Measure.prod_apply (hΦ (measurableSet_singleton p)),
    lintegral_countable', PMF.bind_apply]
  refine tsum_congr fun v => ?_
  rw [mul_comm, PMF.toMeasure_apply_singleton _ v (measurableSet_singleton v), PMF.map_apply]
  refine congrArg _ ?_
  by_cases ha : p.1 = coefficientMod L b q v
  · simp only [Prod.ext_iff, ha, true_and, tsum_ite_eq']
    rw [Measure.toPMF_apply, Measure.map_apply (by fun_prop) (measurableSet_singleton p.2)]
    exact congrArg _ (Set.ext fun e => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Φ, Prod.ext_iff, ha, true_and, eq_comm])
  · have hne (y : ZMod q) : p ≠ (coefficientMod L b q v, y) := fun h => ha (congrArg Prod.fst h)
    simp only [hne, ↓reduceIte, tsum_zero]
    rw [show Prod.mk v ⁻¹' (Φ ⁻¹' {p}) = ∅ from Set.ext fun e => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, Φ,
        Prod.ext_iff]
      exact fun h => ha h.1.symm, measure_empty]

end ZLattice

section Discretization

open _root_.ProbabilityTheory _root_.ZLattice

private theorem gaussianPDFReal_eq_inv_mul_gaussianWeight {s : ℝ} (hs : 0 < s) (x : ℝ) :
    gaussianPDFReal 0 ((s ^ 2 / (2 * Real.pi)).toNNReal) x = s⁻¹ * gaussianWeight s x := by
  have hcoe : (((s ^ 2 / (2 * Real.pi)).toNNReal : ℝ≥0) : ℝ) = s ^ 2 / (2 * Real.pi) :=
    Real.coe_toNNReal _ (by positivity)
  have h2pi : 2 * Real.pi * (((s ^ 2 / (2 * Real.pi)).toNNReal : ℝ≥0) : ℝ) = s ^ 2 := by
    rw [hcoe]
    field_simp [Real.pi_ne_zero]
  rw [gaussianPDFReal_def]
  dsimp only
  rw [h2pi, Real.sqrt_sq hs.le, sub_zero, gaussianWeight, Real.norm_eq_abs, sq_abs, hcoe]
  congr 2
  field_simp [Real.pi_ne_zero, hs.ne']

private theorem gaussianWeight_le_of_sq_le {s a b : ℝ} (hab : b ^ 2 ≤ a ^ 2) :
    gaussianWeight s a ≤ gaussianWeight s b := by
  unfold gaussianWeight
  apply Real.exp_le_exp.mpr
  simp only [Real.norm_eq_abs, sq_abs, neg_mul, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab Real.pi_pos.le) (sq_nonneg s)

private theorem gaussianReal_apply_eq_ofReal_integral {s : ℝ} (hs : 0 < s) (S : Set ℝ) :
    gaussianReal 0 ((s ^ 2 / (2 * Real.pi)).toNNReal) S =
      ENNReal.ofReal ((∫ t in S, gaussianWeight s t) / s) := by
  rw [gaussianReal_apply_eq_integral _ (Real.toNNReal_pos.mpr (by positivity)).ne']
  simp_rw [gaussianPDFReal_eq_inv_mul_gaussianWeight hs]
  rw [MeasureTheory.integral_const_mul, inv_mul_eq_div]

private theorem gaussianReal_unitIco_le {s : ℝ} (hs : 0 < s) (a : ℝ) :
    gaussianReal 0 ((s ^ 2 / (2 * Real.pi)).toNNReal) (Set.Ico a (a + 1)) ≤
      ENNReal.ofReal (1 / s) := by
  have h2pi : 2 * Real.pi * (((s ^ 2 / (2 * Real.pi)).toNNReal : ℝ≥0) : ℝ) = s ^ 2 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    field_simp [Real.pi_ne_zero]
  refine (gaussianReal_le_ofReal_mul_volume 0
    (Real.toNNReal_pos.mpr (by positivity)).ne' _).trans ?_
  rw [h2pi, Real.sqrt_sq hs.le, Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one, mul_one,
    one_div]

private theorem gaussianWeight_const_le_integral_Ico {s a b c : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Ico a b, c ≤ gaussianWeight s t) :
    (b - a) * c ≤ ∫ t in Set.Ico a b, gaussianWeight s t := by
  have hint : IntegrableOn (fun t : ℝ => gaussianWeight s t) (Set.Ico a b) volume :=
    (_root_.ProbabilityTheory.continuous_gaussianWeight s).continuousOn.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self
  have hconst : IntegrableOn (fun _ : ℝ => c) (Set.Ico a b) volume :=
    integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  calc
    (b - a) * c = ∫ _ in Set.Ico a b, c := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    _ ≤ ∫ t in Set.Ico a b, gaussianWeight s t :=
      MeasureTheory.setIntegral_mono_on hconst hint measurableSet_Ico h

private theorem gaussianReal_unitIcc_le_div_mul_Ico {s a b c Δ : ℝ} (hs : 0 < s) (hΔ : 0 < Δ)
    (hupper : ∀ t ∈ Set.Icc a (a + 1), gaussianWeight s t ≤ gaussianWeight s c)
    (hlower : ∀ t ∈ Set.Ico b (b + Δ), gaussianWeight s c ≤ gaussianWeight s t) :
    gaussianReal 0 ((s ^ 2 / (2 * Real.pi)).toNNReal) (Set.Icc a (a + 1)) ≤
      ENNReal.ofReal (1 / Δ) *
        gaussianReal 0 ((s ^ 2 / (2 * Real.pi)).toNNReal) (Set.Ico b (b + Δ)) := by
  have hu : ∫ t in Set.Icc a (a + 1), gaussianWeight s t ≤ gaussianWeight s c := by
    have hint : IntegrableOn (fun t : ℝ => gaussianWeight s t) (Set.Icc a (a + 1)) volume :=
      (_root_.ProbabilityTheory.continuous_gaussianWeight s).continuousOn.integrableOn_Icc
    have hconst : IntegrableOn (fun _ : ℝ => gaussianWeight s c) (Set.Icc a (a + 1)) volume :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    refine (MeasureTheory.setIntegral_mono_on hint hconst measurableSet_Icc hupper).trans_eq ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      add_sub_cancel_left, ENNReal.toReal_ofReal zero_le_one, one_mul]
  have hl : Δ * gaussianWeight s c ≤ ∫ t in Set.Ico b (b + Δ), gaussianWeight s t := by
    simpa only [add_sub_cancel_left] using
      gaussianWeight_const_le_integral_Ico (by linarith : b ≤ b + Δ) hlower
  rw [gaussianReal_apply_eq_ofReal_integral hs, gaussianReal_apply_eq_ofReal_integral hs,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hu hs.le).trans ?_)
  rw [one_div_mul_eq_div, div_div, mul_comm s Δ, ← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hΔ).mpr (by linarith only [hl])) hs.le

private theorem gaussianReal_iUnion_nonneg_unitIcc_le {s a Δ : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hΔ : 0 < Δ) :
    gaussianReal 0 ((s ^ 2 / (2 * Real.pi)).toNNReal)
        (⋃ m : ℕ, Set.Icc (a + ((m + 1 : ℕ) : ℝ) * Δ) (a + ((m + 1 : ℕ) : ℝ) * Δ + 1)) ≤
      ENNReal.ofReal (1 / (2 * Δ)) := by
  set v : ℝ≥0 := (s ^ 2 / (2 * Real.pi)).toNNReal
  set γ : Measure ℝ := gaussianReal 0 v
  have hstep (m : ℕ) :
      γ (Set.Icc (a + ((m + 1 : ℕ) : ℝ) * Δ) (a + ((m + 1 : ℕ) : ℝ) * Δ + 1)) ≤
        ENNReal.ofReal (1 / Δ) *
          γ (Set.Ico (a + (m : ℝ) * Δ) (a + (m : ℝ) * Δ + Δ)) := by
    have hadd : a + (m : ℝ) * Δ + Δ = a + ((m + 1 : ℕ) : ℝ) * Δ := by
      push_cast
      ring
    have hx : 0 ≤ a + (m : ℝ) * Δ := by positivity
    exact gaussianReal_unitIcc_le_div_mul_Ico hs hΔ (c := a + ((m + 1 : ℕ) : ℝ) * Δ)
      (fun t ht => gaussianWeight_le_of_sq_le (by nlinarith only [ht.1, hx, hΔ, hadd]))
      (fun t ht => gaussianWeight_le_of_sq_le (by nlinarith only [ht.1, ht.2, hx, hΔ, hadd]))
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ =>
      Set.Ico (a + (m : ℝ) * Δ) (a + (m : ℝ) * Δ + Δ)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (by omega)).symm
    exact Set.disjoint_left.mpr fun t hti htj => by
      have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      nlinarith only [hti.2, htj.1, hle, hΔ]
  have hhalf : γ (Set.Ici 0) ≤ ENNReal.ofReal (1 / 2) := by
    have h0 : γ ({0} : Set ℝ) = 0 := le_antisymm
      ((gaussianReal_le_ofReal_mul_volume 0 (Real.toNNReal_pos.mpr (by positivity)).ne' _).trans_eq
        (by rw [Real.volume_singleton, mul_zero])) zero_le
    have hle : γ (Set.Ici 0) ≤ γ (Set.Iio 0) := by
      have hpre : Set.Ici (0 : ℝ) = (fun t : ℝ => -t) ⁻¹' Set.Iic 0 := by
        ext t
        simp
      rw [hpre, ← Measure.map_apply measurable_neg measurableSet_Iic, gaussianReal_zero_map_neg v]
      exact ((measure_mono fun t ht => lt_or_eq_of_le ht).trans
        (measure_union_le (Set.Iio 0) {0})).trans_eq (by rw [h0, add_zero])
    have h2 : γ (Set.Ici 0) * 2 ≤ 1 := by
      rw [mul_two]
      refine (add_le_add hle le_rfl).trans ?_
      rw [← measure_union (Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2 h1) measurableSet_Ici]
      exact prob_le_one
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    exact (ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mpr h2
  calc
    γ (⋃ m : ℕ, Set.Icc (a + ((m + 1 : ℕ) : ℝ) * Δ) (a + ((m + 1 : ℕ) : ℝ) * Δ + 1))
      ≤ ∑' m : ℕ, γ (Set.Icc (a + ((m + 1 : ℕ) : ℝ) * Δ) (a + ((m + 1 : ℕ) : ℝ) * Δ + 1)) :=
        measure_iUnion_le _
    _ ≤ ENNReal.ofReal (1 / Δ) *
          ∑' m : ℕ, γ (Set.Ico (a + (m : ℝ) * Δ) (a + (m : ℝ) * Δ + Δ)) :=
        (tsum_le_tsum hstep).trans_eq ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (1 / Δ) *
          γ (⋃ m : ℕ, Set.Ico (a + (m : ℝ) * Δ) (a + (m : ℝ) * Δ + Δ)) := by
        rw [measure_iUnion hdisj fun _ => measurableSet_Ico]
    _ ≤ ENNReal.ofReal (1 / Δ) * γ (Set.Ici 0) := by
        gcongr
        exact Set.iUnion_subset fun m t ht =>
          le_trans (by positivity : (0 : ℝ) ≤ a + (m : ℝ) * Δ) ht.1
    _ ≤ ENNReal.ofReal (1 / (2 * Δ)) := by
        refine (mul_le_mul_of_nonneg_left hhalf zero_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

private theorem roundMod_floor_ne_subset_iUnion (q : ℕ) [NeZero q] (k : ℕ) (μ : ℝ) :
    {t : ℝ | roundMod q (μ + ((Int.floor t : ℤ) : ℝ) / ((q * 2 ^ k : ℕ) : ℝ)) ≠
        roundMod q (μ + t / ((q * 2 ^ k : ℕ) : ℝ))} ⊆
      ⋃ j : ℤ, Set.Ico (((2 : ℝ) ^ k) * (-(q : ℝ) * μ - 1 / 2) + (j : ℝ) * (2 : ℝ) ^ k)
        (((2 : ℝ) ^ k) * (-(q : ℝ) * μ - 1 / 2) + (j : ℝ) * (2 : ℝ) ^ k + 1) := by
  intro t ht
  have hΔ : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul (x : ℝ) :
      (q : ℝ) * (μ + x / ((q * 2 ^ k : ℕ) : ℝ)) = (q : ℝ) * μ + x / (2 : ℝ) ^ k := by
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne q), hΔ.ne']
  set j : ℤ := ⌊(q : ℝ) * μ + t / (2 : ℝ) ^ k + 1 / 2⌋
  have hlt_j : (q : ℝ) * μ + ((Int.floor t : ℤ) : ℝ) / (2 : ℝ) ^ k + 1 / 2 < (j : ℝ) :=
    Int.floor_lt.mp <| lt_of_le_of_ne (Int.floor_mono (by gcongr; exact Int.floor_le t))
      fun h => ht (by simp only [roundMod, hmul, round_eq, h, j])
  exact Set.mem_iUnion.mpr ⟨j,
    by linarith only [(le_div_iff₀ hΔ).mp (by linarith only [Int.floor_le ((q : ℝ) * μ +
        t / (2 : ℝ) ^ k + 1 / 2)] : (j : ℝ) - (q : ℝ) * μ - 1 / 2 ≤ t / (2 : ℝ) ^ k)],
    by linarith only [(div_lt_iff₀ hΔ).mp (by linarith only [hlt_j] :
        ((Int.floor t : ℤ) : ℝ) / (2 : ℝ) ^ k < (j : ℝ) - (q : ℝ) * μ - 1 / 2),
      Int.sub_one_lt_floor t]⟩

namespace ProbabilityTheory

/-- Periodic unit-interval tail bound for a centered 1-D Gaussian: for every width `s > 0`,
offset `b : ℝ`, and period `Δ > 0`, the `N(0, s² / (2π))`-mass of
`⋃ j : ℤ, [b + j * Δ, b + j * Δ + 1)` is at most `1 / Δ + 3 / s`. -/
theorem gaussianReal_iUnion_unitIco_le {s b Δ : ℝ} (hs : 0 < s) (hΔ : 0 < Δ) :
    gaussianReal 0 ((s ^ 2 / (2 * Real.pi)).toNNReal)
        (⋃ j : ℤ, Set.Ico (b + (j : ℝ) * Δ) (b + (j : ℝ) * Δ + 1)) ≤
      ENNReal.ofReal (1 / Δ + 3 / s) := by
  rcases lt_or_ge Δ 1 with hΔ1 | hΔ1
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr <| by
      linarith only [(one_lt_div hΔ).mpr hΔ1, show (0 : ℝ) < 3 / s by positivity])
  set γ : Measure ℝ := gaussianReal 0 ((s ^ 2 / (2 * Real.pi)).toNNReal)
  set j₀ : ℤ := Int.floor (-b / Δ)
  set b' : ℝ := b + (j₀ : ℝ) * Δ
  have hb'_le : b' ≤ 0 := by linarith only [(le_div_iff₀ hΔ).mp (Int.floor_le (-b / Δ))]
  have hb'_ge : 0 ≤ b' + Δ := by
    linarith only [(div_lt_iff₀ hΔ).mp (Int.lt_floor_add_one (-b / Δ))]
  set mid : Finset ℤ := {-1, 0, 1}
  set Spos : Set ℝ := ⋃ m : ℕ, Set.Icc ((b' + Δ) + ((m + 1 : ℕ) : ℝ) * Δ)
    ((b' + Δ) + ((m + 1 : ℕ) : ℝ) * Δ + 1)
  set Sneg : Set ℝ := (fun t : ℝ => -t) ⁻¹'
    (⋃ m : ℕ, Set.Icc ((-b' + Δ - 1) + ((m + 1 : ℕ) : ℝ) * Δ)
      ((-b' + Δ - 1) + ((m + 1 : ℕ) : ℝ) * Δ + 1))
  have hcover : (⋃ j : ℤ, Set.Ico (b + (j : ℝ) * Δ) (b + (j : ℝ) * Δ + 1)) ⊆
      (⋃ k ∈ mid, Set.Ico (b' + (k : ℝ) * Δ) (b' + (k : ℝ) * Δ + 1)) ∪ (Spos ∪ Sneg) :=
    Set.iUnion_subset fun j t ht => by
      have hshift : b + (j : ℝ) * Δ = b' + ((j - j₀ : ℤ) : ℝ) * Δ := by
        rw [Int.cast_sub]
        dsimp only [b']
        ring
      rw [hshift] at ht
      rcases hk : j - j₀ with (_ | _ | m) | (_ | m)
      · exact Or.inl (Set.mem_biUnion (by decide : (0 : ℤ) ∈ mid) (by simpa [hk] using ht))
      · exact Or.inl (Set.mem_biUnion (by decide : (1 : ℤ) ∈ mid) (by simpa [hk] using ht))
      · have heq : b' + ((Int.ofNat (m + 1 + 1) : ℤ) : ℝ) * Δ =
            (b' + Δ) + ((m + 1 : ℕ) : ℝ) * Δ := by
          push_cast [Int.ofNat_eq_natCast]
          ring
        rw [hk] at ht
        exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨m, by linarith only [ht.1, heq],
          by linarith only [ht.2, heq]⟩))
      · exact Or.inl (Set.mem_biUnion (by decide : (-1 : ℤ) ∈ mid) (by simpa [hk] using ht))
      · have heq : b' + ((Int.negSucc (m + 1) : ℤ) : ℝ) * Δ =
            -((-b' + Δ - 1) + ((m + 1 : ℕ) : ℝ) * Δ + 1) := by
          simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
          ring
        rw [hk] at ht
        exact Or.inr (Or.inr (Set.mem_preimage.mpr (Set.mem_iUnion.mpr ⟨m,
          by linarith only [ht.2, heq], by linarith only [ht.1, heq]⟩)))
  have hmid : γ (⋃ k ∈ mid, Set.Ico (b' + (k : ℝ) * Δ) (b' + (k : ℝ) * Δ + 1)) ≤
      ENNReal.ofReal (3 / s) :=
    ((measure_biUnion_finset_le mid _).trans
      (Finset.sum_le_sum fun _ _ => gaussianReal_unitIco_le hs _)).trans_eq <| by
        rw [Finset.sum_const, show mid.card = 3 by decide, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_ofNat, mul_one_div]
  have hneg : γ Sneg ≤ ENNReal.ofReal (1 / (2 * Δ)) := by
    rw [← Measure.map_apply measurable_neg (MeasurableSet.iUnion fun _ => measurableSet_Icc),
      gaussianReal_zero_map_neg]
    exact gaussianReal_iUnion_nonneg_unitIcc_le hs (by linarith only [hb'_le, hΔ1]) hΔ
  exact ((measure_mono hcover).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le Spos Sneg)))).trans <|
      (add_le_add hmid (add_le_add (gaussianReal_iUnion_nonneg_unitIcc_le hs hb'_ge hΔ)
        hneg)).trans_eq <| by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

/-- Point-mass upper bound for `ProbabilityTheory.roundedGaussian q β`: for any width `β > 0`
and residue `z : ZMod q`, the probability of sampling `z` is at most `1 / q + 3 / (β * q)`. -/
theorem roundedGaussian_apply_le {q : ℕ} [NeZero q] {β : ℝ} (hβ : 0 < β) (z : ZMod q) :
    roundedGaussian q β z ≤ ENNReal.ofReal (1 / (q : ℝ) + 3 / (β * (q : ℝ))) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let fl : ℝ → ZMod q := fun x => ((⌊x + 1 / 2⌋ : ℤ) : ZMod q)
  have hfl : Measurable fl := (measurable_of_countable (Int.cast : ℤ → ZMod q)).comp
    ((Monotone.measurable fun _ _ h => Int.floor_mono h).comp (measurable_id.add measurable_const))
  have hsub : fl ⁻¹' {z} ⊆ ⋃ j : ℤ, Set.Ico (((z.val : ℝ) - 1 / 2) + (j : ℝ) * (q : ℝ))
      (((z.val : ℝ) - 1 / 2) + (j : ℝ) * (q : ℝ) + 1) := by
    intro x hx
    have hmod : ((z.val : ℤ) : ZMod q) = ((⌊x + 1 / 2⌋ : ℤ) : ZMod q) := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, fl, Int.cast_natCast,
        ZMod.natCast_zmod_val] using hx.symm
    obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (z.val : ℤ) ⌊x + 1 / 2⌋ q).mp hmod
    have hjR : (⌊x + 1 / 2⌋ : ℝ) = (z.val : ℝ) + (j : ℝ) * (q : ℝ) := by
      exact_mod_cast (by linarith : ⌊x + 1 / 2⌋ = (z.val : ℤ) + j * (q : ℤ))
    exact Set.mem_iUnion.mpr ⟨j, by linarith [Int.floor_le (x + 1 / 2)],
      by linarith [Int.lt_floor_add_one (x + 1 / 2)]⟩
  rw [roundedGaussian_eq_toPMF_map_floor, Measure.toPMF_apply,
    Measure.map_apply hfl (measurableSet_singleton z)]
  exact (measure_mono hsub).trans (gaussianReal_iUnion_unitIco_le (mul_pos hβ hq0) hq0)

end ProbabilityTheory

namespace ZLattice

/-- Elementary 1-D discretization bound: for any width `s > 0`, `discreteGaussianInt s hs 0` is
within half-L¹ statistical distance `1 / s` of the floor pushforward of `N(0, s² / (2π))`. -/
theorem closeTo_discreteGaussianInt_floor_gaussianReal (s : ℝ) (hs : 0 < s) :
    CloseTo (discreteGaussianInt s hs 0)
      (((gaussianReal 0 ((s ^ 2 / (2 * Real.pi)).toNNReal)).map Int.floor).toPMF)
      (ENNReal.ofReal (1 / s)) := by
  set v : ℝ≥0 := (s ^ 2 / (2 * Real.pi)).toNNReal
  set d : ℤ → ℝ≥0∞ := fun k =>
    discreteGaussianInt s hs 0 k - ((gaussianReal 0 v).map Int.floor).toPMF k
  have hsZ : s ≤ gaussianMass intLatticeReal s 0 := by
    simpa only [Module.finrank_self, pow_one, covolume_intLatticeReal, div_one] using
      div_covolume_le_gaussianMass_zero intLatticeReal s hs
  have hsub (k : ℤ) : d k ≤ ENNReal.ofReal ((gaussianWeight s (k : ℝ) -
      ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), gaussianWeight s t) / s) := by
    have hpre : Int.floor ⁻¹' ({k} : Set ℤ) = Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext t
      simp
    dsimp only [d]
    rw [discreteGaussianInt_apply, sub_zero,
      ← ENNReal.ofReal_div_of_pos (hs.trans_le hsZ), Measure.toPMF_apply,
      Measure.map_apply Int.measurable_floor (measurableSet_singleton k), hpre,
      gaussianReal_apply_eq_ofReal_integral hs, ← ENNReal.ofReal_sub _ (div_nonneg
        (MeasureTheory.setIntegral_nonneg measurableSet_Ico
          fun t _ => (gaussianWeight_pos s t).le) hs.le), sub_div]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right
      (div_le_div_of_nonneg_left (gaussianWeight_pos s _).le hs hsZ) _)
  have hterm_neg {k : ℤ} (hk : k < 0) : d k = 0 := by
    have hk1 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : k + 1 ≤ 0)
    have hI : gaussianWeight s (k : ℝ) ≤
        ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), gaussianWeight s t := by
      simpa only [add_sub_cancel_left, one_mul] using
        gaussianWeight_const_le_integral_Ico (s := s) (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
          fun t ht => gaussianWeight_le_of_sq_le (by nlinarith only [ht.1, ht.2, hk1])
    exact le_antisymm ((hsub k).trans (le_of_eq (ENNReal.ofReal_eq_zero.mpr
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hI) hs.le)))) zero_le
  have hterm_nat (m : ℕ) : d (m : ℤ) ≤
      ENNReal.ofReal ((gaussianWeight s (m : ℝ) - gaussianWeight s ((m + 1 : ℕ) : ℝ)) / s) := by
    have hI : gaussianWeight s ((m + 1 : ℕ) : ℝ) ≤
        ∫ t in Set.Ico (m : ℝ) ((m : ℝ) + 1), gaussianWeight s t := by
      simpa only [add_sub_cancel_left, one_mul] using
        gaussianWeight_const_le_integral_Ico (s := s) (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
          fun t ht => gaussianWeight_le_of_sq_le
            (by nlinarith only [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) m, Nat.cast_succ (R := ℝ) m])
    exact (hsub (m : ℤ)).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (by simp only [Int.cast_natCast]; linarith only [hI]) hs.le))
  rw [closeTo_iff_tsum_tsub_le, show (∑' k : ℤ, d k) = ∑' m : ℕ, d (m : ℤ) from
      tsum_eq_tsum_of_ne_zero_bij (fun m => (m.val : ℤ))
        (fun _ _ h => Subtype.ext (Nat.cast_injective (show (_ : ℤ) = _ from h)))
        (fun k hk => (le_or_gt 0 k).elim
          (fun h0 => ⟨⟨k.toNat, by
              simpa only [Function.mem_support, Int.toNat_of_nonneg h0] using hk⟩,
            Int.toNat_of_nonneg h0⟩)
          (fun hneg => absurd (hterm_neg hneg) hk))
        (fun _ => rfl)]
  refine (tsum_le_tsum hterm_nat).trans <|
    ENNReal.tsum_eq_iSup_nat.trans_le (iSup_le fun N => ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => div_nonneg (sub_nonneg.mpr <|
      gaussianWeight_le_of_sq_le
        (by nlinarith only [Nat.cast_nonneg (α := ℝ) m, Nat.cast_succ (R := ℝ) m])) hs.le,
    ← Finset.sum_div, Finset.sum_range_sub' (fun m : ℕ => gaussianWeight s (m : ℝ)) N]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (by linarith only [show gaussianWeight s ((0 : ℕ) : ℝ) = 1 by simp [gaussianWeight],
      gaussianWeight_pos s (N : ℝ)]) hs.le)

/-- Discretization of a shifted continuous rounded Gaussian onto the fine grid `M = q * 2 ^ k`:
with `s = M * α'`, pushing `discreteGaussianInt s hs 0` through `y ↦ roundMod q (μ + y / M)` is
within half-L¹ statistical distance `1 / 2 ^ k + 4 / s` of the continuous shifted rounded Gaussian
`((gaussianReal 0 ((α' ^ 2 / (2 * Real.pi)).toNNReal)).map (fun e => roundMod q (μ + e))).toPMF`. -/
theorem closeTo_map_roundMod_discreteGaussianInt (q : ℕ) [NeZero q] (k : ℕ) (α' : ℝ) (hα' : 0 < α')
    (μ : ℝ) :
    let M : ℕ := q * 2 ^ k
    let s : ℝ := (M : ℝ) * α'
    have hs : 0 < s := mul_pos (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos q) (by positivity))) hα'
    CloseTo
      ((discreteGaussianInt s hs 0).map fun y : ℤ => roundMod q (μ + (y : ℝ) / (M : ℝ)))
      (((gaussianReal 0 ((α' ^ 2 / (2 * Real.pi)).toNNReal)).map
        fun e : ℝ => roundMod q (μ + e)).toPMF)
      (ENNReal.ofReal (1 / (2 : ℝ) ^ k + 4 / s)) := by
  intro M s hs
  set v : ℝ≥0 := (α' ^ 2 / (2 * Real.pi)).toNNReal
  set vs : ℝ≥0 := (s ^ 2 / (2 * Real.pi)).toNNReal
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos q) (by positivity))
  set f₁ : ℝ → ZMod q := fun t => roundMod q (μ + ((Int.floor t : ℤ) : ℝ) / (M : ℝ))
  set f₂ : ℝ → ZMod q := fun t => roundMod q (μ + t / (M : ℝ))
  have hf₁ : Measurable f₁ := (measurable_roundMod q).comp
    (measurable_const.add ((measurable_from_top.comp Int.measurable_floor).div_const (M : ℝ)))
  have hfloor : (((gaussianReal 0 vs).map Int.floor).toPMF).map
      (fun y : ℤ => roundMod q (μ + (y : ℝ) / (M : ℝ))) = ((gaussianReal 0 vs).map f₁).toPMF :=
    PMF.toMeasure_injective <| by
      rw [← PMF.toMeasure_map _ _ measurable_from_top, Measure.toPMF_toMeasure,
        Measure.toPMF_toMeasure, Measure.map_map measurable_from_top Int.measurable_floor]
      rfl
  have hscale : ((gaussianReal 0 vs).map f₂).toPMF =
      ((gaussianReal 0 v).map fun e : ℝ => roundMod q (μ + e)).toPMF :=
    PMF.toMeasure_injective <| by
      have hvar : NNReal.mk (((M : ℝ)⁻¹) ^ 2) (sq_nonneg _) * vs = v := NNReal.coe_injective <| by
        rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity),
          Real.coe_toNNReal _ (by positivity)]
        dsimp only [s]
        field_simp [hM.ne', Real.pi_ne_zero]
      have hgm : (gaussianReal 0 vs).map (fun t : ℝ => t / (M : ℝ)) = gaussianReal 0 v := by
        simpa only [div_eq_inv_mul, mul_zero, hvar] using
          gaussianReal_map_const_mul (μ := 0) (v := vs) ((M : ℝ)⁻¹)
      rw [Measure.toPMF_toMeasure, Measure.toPMF_toMeasure, ← hgm,
        Measure.map_map (f := fun t : ℝ => t / (M : ℝ))
          (g := fun e : ℝ => roundMod q (μ + e)) (by fun_prop) (by fun_prop)]
      rfl
  have hstep2 : CloseTo (((gaussianReal 0 vs).map f₁).toPMF) (((gaussianReal 0 vs).map f₂).toPMF)
      (ENNReal.ofReal (1 / (2 : ℝ) ^ k + 3 / s)) := fun E => by
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
      ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
      Measure.toPMF_toMeasure, Measure.toPMF_toMeasure,
      Measure.map_apply hf₁ MeasurableSet.of_discrete,
      Measure.map_apply (by fun_prop : Measurable f₂) MeasurableSet.of_discrete]
    have hsub : f₁ ⁻¹' E ⊆ f₂ ⁻¹' E ∪ {t : ℝ | f₁ t ≠ f₂ t} :=
      fun t ht => (eq_or_ne (f₁ t) (f₂ t)).imp
        (fun h => by simpa only [Set.mem_preimage, h] using ht) id
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans <| add_le_add le_rfl <|
      (measure_mono (roundMod_floor_ne_subset_iUnion q k μ)).trans
        (ProbabilityTheory.gaussianReal_iUnion_unitIco_le hs (by positivity))
  have hcomb := (hfloor ▸ (closeTo_discreteGaussianInt_floor_gaussianReal s hs).map _).trans
    (hscale ▸ hstep2)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hcomb
  exact hcomb.mono (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))

end ZLattice

end Discretization

end Cslib.ForMathlib
